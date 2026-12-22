"""Are the tables of verschmelzen/weights.py (closed form of BEWEIS.md, section 4) the same linear conditions as those of weights.py here?
usage: compare_weights.py own.bin reviewed.bin"""
import struct
import sys


def read(name):
    b, i, out = open(name, "rb").read(), 0, {}
    while i < len(b):
        N, L, rows = struct.unpack_from("iii", b, i)
        size = rows * 2 * L
        out[N, L] = (rows, b[i + 12:i + 12 + 8 * size])
        i += 12 + 8 * size
    return out


a, b = read(sys.argv[1]), read(sys.argv[2])
common = sorted(set(a) & set(b))
different = [x for x in common if a[x] != b[x]]
tiny = min(abs(x) for _, d in b.values() for x in struct.unpack(f"{len(d) // 8}d", d) if x)
print(f"{len(b)} tables under review, {len(common)} compared, {len(different)} differ {different[:5]}, smallest nonzero weight under review {tiny:.1e}")
