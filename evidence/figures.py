"""Write the matrices of orders 36 and 392 as images for the paper (black = +1; each entry is a square of pixels).

Usage: figures.py OUTDIR   writes OUTDIR/H36.png and OUTDIR/H392.png after checking H^T H = nI.
       figures.py compare DIR1 DIR2   checks that the images in DIR1 and DIR2 have identical pixels.
Rows and columns are in the order of Theorem 7 (Section 4): the pair (x, c) is row 2^s * index(x) + c, where the points x of
F_{q^2} = F_p[X]/(f) are listed by their coordinate vectors in lexicographic order (verify.field_logs fixes f).
"""
import itertools
import os
import sys

import numpy as np
from PIL import Image

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify  # noqa: E402


def matrix(s, p):
    f, q = verify.blocks(s, p)
    D = f.shape[0]
    pts = list(itertools.product(range(p), repeat=2))
    n = D * q * q
    H = np.zeros((n, n), dtype=np.int64)
    for xi, x in enumerate(pts):
        for xpi, xp in enumerate(pts):
            d = tuple((a - b) % p for a, b in zip(xp, x))
            H[xi * D:(xi + 1) * D, xpi * D:(xpi + 1) * D] = f[(slice(None), slice(None)) + d].T
    assert np.array_equal(H.T @ H, n * np.eye(n, dtype=np.int64))
    return H


def compare(dir1, dir2):
    """Compare the pixels of the figure images in two directories; PNG bytes depend on the zlib version."""
    for name in ("H36.png", "H392.png"):
        a = np.asarray(Image.open(os.path.join(dir1, name)))
        b = np.asarray(Image.open(os.path.join(dir2, name)))
        if a.shape != b.shape or not np.array_equal(a, b):
            sys.exit("figure %s differs" % name)


if __name__ == "__main__":
    if sys.argv[1] == "compare":
        compare(sys.argv[2], sys.argv[3])
        sys.exit(0)
    out = sys.argv[1]
    for s, p in ((2, 3), (3, 7)):
        H = matrix(s, p)
        img = np.where(H > 0, 0, 255).astype(np.uint8)      # black = +1
        k = 2048 // H.shape[0]                                # each entry becomes a k x k square of pixels, so
        img = np.kron(img, np.ones((k, k), dtype=np.uint8))   # viewers that smooth images still show sharp cells
        Image.fromarray(img).save(os.path.join(out, "H%d.png" % H.shape[0]), optimize=False)
        print("order %d: H^T H = %d I; image written" % (H.shape[0], H.shape[0]))
