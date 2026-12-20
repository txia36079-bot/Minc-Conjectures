"""Check augmented minors, column formulas, and alternating-path identities."""
from random import Random
from identities import trial

rng = Random(50277)
total = 0
for n in range(3, 6):
    for k in (n, n+1, n+3, n+6):
        for r in range(2, n+1):
            trial(n, k, r, rng=rng, sparse=False)
            total += 1
print("Passed", total, "rational arithmetic tests including (5), (10), (29), (32) quotient, (34), (37) both modes and (51)")
