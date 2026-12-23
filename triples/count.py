"""Enumerate costs of the two block designs, up to the first cost cutoff."""
from math import comb
if not __debug__: raise SystemExit("Enable assertions")
def costs():
    for n in range(19):
        yield 7*n+comb(n,2)+comb(n,3), max(n-2,0)
        yield 15*n+comb(n,2), max(n-1,0)
# The only larger blocks start at 7*19 vertices or more.
prices=[0]
for i in range(1,8):
    prices.append(min(c+prices[max(0,i-k)] for c,k in costs() if k))
assert prices==[0,25,38,55,76,93,110,131]
assert 7*19>prices[-1]
assert sum(7*n+comb(n,2)+comb(n,3) for n in [5,6])+9==141
print("Minimum block costs at thresholds 0 through 7",prices)
