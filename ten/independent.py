"""Independent checks with named roles and unlabelled colours, Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")

# A colour is the string of all roles where it occurs. Root is R.
roles = "UAEBDXYZR"  # D = special b, X = cycle, Y = S satellite, Z = T satellite
controls = roles[:5]
bans = dict(zip(roles, ("BDYZR", "DY", "DZ", "UX", "UAEX", "BD", "UA", "UE", "U")))


def move(rem, state, alphabet):
    for r in alphabet:
        if r in controls and not rem[controls.index(r)]:
            continue
        for col in sorted(set(state)):
            if set(col).intersection(bans[r]):
                continue
            updated = list(state)
            updated.remove(col)
            updated.append("".join(sorted(set(col + r))))
            cap = tuple(x - (j == r) for x, j in zip(rem, controls))
            yield cap, tuple(sorted(updated))


# Only the three remaining control pools matter in this stronger game.
# An unassigned colour has a set of forbidden pools. Bob can consume a
# slot, remove an unassigned colour, forbid one pool, or pass.
@cache
def reserve(cap, pool):
    if not pool:
        return True
    if any("B" in r for r in pool) or len(pool) > sum(cap):
        return False

    def assign(c, p):
        for i, value in enumerate(p):
            for j, key in enumerate("AEB"):
                if c[j] and key not in value:
                    yield (tuple(n - (j == k) for k, n in enumerate(c)),
                           p[:i] + p[i + 1:])

    trials = {(cap, pool)}
    trials.update(assign(cap, pool))
    for j, n in enumerate(cap):
        if n:
            trials.add((tuple(m - (k == j) for k, m in enumerate(cap)), pool))
    for i, value in enumerate(pool):
        for k in "AEB":
            alt = list(pool)
            alt[i] = "".join(sorted(set(value + k)))
            trials.add((cap, tuple(sorted(alt))))
    return all(not p or any(reserve(*a) for a in assign(c, p)) for c, p in sorted(trials))


def ready(cap, state):
    if cap[-1]:
        return False
    n = sum("U" in c for c in state)
    if n >= 3:
        return True
    if n != 2 or any("U" in c and "X" in c for c in state):
        return False
    pool = tuple(sorted("".join(k for k, x in zip("AEB", "YZX") if x in c)
                        for c in state if not set(c).intersection(controls)))
    return reserve(cap[1:4], pool)


@cache
def opening(cap, state, depth):
    if ready(cap, state):
        return True
    if not depth or not any(move(cap, state, controls)):
        return False
    for c, s in move(cap, state, "YZXAEBUDR"):
        if not c[-1] and sum("U" in x for x in s) >= 3:
            continue
        if not any(opening(v, w, depth - 1) for v, w in move(c, s, "UDBAE")):
            return False
    return True


def geometry():
    n = [set() for _ in range(129)]
    edges = Path("129.edges").read_text().splitlines()
    assert len(edges) == len(set(edges)) == 1364
    for e in edges:
        i, j = map(int, e.split())
        assert 0 <= i < j < len(n)
        n[i].add(j)
        n[j].add(i)
    role = "UUUUAEBBD" + "Y"*30 + "Z"*20 + "RXXXXXX"*10
    assert len(role) == len(n)
    for i, r in enumerate(role):
        for j, u in enumerate(role):
            if i < 9 or j < 9:
                assert (j in n[i]) == (u in bans[r])
        if r in "BDYZR":
            assert n[i] <= n[8]
    from itertools import combinations
    supports = {}
    for z in range(9,59):
        block = frozenset((x-59)//7 for x in n[z] if x>=59)
        assert len(block) == (3 if z<29 else 9 if z<39 else 2)
        assert block not in supports
        supports[block]=z
    for block in supports:
        if len(block)<9:assert all((i<5)==(min(block)<5) for i in block)
    for clean in combinations(range(10),4):
        dirty=set(range(10))-set(clean)
        for omitted in dirty:
            z=supports[frozenset(range(10))-{omitted}]
            assert 29<=z<39
            for touched in clean:
                assert any(frozenset(a) in supports for a in combinations(set(clean)-{touched},2))
    tests=0
    for free in combinations(range(10),5):
        a=next(b for b in combinations(free,3) if frozenset(b) in supports)
        # After the first move, a reply can hit one unit, or the T for one pair.
        # Charge a T to its smaller endpoint. The two others remain usable.
        for i in a:
            b=frozenset(a)-{i}
            assert supports[b]>=39
            for j in b:
                survivor=next(iter(b-{j}))
                assert survivor not in (i,j)
                tests+=1
    print("Projected replies",tests)
    for g in range(10):
        root = 59+7*g
        cycle = list(range(root+1, root+7))
        assert n[root] == set(cycle) | set(range(4))
        for i, x in enumerate(cycle):
            expected = {root, 6, 7, 8, cycle[i-1], cycle[(i+1)%6]}
            for block,z in supports.items():
                if g in block and i not in (0,2 if z<39 else 4):expected.add(z)
            assert n[x] == expected
            for guard in (0, 4, 5):
                assert any(n[cycle[j%6]] - set(cycle) <= n[x] | n[guard]
                           for j in (i-2, i+2))
    # Every cycle vertex and every control/root has now been checked.
    assert all(all(role[j] in "UAEX" for j in n[i]) for i, r in enumerate(role) if r in "YZ")
    print("Verified graph incidence, triple and pair supports and exterior partners.")


def play(r, i, c):
    return r[:i] + (c,) + r[i+1:]


def sound(r, special=None):
    # Try to block each blank with both orders of the two base colours.
    for i, x in enumerate(r):
        if x or i == special:
            continue
        for a, b in ((1, 2), (2, 1)):
            if r[i-1] in (0, a) and r[(i+1)%6] in (0, b):
                if r[i-2] != a and r[(i+2)%6] != b:
                    return False
    return True


def replies(r):
    for i, x in enumerate(r):
        if not x:
            for c in {1, 2} - {r[i-1], r[(i+1)%6]}:
                yield i, c, play(r, i, c)


def local():
    stats = Counter()
    for r in product((0, 3), repeat=6):
        if r.count(0) % 2:
            stats["idle"] += 1
            assert r.count(3) == 1 or any(sound(t) for _, _, t in replies(r))
        for j, c, t in replies(r):
            if 0 not in t:
                stats["full"] += 1
            elif any(sound(q) for _, _, q in replies(t)):
                stats["normal"] += 1
            else:
                stats["special"] += 1
                assert r.count(3) == 1
                i = r.index(3)
                assert (i-j)%6 == 3
                for d in (1, -1):
                    # Partner j' = i + 2d. Its other neighbour borders i.
                    dest = (i-d)%6
                    assert (dest, c, play(t, dest, c)) in set(replies(t))
                    assert sound(play(t, dest, c), (i+2*d)%6)
    print("Cycle checks", dict(stats))


@cache
def trap(m, r, bob):
    options = [(i, c) for i, x in enumerate(r) if not x
               for c in range(1, (m if i == 0 else 2)+1)
               if c not in (r[i-1], r[(i+1)%6])]
    if any(not x and not any(i == j for j, _ in options) for i, x in enumerate(r)):
        return True
    if 0 not in r:
        return False
    children = (trap(m, play(r, i, c), not bob) for i, c in options)
    return any(children) if bob else trap(m, r, True) and all(children)


if __name__ == "__main__":
    geometry()
    local()
    for m in (3, 4):
        assert trap(m, (0,)*6, False)
    print("Both last-cycle traps checked with Alice passes.")
    assert opening((3, 1, 1, 2, 1), ("", "", "", "", "U"), 3)
    print("Opening and assignment checks", opening.cache_info(), reserve.cache_info())
