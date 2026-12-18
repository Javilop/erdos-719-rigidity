"""Direct tests, including maximum packing and small optimum checks."""
from collections import Counter
from itertools import combinations
from random import Random
from basics import System, check, complete
from construct import cover
from transfer import transfer

def hit(a, b):
    return sum(x in b for x in a) >= 3


def larger(f, r):
    # Include/exclude search on the actual family.
    def go(rows, left):
        while len(rows) >= left:
            if left == 1:
                return True
            first, *rows = rows
            if go([t for t in rows if not hit(first, t)], left-1):
                return True
        return False

    return go(sorted(f, key=lambda a: tuple(sorted(a))), r+1)



def optimum(f):
    # Minimum cover on a small instance, by branching at an unpaid member.
    mem = list(f)
    masks = {}
    for i,t in enumerate(mem):
        for a in combinations(sorted(t), 3):
            masks[a] = masks.get(a, 0) | 1 << i
    seen = {0:0}

    def go(bits):
        if bits not in seen:
            first = (bits & -bits).bit_length()-1
            seen[bits] = 1+min(go(bits & ~masks[a]) for a in
                               combinations(sorted(mem[first]), 3))
        return seen[bits]

    return go((1 << len(f))-1)


def direct(f, m, c, exact=False):
    stats = {}
    paid = cover(f, m, stats)
    private = {v: {t for t in f-m if hit(v,t) and not any(
               hit(w,t) for w in m-{v})} for v in m}
    p = sum(len(a) <= 1 for a in private.values())
    cap = 3*len(m)+(p-2 if p else 0)
    check(p == stats["weak"] and len(paid) <= cap, "bound")
    check(all(len(a) == 3 for a in paid), "payment size")
    check(all(any(a <= t for a in paid) for t in f), "direct inclusion")
    if p == 0:
        blocks = [v.union(*private[v]) for v in m]
        equality = (len(f) == 5*len(m) and all(len(b) == 5 for b in blocks)
                    and all(not hit(u,v) for u,v in combinations(blocks, 2)))
        check(stats["equality"] == equality, "block characterization")
        if exact:
            check((optimum(f) == cap) == equality, "optimum")
        c["rich"] += 1
        c["sharp"] += int(equality)
    c[stats["rule"]] += 1

def six(c):
    ground = frozenset(range(6))
    rows = {ground - set(a) for a in combinations(ground, 2)}
    for m in range(1, 4):
        pack = {ground - {2*i, 2*i+1} for i in range(m)}
        big = [set(a) for a in combinations(rows, m+1)
               if all(not hit(u, v) for u, v in combinations(a, 2))]
        legal = 0
        extra = sorted((t for t in rows - pack if any(hit(t,u) for u in pack)), key=lambda a: tuple(sorted(a)))
        for mask in range(1 << len(extra)):
            f = pack | {t for i,t in enumerate(extra) if (mask >> i) & 1}
            if any(q <= f for q in big):
                continue
            legal += 1
            direct(f,pack,c,True)
        print("six points: packing", m, "families", legal)


def sample(c):
    rng = Random(719)
    nmax = 0
    for n in range(7, 13):
        rows = [frozenset(x) for x in combinations(range(n), 4)]
        for _ in range(500):
            f = set(rng.sample(rows, 5+rng.randrange(11)))
            m = set()
            for u in sorted(f, key=lambda a: tuple(sorted(a))):
                if all(not hit(u,t) for t in m):
                    m.add(u)
            if not larger(f,len(m)):
                direct(f,m,c,True)
                nmax += 1
    print("sample: maximum packings retained", nmax)


def blocks(c):
    # Supports are chosen on up to ten points. Each choice gives
    # every private top list with at least two distinct deletions.
    for size in range(3):
        v = frozenset(range(4))
        w = frozenset(range(4-size,8-size))
        pair = {v,w}
        ground = v | w | {8,9}
        cross = [frozenset(t) for t in combinations(sorted(ground), 4)
                 if hit(t,v) and hit(t,w)]

        def lists(a,b):
            for h in sorted(ground-a):
                menu = [a-{x}|{h} for x in sorted(a) if not hit(a-{x}|{h},b)]
                for k in range(2,len(menu)+1):
                    yield from combinations(menu,k)

        tried = kept = 0
        for left in lists(v,w):
            for right in lists(w,v):
                for mask in range(1 << len(cross)):
                    f = pair | set(left) | set(right)
                    f.update(t for i,t in enumerate(cross) if mask >> i & 1)
                    tried += 1
                    if not larger(f,2):
                        direct(f,pair,c,True)
                        kept += 1
        print("two top lists: intersection", size, "tried", tried, "kept", kept)
def eight(c):
    # At packing size two, any private list is a clique in the
    # actual intersection graph. Enumerate these directly.
    rows = [frozenset(a) for a in combinations(range(8),4)]
    for size in range(3):
        v = frozenset(range(4))
        w = frozenset(range(4-size,8-size))
        pair = {v,w}
        cross = [t for t in rows if hit(t,v) and hit(t,w)]

        def cliques(candidates):
            yield set()
            for j,t in enumerate(candidates):
                sub = [q for q in candidates[j+1:] if hit(t,q)]
                for clique in cliques(sub):
                    yield clique | {t}

        def lists(a,b):
            return list(cliques([t for t in rows if t != a and hit(t,a) and not hit(t,b)]))

        tried = kept = 0
        L, R = lists(v,w), lists(w,v)
        for left in L:
            for right in R:
                for mask in range(1 << len(cross)):
                    f = pair | left | right
                    f.update(t for i,t in enumerate(cross) if mask >> i & 1)
                    tried += 1
                    if not larger(f,2):
                        direct(f,pair,c,True)
                        kept += 1
        print("eight points: intersection",size,"tried",tried,"maximum",kept)


def examples(c):
    cycle = {frozenset(map(int,t)) for t in
             "0123 0145 1234 0234 1245 0245 0124".split()}
    pack = {frozenset(map(int,t)) for t in ("0123", "0145")}
    s = System(cycle,pack)
    check(set(s.request) == pack, "missing reciprocal transfers")
    check(len(transfer(s, pack)) <= 4, "failed reciprocal transfers")
    book = {frozenset(map(int,t)) for t in
            "0123 0345 0124 0125 0145 0245 0234".split()}
    bp = {frozenset(map(int,t)) for t in ("0123", "0345")}
    check(len(System(book,bp).books) == 2, "wrong book example")
    overlap = set()
    rows = set()
    for i in range(3):
        base = frozenset([0,1,2,3+2*i,4+2*i])
        overlap.update(base-{x} for x in base)
        rows.add(base-{2})
    isolated = frozenset(range(20,24))
    fs = {v-{j}|{k+4} for k in (0,5) for j in range(k,k+3)
          for v in [frozenset(range(k,k+4))]}
    ms = {frozenset(range(k,k+4)) for k in (0,5)}
    pairs = [(cycle,pack),(book,bp),(overlap,rows),(fs|ms,ms)]
    for f,m in pairs:
        for extra in [set(), {isolated}]:
            check(not larger(f|extra,len(m|extra)), "bad example packing")
            direct(f|extra,m|extra,c,True)
    base = frozenset(range(5))
    box = {frozenset(a) for a in combinations(sorted(base),3)}
    for g,h in combinations(box,2):
        pay = complete(base,{g,h})
        check({g,h} <= pay and len(pay) == 3, "missing prescription")
        check(all(any(p <= base-{x} for p in pay) for x in base), "payment error")
    print("examples: 8 covers, reciprocal transfers, 45 double prescriptions")


def controls():
    a, b = frozenset(range(4)), frozenset(range(4,8))
    g = frozenset([0,1,2,4])
    h = frozenset([0,1,3,5])
    z = frozenset(range(5))
    s = System({a}, {a})
    checks = [
        lambda: cover({a}, {b}),
        lambda: cover({a,b}, {a}),
        lambda: cover({a,g}, {a,g}),
        lambda: cover({a,g,h}, {a}),
        lambda: cover({z}, {z}),
        lambda: cover({a-{3}}, set()),
        lambda: complete(a),
        lambda: complete(z, {b-{4}}),
        lambda: complete(z, {a}),
        lambda: complete(z, {a-{0},a-{1},a-{2}}),
        lambda: transfer(s, {a}),
        lambda: s.verify(set(), 3),
        lambda: s.verify({a}, 3),
        lambda: s.verify({a-{1},a-{2}}, 1),
    ]
    for action in checks:
        try:
            action()
        except ValueError:
            continue
        raise RuntimeError("negative control accepted")
    print("negative controls rejected:", len(checks))


if __name__ == "__main__":
    counts = Counter()
    six(counts)
    blocks(counts)
    sample(counts)
    eight(counts)
    examples(counts)
    controls()
    for name in sorted(counts):
        print(name, counts[name])
