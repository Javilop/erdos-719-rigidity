"""Basic operations on four-sets, their triples, and maximum packings.

All labels are integers. The check on the supplied packing is structural.
The hypothesis that its size is maximum is not checked here.
"""
from itertools import combinations


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def key(a):
    return tuple(sorted(a))


def only(a):
    check(len(a) == 1, "expected a singleton")
    return next(iter(a))


def faces(v):
    return {v - {x} for x in v}


def meet(x, y):
    return len(x & y) >= 3


def complete(top, required=()):
    """Pay for the five members using at most three triples."""
    req = set(required)
    check(len(top) == 5, "a five-point support is needed")
    check(len(req) <= 2 and all(len(q) == 3 and q <= top for q in req),
          "bad prescription for a top")
    left = {t for t in faces(top) if not any(q <= t for q in req)}
    a = sorted(left, key=key)
    req.update(x & y for x, y in zip(a[::2], a[1::2]))
    if len(a) % 2:
        req.add(a[-1] - {min(a[-1])})
    check(len(req) <= 3, "too many payments")
    return req


def pair_four(group):
    check(len(group) == 4, "four present members required")
    x, y, z, t = sorted(group, key=key)
    check(meet(x, y) and meet(z, t), "wrong pairs")
    return {x & y, z & t}


def common(group):
    if not group:
        return set()
    a = set(next(iter(group)))
    for v in group:
        a.intersection_update(v)
    check(len(a) >= 3, "no common triple")
    return {frozenset(sorted(a)[:3])}


class System:
    def __init__(self, family, packing):
        self.f, self.m = (set(map(frozenset, q)) for q in (family, packing))
        f, m = self.f, self.m
        check(m <= f, "row outside family")
        check(all(len(t) == 4 and all(isinstance(a, int) for a in t)
                  for t in f), "need four distinct integers")
        index = {}
        for v in m:
            for g in faces(v):
                check(g not in index, "rows touch")
                index[g] = v
        self.index = index
        self.contact = {t: {index[g] for g in faces(t) if g in index} for t in f}
        self.private = {v: set() for v in m}
        for t in f - m:
            rows = self.contact[t]
            check(rows, "a member misses the packing")
            if len(rows) == 1:
                self.private[only(rows)].add(t)
        check(all(meet(x, y) for ps in self.private.values()
                  for x, y in combinations(ps, 2)), "incompatible private members")
        self.weak = {v for v in m if len(self.private[v]) <= 1}
        self.rich = m - self.weak
        self.h = {t for t in f if not self.weak & self.contact[t]}
        self.marks = {v: {only(v - p) for p in self.private[v]} for v in self.rich}
        self.books, self.two, self.three, self.full = (
            {v for v in self.rich if len(self.marks[v]) == i} for i in range(1, 5))
        self.top = {
            v: v | only({p - v for p in self.private[v]}) for v in self.rich - self.books}
        check(all((faces(self.top[v]) & self.h) == self.private[v] | {v}
                  for v in self.three | self.full), "bad high-mark top")
        self.request = {}
        for v in self.two:
            z = self.top[v]
            extra = (faces(z) & self.h) - self.private[v] - {v}
            if extra:
                g = z - (v - self.marks[v])
                check(g in index and index[g] in self.rich - {v},
                      "unowned transfer request")
                self.request[v] = (index[g], g)

    def verify(self, paid, cap):
        check(len(paid) <= cap, "over budget")
        check(all(len(g) == 3 for g in paid), "payment not a triple")
        check(all(faces(t) & paid for t in self.f), "uncovered member")
