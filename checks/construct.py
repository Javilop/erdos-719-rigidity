"""Construct a cover realizing the bounds in Theorem 1.

The inputs are a family of four-sets and a maximum packing in it.
The procedure verifies the returned cover, not the maximality by size.
"""
from basics import System, check, complete, faces, key, meet, common, only, pair_four
from transfer import fallback


def protect(s, u, local):
    # Discount one three-mark row and protect it from any prescription.
    x = min(s.three, key=key)
    choices = u & x if len(u & x) == 2 else u
    if s.private[u]:
        choices = choices - (u - only(s.private[u]))
    d = min(choices)
    pay = faces(u) - {u - {d}}
    req = {v:set() for v in s.rich}
    for t in local:
        if faces(t) & pay:
            continue
        owners = s.contact[t] - {u}
        check(owners and x not in owners, "protected contact")
        v = min(owners, key=key)
        req[v].add(t & v)
    for v in s.rich:
        if v == x:
            pay.update(pair_four({x} | s.private[x]))
        else:
            pay.update(complete(s.top[v], req[v]))
    return pay


def product(s, u, local):
    # With all supports full and mutually separated the neighborhood
    # at u is either a book or contained in a single top.
    if len({u - t for t in local - {u}}) <= 1:
        pay = common(local)
        for v in s.rich:
            pay.update(complete(s.top[v]))
        return pay
    tip = only({t - u for t in local - {u}})
    req = {v:set() for v in s.rich}
    for t in local - s.private[u] - {u}:
        v = min(s.contact[t] - {u}, key=key)
        g = (v & u) | tip
        check(g <= t and g <= v and len(g) == 3, "bad product contact")
        req[v].add(g)
    pay = common({u} | s.private[u])
    for v in s.rich:
        check(len(req[v]) <= 1, "two different product contacts")
        pay.update(complete(s.top[v], req[v]))
    return pay


def cover(family, packing, stats=None):
    s = System(family, packing)
    p = len(s.weak)
    m = len(s.m)
    cap = 3*m + (p-2 if p else 0)
    pay, links, rule = fallback(s)
    r = 3*len(s.rich)
    check(all(faces(t) & pay for t in s.h), "rich part not covered")
    pure = rule == "support" and not s.two and not links
    if p == 0:
        if not pure:
            cap -= 1
        check(pure == (len(pay) == 3*m), "wrong equality branch")
    elif len(pay) <= r-2:
        for v in s.weak:
            pay.update(faces(v))
        rule += "/two saved"
    else:
        u = min(s.weak, key=key)
        local = {t for t in s.f if s.contact[t] & s.weak == {u}}
        if rule == "three":
            pay = protect(s, u, local)
            rule += "/protect"
        elif pure:
            pay = product(s, u, local)
            rule += "/product"
        else:
            check(rule == "support" and len(pay) <= r-1, "need one saving")
            z = only(s.two) if s.two else links[0][0]
            check(all(z in edge for edge in links), "extra overlap")
            first = sorted(u - z)[:2]
            pay.update(u - {i} for i in first)
            left = {t for t in local if not faces(t) & pay}
            check(all(not meet(t,z) for t in left), "exception not avoided")
            pay.update(common(left))
            rule += "/exclude"
        for v in s.weak - {u}:
            pay.update(faces(v))
    s.verify(pay, cap)
    if stats is not None:
        stats.update(cap=cap, weak=p, equality=(p == 0 and pure), rule=rule)
    return pay
