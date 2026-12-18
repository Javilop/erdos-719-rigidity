"""Savings in the part with no weak rows."""
from itertools import combinations
from basics import check, complete, faces, key, pair_four


def book(s, v, chosen):
    base = v - s.marks[v]
    tips = {next(iter(p - v)) for p in s.private[v]}
    if chosen or len(tips) > 2:
        return {base}
    pairs = [set(a) for a in combinations(sorted(base), 2)
             if (v - set(a)) | tips in s.rich]
    check(len(pairs) <= 1, "two forbidden pairs")
    return {base} | {v - {b} for pair in pairs for b in pair}


def transfer(s, senders):
    """Discount two-mark sources under the distinct-tip condition."""
    senders = set(senders)
    check(not s.books and senders <= s.two, "transfer needs tops and two-mark sources")
    req = {v: set() for v in s.rich}
    for v in senders & s.request.keys():
        w, g = s.request[v]
        req[w].add(g)
    exposed = [v for v in s.two if req[v]]
    check(len({s.top[v] - v for v in exposed}) == len(exposed),
          "exposed receivers have equal tips")
    pay = set()
    for v in s.rich:
        z = s.top[v]
        want = req[v]
        if v in senders:
            check(len(want) <= 1, "a sender may receive just one prescription")
            if want:
                pay.update(want)
                pay.add(z - s.marks[v])
            else:
                pay.update(v - {b} for b in s.marks[v])
        elif v in s.two and not want:
            pay.update(v - {b} for b in s.marks[v])
            pay.add(z - (v - s.marks[v]))
        else:
            pay.update(complete(z, want))
    check(all(faces(t) & pay for t in s.h), "transfer failed to cover")
    check(len(pay) <= 3 * len(s.rich) - len(senders), "transfer price")
    return pay


def two_senders(s):
    check(len(s.two) >= 2, "two senders required")
    for v in sorted(s.request, key=key):
        if s.request[v][0] in s.two:
            return {v, s.request[v][0]}
    return set(sorted(s.two, key=key)[:2])


def support_cover(s):
    """Used with at most one two-mark row and otherwise full rows."""
    order = sorted(s.rich, key=key)
    req = {v: set() for v in order}
    links = [(v,w) for v,w in combinations(order, 2)
             if len(s.top[v] & s.top[w]) >= 3]
    for v,w in links[:2]:
        g = frozenset(sorted(s.top[v] & s.top[w])[:3])
        req[v].add(g)
        req[w].add(g)
    pay = set()
    for v in order:
        if v in s.two and not any(v in edge for edge in links):
            check(v not in s.request, "isolated top makes a request")
            pay.update(v - {b} for b in s.marks[v])
        else:
            pay.update(complete(s.top[v], req[v]))
    check(all(faces(t) & pay for t in s.h), "support cover failed")
    return pay, links


def fallback(s):
    """Two savings, or a zero/one-defect support configuration."""
    if s.books:
        pay = set()
        chosen = min(s.books, key=key)
        for v in s.books:
            pay.update(book(s, v, v == chosen))
        for v in s.rich - s.books:
            z = s.top[v]
            if v in s.two:
                pay.update(v - {b} for b in s.marks[v])
                pay.add(z - (v - s.marks[v]))
            else:
                pay.update(complete(z))
        return pay, [], "book"
    if len(s.two) >= 2:
        return transfer(s, two_senders(s)), [], "transfer"
    if s.three:
        pay = set()
        for v in s.rich:
            if v in s.three:
                pay.update(pair_four({v} | s.private[v]))
            else:
                pay.update(complete(s.top[v]))
        return pay, [], "three"
    pay, links = support_cover(s)
    return pay, links, "support"
