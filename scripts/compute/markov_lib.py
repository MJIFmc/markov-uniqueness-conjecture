#!/usr/bin/env python3
"""Markov 方程 x^2+y^2+z^2 = 3xyz 的枚举工具（公共库）。

约定：三元组一律写成有序形式 x <= y <= z（正整数）。
子节点（Vieta 树）：(x, z, 3xz-y) 与 (y, z, 3yz-x)；x=y 时两者重合。
树根为 (1,1,1)。

本文件只提供函数，不含实验逻辑；实验脚本见同目录其余文件。
"""
from __future__ import annotations

import heapq
import math
from typing import Iterator, List, Tuple

Triple = Tuple[int, int, int]


def is_markov(t: Triple) -> bool:
    """三元组是否满足 Markov 方程。"""
    x, y, z = t
    return x * x + y * y + z * z == 3 * x * y * z


def children(t: Triple) -> List[Triple]:
    """有序三元组 x<=y<=z 的子节点（已自动有序；x=y 时两个子节点重合，只返回一次）。"""
    x, y, z = t
    c1 = (x, z, 3 * x * z - y)
    c2 = (y, z, 3 * y * z - x)
    # 两个子节点的最大元素都 >= z，且 (3x-1)z >= y 保证有序
    assert c1[0] <= c1[1] <= c1[2], t
    assert c2[0] <= c2[1] <= c2[2], t
    return [c1] if c2 == c1 else [c1, c2]


def tree_bestfirst(N: int) -> Iterator[Tuple[Triple, int]]:
    """按最大元素递增（小顶堆）枚举所有 max<=N 的有序三元组，产出 (三元组, 深度)。

    深度：根 (1,1,1) 深度为 0。剪枝是精确的，因为子节点的最大元素严格大于父节点的。
    """
    if N < 1:
        return
    heap = [(1, (1, 1, 1), 0)]
    while heap:
        m, t, d = heapq.heappop(heap)
        if m > N:
            break
        yield t, d
        for c in children(t):
            if c[2] <= N:
                heapq.heappush(heap, (c[2], c, d + 1))


def tree_dfs(N: int) -> Iterator[Triple]:
    """迭代 DFS（显式栈，无递归）枚举所有 max<=N 的有序三元组。"""
    if N < 1:
        return
    stack = [(1, 1, 1)]
    while stack:
        t = stack.pop()
        yield t
        for c in children(t):
            if c[2] <= N:
                stack.append(c)


def _solve_z(x: int, y: int, M: int) -> List[Triple]:
    """给定 x<=y，解 t^2 - 3xy t + (x^2+y^2) = 0 的两个根，返回满足 y<=z<=M 且是解的三元组。"""
    s = 3 * x * y
    D = s * s - 4 * (x * x + y * y)
    if D < 0:
        return []
    r = math.isqrt(D)
    if r * r != D or (s + r) & 1:
        return []
    out = []
    for z in ((s + r) // 2, (s - r) // 2):
        if y <= z <= M and x * x + y * y + z * z == 3 * x * y * z:
            out.append((x, y, z))
    return out


def brute_force(M: int) -> Iterator[Triple]:
    """不引用任何引理的暴力枚举：所有 1<=x<=y<=z<=M 的解。

    对每个 (x,y) 解关于 z 的二次方程。复杂度 O(M^2)，只用于小范围。
    """
    for x in range(1, M + 1):
        for y in range(x, M + 1):
            yield from _solve_z(x, y, M)


def brute_force_window(M: int) -> Iterator[Triple]:
    """只引用下降不等式 (3x-1)y <= z（唯一例外是 (1,1,1)）的枚举，复杂度约 (M/3) ln M。

    下降不等式本身是初等的：z' = 3xy-z 满足 z z' = x^2+y^2 > 0，且
    f(y) = y^2 - 3xy^2 + x^2+y^2 = x^2 - (3x-2)y^2 <= 0（等号仅 x=y=1）。
    """
    if M == 1:
        yield (1, 1, 1)  # M>=2 时 (1,1,1) 已由下面的循环给出（x=y=1 的小根）
    x = 1
    while x * (3 * x - 1) <= M:
        ymax = M // (3 * x - 1)
        for y in range(x, ymax + 1):
            yield from _solve_z(x, y, M)
        x += 1


def max_bound_for_smallest(a: int) -> int:
    """若 (x,y,a) 是解且 x<=y<=a，则 x(3x-1) <= a（a>=2），故 x 不超过本函数返回值。

    证明：a = 3xy - z'，z' = 3xy-a <= y（见 brute_force_window 的说明），x<=y。
    """
    if a < 2:
        return 1
    return (1 + math.isqrt(1 + 12 * a)) // 6


def markov_numbers(N: int) -> List[Tuple[int, Triple, int]]:
    """所有 max<=N 的 (最大数, 三元组, 深度)，按最大数递增。"""
    return [(t[2], t, d) for t, d in tree_bestfirst(N)]


def parse_bound(s: str) -> int:
    """把 '10**15' / '1e15' / '12345' 解析成整数。"""
    s = s.strip()
    if "e" in s.lower() and "**" not in s:
        m, e = s.lower().split("e")
        return int(m) * 10 ** int(e)
    return int(eval(s, {"__builtins__": {}}, {}))
