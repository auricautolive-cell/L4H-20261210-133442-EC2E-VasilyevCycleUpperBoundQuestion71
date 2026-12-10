# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Vasilyev’s Question 7.1 on the strict upper bound for cycle ratios in up-down maps

## Original statement

    For every set $S\subseteq P$ and every periodic point $x\in P$ of $T_S$, let $\ell$ be the least positive period of $x$ and let $a$ be the number of up steps in that cycle. Does one always have
    $$
    2^\ell<3^{a+1}?
    $$
    Equivalently, does every cycle satisfy $a=\lfloor\ell\log_3 2\rfloor$?

## Source or original work

    Oleg Vasilyev, Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph, arXiv:2611.20344v2 (18 November 2026). §7, Question 7.1 under “Cycles,” printed and PDF p. 32, first sentence. The later conditional question asks for the supremum if the answer is negative. The map and cycles are defined in §1.1 (pp. 1–2). See §4, Theorem 4.1(c)–(d) (pp. 16–18), Table 4.1 (p. 19), and Appendix A (p. 34).

## Definitions and assumptions

    Let $P=\{1,2,3,\ldots\}$ be the positive integers. For $x\in P$ and an arbitrary subset $S\subseteq P$, define 
    $$
    U(x)=\left\lceil\frac{3x}{2}\right\rceil,\qquad
    D(x)=\left\lceil\frac{x}{2}\right\rceil.
    $$
    $$
    T_S(x)=\begin{cases}
    U(x) & x\in S,\\
    D(x) & x\notin S.
    \end{cases}
    $$
    Here $T_S^i$ denotes the $i$-fold iterate and $T_S^0$ is the identity. The least positive period $\ell\ge1$ is characterized by
    $$
    T_S^\ell(x)=x,\qquad
    T_S^k(x)\ne x\quad(1\le k<\ell).
    $$
    The cycle is $(x,T_S(x),\ldots,T_S^{\ell-1}(x))$, and its up-step count is
    $$
    a=\#\{i\in\{0,\ldots,\ell-1\}:T_S^i(x)\in S\}.
    $$
    Every visit to a member of $S$ is an actual up step, since $U(y)>y$ for all $y\in P$ and $D(y)\le y$. The fixed point $1$, when $1\notin S$, is included as a cycle of length $1$ with $a=0$. Theorem 4.1(c) gives $3^a<2^\ell$ for every cycle, which makes the two formulations in the question equivalent.
