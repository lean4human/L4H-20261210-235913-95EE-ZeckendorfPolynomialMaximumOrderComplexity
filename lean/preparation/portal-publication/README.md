# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum order complexity of polynomial Zeckendorf subsequences

## Original statement

    Do the following two bounds hold for every monic polynomial $P\in\mathbb Z[X]$ of degree $d\ge 2$ with $P(\mathbb N_0)\subseteq\mathbb N_0$? Write $S_{Z,P}=(s_Z(P(n))\bmod 2)_{n\ge 0}$. The conjecture asserts that there are positive real constants $c,C$ and an integer $N_0\ge 2$, which may depend on $P$, such that for every integer $N\ge N_0$,
    $$
    cN^{1/(2d)}\le M(S_{Z,P},N)\le CN^{1/(2d)}.
    $$

## Source or original work

    Damien Jamet, Pierre Popoli and Thomas Stoll, Maximum order complexity of the sum of digits function in Zeckendorf base and polynomial subsequences, arXiv:2106.09959v1 (2021). Section 3.2, Conjecture 3, p. 18. The polynomial class is specified in Section 1.3, p. 6. Definition 1 is on p. 2.

## Definitions and assumptions

    Use $F_0=0$, $F_1=1$, and $F_{j+2}=F_{j+1}+F_j$ for $j\ge 0$. For $n\in\mathbb N_0$, the Zeckendorf expansion is the unique finite sum of distinct $F_j$ with $j\ge 2$ and no consecutive indices. Let $s_Z(n)$ count the summands, with $s_Z(0)=0$.
    
    For a sequence $S=(s_i)_{i\ge 0}$ over $\mathbb F_2$ and $N\ge 2$, suppose the first $N-1$ terms are not all equal. Then $M(S,N)$ is the least positive integer $m$ for which some $f\in\mathbb F_2[x_1,\ldots,x_m]$ satisfies
    $$
    s_{i+m}=f(s_i,\ldots,s_{i+m-1})\qquad\text{for every }i\ge 0\text{ with }i+m<N.
    $$
    If the first $N-1$ terms all equal $a$, set $M(S,N)=0$ when $s_{N-1}=a$ and $M(S,N)=N-1$ when $s_{N-1}\ne a$.
