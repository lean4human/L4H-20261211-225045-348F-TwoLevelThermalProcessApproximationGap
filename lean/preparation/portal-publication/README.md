# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A positive approximation gap for two-level thermal processes

## Original statement

    Take the initial and target probability vectors
    $$
    p=(1,0,\ldots,0),\qquad
    r=\left(1-\sum_{i=1}^{d-1}q_i,\ q_1,\ldots,q_{d-1}\right).
    $$
    Let $R$ be the convex hull of all outputs from $p$ under finite products of two-level thermal processes, with the empty product acting as the identity. The pair of levels may vary from step to step. Use the distance $\|x-r\|_1=\sum_{i=0}^{d-1}|x_i-r_i|$.
    
    Mazurek and Horodecki ask whether every $\varepsilon>0$ admits an $x\in R$ with $\|x-r\|_1\le\varepsilon$. Their result gives a negative answer. For each system and temperature satisfying the assumptions, there exists a $\delta>0$ such that $\|x-r\|_1\ge\delta$ for every $x\in R$.

## Source or original work

    Paweł Mazurek and Michał Horodecki, Decomposability and convex structure of thermal processes, New Journal of Physics 20 (2018), 053040. In the second arXiv version, the authors pose and answer this question in Section Five, pages ten through twelve. The states are given in Equation One on page three, and the matrix model follows Definition One on page two.

## Definitions and assumptions

    Fix a Hamiltonian with $d\ge 3$ levels indexed by $0,\ldots,d-1$, energies $E_i\ge 0$ and ground energy $E_0=0$. Fix a finite positive inverse temperature $\beta$ and write $q_i=e^{-\beta E_i}$. Assume $\sum_{i=1}^{d-1}q_i\le 1$.
    
    A thermal process is a real matrix $T$ with $T_{ij}\ge 0$, $\sum_i T_{ij}=1$ for every $j$, and $Tq=q$. Preserving $q$ is equivalent to preserving the normalized Gibbs vector. A two-level thermal process is the identity outside a chosen two-level block, with zero entries between that block and its complement. The Hamiltonian and temperature are fixed in every factor of every product.
