# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact subcube saturation by a finite sum

## Original statement

    For $2\le m\le d$, prove that $\operatorname{sat}(Q_d,Q_m)=R$, including attainment and a lower bound for every saturated graph.

## Source or original work

    The Garden asks for the general minimum. Morrison, Noel and Scott establish the order of growth. The finite sum is proposed here.

## Definitions and assumptions

    For a finite simple graph with edge set $E$, a spanning edge set $F$ is saturated for a family $\mathcal C$ of forbidden edge sets if it contains none of them but adding any one missing host edge creates one. Write $\operatorname{sat}$ for the fewest edges in such an $F$. The cube $Q_d$ has binary words of length $d$ as vertices and edges between words differing in exactly one coordinate. Take all edge sets of copies of $Q_m$ in $Q_d$ as $\mathcal C$. A copy is an injective map of vertices that preserves edges. Write $N=|E|$, $b=2^N+1$ and $\mathcal D_U=\{C\setminus U:C\in\mathcal C,\ |C\cap U|\le1\}$. Define $Z=\sum_{U\subseteq E}(-b)^{|U|}\sum_{A\subseteq\mathcal D_U}(-1)^{|A|}(1+b)^{|(E\setminus U)\setminus\bigcup A|}$ and $R=N-\lfloor\log_b |Z|\rfloor$.
