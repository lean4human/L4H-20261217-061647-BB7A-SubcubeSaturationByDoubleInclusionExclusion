# Exact subcube saturation by a finite sum

## Original statement

For $2\le m\le d$, prove that $\operatorname{sat}(Q_d,Q_m)=R$, including attainment and a lower bound for every saturated graph.

## Source or original work

The Garden asks for the general minimum. Morrison, Noel and Scott establish the order of growth. The finite sum is proposed here.

## Definitions and assumptions

For a finite simple graph with edge set $E$, a spanning edge set $F$ is saturated for a family $\mathcal C$ of forbidden edge sets if it contains none of them but adding any one missing host edge creates one. Write $\operatorname{sat}$ for the fewest edges in such an $F$. The cube $Q_d$ has binary words of length $d$ as vertices and edges between words differing in exactly one coordinate. Take all edge sets of copies of $Q_m$ in $Q_d$ as $\mathcal C$. A copy is an injective map of vertices that preserves edges. Write $N=|E|$, $b=2^N+1$ and $\mathcal D_U=\{C\setminus U:C\in\mathcal C,\ |C\cap U|\le1\}$. Define $Z=\sum_{U\subseteq E}(-b)^{|U|}\sum_{A\subseteq\mathcal D_U}(-1)^{|A|}(1+b)^{|(E\setminus U)\setminus\bigcup A|}$ and $R=N-\lfloor\log_b |Z|\rfloor$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Saturation in the Hypercube

https://web.archive.org/web/20260615233059id_/https://openproblemgarden.org/op/saturation_in_the_hypercube

File SHA-256: aedef6b6262ed8bf21410e315ec896aab5bf647105d0ead0f8c8cd32c9a0b50d

Open Problem Garden, node 60002, Discussion, minimum subcube saturation

Another open problem is to determine the saturation number of sub-hypercubes in $ Q_d $. This was first considered by Johnson and Pinto [JP] who proved that $ \text{sat}(Q_d,Q_m) = o\left(|E(Q_d)|\right) $ for fixed $ m $ and $ d\to \infty $. This upper bound was improved to $ (1+o(1))72m^2 2^d $ by Morrison, Noel and Scott [MNS]. The best known lower bound on $ \text{sat}(Q_d,Q_m) $ for fixed $ m $ and large $ d $, also due to [MNS], is $ (m-1-o(1))2^d $.
