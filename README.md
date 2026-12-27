# Equality and the tight-frame condition for six Bloch axes

## Original statement

For a nonzero sextuple, $L=6M/\sqrt{10}$ holds exactly when the vectors have the same positive length and every signed sum of the unit directions has squared length at most ten. In the equality case the unit directions have frame operator $2I_3$.

## Source or original work

Ion Nechita and Monique Laurent, December 2026 preprint on the most incompatible dichotomic qubit measurements, arXiv version one.

## Definitions and assumptions

For a family of vectors in $\mathbb R^3$, let $L$ be the sum of their lengths, $Q$ the sum of their squared lengths, and $M$ the largest length of a signed sum. There are exactly six vectors.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 5. Six settings

https://arxiv.org/pdf/2612.36545v1

Paper 6b30dbb602cdd4afa4a51587 / 6 / six-settings

SHA-256: 298681ee2d8578d3ab3060aa4cad138bd71483e73a9fa7c53e6174f128c7d05d

Section 5, Theorem 5.3, equality statement and equation 5.10, page 17

If $x\ne0$, equality holds in (5.9) if and only if (i) $\|x_1\|=\cdots=\|x_6\|=:\ell>0$, and (ii) the unit vectors $u_i=x_i/\ell$ satisfy $\|\sum_{i=1}^6\varepsilon_i u_i\|\le\sqrt{10}$ for every $\varepsilon\in\{\pm1\}^6$. In that case, $M(x)=\sqrt{10}\,\ell$, $L(x)=6\ell$, and the unit vectors form a tight frame of $\mathbb R^3$.
