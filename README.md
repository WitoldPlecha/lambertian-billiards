# Recurrence and escape in planar Lambertian channels

[Overview (2 pages)](./paper/overview.pdf) · [Full paper (43 pages)](./paper/paper.pdf) · [Main theorems in Lean](./lean/LambertianBilliards/TwoWallTheorem.lean)

A particle travels at unit speed through a planar channel. At each regular collision it independently draws an outgoing angle $\theta$ from the inward normal with density $\tfrac12\cos\theta$ on $(-\pi/2,\pi/2)$. This is the Lambertian, or cosine, law of reflection. How fast must the channel widen for the particle to escape?

For walls $y=\pm x^\gamma$ with $x>A>0$ and $\gamma<1$, **the particle escapes to infinity almost surely exactly when $\gamma>1/2$**. At the critical profile $y=\pm\sqrt{x}$, it travels arbitrarily far to the right and returns to every open interval of the reflecting left wall infinitely often, almost surely.

The project includes a Lean 4 formalization. OpenAI Codex helped prepare the detailed exposition from the research manuscript and the Lean sources. The written proofs are drafts for independent human review.

## The original problem

In 2008, Menshikov, Vachkovskaia and Wade classified power-law channels for reflection angles bounded away from tangency. In §2.3 they asked what happens when reflections can come arbitrarily close to the tangent. The Lambertian law allows precisely such flights and has $\mathbb E[\tan^2\Theta]=\infty$. [*Asymptotic behaviour of randomly reflecting billiards in unbounded tubular domains*, §2.3](https://arxiv.org/pdf/0802.1865#page=10)

Menshikov, Popov and Wade returned to this question in **Open Problem 6.4.13**. They asked about reflection laws with $\mathbb E[\tan^2\Theta]=\infty$ and conjectured that, for the cosine law, the particle is transient if and only if $\gamma>1/2$. Corollary 3 proves this conjecture, including recurrence at equality. The broader question also concerns other reflection laws. [*Non-homogeneous Random Walks* (2016), §6.3, Eq. (6.43), and p. 307](https://www.cambridge.org/core/books/abs/nonhomogeneous-random-walks/further-applications/7FA13B9950B3BAFBDB453DFA3867C016)

Da Costa, Menshikov and Wade explicitly restated the cosine-law conjecture for a channel whose walls meet at the origin. Corollary 3 covers this geometry as well. For $A=0$ and $0<\gamma\le 1/2$, the particle comes arbitrarily close to the tip infinitely often and almost surely never hits the tip after launch. The case $A=0$, $\gamma=0$ is the recurrent half-strip. [*Stochastic billiards with Markovian reflections in generalized parabolic domains* (2023), Remark 3.3(e)](https://arxiv.org/pdf/2107.13976#page=16)

## What the width determines

The upper and lower walls may be different graphs, $u(x)$ and $\ell(x)$, for $x>A$. Assume $\ell<u$, both walls are locally Lipschitz, both have finite arclength over each $(A,b]$, and both are Lipschitz on a common tail. Write $g=(u-\ell)/2$ for the **half-width**. For sufficiently large $a$, define

$$
I_g=\int_a^\infty \frac{dx}{g(x)^2[1+\log^+(x/g(x))]},
\qquad
J_g=\int_a^\infty \frac{dx}{g(x)^2},
$$

where $\log^+r=\max(0,\log r)$. The conclusions hold from every admissible start. The first direction may have any angular density supported on directions that enter the channel for positive time.

| Geometry and condition | Conclusion |
| --- | --- |
| Any admissible walls, $I_g=\infty$ | For each fixed Borel subset of the boundary with positive arclength, the particle hits it infinitely often almost surely. |
| Any admissible walls, $J_g<\infty$ | The horizontal position $X(t)$ tends to $+\infty$ almost surely. |
| Prescribed half-width, $J_g=\infty$ | There exists a recurrent channel with the same left endpoint and exactly this half-width at every cross-section. |
| Convex tail: $u$ eventually concave and $\ell$ eventually convex | $I_g$ gives the full classification. Divergence gives recurrence and convergence gives escape. |

On a convex tail with $I_g<\infty$, the particle escapes almost surely. The limit $k=\lim_{x\to\infty}g(x)/x$ determines how it escapes. If $k=0$, it undergoes infinitely many collisions. If $k>0$, it makes a final infinite flight to the right.

For the original power-law question, substitute $g(x)=x^\gamma$. When $\gamma>1/2$, the escape integral $J_g=\int_a^\infty x^{-2\gamma}\,dx$ is finite. When $\gamma\le 1/2$, $I_g$ diverges. At equality its integrand is comparable to $1/(x\log x)$, so the square-root channel is recurrent. [Full paper, pp. 38–39](./paper/paper.pdf#page=38)

## Two channels with the same width and opposite behavior

Fix $g(x)=\sqrt{x}\log\log x$ and choose the left endpoint $A$ sufficiently large. Consider two channels with this exact half-width and the same $A$.

- With walls $-g(x)$ and $g(x)$, the particle **escapes** almost surely through infinitely many collisions.
- With walls $h(x)-g(x)$ and $h(x)+g(x)$, one can choose a piecewise linear function $h$ for which the particle **returns** almost surely.

The vertical distance between the walls is $2g(x)$ at every $x$ in both channels. Moving their midpoint to $h(x)$ changes which boundary points can be joined by a straight flight. The construction places successive peaks in $h$ so that a straight flight cannot cross an entire cell of the construction. [Geometric construction, pp. 28–29](./paper/paper.pdf#page=28) · [The two realizations in Lean](./lean/LambertianBilliards/DoubleLogRealizations.lean)

## The double-logarithmic threshold

The example above takes $\beta=1$ in the family $g(x)=\sqrt{x}(\log\log x)^\beta$. More generally, suppose that on a sufficiently large tail the prescribed half-width $g$ lies between two positive constant multiples of this profile.

- **If $\beta\le 1/2$**, every admissible channel with this half-width is recurrent. This includes the critical value $\beta=1/2$.
- **If $\beta>1/2$**, every realization with a convex tail escapes through infinitely many collisions. For the same prescribed $g$ and the same left endpoint $A$, there also exists a recurrent realization.

For the exact profile $g(x)=c\sqrt{x}(\log\log x)^\beta$, the centered channel has a convex tail. Thus, for **each fixed** $c>0$ and $\beta>1/2$, both behaviors occur at exactly the same width. [Full paper, pp. 40–41](./paper/paper.pdf#page=40)

## Repository guide

| Material | Current location |
| --- | --- |
| Two-page overview of the problem, method and results | [overview.pdf](./paper/overview.pdf) · [LaTeX source](./paper/source/overview.tex) |
| Detailed proof, with a guide to the Lean declarations on pp. 42–43 | [paper.pdf](./paper/paper.pdf) · [LaTeX source](./paper/source/paper.tex) |
| Lean 4 formalization and Lake configuration | [Lean project](./lean/) · [Main theorems](./lean/LambertianBilliards/TwoWallTheorem.lean) |

To rebuild the PDFs from `paper/`, run `pdflatex source/overview.tex` and `pdflatex source/paper.tex` twice each to resolve cross-references.

The project pins Lean and Mathlib to `v4.37.0-rc1`. To build from the current repository root, run

```sh
cd lean
lake build
```

The import `import LambertianBilliards` exposes the main results. On 13 December 2026, a local `#print axioms` check of eight compiled declarations covering the width tests, boundary returns, sharpness, convex tails, the power-law threshold and the double-logarithmic results reported only `propext`, `Classical.choice` and `Quot.sound`.
