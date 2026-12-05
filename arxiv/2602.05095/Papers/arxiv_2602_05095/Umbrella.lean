module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Chris Cummins, Ben Eltschig,
   Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather,
   Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex
   Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang, "Dead ends
   in square-free digit walks", arXiv:2602.05095 (v2), https://arxiv.org/abs/2602.05095. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.DigitWalk.Basic
public import Papers.arxiv_2602_05095.EulerProduct
public import Papers.arxiv_2602_05095.InclusionExclusion
public import Papers.arxiv_2602_05095.LocalObstruction
public import Papers.arxiv_2602_05095.NumericalDensity
public import Papers.arxiv_2602_05095.PrimePowerTails
public import Papers.arxiv_2602_05095.SieveAsymptotics
public import Papers.arxiv_2602_05095.StochasticModel

/-!
# Dead Ends in Square-Free Digit Walks (`arXiv:2602.05095v2`)

Umbrella module exporting the Lean 4 formalization of:

- Evan Chen, Chris Cummins, Ben Eltschig, Dejan Grubisic, Leopold Haller, Letong Hong,
  Andranik Kurghinyan, Kenny Lau, Hugh Leather, Seewoo Lee, Aram Markosyan, Ken Ono,
  Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex Schneidman, Volker Seeker,
  Shubho Sengupta, Ishan Sinha, Jimmy Xin, and Jujian Zhang,
  *Dead ends in square-free digit walks*, `arXiv:2602.05095v2` (`math.CO`, 2026),
  https://arxiv.org/abs/2602.05095.

Every definition, lemma, proposition, theorem, and numerical enclosure in this formalization is
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorems. The open Infinite Square-Free Digit Walk Conjecture of Miller et al.
(Section 1) is stated as the `Prop` predicate `Nat.SquarefreeDigitWalkConjecture` in
`PaperLib.NumberTheory.DigitWalk.Basic` and is not assumed in any unconditional result.
Non-mathematical narrative in Section 3 (*AxiomProver* process description) has no theorem
content.

## Module map

- `PaperLib.NumberTheory.DigitWalk.Basic`: constrained base-$b$ digit walks, rooted digit-walk
  trees, Kőnig's lemma equivalence for infinite walks, `Nat.IsSquarefreeDeadEnd`, and the open
  conjecture `Nat.SquarefreeDigitWalkConjecture`.
- `Papers.arxiv_2602_05095.LocalObstruction`: Chinese Remainder Theorem residue-set product
  formula, digit sets $\mathcal{D}_b$ and $\mathcal{D}$, bad residue sets
  $B_{p,b}(S)$, local obstruction counts $\nu_{p,b}(S)$, and explicit prime-by-prime formulas.
- `Papers.arxiv_2602_05095.EulerProduct`: truncated and infinite Euler products $C_{b,z}(S)$
  and $C_b(S)$, absolute convergence and $O(1/z)$ tail bounds,
  dead-end density constants $c_{\mathrm{dead}}(b)$ and $c_{\mathrm{dead}}$, and the Section 4.2
  logarithmic prime-power double-series identity.
- `Papers.arxiv_2602_05095.InclusionExclusion`: Möbius square-free indicator (`\eqref{sqrfree}`),
  dead-end indicator identity, exact digit inclusion-exclusion, elementary
  residue counting in $[1, X]$, and Section 1 concrete walk and dead-end witnesses including
  $N = 231546210170694222$.
- `Papers.arxiv_2602_05095.SieveAsymptotics`: $z$-sifted counting,
  large-prime square tail bounds, simultaneous square-free
  asymptotics, strict positivity $c_{\mathrm{dead}}(b) > 0$ for every
  $b \ge 2$, and the main asymptotic theorems in base $b$ and base $10$.
- `Papers.arxiv_2602_05095.StochasticModel`: the Section 1 "Blind Unlimited Model" branching
  recursion $P_{k+1} = ((1 - \rho) + \rho P_k)^{10}$ with $\rho = 6/\pi^2$, convergence to the
  extinction limit $\ell$, and certified rational enclosures for $\rho P_1$ and $\ell$.
- `Papers.arxiv_2602_05095.PrimePowerTails`: certified rational enclosures for the prime-power
  tail series $S_k = \sum_{p > 73} p^{-2k}$ ($k = 1, 2, 3$) via $\zeta(2)$, $\zeta(4)$, and
  $\zeta(6)$.
- `Papers.arxiv_2602_05095.NumericalDensity`: exact rational linear combinations over tail
  Euler products $\prod_{p \ge 7} (1 - a/p^2)$, certified enclosure
  $1.31705 \times 10^{-9} < c_{\mathrm{dead}} < 1.31706 \times 10^{-9}$, ratio comparison against
  the stochastic prediction $\rho P_1$, and certified enclosures for Table 1 prime bases
  $b \in \{2, 3, 5, 7\}$.

## Formalization Notes

None. See `README.md`.
-/

public section

namespace Papers.arxiv_2602_05095

/-- Combined statement of the main decimal dead-end theorem (`\label{thm:main}`, Section 1):
the decimal dead-end counting function satisfies
$D(X) = c_{\mathrm{dead}} X + O(X / \sqrt{\log X})$ uniformly for all $X \ge 3$, with certified
numerical enclosure $1.31705 \times 10^{-9} < c_{\mathrm{dead}} < 1.31706 \times 10^{-9}$. -/
theorem main_decimal_deadEnd_theorem :
    ((131705 : ℝ) / 10 ^ 14 < decimalDeadEndDensity ∧
      decimalDeadEndDensity < (131706 : ℝ) / 10 ^ 14) ∧
      ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
        |(decimalDeadEndCount X : ℝ) - decimalDeadEndDensity * X| ≤
          K * (X / Real.sqrt (Real.log X)) :=
  ⟨decimalDeadEndDensity_bounds, decimalDeadEndCount_asymptotic.2⟩

end Papers.arxiv_2602_05095
