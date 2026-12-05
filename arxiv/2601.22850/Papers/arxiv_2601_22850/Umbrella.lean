module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glaydston C. Bento, Boris S. Mordukhovich,
   Tiago S. Mota, Antoine Soubeyran, "Convergence Rates for the Alternating Minimization
   Algorithm in Structured Nonsmooth and Nonconvex Optimization", arXiv:2601.22850,
   https://arxiv.org/abs/2601.22850v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_22850/README.md.
-/

public import Papers.arxiv_2601_22850.Basic
public import Papers.arxiv_2601_22850.PLKCalculus
public import Papers.arxiv_2601_22850.ConvergenceRates

/-!
# Convergence Rates for Alternating Minimization in Structured Nonsmooth Optimization

Formalization under standard Lean axioms of:
- Glaydston C. Bento, Boris S. Mordukhovich, Tiago S. Mota, and Antoine Soubeyran,
  *Convergence Rates for the Alternating Minimization Algorithm in Structured Nonsmooth and
  Nonconvex Optimization*, `arXiv:2601.22850v1` (`https://arxiv.org/abs/2601.22850v1`, 2026).

## Mathematical Scope

This umbrella module re-exports the three component modules covering Sections 1–4 of
`arXiv:2601.22850v1` on canonical real Hilbert, normed, and Euclidean product spaces (`WithLp 2`
and `PiLp 2`), and provides direct equivalence and transfer corollaries phrasing the Section 3
Polyak–Łojasiewicz–Kurdyka (`PLK`) calculus and examples in terms of `HasExponentPLKAt`,
`HasLowerExponentPLKAt`, and `IsMinimalExponentPLKAt`:

- `Papers.arxiv_2601_22850.Basic`: structured cost `structuredCost f Q g`, standing assumptions
  `HasStandingAssumptions` (`(ℋ)`) and `HasInitialStepAssumptions` (`(ℋ₁)`), proximal alternating
  minimization dynamics `IsProximalAMSeq`, finite-dimensional iterate existence, sufficient
  decrease, square-summable steps, Mordukhovich limiting subgradient relative-error bounds,
  cluster-point `M`-stationarity, and `HasBasicPLKAt`, `HasExponentPLKAt`, and
  `HasLowerExponentPLKAt`.
- `Papers.arxiv_2601_22850.PLKCalculus`: minimal Łojasiewicz exponent predicate
  `IsMinimalLojasiewiczExponentAt`, scalar consistency with lower exponents (`1 / 3 < 1 / 2`),
  block-separable sum subdifferential and exponent calculus (`blockSeparableSum`), proximally
  perturbed potential exponent transfer (`proxPerturbedCost`), and sharpness / non-minimality /
  coupling examples.
- `Papers.arxiv_2601_22850.ConvergenceRates`: global finite-length convergence under basic `PLK`,
  the power-weighted discrete telescoping inequality, four-regime value-sequence and
  iterate-sequence convergence rates (finite termination for `q = 0`, finite termination or Q- and
  R-superlinear convergence for `q ∈ (0, 1 / 2)`, Q- and R-linear convergence for `q = 1 / 2`, and
  sublinear algebraic rates for `q ∈ (1 / 2, 1)`), Euclidean specializations, and an end-to-end
  coupled non-quadratic low-exponent superlinear convergence witness.

Section 5 of `arXiv:2601.22850v1` is a qualitative literature discussion on
behavioral science and noncooperative worthwhile-to-move games containing no formal definitions,
lemmas, or theorems.

## Main declarations

- Re-exported from `Basic`, `PLKCalculus`, and `ConvergenceRates` under
  `namespace Papers.arxiv_2601_22850`.
- Umbrella `PLK` bridges: `IsMinimalExponentPLKAt`,
  `isMinimalLojasiewiczExponentAt_iff_isMinimalExponentPLKAt`,
  `hasLowerExponentPLKAt_example1Cost`, `isMinimalExponentPLKAt_example1Cost`,
  `hasExponentPLKAt_blockSeparableSum`, `isMinimalExponentPLKAt_blockSeparableSum`,
  `hasExponentPLKAt_proxPerturbedCost`, `isMinimalExponentPLKAt_example2Cost`,
  `hasExponentPLKAt_example3Cost`, `hasLowerExponentPLKAt_example4Cost`,
  `hasExponentPLKAt_example5Cost`, `not_hasExponentPLKAt_proxPerturbedCost_abs_lt_half`.

## Source correspondence

Anchored to `ProximalAlternating30January2026.tex`
(`arXiv:2601.22850v1`):
- Section 1 and Section 2: `Basic.lean`.
- Section 3: `PLKCalculus.lean` and umbrella `HasExponentPLKAt`
  bridges below.
- Section 4: `ConvergenceRates.lean`.

## Formalization Notes

In `ProximalAlternating30January2026.tex` (`arXiv:2601.22850v1`), `\label{exa5}` (lines 310–335),
for `L(x, y) = |x| + |y| + (x - y)^2` at `(0, 0)`, the displayed lower bound on line 332 shows that
near `(0, 0)` every limiting subgradient has norm bounded away from zero, hence dominates
`M (|x| + |y| + (x - y)^2)^q` for all `q ∈ [0, 1)`. The concluding clause on line 334 ("which
indicates the violation of the exponent PLK condition") states the opposite of what that bound
establishes: `L` satisfies `HasExponentPLKAt` at `(0, 0)` for every `q ∈ [0, 1)`
(`hasExponentPLKAt_example5Cost`), whereas the proximally perturbed counterpart
`F(x, y) = |x| + (x - y)^2` of form `\eqref{prox}` violates `HasExponentPLKAt` at `(0, 0)` for all
`q ∈ [0, 1 / 2)` (`not_hasExponentPLKAt_proxPerturbedCost_abs_lt_half`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology

namespace Papers.arxiv_2601_22850

/-! ### Exponent PLK Minimality and Section 3 Bridges -/

/-- Minimal exponent `q ∈ [0, 1)` for `HasExponentPLKAt h xBar q`: `h` satisfies the exponent `PLK`
condition at `xBar` with exponent `q` and fails it for every smaller exponent `q' ∈ [0, q)`. -/
def IsMinimalExponentPLKAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → EReal) (xBar : E) (q : ℝ) : Prop :=
  HasExponentPLKAt h xBar q ∧ ∀ q' ∈ Set.Ico 0 q, ¬ HasExponentPLKAt h xBar q'

/-- Definitional unfolding of `IsMinimalExponentPLKAt`. -/
theorem isMinimalExponentPLKAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → EReal) (xBar : E) (q : ℝ) :
    IsMinimalExponentPLKAt h xBar q =
      (HasExponentPLKAt h xBar q ∧ ∀ q' ∈ Set.Ico 0 q, ¬ HasExponentPLKAt h xBar q') := rfl

/-- Logical equivalence characterizing `IsMinimalExponentPLKAt`. -/
@[simp, grind =]
theorem isMinimalExponentPLKAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → EReal} {xBar : E} {q : ℝ} :
    IsMinimalExponentPLKAt h xBar q ↔
      HasExponentPLKAt h xBar q ∧ ∀ q' ∈ Set.Ico 0 q, ¬ HasExponentPLKAt h xBar q' := Iff.rfl

/-- For positive exponents `0 < q`, `IsMinimalLojasiewiczExponentAt` and `IsMinimalExponentPLKAt`
are equivalent (since exponent monotonicity rules out `q' = 0` whenever `(0, q)` fails). -/
theorem isMinimalLojasiewiczExponentAt_iff_isMinimalExponentPLKAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → EReal} {xBar : E} {q : ℝ} (hq : 0 < q) :
    IsMinimalLojasiewiczExponentAt h xBar q ↔ IsMinimalExponentPLKAt h xBar q := by
  rw [isMinimalLojasiewiczExponentAt_iff, isMinimalExponentPLKAt_iff,
    hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt hq]
  refine and_congr_right fun hkl ↦ ⟨fun hmin q' hq' hplk' ↦ ?_, fun hmin q' hq' hloj' ↦ ?_⟩
  · have hmid_pos : 0 < (q' + q) / 2 := by linarith [hq'.1]
    have hmid_lt : (q' + q) / 2 < q := by linarith [hq'.2]
    have hplk_mid : HasExponentPLKAt h xBar ((q' + q) / 2) :=
      hplk'.mono_exponent (by linarith [hq'.2]) (hmid_lt.trans hkl.1.2)
    exact hmin ((q' + q) / 2) ⟨hmid_pos, hmid_lt⟩
      ((hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt hmid_pos).1 hplk_mid)
  · exact hmin q' ⟨hq'.1.le, hq'.2⟩ ((hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt hq'.1).2 hloj')

/-- `example1Cost` (`L(x) = |x|^{3/2} + x^2`) satisfies `HasLowerExponentPLKAt` at `0` with lower
exponent `1 / 3 ∈ (0, 1 / 2)`. -/
theorem hasLowerExponentPLKAt_example1Cost :
    HasLowerExponentPLKAt example1Cost 0 (1 / 3) := by
  rw [hasLowerExponentPLKAt_iff]
  exact ⟨⟨by norm_num, by norm_num⟩,
    (hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt (by norm_num)).2
      hasSubdiffLojasiewiczAt_example1Cost⟩

/-- `1 / 3` is the minimal `[0, 1)` `PLK` exponent of `example1Cost` at `0`. -/
theorem isMinimalExponentPLKAt_example1Cost :
    IsMinimalExponentPLKAt example1Cost 0 (1 / 3) :=
  (isMinimalLojasiewiczExponentAt_iff_isMinimalExponentPLKAt (by norm_num)).1
    isMinimalLojasiewiczExponentAt_example1Cost

/-- **Block-separable sum `HasExponentPLKAt` calculus**: if `m > 0` and each lower semicontinuous
non-`⊥` block functional `f j` satisfies `HasExponentPLKAt (f j) (xBar j) (α j)` with `0 < α j`,
then `blockSeparableSum f` satisfies `HasExponentPLKAt` at `xBar` with exponent `max_j α_j`. -/
theorem hasExponentPLKAt_blockSeparableSum {m : ℕ} (hm : 0 < m)
    {E : Fin m → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {f : ∀ j, E j → EReal} {α : Fin m → ℝ} {xBar : PiLp 2 E}
    (hbot : ∀ j z, f j z ≠ ⊥) (hlsc : ∀ j, LowerSemicontinuous (f j))
    (hα_pos : ∀ j, 0 < α j) (hplk : ∀ j, HasExponentPLKAt (f j) (xBar j) (α j)) :
    HasExponentPLKAt (blockSeparableSum f) xBar
      (Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) α) := by
  have hmax_pos : 0 < Finset.univ.sup'
      (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) α :=
    (hα_pos ⟨0, hm⟩).trans_le (Finset.le_sup' α (Finset.mem_univ _))
  rw [hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt hmax_pos]
  exact hasSubdiffLojasiewiczAt_blockSeparableSum hm hbot hlsc fun j ↦
    (hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt (hα_pos j)).1 (hplk j)

/-- **Minimality of `max_j α_j` for `IsMinimalExponentPLKAt`** at blockwise critical points. -/
theorem isMinimalExponentPLKAt_blockSeparableSum {m : ℕ} (hm : 0 < m)
    {E : Fin m → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    {f : ∀ j, E j → EReal} {α : Fin m → ℝ} {xBar : PiLp 2 E}
    (hbot : ∀ j z, f j z ≠ ⊥) (hlsc : ∀ j, LowerSemicontinuous (f j))
    (hcrit : ∀ j, (0 : E j →L[ℝ] ℝ) ∈ limitingSubdiff (f j) (xBar j))
    (hα_pos : ∀ j, 0 < α j)
    (hmin : ∀ j, IsMinimalExponentPLKAt (f j) (xBar j) (α j)) :
    IsMinimalExponentPLKAt (blockSeparableSum f) xBar
      (Finset.univ.sup' (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) α) := by
  have hmax_pos : 0 < Finset.univ.sup'
      (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)) α :=
    (hα_pos ⟨0, hm⟩).trans_le (Finset.le_sup' α (Finset.mem_univ _))
  rw [← isMinimalLojasiewiczExponentAt_iff_isMinimalExponentPLKAt hmax_pos]
  exact isMinimalLojasiewiczExponentAt_blockSeparableSum hm hbot hlsc hcrit fun j ↦
    (isMinimalLojasiewiczExponentAt_iff_isMinimalExponentPLKAt (hα_pos j)).2 (hmin j)

/-- **Proximally perturbed potential `HasExponentPLKAt` transfer** for `α ∈ [1 / 2, 1)` and
`β > 0`. -/
theorem hasExponentPLKAt_proxPerturbedCost {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {xBar : E} {α β : ℝ}
    (hα : α ∈ Set.Ico (1 / 2) 1) (hβ : 0 < β) (hplk : HasExponentPLKAt f xBar α) :
    HasExponentPLKAt (proxPerturbedCost f β) (WithLp.toLp 2 (xBar, xBar)) α := by
  have hα_pos : 0 < α := by linarith [hα.1]
  rw [hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt hα_pos] at hplk ⊢
  exact hasSubdiffLojasiewiczAt_proxPerturbedCost hα hβ hplk

/-- `example2Cost` (`f(x, y) = |x|^{3/2} + y^2`) has minimal `[0, 1)` `PLK` exponent `1 / 2` at
`(0, 0)`. -/
theorem isMinimalExponentPLKAt_example2Cost :
    IsMinimalExponentPLKAt example2Cost 0 (1 / 2) :=
  (isMinimalLojasiewiczExponentAt_iff_isMinimalExponentPLKAt (by norm_num)).1
    isMinimalLojasiewiczExponentAt_example2Cost

/-- `example3Cost` (`f(x, y) = x^2 + y`) satisfies `HasExponentPLKAt` for every `q ∈ [0, 1)` at
every point `zBar ∈ WithLp 2 (ℝ × ℝ)`. -/
theorem hasExponentPLKAt_example3Cost (zBar : WithLp 2 (ℝ × ℝ)) {q : ℝ}
    (hq : q ∈ Set.Ico 0 1) : HasExponentPLKAt example3Cost zBar q := by
  obtain ⟨hbot, htop, U, hU, η, hη, c, hc, hsat⟩ :=
    exists_satisfiesSubdiffKLOn_example3Cost_zero zBar hq
  have hp : 0 < 1 - q := sub_pos.2 hq.2
  rw [hasExponentPLKAt_iff_lojasiewiczProfile]
  refine ⟨hq, hbot, htop, U, hU, η, hη, c / (1 - q), div_pos hc hp, ?_⟩
  rwa [div_mul_cancel₀ c hp.ne']

/-- `example4Cost` (`L(x, y) = |x|^{3/2} + |y|^{3/2} + (x - y)^2`) satisfies `HasLowerExponentPLKAt`
at `(0, 0)` with lower exponent `1 / 3 ∈ (0, 1 / 2)`. -/
theorem hasLowerExponentPLKAt_example4Cost :
    HasLowerExponentPLKAt example4Cost 0 (1 / 3) := by
  rw [hasLowerExponentPLKAt_iff]
  exact ⟨⟨by norm_num, by norm_num⟩,
    (hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt (by norm_num)).2
      hasSubdiffLojasiewiczAt_example4Cost⟩

/-- `example5Cost` (`L(x, y) = |x| + |y| + (x - y)^2`) **satisfies** `HasExponentPLKAt` at `(0, 0)`
for **every** `q ∈ [0, 1)` (including `q = 0`). -/
theorem hasExponentPLKAt_example5Cost {q : ℝ} (hq : q ∈ Set.Ico 0 1) :
    HasExponentPLKAt example5Cost 0 q := by
  obtain ⟨hbot, htop, U, hU, η, hη, c, hc, hsat⟩ :=
    exists_satisfiesSubdiffKLOn_example5Cost_zero hq
  have hp : 0 < 1 - q := sub_pos.2 hq.2
  rw [hasExponentPLKAt_iff_lojasiewiczProfile]
  refine ⟨hq, hbot, htop, U, hU, η, hη, c / (1 - q), div_pos hc hp, ?_⟩
  rwa [div_mul_cancel₀ c hp.ne']

/-- The genuine proximally perturbed potential `F(x, y) = |x| + (x - y)^2` (`proxPerturbedCost`
with `f(x) = |x|` and `β = 2`) **violates** `HasExponentPLKAt` at `(0, 0)` for every lower exponent
`q ∈ [0, 1 / 2)` (including `q = 0`). -/
theorem not_hasExponentPLKAt_proxPerturbedCost_abs_lt_half {q : ℝ}
    (hq : q ∈ Set.Ico 0 (1 / 2)) :
    ¬ HasExponentPLKAt (proxPerturbedCost (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 2) 0 q := by
  intro hplk
  have hmid_pos : 0 < max q (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right q (1 / 4))
  have hmid_lt : max q (1 / 4) < 1 / 2 := max_lt hq.2 (by norm_num)
  have hplk_mid : HasExponentPLKAt
      (proxPerturbedCost (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 2) 0 (max q (1 / 4)) :=
    hplk.mono_exponent (le_max_left q (1 / 4)) (by linarith)
  exact not_hasSubdiffLojasiewiczAt_proxPerturbedCost_abs_lt_half ⟨hmid_pos, hmid_lt⟩
    ((hasExponentPLKAt_iff_hasSubdiffLojasiewiczAt hmid_pos).1 hplk_mid)

end Papers.arxiv_2601_22850
