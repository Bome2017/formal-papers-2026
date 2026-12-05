module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philemon Urbain Mballa, "Potential Relation
   Between the Riemann Zeta Function and the Polynomial Function $F$ of the Generalized
   Erdős--Straus Conjecture, Subject to its Analytic Continuation", arXiv:2602.21112,
   https://arxiv.org/abs/2602.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21112.RealSeries
public import PaperLib.NumberTheory.LSeries.Continuation
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.Analysis.Meromorphic.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional Analytic Continuation, Functional Equations, and Zero Coincidence

This module formalizes the complex-analytic continuation, functional equations, pole behavior at
$s = 1$, and zero-coincidence / Riemann hypothesis consequences of Philemon Urbain Mballa's
preprint `arXiv:2602.21112` under standard Lean axioms.

## Main declarations

- `differentiableOn_quadParam_cpow`, `differentiableOn_quadRootMinus_cpow`,
  `differentiableOn_quadRootPlus_cpow`, `meromorphicOn_quadParam_cpow`,
  `meromorphicOn_quadRootMinus_cpow`, `meromorphicOn_quadRootPlus_cpow`: preservation of complex
  differentiability and meromorphy through $F_{x,t}^{(k)}(n^s)$ and the root formulas $y_s(n)$,
  $z_s(n)$.
- `constDoubleT`, `constDoubleY`, `constDoubleZ`, `meromorphicOn_constDoubleT`,
  `meromorphicOn_constDoubleY`, `meromorphicOn_constDoubleZ`, `constDouble_inv_sum_eq`,
  `not_summable_const_inv`: concrete meromorphic double-root parametrization with constant
  $x_s(n) = x_0 \neq 0$, together with divergence of individual ungrouped series $\sum 1/x_0$.
- `canonComplexX`, `canonComplexY`, `canonComplexZ`, `distinctComplexM`, `distinctComplexY`,
  `distinctComplexZ`, `isComplexQuadDecomp_canon`, `isComplexQuadDecomp_distinct`,
  `complexDecompSeries_canon_eq`, `complexDecompSeries_distinct_eq`: explicit entire
  nowhere-vanishing complex extensions of the canonical double-root and distinct-root families
  agreeing with the real families along the real axis.
- `analytic_continuation_eq_mul_riemannZeta_of_eq_on_re_gt_one`,
  `analytic_continuation_eq_mul_riemannZeta_of_eq_on_real_gt_one`,
  `analytic_continuation_nonvacuity_witness`: conditional analytic continuation uniqueness
  $\tilde{G}_k(s) = k\,\zeta(s)$ on $\mathbb{C} \setminus \{1\}$ from either the half-plane
  $\mathrm{Re}(s) > 1$ or the real ray $s > 1$, together with a joint non-vacuity witness.
- `tendsto_sub_one_mul_analytic_continuation`, `meromorphicOrderAt_analytic_continuation_one`,
  `not_differentiable_analytic_continuation_of_one_le`: simple pole of $\tilde{G}_k$ at $s = 1$ with
  residue $k$ (for $k \ge 1$), ruling out global entire extensions.
- `analytic_continuation_functional_eq_one_sub`, `analytic_continuation_functional_eq`,
  `analytic_continuation_symmetric_functional_eq`: asymmetric and symmetric functional equations
  inherited by $\tilde{G}_k(s)$ from $\zeta(s)$.
- `analytic_continuation_eq_zero_iff_riemannZeta_eq_zero`,
  `riemannHypothesis_iff_analytic_continuation_zeros`,
  `riemannHypothesis_iff_analytic_continuation_strip`,
  `analytic_continuation_one_sub_eq_zero_iff`,
  `analytic_continuation_one_sub_conj_eq_zero_iff`: coincidence of zeros of $\tilde{G}_k$ and
  $\zeta$ on $\mathbb{C} \setminus \{1\}$, equivalence with `RiemannHypothesis`, and reflection
  symmetry across $\mathrm{Re}(s) = 1/2$.

## Source correspondence

- `main.tex`, Section 4 (Analytic continuation and consequences
  (conditional)):
  - Corollary 1 [Conditional]: `analytic_continuation_eq_mul_riemannZeta_of_eq_on_re_gt_one`,
    `analytic_continuation_eq_mul_riemannZeta_of_eq_on_real_gt_one`,
    `analytic_continuation_eq_zero_iff_riemannZeta_eq_zero`, and
    `riemannHypothesis_iff_analytic_continuation_strip`.
- `main.tex`, Section 5 (Link with the quadratic equation):
  - Remark 1: inheritance of analyticity and meromorphy (`differentiableOn_quadParam_cpow`,
    `differentiableOn_quadRootMinus_cpow`, `differentiableOn_quadRootPlus_cpow`,
    `meromorphicOn_quadParam_cpow`, `meromorphicOn_quadRootMinus_cpow`,
    `meromorphicOn_quadRootPlus_cpow`, `meromorphicOn_constDoubleY`,
    `meromorphicOn_constDoubleZ`), simple pole with residue $k$ at $s = 1$
    (`tendsto_sub_one_mul_analytic_continuation`, `meromorphicOrderAt_analytic_continuation_one`),
    asymmetric functional equation (`analytic_continuation_functional_eq`), symmetric functional
    equation (`analytic_continuation_symmetric_functional_eq`), and critical-strip zero symmetry
    (`analytic_continuation_one_sub_eq_zero_iff`, `analytic_continuation_one_sub_conj_eq_zero_iff`).
- `main.tex`, Section 6 (Perspectives and open questions):
  - Concrete entire and meromorphic choices of $x_s(n)$ (`canonComplexX`, `constDoubleT`) and
    divergence of individual ungrouped reciprocal sums (`not_summable_const_inv`).

## Formalization Notes

- None in Sections 4–5 beyond noting explicitly that the symmetric Gamma functional equation
  requires avoiding the poles of $\Gamma(s/2)$ and $\Gamma((1-s)/2)$ at $s \in \{-2, -4, \dots\}$
  and $s \in \{1, 3, 5, \dots\}$ (`analytic_continuation_symmetric_functional_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2602_21112

open Filter Set
open scoped Topology

/-! ### Analyticity and meromorphy preservation through the quadratic parametrization -/

private lemma differentiable_natCast_cpow {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (fun s : ℂ ↦ (n : ℂ) ^ s) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro s
  exact ((differentiableAt_id.const_mul (Complex.log (n : ℂ))).cexp).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by
      dsimp only
      rw [Complex.cpow_def_of_ne_zero hn0, id_eq])

private lemma analyticAt_natCast_cpow {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ (n : ℂ) ^ w) s :=
  (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_natCast_cpow hn)) s trivial

/-- Complex differentiability inheritance for `quadParam`: if `1 ≤ n` and `x, t : ℂ → ℂ` are
differentiable on `U`, then `s ↦ quadParam k (x s) (t s) ((n : ℂ) ^ s)` is differentiable on `U`.
-/
theorem differentiableOn_quadParam_cpow {k n : ℕ} (hn : 1 ≤ n) {x t : ℂ → ℂ} {U : Set ℂ}
    (hx : DifferentiableOn ℂ x U) (ht : DifferentiableOn ℂ t U) :
    DifferentiableOn ℂ (fun s : ℂ ↦ quadParam k (x s) (t s) ((n : ℂ) ^ s)) U := by
  have hns : DifferentiableOn ℂ (fun s : ℂ ↦ (n : ℂ) ^ s) U :=
    (differentiable_natCast_cpow hn).differentiableOn
  simp only [quadParam_def]
  exact ((ht.pow 2).mul (((hx.const_mul (k : ℂ)).sub hns).pow 2)).sub
    (((hns.const_mul (2 : ℂ)).mul hx).mul ht)

/-- Complex differentiability inheritance for `quadRootMinus`: if `1 ≤ n` and `x, t, m : ℂ → ℂ`
are differentiable on `U`, then `s ↦ quadRootMinus k (x s) (t s) ((n : ℂ) ^ s) (m s)` is
differentiable on `U`. -/
theorem differentiableOn_quadRootMinus_cpow {k n : ℕ} (hn : 1 ≤ n) {x t m : ℂ → ℂ} {U : Set ℂ}
    (hx : DifferentiableOn ℂ x U) (ht : DifferentiableOn ℂ t U) (hm : DifferentiableOn ℂ m U) :
    DifferentiableOn ℂ (fun s : ℂ ↦ quadRootMinus k (x s) (t s) ((n : ℂ) ^ s) (m s)) U := by
  have hns : DifferentiableOn ℂ (fun s : ℂ ↦ (n : ℂ) ^ s) U :=
    (differentiable_natCast_cpow hn).differentiableOn
  simp only [quadRootMinus_def]
  exact (ht.mul ((hx.const_mul (k : ℂ)).sub hns)).sub hm

/-- Complex differentiability inheritance for `quadRootPlus`: if `1 ≤ n` and `x, t, m : ℂ → ℂ`
are differentiable on `U`, then `s ↦ quadRootPlus k (x s) (t s) ((n : ℂ) ^ s) (m s)` is
differentiable on `U`. -/
theorem differentiableOn_quadRootPlus_cpow {k n : ℕ} (hn : 1 ≤ n) {x t m : ℂ → ℂ} {U : Set ℂ}
    (hx : DifferentiableOn ℂ x U) (ht : DifferentiableOn ℂ t U) (hm : DifferentiableOn ℂ m U) :
    DifferentiableOn ℂ (fun s : ℂ ↦ quadRootPlus k (x s) (t s) ((n : ℂ) ^ s) (m s)) U := by
  have hns : DifferentiableOn ℂ (fun s : ℂ ↦ (n : ℂ) ^ s) U :=
    (differentiable_natCast_cpow hn).differentiableOn
  simp only [quadRootPlus_def]
  exact (ht.mul ((hx.const_mul (k : ℂ)).sub hns)).add hm

/-- Meromorphy inheritance for `quadParam`: if `1 ≤ n` and `x, t : ℂ → ℂ` are meromorphic on `U`,
then `s ↦ quadParam k (x s) (t s) ((n : ℂ) ^ s)` is meromorphic on `U`. -/
theorem meromorphicOn_quadParam_cpow {k n : ℕ} (hn : 1 ≤ n) {x t : ℂ → ℂ} {U : Set ℂ}
    (hx : MeromorphicOn x U) (ht : MeromorphicOn t U) :
    MeromorphicOn (fun s : ℂ ↦ quadParam k (x s) (t s) ((n : ℂ) ^ s)) U := by
  intro s hs
  have hxs := hx s hs
  have hts := ht s hs
  have hns : MeromorphicAt (fun w : ℂ ↦ (n : ℂ) ^ w) s :=
    (analyticAt_natCast_cpow hn s).meromorphicAt
  simp only [quadParam_def]
  fun_prop

/-- Meromorphy inheritance for `quadRootMinus`: if `1 ≤ n` and `x, t, m : ℂ → ℂ` are meromorphic on
`U`, then `s ↦ quadRootMinus k (x s) (t s) ((n : ℂ) ^ s) (m s)` is meromorphic on `U`. -/
theorem meromorphicOn_quadRootMinus_cpow {k n : ℕ} (hn : 1 ≤ n) {x t m : ℂ → ℂ} {U : Set ℂ}
    (hx : MeromorphicOn x U) (ht : MeromorphicOn t U) (hm : MeromorphicOn m U) :
    MeromorphicOn (fun s : ℂ ↦ quadRootMinus k (x s) (t s) ((n : ℂ) ^ s) (m s)) U := by
  intro s hs
  have hxs := hx s hs
  have hts := ht s hs
  have hms := hm s hs
  have hns : MeromorphicAt (fun w : ℂ ↦ (n : ℂ) ^ w) s :=
    (analyticAt_natCast_cpow hn s).meromorphicAt
  simp only [quadRootMinus_def]
  fun_prop

/-- Meromorphy inheritance for `quadRootPlus`: if `1 ≤ n` and `x, t, m : ℂ → ℂ` are meromorphic on
`U`, then `s ↦ quadRootPlus k (x s) (t s) ((n : ℂ) ^ s) (m s)` is meromorphic on `U`. -/
theorem meromorphicOn_quadRootPlus_cpow {k n : ℕ} (hn : 1 ≤ n) {x t m : ℂ → ℂ} {U : Set ℂ}
    (hx : MeromorphicOn x U) (ht : MeromorphicOn t U) (hm : MeromorphicOn m U) :
    MeromorphicOn (fun s : ℂ ↦ quadRootPlus k (x s) (t s) ((n : ℂ) ^ s) (m s)) U := by
  intro s hs
  have hxs := hx s hs
  have hts := ht s hs
  have hms := hm s hs
  have hns : MeromorphicAt (fun w : ℂ ↦ (n : ℂ) ^ w) s :=
    (analyticAt_natCast_cpow hn s).meromorphicAt
  simp only [quadRootPlus_def]
  fun_prop

/-! ### Concrete meromorphic constant-`x` parametrization and ungrouped divergence -/

/-- Double-root parameter $t_s(n) = 2 n^s x_0 / (k x_0 - n^s)^2$ associated with a constant
choice $x_s(n) = x_0$. -/
noncomputable def constDoubleT (k : ℕ) (x₀ : ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  2 * (n : ℂ) ^ s * x₀ / ((k : ℂ) * x₀ - (n : ℂ) ^ s) ^ 2

/-- Definitional equality for `constDoubleT`. -/
theorem constDoubleT_def (k : ℕ) (x₀ : ℂ) (n : ℕ) (s : ℂ) :
    constDoubleT k x₀ n s = 2 * (n : ℂ) ^ s * x₀ / ((k : ℂ) * x₀ - (n : ℂ) ^ s) ^ 2 :=
  rfl

/-- Double-root denominator `y_s(n)` for constant $x_s(n) = x_0$. -/
noncomputable def constDoubleY (k : ℕ) (x₀ : ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  quadRootMinus k x₀ (constDoubleT k x₀ n s) ((n : ℂ) ^ s) 0

/-- Definitional equality for `constDoubleY`. -/
theorem constDoubleY_def (k : ℕ) (x₀ : ℂ) (n : ℕ) (s : ℂ) :
    constDoubleY k x₀ n s = quadRootMinus k x₀ (constDoubleT k x₀ n s) ((n : ℂ) ^ s) 0 :=
  rfl

/-- Double-root denominator `z_s(n)` for constant $x_s(n) = x_0$. -/
noncomputable def constDoubleZ (k : ℕ) (x₀ : ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  quadRootPlus k x₀ (constDoubleT k x₀ n s) ((n : ℂ) ^ s) 0

/-- Definitional equality for `constDoubleZ`. -/
theorem constDoubleZ_def (k : ℕ) (x₀ : ℂ) (n : ℕ) (s : ℂ) :
    constDoubleZ k x₀ n s = quadRootPlus k x₀ (constDoubleT k x₀ n s) ((n : ℂ) ^ s) 0 :=
  rfl

/-- For `1 ≤ n`, `constDoubleT k x₀ n` is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_constDoubleT {k n : ℕ} (hn : 1 ≤ n) (x₀ : ℂ) :
    MeromorphicOn (constDoubleT k x₀ n) Set.univ := by
  intro s _
  have hns : MeromorphicAt (fun w : ℂ ↦ (n : ℂ) ^ w) s :=
    (analyticAt_natCast_cpow hn s).meromorphicAt
  change MeromorphicAt
    (fun w : ℂ ↦ 2 * (n : ℂ) ^ w * x₀ / ((k : ℂ) * x₀ - (n : ℂ) ^ w) ^ 2) s
  fun_prop

/-- For `1 ≤ n`, `constDoubleY k x₀ n` is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_constDoubleY {k n : ℕ} (hn : 1 ≤ n) (x₀ : ℂ) :
    MeromorphicOn (constDoubleY k x₀ n) Set.univ :=
  meromorphicOn_quadRootMinus_cpow hn (fun _ _ ↦ MeromorphicAt.const x₀ _)
    (meromorphicOn_constDoubleT hn x₀) (fun _ _ ↦ MeromorphicAt.const 0 _)

/-- For `1 ≤ n`, `constDoubleZ k x₀ n` is meromorphic on all of `ℂ`. -/
theorem meromorphicOn_constDoubleZ {k n : ℕ} (hn : 1 ≤ n) (x₀ : ℂ) :
    MeromorphicOn (constDoubleZ k x₀ n) Set.univ :=
  meromorphicOn_quadRootPlus_cpow hn (fun _ _ ↦ MeromorphicAt.const x₀ _)
    (meromorphicOn_constDoubleT hn x₀) (fun _ _ ↦ MeromorphicAt.const 0 _)

/-- Away from `(k : ℂ) * x₀ = (n : ℂ) ^ s`, `constDoubleT`, `constDoubleY`, and `constDoubleZ`
yield `quadParam = 0` and `1 / x₀ + 1 / constDoubleY + 1 / constDoubleZ = k / n ^ s`. -/
theorem constDouble_inv_sum_eq {k n : ℕ} (hn : 1 ≤ n) {x₀ s : ℂ} (hx₀ : x₀ ≠ 0)
    (hne : (k : ℂ) * x₀ ≠ (n : ℂ) ^ s) :
    quadParam k x₀ (constDoubleT k x₀ n s) ((n : ℂ) ^ s) = 0 ^ 2 ∧
      1 / x₀ + 1 / constDoubleY k x₀ n s + 1 / constDoubleZ k x₀ n s =
        (k : ℂ) / (n : ℂ) ^ s := by
  have hns : (n : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  have hsub : (k : ℂ) * x₀ - (n : ℂ) ^ s ≠ 0 := sub_ne_zero.mpr hne
  have ht : constDoubleT k x₀ n s ≠ 0 := by
    rw [constDoubleT_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hns) hx₀) (pow_ne_zero 2 hsub)
  have hq : quadParam k x₀ (constDoubleT k x₀ n s) ((n : ℂ) ^ s) = 0 ^ 2 := by
    rw [quadParam_def, constDoubleT_def]
    field_simp
    ring
  have hdecomp := (field_decomp_of_quadParam hns hx₀ ht hq).2.2
  exact ⟨hq, hdecomp.symm⟩

/-- For any nonzero constant $x_0$, the individual ungrouped series $\sum_{n=0}^{\infty} 1/x_0$
is not summable, illustrating why $G_k(s)$ sums the grouped three-term expression per $n$. -/
theorem not_summable_const_inv {x₀ : ℂ} (hx₀ : x₀ ≠ 0) :
    ¬ Summable (fun _ : ℕ ↦ 1 / x₀) := by
  intro hsum
  have h0 : Tendsto (fun _ : ℕ ↦ 1 / x₀) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hconst : Tendsto (fun _ : ℕ ↦ 1 / x₀) atTop (𝓝 (1 / x₀)) := tendsto_const_nhds
  exact one_div_ne_zero hx₀ (tendsto_nhds_unique hconst h0)

/-! ### Entire nowhere-vanishing extensions of the canonical families -/

/-- Canonical entire nowhere-vanishing choice $x_s(n) = n^s$ on `ℂ`. -/
noncomputable def canonComplexX (s : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) ^ s

/-- Definitional equality for `canonComplexX`. -/
theorem canonComplexX_def (s : ℂ) (n : ℕ) : canonComplexX s n = (n : ℂ) ^ s :=
  rfl

/-- Canonical entire double-root denominator `y_s(n)` on `ℂ`. -/
noncomputable def canonComplexY (k : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  quadRootMinus k (canonComplexX s n) (canonT k : ℂ) ((n : ℂ) ^ s) 0

/-- Definitional equality for `canonComplexY`. -/
theorem canonComplexY_def (k : ℕ) (s : ℂ) (n : ℕ) :
    canonComplexY k s n = quadRootMinus k (canonComplexX s n) (canonT k : ℂ) ((n : ℂ) ^ s) 0 :=
  rfl

/-- Canonical entire double-root denominator `z_s(n)` on `ℂ`. -/
noncomputable def canonComplexZ (k : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  quadRootPlus k (canonComplexX s n) (canonT k : ℂ) ((n : ℂ) ^ s) 0

/-- Definitional equality for `canonComplexZ`. -/
theorem canonComplexZ_def (k : ℕ) (s : ℂ) (n : ℕ) :
    canonComplexZ k s n = quadRootPlus k (canonComplexX s n) (canonT k : ℂ) ((n : ℂ) ^ s) 0 :=
  rfl

/-- Canonical entire distinct-root square root $m_s(n) = \frac{3}{4(k - 1)} n^s$ on `ℂ`. -/
noncomputable def distinctComplexM (k : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  (distinctM k 1 1 : ℂ) * (n : ℂ) ^ s

/-- Definitional equality for `distinctComplexM`. -/
theorem distinctComplexM_def (k : ℕ) (s : ℂ) (n : ℕ) :
    distinctComplexM k s n = (distinctM k 1 1 : ℂ) * (n : ℂ) ^ s :=
  rfl

/-- Canonical entire distinct-root denominator `y_s(n)` on `ℂ`. -/
noncomputable def distinctComplexY (k : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  quadRootMinus k (canonComplexX s n) (distinctT k : ℂ) ((n : ℂ) ^ s) (distinctComplexM k s n)

/-- Definitional equality for `distinctComplexY`. -/
theorem distinctComplexY_def (k : ℕ) (s : ℂ) (n : ℕ) :
    distinctComplexY k s n =
      quadRootMinus k (canonComplexX s n) (distinctT k : ℂ) ((n : ℂ) ^ s)
        (distinctComplexM k s n) :=
  rfl

/-- Canonical entire distinct-root denominator `z_s(n)` on `ℂ`. -/
noncomputable def distinctComplexZ (k : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  quadRootPlus k (canonComplexX s n) (distinctT k : ℂ) ((n : ℂ) ^ s) (distinctComplexM k s n)

/-- Definitional equality for `distinctComplexZ`. -/
theorem distinctComplexZ_def (k : ℕ) (s : ℂ) (n : ℕ) :
    distinctComplexZ k s n =
      quadRootPlus k (canonComplexX s n) (distinctT k : ℂ) ((n : ℂ) ^ s)
        (distinctComplexM k s n) :=
  rfl

/-- For `1 ≤ n`, `s ↦ canonComplexX s n` is entire and nowhere vanishing on `ℂ`. -/
theorem differentiable_and_ne_zero_canonComplexX {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (fun s : ℂ ↦ canonComplexX s n) ∧ ∀ s : ℂ, canonComplexX s n ≠ 0 := by
  refine ⟨differentiable_natCast_cpow hn, fun s ↦ ?_⟩
  rw [canonComplexX_def]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

private lemma quadParam_canonComplex_eq_zero {k : ℕ} (hk : 2 ≤ k) (s : ℂ) (n : ℕ) :
    quadParam k (canonComplexX s n) (canonT k : ℂ) ((n : ℂ) ^ s) = (0 : ℂ) ^ 2 := by
  have hk1 : ((k : ℂ) - 1) ≠ 0 := by
    have hkR : (k : ℝ) - 1 ≠ 0 := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    simpa using Complex.ofReal_ne_zero.mpr hkR
  rw [quadParam_def, canonComplexX_def, canonT_def]
  push_cast
  field_simp
  ring

/-- For `2 ≤ k` and `1 ≤ n`, `s ↦ canonComplexY k s n` is entire and nowhere vanishing on `ℂ`. -/
theorem differentiable_and_ne_zero_canonComplexY {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Differentiable ℂ (fun s : ℂ ↦ canonComplexY k s n) ∧ ∀ s : ℂ, canonComplexY k s n ≠ 0 := by
  have hx := differentiable_and_ne_zero_canonComplexX hn
  have hdiff : Differentiable ℂ (fun s : ℂ ↦ canonComplexY k s n) := by
    rw [← differentiableOn_univ]
    exact differentiableOn_quadRootMinus_cpow hn hx.1.differentiableOn
      (differentiableOn_const _) (differentiableOn_const _)
  refine ⟨hdiff, fun s ↦ ?_⟩
  have ht : (canonT k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (canonT_pos hk).ne'
  exact quadRootMinus_ne_zero_of_quadParam (hx.2 s) (hx.2 s) ht
    (quadParam_canonComplex_eq_zero hk s n)

/-- For `2 ≤ k` and `1 ≤ n`, `s ↦ canonComplexZ k s n` is entire and nowhere vanishing on `ℂ`. -/
theorem differentiable_and_ne_zero_canonComplexZ {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Differentiable ℂ (fun s : ℂ ↦ canonComplexZ k s n) ∧ ∀ s : ℂ, canonComplexZ k s n ≠ 0 := by
  have hx := differentiable_and_ne_zero_canonComplexX hn
  have hdiff : Differentiable ℂ (fun s : ℂ ↦ canonComplexZ k s n) := by
    rw [← differentiableOn_univ]
    exact differentiableOn_quadRootPlus_cpow hn hx.1.differentiableOn
      (differentiableOn_const _) (differentiableOn_const _)
  refine ⟨hdiff, fun s ↦ ?_⟩
  have ht : (canonT k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (canonT_pos hk).ne'
  exact quadRootPlus_ne_zero_of_quadParam (hx.2 s) (hx.2 s) ht
    (quadParam_canonComplex_eq_zero hk s n)

/-- Along the real axis, `canonComplexX`, `canonComplexY`, and `canonComplexZ` restrict to
`canonX`, `canonY`, and `canonZ`. -/
theorem canonComplex_ofReal_eq (k : ℕ) (s : ℝ) (n : ℕ) :
    canonComplexX (s : ℂ) n = (canonX s n : ℂ) ∧
      canonComplexY k (s : ℂ) n = (canonY k s n : ℂ) ∧
      canonComplexZ k (s : ℂ) n = (canonZ k s n : ℂ) := by
  have hns : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rw [canonComplexX_def, canonX_def, hns]
  · rw [canonComplexY_def, canonY_def, quadRootMinus_def, quadRootMinus_def,
      canonComplexX_def, canonX_def, hns]
    push_cast
    rfl
  · rw [canonComplexZ_def, canonZ_def, quadRootPlus_def, quadRootPlus_def,
      canonComplexX_def, canonX_def, hns]
    push_cast
    rfl

/-- The canonical entire double-root family satisfies `IsComplexQuadDecomp` for every `k ≥ 2`. -/
theorem isComplexQuadDecomp_canon {k : ℕ} (hk : 2 ≤ k) :
    IsComplexQuadDecomp k canonComplexX (canonComplexY k) (canonComplexZ k) := by
  intro s _ n hn
  have hx := (differentiable_and_ne_zero_canonComplexX hn).2 s
  have hy := (differentiable_and_ne_zero_canonComplexY hk hn).2 s
  have hz := (differentiable_and_ne_zero_canonComplexZ hk hn).2 s
  have ht : (canonT k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (canonT_pos hk).ne'
  exact ⟨hx, hy, hz, (canonT k : ℂ), 0, ht, quadParam_canonComplex_eq_zero hk s n, rfl, rfl⟩

/-- The canonical entire distinct-root family satisfies `IsComplexQuadDecomp` for every `k ≥ 2`,
and its component functions are entire and nowhere vanishing on `ℂ`. -/
theorem isComplexQuadDecomp_distinct {k : ℕ} (hk : 2 ≤ k) :
    IsComplexQuadDecomp k canonComplexX (distinctComplexY k) (distinctComplexZ k) ∧
      ∀ n : ℕ, 1 ≤ n →
        Differentiable ℂ (fun s : ℂ ↦ distinctComplexY k s n) ∧
        Differentiable ℂ (fun s : ℂ ↦ distinctComplexZ k s n) ∧
        (∀ s : ℂ, distinctComplexY k s n ≠ 0) ∧
        (∀ s : ℂ, distinctComplexZ k s n ≠ 0) := by
  have hk1R : (k : ℝ) - 1 ≠ 0 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk1 : ((k : ℂ) - 1) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr hk1R
  have hq_all : ∀ s : ℂ, ∀ n : ℕ,
      quadParam k (canonComplexX s n) (distinctT k : ℂ) ((n : ℂ) ^ s) =
        (distinctComplexM k s n) ^ 2 := by
    intro s n
    rw [quadParam_def, canonComplexX_def, distinctT_def, distinctComplexM_def, distinctM_def]
    push_cast
    field_simp
    norm_num
    ring
  refine ⟨?_, ?_⟩
  · intro s _ n hn
    have hns : (n : ℂ) ^ s ≠ 0 := (differentiable_and_ne_zero_canonComplexX hn).2 s
    have ht : (distinctT k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (distinctT_pos hk).ne'
    have hy0 := quadRootMinus_ne_zero_of_quadParam hns hns ht (hq_all s n)
    have hz0 := quadRootPlus_ne_zero_of_quadParam hns hns ht (hq_all s n)
    exact ⟨hns, hy0, hz0, (distinctT k : ℂ), distinctComplexM k s n, ht, hq_all s n, rfl, rfl⟩
  · intro n hn
    have hx := differentiable_and_ne_zero_canonComplexX hn
    have hm : Differentiable ℂ (fun s : ℂ ↦ distinctComplexM k s n) := by
      intro s
      exact (hx.1 s).const_mul _
    have hy_diff : Differentiable ℂ (fun s : ℂ ↦ distinctComplexY k s n) := by
      rw [← differentiableOn_univ]
      exact differentiableOn_quadRootMinus_cpow hn hx.1.differentiableOn
        (differentiableOn_const _) hm.differentiableOn
    have hz_diff : Differentiable ℂ (fun s : ℂ ↦ distinctComplexZ k s n) := by
      rw [← differentiableOn_univ]
      exact differentiableOn_quadRootPlus_cpow hn hx.1.differentiableOn
        (differentiableOn_const _) hm.differentiableOn
    have ht : (distinctT k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (distinctT_pos hk).ne'
    refine ⟨hy_diff, hz_diff,
      fun s ↦ quadRootMinus_ne_zero_of_quadParam (hx.2 s) (hx.2 s) ht (hq_all s n),
      fun s ↦ quadRootPlus_ne_zero_of_quadParam (hx.2 s) (hx.2 s) ht (hq_all s n)⟩

/-! ### Conditional analytic continuation uniqueness and pole behavior at `s = 1` -/

private lemma isOpen_compl_one : IsOpen ({(1 : ℂ)}ᶜ) :=
  isOpen_compl_singleton

private lemma isPreconnected_compl_one : IsPreconnected ({(1 : ℂ)}ᶜ) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected

/-- Conditional analytic continuation uniqueness from the half-plane `1 < s.re`: if `Gtilde` is
complex differentiable on `ℂ \ {1}` and agrees with `complexDecompSeries x y z` on `1 < s.re` for an
admissible complex quadratic decomposition family `(x, y, z)`, then `Gtilde s = k * riemannZeta s`
for every `s ≠ 1`. -/
theorem analytic_continuation_eq_mul_riemannZeta_of_eq_on_re_gt_one
    {k : ℕ} {x y z : ℂ → ℕ → ℂ} {Gtilde : ℂ → ℂ}
    (hdecomp : IsComplexQuadDecomp k x y z)
    (hdiff : DifferentiableOn ℂ Gtilde {(1 : ℂ)}ᶜ)
    (heq : ∀ s : ℂ, 1 < s.re → Gtilde s = complexDecompSeries x y z s) :
    ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s := by
  have hanG : AnalyticOnNhd ℂ Gtilde {(1 : ℂ)}ᶜ := hdiff.analyticOnNhd isOpen_compl_one
  have hanZ : AnalyticOnNhd ℂ (fun s : ℂ ↦ (k : ℂ) * riemannZeta s) {(1 : ℂ)}ᶜ :=
    (differentiableOn_riemannZeta.const_mul (k : ℂ)).analyticOnNhd isOpen_compl_one
  have hfreq : ∃ᶠ s in 𝓝[≠] (2 : ℂ), Gtilde s = (k : ℂ) * riemannZeta s := by
    have hopen2 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
    refine (eventually_nhdsWithin_of_eventually_nhds (hopen2.mem_nhds hmem2)).frequently.mono ?_
    intro s hs
    rw [heq s hs, complexDecompSeries_eq_mul_riemannZeta hdecomp hs]
  intro s hs
  exact hanG.eqOn_of_preconnected_of_frequently_eq hanZ isPreconnected_compl_one
    (by norm_num : (2 : ℂ) ∈ {(1 : ℂ)}ᶜ) hfreq hs

/-- Conditional analytic continuation uniqueness from the real ray `1 < s`: if `Gtilde` is
complex differentiable on `ℂ \ {1}` and agrees along real `s > 1` with `realDecompSeries x y z s`
for an admissible real quadratic decomposition family `(x, y, z)`, then
`Gtilde s = k * riemannZeta s` for every `s ≠ 1`. -/
theorem analytic_continuation_eq_mul_riemannZeta_of_eq_on_real_gt_one
    {k : ℕ} {x y z : ℝ → ℕ → ℝ} {Gtilde : ℂ → ℂ}
    (hdecomp : IsRealQuadDecomp k x y z)
    (hdiff : DifferentiableOn ℂ Gtilde {(1 : ℂ)}ᶜ)
    (heq : ∀ s : ℝ, 1 < s → Gtilde (s : ℂ) = ((realDecompSeries x y z s : ℝ) : ℂ)) :
    ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s := by
  have hanG : AnalyticOnNhd ℂ Gtilde {(1 : ℂ)}ᶜ := hdiff.analyticOnNhd isOpen_compl_one
  have hanZ : AnalyticOnNhd ℂ (fun s : ℂ ↦ (k : ℂ) * riemannZeta s) {(1 : ℂ)}ᶜ :=
    (differentiableOn_riemannZeta.const_mul (k : ℂ)).analyticOnNhd isOpen_compl_one
  have hfreq : ∃ᶠ s in 𝓝[≠] (2 : ℂ), Gtilde s = (k : ℂ) * riemannZeta s := by
    have hmap : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto (2 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : (2 : ℝ) < r)
        intro h2
        have hr2 : r = 2 := Complex.ofReal_injective h2
        linarith
    have hevR : ∀ᶠ r : ℝ in 𝓝[>] (2 : ℝ), Gtilde (r : ℂ) = (k : ℂ) * riemannZeta (r : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : (2 : ℝ) < r)
      have hr1 : 1 < r := by linarith
      rw [heq r hr1, ofReal_realDecompSeries_eq_mul_riemannZeta hdecomp hr1]
    intro hnot
    obtain ⟨r, hr1, hr2⟩ := (hevR.and (hmap.eventually hnot)).exists
    exact hr2 hr1
  intro s hs
  exact hanG.eqOn_of_preconnected_of_frequently_eq hanZ isPreconnected_compl_one
    (by norm_num : (2 : ℂ) ∈ {(1 : ℂ)}ᶜ) hfreq hs

/-- Residue at `s = 1`: whenever `Gtilde s = k * riemannZeta s` away from `1`,
`(s - 1) * Gtilde s → k` as `s → 1` (`s ≠ 1`). -/
theorem tendsto_sub_one_mul_analytic_continuation {k : ℕ} {Gtilde : ℂ → ℂ}
    (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s) :
    Tendsto (fun s : ℂ ↦ (s - 1) * Gtilde s) (𝓝[≠] 1) (𝓝 (k : ℂ)) := by
  have hlim : Tendsto (fun s : ℂ ↦ (k : ℂ) * ((s - 1) * riemannZeta s))
      (𝓝[≠] 1) (𝓝 ((k : ℂ) * 1)) :=
    riemannZeta_residue_one.const_mul (k : ℂ)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
  rw [hG s hs]
  ring

/-- Simple pole at `s = 1`: for `1 ≤ k`, any function `Gtilde` agreeing with `k * riemannZeta s`
on `ℂ \ {1}` has meromorphic order `-1` at `s = 1`. -/
theorem meromorphicOrderAt_analytic_continuation_one {k : ℕ} (hk : 1 ≤ k) {Gtilde : ℂ → ℂ}
    (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s) :
    meromorphicOrderAt Gtilde 1 = -1 := by
  have hev : Gtilde =ᶠ[𝓝[≠] (1 : ℂ)] fun s : ℂ ↦ (k : ℂ) * riemannZeta s := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    exact hG s hs
  have hconst : AnalyticAt ℂ (fun _ : ℂ ↦ (k : ℂ)) 1 := analyticAt_const
  have hne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsmul : (fun s : ℂ ↦ (k : ℂ) * riemannZeta s) = ((fun _ : ℂ ↦ (k : ℂ)) • riemannZeta) := rfl
  rw [meromorphicOrderAt_congr hev, hsmul, meromorphicOrderAt_smul_of_ne_zero hconst hne,
    LSeries.meromorphicOrderAt_riemannZeta_one]

/-- Obstruction to global entireness: for `1 ≤ k`, no entire function `Gtilde : ℂ → ℂ` can satisfy
`Gtilde s = k * riemannZeta s` for all `s ≠ 1`. -/
theorem not_differentiable_analytic_continuation_of_one_le {k : ℕ} (hk : 1 ≤ k) {Gtilde : ℂ → ℂ}
    (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s) :
    ¬ Differentiable ℂ Gtilde := by
  intro hdiff
  have han : AnalyticAt ℂ Gtilde 1 :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff) 1 trivial
  have hnonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt Gtilde 1 :=
    han.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_analytic_continuation_one hk hG] at hnonneg
  exact absurd hnonneg (by decide)

/-! ### Functional equations of the analytically continued function -/

/-- Functional equation in `1 - s` form: whenever `Gtilde s = k * riemannZeta s` away from `1`,
for every `s ≠ 1` avoiding non-positive integers `0, -1, -2, ...`,
`Gtilde (1 - s) = k * (2 * (2 * π) ^ (-s) * Γ(s) * cos(π * s / 2) * ζ(s))`. -/
theorem analytic_continuation_functional_eq_one_sub {k : ℕ} {Gtilde : ℂ → ℂ}
    (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) :
    Gtilde (1 - s) =
      (k : ℂ) * (2 * (2 * ↑Real.pi) ^ (-s) * Complex.Gamma s *
        Complex.cos (↑Real.pi * s / 2) * riemannZeta s) := by
  have h1s : 1 - s ≠ 1 := fun h1 ↦ hs 0 (by simpa using sub_eq_self.mp h1)
  rw [hG (1 - s) h1s, riemannZeta_one_sub hs hs']

/-- Asymmetric functional equation of `Gtilde(s)`: whenever `Gtilde s = k * riemannZeta s` away
from `1`, for every `s ≠ 0` such that `1 - s` is not a non-positive integer,
`Gtilde s = k * (2 ^ s * π ^ (s - 1) * sin(π * s / 2) * Γ(1 - s) * ζ(1 - s))`. -/
theorem analytic_continuation_functional_eq {k : ℕ} {Gtilde : ℂ → ℂ}
    (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s)
    {s : ℂ} (hs0 : s ≠ 0) (hs : ∀ n : ℕ, 1 - s ≠ -n) :
    Gtilde s =
      (k : ℂ) * ((2 : ℂ) ^ s * (↑Real.pi : ℂ) ^ (s - 1) *
        Complex.sin (↑Real.pi * s / 2) * Complex.Gamma (1 - s) * riemannZeta (1 - s)) := by
  have hs1 : s ≠ 1 := fun h1 ↦ hs 0 (by simp [h1])
  have h1s_ne : 1 - s ≠ 1 := by
    intro h1
    apply hs0
    linear_combination -h1
  rw [hG s hs1]
  have hzeta : riemannZeta s =
      2 * (2 * ↑Real.pi) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        Complex.cos (↑Real.pi * (1 - s) / 2) * riemannZeta (1 - s) := by
    simpa only [sub_sub_cancel] using riemannZeta_one_sub hs h1s_ne
  rw [hzeta]
  congr 1
  have hcos : Complex.cos (↑Real.pi * (1 - s) / 2) = Complex.sin (↑Real.pi * s / 2) := by
    have harg : (↑Real.pi : ℂ) * (1 - s) / 2 = ↑Real.pi / 2 - ↑Real.pi * s / 2 := by ring
    rw [harg, Complex.cos_pi_div_two_sub]
  have h2pi : ((2 : ℂ) * ↑Real.pi) ^ (-(1 - s)) = (2 : ℂ) ^ (s - 1) * (↑Real.pi : ℂ) ^ (s - 1) := by
    have hexp : -(1 - s) = s - 1 := by ring
    rw [hexp]
    simpa only [Complex.ofReal_ofNat] using
      Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_nonneg (s - 1)
  have htwo : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
    nth_rw 1 [← Complex.cpow_one (2 : ℂ)]
    rw [← Complex.cpow_add _ _ two_ne_zero, add_sub_cancel]
  rw [hcos, h2pi]
  calc
    2 * ((2 : ℂ) ^ (s - 1) * (↑Real.pi : ℂ) ^ (s - 1)) * Complex.Gamma (1 - s) *
        Complex.sin (↑Real.pi * s / 2) * riemannZeta (1 - s)
      = (2 * (2 : ℂ) ^ (s - 1)) * (↑Real.pi : ℂ) ^ (s - 1) *
          Complex.sin (↑Real.pi * s / 2) * Complex.Gamma (1 - s) * riemannZeta (1 - s) := by ring
    _ = (2 : ℂ) ^ s * (↑Real.pi : ℂ) ^ (s - 1) *
          Complex.sin (↑Real.pi * s / 2) * Complex.Gamma (1 - s) * riemannZeta (1 - s) := by
        rw [htwo]

/-- Symmetric functional equation of `Gtilde(s)`: whenever `Gtilde s = k * riemannZeta s` away
from `1`, for every `s ≠ 0, 1` avoiding the poles of `Γ(s / 2)` (`s ≠ -2(n + 1)`) and
`Γ((1 - s) / 2)` (`1 - s ≠ -2(n + 1)`),
`π ^ (-s / 2) * Γ(s / 2) * Gtilde s = k * (π ^ (-(1 - s) / 2) * Γ((1 - s) / 2) * ζ(1 - s))`. -/
theorem analytic_continuation_symmetric_functional_eq {k : ℕ} {Gtilde : ℂ → ℂ}
    (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hs_even : ∀ n : ℕ, s ≠ -2 * (n + 1)) (h1s_even : ∀ n : ℕ, 1 - s ≠ -2 * (n + 1)) :
    (↑Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * Gtilde s =
      (k : ℂ) * ((↑Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) *
        riemannZeta (1 - s)) := by
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hgamma_s : Complex.Gamma (s / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m ↦ ?_
    rcases m with _ | n
    · simp [div_eq_zero_iff, hs0]
    · intro hm
      apply hs_even n
      push_cast at hm ⊢
      linear_combination 2 * hm
  have hgamma_1s : Complex.Gamma ((1 - s) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m ↦ ?_
    rcases m with _ | n
    · simp [div_eq_zero_iff, h1s0]
    · intro hm
      apply h1s_even n
      push_cast at hm ⊢
      linear_combination 2 * hm
  have hGammaR_s : Complex.Gammaℝ s ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) hgamma_s
  have hGammaR_1s : Complex.Gammaℝ (1 - s) ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) hgamma_1s
  have hleft : Complex.Gammaℝ s * riemannZeta s = completedRiemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hGammaR_s]
  have hright : Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) = completedRiemannZeta (1 - s) := by
    rw [riemannZeta_def_of_ne_zero h1s0, mul_div_cancel₀ _ hGammaR_1s]
  rw [hG s hs1]
  have hfe : Complex.Gammaℝ s * riemannZeta s = Complex.Gammaℝ (1 - s) * riemannZeta (1 - s) := by
    rw [hleft, hright, completedRiemannZeta_one_sub]
  simp only [Complex.Gammaℝ_def] at hfe
  calc
    (↑Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * ((k : ℂ) * riemannZeta s)
      = (k : ℂ) * ((↑Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s) := by ring
    _ = (k : ℂ) * ((↑Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2) *
          riemannZeta (1 - s)) := by rw [hfe]

/-! ### Zero coincidence, Riemann hypothesis equivalence, and critical-strip symmetry -/

/-- Coincidence of zeros on `ℂ \ {1}`: for `1 ≤ k`, whenever `Gtilde s = k * riemannZeta s` for
`s ≠ 1`, we have `Gtilde s = 0 ↔ riemannZeta s = 0`. -/
theorem analytic_continuation_eq_zero_iff_riemannZeta_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {Gtilde : ℂ → ℂ} (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s)
    {s : ℂ} (hs : s ≠ 1) :
    Gtilde s = 0 ↔ riemannZeta s = 0 := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hG s hs, mul_eq_zero, or_iff_right hk0]

/-- Equivalence with Mathlib's `RiemannHypothesis`: for `1 ≤ k`, `RiemannHypothesis` holds if and
only if every zero of `Gtilde` away from `s = 1` and the trivial zeros `-2(n + 1)` has real part
`1 / 2`. -/
theorem riemannHypothesis_iff_analytic_continuation_zeros {k : ℕ} (hk : 1 ≤ k)
    {Gtilde : ℂ → ℂ} (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s) :
    RiemannHypothesis ↔
      ∀ s : ℂ, Gtilde s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 := by
  constructor
  · intro hRH s hGs htriv hs1
    exact hRH s ((analytic_continuation_eq_zero_iff_riemannZeta_eq_zero hk hG hs1).mp hGs) htriv hs1
  · intro h s hζ htriv hs1
    exact h s ((analytic_continuation_eq_zero_iff_riemannZeta_eq_zero hk hG hs1).mpr hζ) htriv hs1

/-- Critical-strip formulation of `RiemannHypothesis` in terms of `Gtilde`: for `1 ≤ k`,
`RiemannHypothesis` holds if and only if every zero of `Gtilde` in `0 < s.re < 1` satisfies
`s.re = 1 / 2`. -/
theorem riemannHypothesis_iff_analytic_continuation_strip {k : ℕ} (hk : 1 ≤ k)
    {Gtilde : ℂ → ℂ} (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s) :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Gtilde s = 0 → s.re = 1 / 2 := by
  rw [riemannHypothesis_iff_strip]
  constructor
  · intro hRH s hs0 hs1 hGs
    have hne1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs1
    exact hRH s hs0 hs1 ((analytic_continuation_eq_zero_iff_riemannZeta_eq_zero hk hG hne1).mp hGs)
  · intro h s hs0 hs1 hζ
    have hne1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs1
    exact h s hs0 hs1 ((analytic_continuation_eq_zero_iff_riemannZeta_eq_zero hk hG hne1).mpr hζ)

/-- Reflection symmetry `s ↦ 1 - s` of zeros of `Gtilde` in the open critical strip
`0 < s.re < 1`. -/
theorem analytic_continuation_one_sub_eq_zero_iff {k : ℕ} (hk : 1 ≤ k)
    {Gtilde : ℂ → ℂ} (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Gtilde (1 - s) = 0 ↔ Gtilde s = 0 := by
  have hne1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs1
  have h1s_ne1 : 1 - s ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    simp at hre
    linarith
  rw [analytic_continuation_eq_zero_iff_riemannZeta_eq_zero hk hG h1s_ne1,
    analytic_continuation_eq_zero_iff_riemannZeta_eq_zero hk hG hne1,
    riemannZeta_one_sub_eq_zero_iff hs0 hs1]

/-- Reflection symmetry `s ↦ 1 - conj s` across the critical line `Re(s) = 1 / 2` for zeros of
`Gtilde` in the open critical strip `0 < s.re < 1`. -/
theorem analytic_continuation_one_sub_conj_eq_zero_iff {k : ℕ} (hk : 1 ≤ k)
    {Gtilde : ℂ → ℂ} (hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Gtilde (1 - starRingEnd ℂ s) = 0 ↔ Gtilde s = 0 := by
  have hne1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs1
  have h1s_ne1 : 1 - starRingEnd ℂ s ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    simp at hre
    linarith
  rw [analytic_continuation_eq_zero_iff_riemannZeta_eq_zero hk hG h1s_ne1,
    analytic_continuation_eq_zero_iff_riemannZeta_eq_zero hk hG hne1,
    riemannZeta_one_sub_conj_eq_zero_iff hs0 hs1]

/-- Concrete complex zeta-series evaluation on `1 < s.re` for the canonical entire double-root
family (`2 ≤ k`). -/
theorem complexDecompSeries_canon_eq {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    complexDecompSeries canonComplexX (canonComplexY k) (canonComplexZ k) s =
      (k : ℂ) * riemannZeta s :=
  complexDecompSeries_eq_mul_riemannZeta (isComplexQuadDecomp_canon hk) hs

/-- Concrete complex zeta-series evaluation on `1 < s.re` for the canonical entire distinct-root
family (`2 ≤ k`). -/
theorem complexDecompSeries_distinct_eq {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    complexDecompSeries canonComplexX (distinctComplexY k) (distinctComplexZ k) s =
      (k : ℂ) * riemannZeta s :=
  complexDecompSeries_eq_mul_riemannZeta (isComplexQuadDecomp_distinct hk).1 hs

/-- Non-vacuity witness for the conditional analytic continuation theorems in Sections 4–5: for
every `k ≥ 2`, the canonical entire double-root family `(canonComplexX, canonComplexY k,
canonComplexZ k)` and `Gtilde s = k * riemannZeta s` jointly satisfy every hypothesis of
`analytic_continuation_eq_mul_riemannZeta_of_eq_on_re_gt_one`,
`analytic_continuation_eq_mul_riemannZeta_of_eq_on_real_gt_one`,
`meromorphicOrderAt_analytic_continuation_one`, and the functional-equation and zero-coincidence
theorems. -/
theorem analytic_continuation_nonvacuity_witness {k : ℕ} (hk : 2 ≤ k) :
    ∃ Gtilde : ℂ → ℂ,
      IsComplexQuadDecomp k canonComplexX (canonComplexY k) (canonComplexZ k) ∧
      DifferentiableOn ℂ Gtilde {(1 : ℂ)}ᶜ ∧
      (∀ s : ℂ, 1 < s.re →
        Gtilde s = complexDecompSeries canonComplexX (canonComplexY k) (canonComplexZ k) s) ∧
      (∀ s : ℝ, 1 < s →
        Gtilde (s : ℂ) = ((realDecompSeries canonX (canonY k) (canonZ k) s : ℝ) : ℂ)) ∧
      (∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s) ∧
      meromorphicOrderAt Gtilde 1 = -1 := by
  let Gtilde : ℂ → ℂ := fun s ↦ (k : ℂ) * riemannZeta s
  have hdiff : DifferentiableOn ℂ Gtilde {(1 : ℂ)}ᶜ :=
    differentiableOn_riemannZeta.const_mul (k : ℂ)
  have hcomp : IsComplexQuadDecomp k canonComplexX (canonComplexY k) (canonComplexZ k) :=
    isComplexQuadDecomp_canon hk
  have hre : ∀ s : ℂ, 1 < s.re →
      Gtilde s = complexDecompSeries canonComplexX (canonComplexY k) (canonComplexZ k) s :=
    fun s hs ↦ (complexDecompSeries_canon_eq hk hs).symm
  have hreal : ∀ s : ℝ, 1 < s →
      Gtilde (s : ℂ) = ((realDecompSeries canonX (canonY k) (canonZ k) s : ℝ) : ℂ) :=
    fun s hs ↦ (ofReal_realDecompSeries_canon_eq hk hs).symm
  have hG : ∀ s : ℂ, s ≠ 1 → Gtilde s = (k : ℂ) * riemannZeta s := fun _ _ ↦ rfl
  exact ⟨Gtilde, hcomp, hdiff, hre, hreal, hG,
    meromorphicOrderAt_analytic_continuation_one (by omega) hG⟩

end Papers.arxiv_2602_21112
