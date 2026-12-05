module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovick Bouthat, Pierre-Olivier Parisé,
   "Weighted Hardy Inequalities for Nested Averages", arXiv:2606.24044 (v1),
   https://arxiv.org/abs/2606.24044. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2606_24044.Section1

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Count

/-!
# Local Sufficient Conditions for Nested-Average Hardy Inequalities

Broadbent-type local sufficient condition for weighted nested-average Hardy inequalities across
`1 < p ≤ q < ∞` on arbitrary measure spaces under standard Lean axioms, together with the
discrete equal-exponent reduction on `(ℕ, Measure.count)`.

## Main declarations

- `Papers.«arxiv-2606.24044».localGamma`: auxiliary ratio
  `γ_n = b_n^{1/p + 1/q'} / w_n` valued in `ℝ` via extended-nonnegative division.
- `Papers.«arxiv-2606.24044».localConditionExpr`: local difference-quotient sequence
  `q⁻¹ M_n (γ_n - γ_{n+1}) / b_n + (q')⁻¹ γ_n (M_n - M_{n-1}) / b_n`.
- `Papers.«arxiv-2606.24044».weightSeq_lt_top_of_localCondition`: finiteness `w_n < ∞` forced
  automatically by positivity of the local sufficient condition.
- `Papers.«arxiv-2606.24044».integrableOn_of_thm_main`,
  `Papers.«arxiv-2606.24044».thm_main`,
  `Papers.«arxiv-2606.24044».thm_main_b_one`: weighted nested-average Hardy inequality under the
  uniform local bound `localConditionExpr ≥ 1 / ρ`.
- `Papers.«arxiv-2606.24044».reducedLocalExpr`,
  `Papers.«arxiv-2606.24044».weightSeq_count_singleton`,
  `Papers.«arxiv-2606.24044».localConditionExpr_eq_reduced`: specialization to `X = ℕ` with
  counting measure, `p = q`, `b ≡ 1`, and cumulative sum weights `M_n = ∑_{k ≤ n} w_k`.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 3 (Theorem 3 and the reduced discrete local condition).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Auxiliary Weight Ratio and Local Difference Expression -/

/-- Auxiliary weight ratio `γ_n = b_n^{1/p + 1/q'} / w_n`, defined via extended-nonnegative
division followed by projection to `ℝ` so that `γ_n = 0` whenever `w_n = ∞`. -/
noncomputable def localGamma {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b : ℕ → ℝ≥0∞) (p q : ℝ≥0∞)
    (m : X → 𝕜) (n : ℕ) : ℝ :=
  (b n ^ (1 / p.toReal + 1 / (ENNReal.conjExponent q).toReal) /
    weightSeq μ X_set m p n).toReal

theorem localGamma_def {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b : ℕ → ℝ≥0∞) (p q : ℝ≥0∞)
    (m : X → 𝕜) (n : ℕ) :
    localGamma μ X_set b p q m n =
      (b n ^ (1 / p.toReal + 1 / (ENNReal.conjExponent q).toReal) /
        weightSeq μ X_set m p n).toReal := by
  rfl

/-- Every term of `localGamma` is nonnegative. -/
@[simp] theorem localGamma_nonneg {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b : ℕ → ℝ≥0∞) (p q : ℝ≥0∞)
    (m : X → 𝕜) (n : ℕ) :
    0 ≤ localGamma μ X_set b p q m n :=
  ENNReal.toReal_nonneg

/-- Whenever `weightSeq μ X_set m p n = ∞`, extended-nonnegative division yields
`localGamma μ X_set b p q m n = 0`. -/
theorem localGamma_eq_zero_of_weightSeq_eq_top {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} {X_set : ℕ → Set X} (b : ℕ → ℝ≥0∞) (p q : ℝ≥0∞)
    {m : X → 𝕜} {n : ℕ} (hw : weightSeq μ X_set m p n = ∞) :
    localGamma μ X_set b p q m n = 0 := by
  rw [localGamma_def, hw, ENNReal.div_top, ENNReal.toReal_zero]

/-- Quotient representation of `localGamma` in `ℝ`:
`(b n).toReal ^ (1 / p.toReal + 1 / (q').toReal) / (weightSeq μ X_set m p n).toReal`. -/
theorem localGamma_eq_div {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} {X_set : ℕ → Set X} {b : ℕ → ℝ≥0∞} (p q : ℝ≥0∞)
    {m : X → 𝕜} {n : ℕ} :
    localGamma μ X_set b p q m n =
      (b n).toReal ^ (1 / p.toReal + 1 / (ENNReal.conjExponent q).toReal) /
        (weightSeq μ X_set m p n).toReal := by
  rw [localGamma_def, ENNReal.toReal_div, ENNReal.toReal_rpow]

/-- When `0 < b n < ∞` and `0 < weightSeq μ X_set m p n < ∞`, `localGamma` is strictly
positive. -/
theorem localGamma_pos {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} {X_set : ℕ → Set X} {b : ℕ → ℝ≥0∞} (p q : ℝ≥0∞)
    {m : X → 𝕜} {n : ℕ} (hb0 : 0 < b n) (hbt : b n < ∞)
    (hw0 : 0 < weightSeq μ X_set m p n) (hwt : weightSeq μ X_set m p n < ∞) :
    0 < localGamma μ X_set b p q m n := by
  rw [localGamma_eq_div]
  exact div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos hb0.ne' hbt.ne) _)
    (ENNReal.toReal_pos hw0.ne' hwt.ne)

/-- Local difference expression
`q⁻¹ M_n (γ_n - γ_{n+1}) / b_n + (q')⁻¹ γ_n (M_n - M_{n-1}) / b_n`
with convention `M_{-1} = 0` at `n = 0`. -/
noncomputable def localConditionExpr {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞)
    (m : X → 𝕜) (n : ℕ) : ℝ :=
  let prevM := if n = 0 then (0 : ℝ) else (M (n - 1)).toReal
  (1 / q.toReal) *
      ((M n).toReal * (localGamma μ X_set b p q m n - localGamma μ X_set b p q m (n + 1)) /
        (b n).toReal) +
    (1 / (ENNReal.conjExponent q).toReal) *
      (localGamma μ X_set b p q m n * ((M n).toReal - prevM) / (b n).toReal)

theorem localConditionExpr_def {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞)
    (m : X → 𝕜) (n : ℕ) :
    localConditionExpr μ X_set b M p q m n =
      (1 / q.toReal) *
          ((M n).toReal * (localGamma μ X_set b p q m n - localGamma μ X_set b p q m (n + 1)) /
            (b n).toReal) +
        (1 / (ENNReal.conjExponent q).toReal) *
          (localGamma μ X_set b p q m n *
            ((M n).toReal - if n = 0 then (0 : ℝ) else (M (n - 1)).toReal) /
            (b n).toReal) := by
  rfl

/-- Initial value of `localConditionExpr` at `n = 0`, using `M_{-1} = 0`. -/
@[simp] theorem localConditionExpr_zero {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞) (m : X → 𝕜) :
    localConditionExpr μ X_set b M p q m 0 =
      (1 / q.toReal) *
          ((M 0).toReal * (localGamma μ X_set b p q m 0 - localGamma μ X_set b p q m 1) /
            (b 0).toReal) +
        (1 / (ENNReal.conjExponent q).toReal) *
          (localGamma μ X_set b p q m 0 * (M 0).toReal / (b 0).toReal) := by
  rw [localConditionExpr_def]
  simp

/-- Value of `localConditionExpr` at `n + 1`, with previous cumulative weight `M n`. -/
@[simp] theorem localConditionExpr_succ {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (p q : ℝ≥0∞)
    (m : X → 𝕜) (n : ℕ) :
    localConditionExpr μ X_set b M p q m (n + 1) =
      (1 / q.toReal) *
          ((M (n + 1)).toReal *
            (localGamma μ X_set b p q m (n + 1) - localGamma μ X_set b p q m (n + 2)) /
            (b (n + 1)).toReal) +
        (1 / (ENNReal.conjExponent q).toReal) *
          (localGamma μ X_set b p q m (n + 1) * ((M (n + 1)).toReal - (M n).toReal) /
            (b (n + 1)).toReal) := by
  rw [localConditionExpr_def]
  simp

/-- Positivity of `localConditionExpr` at index `n` forces `weightSeq μ X_set m p n < ∞`:
if `w_n = ∞`, then `γ_n = 0` while `γ_{n+1} ≥ 0`, making `localConditionExpr ≤ 0`. -/
theorem weightSeq_lt_top_of_localCondition {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} {X_set : ℕ → Set X} {b M : ℕ → ℝ≥0∞} {p q : ℝ≥0∞}
    {m : X → 𝕜} {ρ : ℝ} (hρ : 0 < ρ)
    (hloc : ∀ n, 1 / ρ ≤ localConditionExpr μ X_set b M p q m n) (n : ℕ) :
    weightSeq μ X_set m p n < ∞ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hγ0 : localGamma μ X_set b p q m n = 0 :=
    localGamma_eq_zero_of_weightSeq_eq_top b p q htop
  have hle0 : localConditionExpr μ X_set b M p q m n ≤ 0 := by
    rw [localConditionExpr_def, hγ0, zero_sub, zero_mul, zero_div, mul_zero, add_zero]
    have hnonneg : 0 ≤ (1 / q.toReal) *
        ((M n).toReal * localGamma μ X_set b p q m (n + 1) / (b n).toReal) :=
      mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
        (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (localGamma_nonneg _ _ _ _ _ _ _))
          ENNReal.toReal_nonneg)
    have heq : (1 / q.toReal) *
        ((M n).toReal * -localGamma μ X_set b p q m (n + 1) / (b n).toReal) =
        -((1 / q.toReal) *
          ((M n).toReal * localGamma μ X_set b p q m (n + 1) / (b n).toReal)) := by
      ring
    linarith
  linarith [one_div_pos.mpr hρ, hloc n]

/-! ### Section 3: Local Sufficiency Theorem (Theorem 3) -/

/-- Finite `ℓ^r ≤ ℓ^1` inequality: for `1 ≤ r` and nonnegative terms `x_i ≥ 0`,
`∑_{i ∈ A} x_i^r ≤ (∑_{i ∈ A} x_i)^r`. -/
private lemma sum_rpow_le_rpow_sum {ι : Type*} (A : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ A, 0 ≤ x i) {r : ℝ} (hr1 : 1 ≤ r) :
    ∑ i ∈ A, x i ^ r ≤ (∑ i ∈ A, x i) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  set S := ∑ i ∈ A, x i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hx
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0, Real.zero_rpow hr0.ne']
    have hx0 : ∀ i ∈ A, x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hx).mp hS0.symm
    refine Finset.sum_nonpos fun i hi ↦ ?_
    rw [hx0 i hi, Real.zero_rpow hr0.ne']
  · have hterm (i : ι) (hi : i ∈ A) : x i ^ r ≤ S ^ (r - 1) * x i := by
      rcases eq_or_lt_of_le (hx i hi) with hxi0 | hxi_pos
      · rw [← hxi0, Real.zero_rpow hr0.ne', mul_zero]
      · have hleS : x i ≤ S := Finset.single_le_sum hx hi
        calc x i ^ r = x i ^ ((r - 1) + 1) := by ring_nf
          _ = x i ^ (r - 1) * x i := by
              rw [Real.rpow_add hxi_pos, Real.rpow_one]
          _ ≤ S ^ (r - 1) * x i :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hxi_pos.le hleS (sub_nonneg.mpr hr1)) hxi_pos.le
    calc ∑ i ∈ A, x i ^ r
        ≤ ∑ i ∈ A, S ^ (r - 1) * x i := Finset.sum_le_sum hterm
      _ = S ^ (r - 1) * S := by rw [← Finset.mul_sum]
      _ = S ^ ((r - 1) + 1) := by rw [Real.rpow_add hS_pos, Real.rpow_one]
      _ = S ^ r := by ring_nf

/-- Extraction of blockwise `L^p` finiteness from finiteness of `eHardyMeasureRHS`. -/
private lemma eLpNorm_restrict_lt_top_of_rhs_lt_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {X_set : ℕ → Set X} {b : ℕ → ℝ≥0∞} (hb : ∀ n, 0 < b n ∧ b n < ∞)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) {f : X → ℂ}
    (hRHS : eHardyMeasureRHS μ X_set b p f < ∞) (n : ℕ) :
    eLpNorm f p (μ.restrict (X_set n)) < ∞ := by
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  rw [eHardyMeasureRHS_def, weightedSeqELpNorm_of_ne_top _ _ hp_top] at hRHS
  have htsum_lt : (∑' k, b k * eLpNorm f p (μ.restrict (X_set k)) ^ p.toReal) < ∞ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hRHS
    exact lt_irrefl _ hRHS
  have hterm_lt : b n * eLpNorm f p (μ.restrict (X_set n)) ^ p.toReal < ∞ :=
    (le_tsum (fun k ↦ b k * eLpNorm f p (μ.restrict (X_set k)) ^ p.toReal) n).trans_lt htsum_lt
  have hrpow_lt : eLpNorm f p (μ.restrict (X_set n)) ^ p.toReal < ∞ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, ENNReal.mul_top (hb n).1.ne'] at hterm_lt
    exact lt_irrefl _ hterm_lt
  rw [lt_top_iff_ne_top]
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hp0] at hrpow_lt
  exact lt_irrefl _ hrpow_lt

/-- Hölder bound on a single partition block `X_set n`:
`∫⁻ x in X_n, ‖m x * f x‖ₑ ∂μ ≤ w_n * ‖f‖_{L^p(X_n)}`. -/
private lemma setLIntegral_mul_le_weightSeq_mul_eLpNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (X_set : ℕ → Set X) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {m f : X → ℂ} (hm : AEStronglyMeasurable m μ) (hf : AEStronglyMeasurable f μ) (n : ℕ) :
    ∫⁻ x in X_set n, ‖m x * f x‖ₑ ∂μ ≤
      weightSeq μ X_set m p n * eLpNorm f p (μ.restrict (X_set n)) := by
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hc : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp1.le
  have hcr : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal := hc.toReal hpr
  have hqt : ENNReal.conjExponent p ≠ ∞ := fun h ↦
    hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one))
  have hmul : (fun x ↦ ‖m x * f x‖ₑ) = fun x ↦ ‖m x‖ₑ * ‖f x‖ₑ := by
    ext x
    exact eNorm_mul (m x) (f x)
  rw [hmul, weightSeq_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hc.symm.ne_zero hqt hm.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hp_top hf.restrict]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (X_set n)) hcr.symm
    hm.restrict.eNorm hf.restrict.eNorm

/-- Under the local sufficient condition and finiteness of `eHardyMeasureRHS`, the product
`m * f` is Bochner integrable on every cumulative union `nestedUnion X_set n`. -/
theorem integrableOn_of_thm_main {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {X_set : ℕ → Set X} {b M : ℕ → ℝ≥0∞} (hb : ∀ n, 0 < b n ∧ b n < ∞)
    {m : X → ℂ} (hm : AEStronglyMeasurable m μ)
    {ρ : ℝ} (hρ : 0 < ρ) (hloc : ∀ n, 1 / ρ ≤ localConditionExpr μ X_set b M p q m n)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hRHS : eHardyMeasureRHS μ X_set b p f < ∞) (n : ℕ) :
    IntegrableOn (fun x ↦ m x * f x) (nestedUnion X_set n) μ := by
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top hq_top hpq
  rw [nestedUnion_def, integrableOn_finset_iUnion]
  intro k _
  refine ⟨hm.restrict.mul hf.restrict, ?_⟩
  rw [HasFiniteIntegral]
  exact (setLIntegral_mul_le_weightSeq_mul_eLpNorm μ X_set hp1 hp_top hm hf k).trans_lt
    (ENNReal.mul_lt_top (weightSeq_lt_top_of_localCondition hρ hloc k)
      (eLpNorm_restrict_lt_top_of_rhs_lt_top μ hb hp1 hp_top hRHS k))

/-- Weighted nested-average Hardy inequality under a local sufficient condition: for
`1 < p ≤ q < ∞`, pairwise disjoint measurable sets `X_set`, positive finite weights `b` and
`M`, measurable `m` with `weightSeq μ X_set m p n > 0`, and
`localConditionExpr μ X_set b M p q m n ≥ 1 / ρ` for all `n`, one has
`eHardyMeasureLHS μ X_set b M q m f ≤ ENNReal.ofReal ρ * eHardyMeasureRHS μ X_set b p f`. -/
theorem thm_main {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    {b M : ℕ → ℝ≥0∞} (hb : ∀ n, 0 < b n ∧ b n < ∞) (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm : AEStronglyMeasurable m μ) (hw_pos : ∀ n, 0 < weightSeq μ X_set m p n)
    {ρ : ℝ} (hρ : 0 < ρ) (hloc : ∀ n, 1 / ρ ≤ localConditionExpr μ X_set b M p q m n)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eHardyMeasureLHS μ X_set b M q m f ≤
      ENNReal.ofReal ρ * eHardyMeasureRHS μ X_set b p f := by
  rcases eq_top_or_lt_top (eHardyMeasureRHS μ X_set b p f) with hRHS_top | hRHS
  · rw [hRHS_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hρ).ne']
    exact le_top
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top hq_top hpq
  have hq1 : 1 < q := hp1.trans_le hpq
  set pr := p.toReal
  set qr := q.toReal
  have hpr : 1 < pr := by simpa [pr] using ENNReal.toReal_strict_mono hp_top hp1
  have hqr : 1 < qr := by simpa [qr] using ENNReal.toReal_strict_mono hq_top hq1
  have hp0 : 0 < pr := zero_lt_one.trans hpr
  have hq0 : 0 < qr := zero_lt_one.trans hqr
  have hpr_le_qr : pr ≤ qr := ENNReal.toReal_mono hq_top hpq
  set p'r := (ENNReal.conjExponent p).toReal
  set q'r := (ENNReal.conjExponent q).toReal
  have hcp : pr.HolderConjugate p'r := (ENNReal.HolderConjugate.conjExponent hp1.le).toReal hpr
  have hcq : qr.HolderConjugate q'r := (ENNReal.HolderConjugate.conjExponent hq1.le).toReal hqr
  have hp'0 : 0 < p'r := hcp.symm.pos
  have hq'0 : 0 < q'r := hcq.symm.pos
  have hwt (n : ℕ) : weightSeq μ X_set m p n < ∞ :=
    weightSeq_lt_top_of_localCondition hρ hloc n
  have hFt (n : ℕ) : eLpNorm f p (μ.restrict (X_set n)) < ∞ :=
    eLpNorm_restrict_lt_top_of_rhs_lt_top μ hb hp1 hp_top hRHS n
  let br : ℕ → ℝ := fun n ↦ (b n).toReal
  let Mr : ℕ → ℝ := fun n ↦ (M n).toReal
  let wr : ℕ → ℝ := fun n ↦ (weightSeq μ X_set m p n).toReal
  let γ : ℕ → ℝ := fun n ↦ localGamma μ X_set b p q m n
  let F : ℕ → ℝ := fun n ↦ (eLpNorm f p (μ.restrict (X_set n))).toReal
  let I : ℕ → ℝ := fun n ↦ ∫ x in nestedUnion X_set n, ‖m x * f x‖ ∂μ
  let T : ℕ → ℝ := fun n ↦ I n / Mr n
  let prevM : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Mr (n - 1)
  let prevT : ℕ → ℝ := fun n ↦ if n = 0 then 0 else T (n - 1)
  let Δ : ℕ → ℝ := fun n ↦ br n * T n ^ qr - ρ * γ n * wr n * F n * T n ^ (qr - 1)
  have hbr_pos (n : ℕ) : 0 < br n := ENNReal.toReal_pos (hb n).1.ne' (hb n).2.ne
  have hMr_pos (n : ℕ) : 0 < Mr n := ENNReal.toReal_pos (hM n).1.ne' (hM n).2.ne
  have hwr_pos (n : ℕ) : 0 < wr n := ENNReal.toReal_pos (hw_pos n).ne' (hwt n).ne
  have hF_nn (n : ℕ) : 0 ≤ F n := ENNReal.toReal_nonneg
  have hI_nn (n : ℕ) : 0 ≤ I n :=
    setIntegral_nonneg (measurableSet_nestedUnion hXm n) fun _ _ ↦ norm_nonneg _
  have hT_nn (n : ℕ) : 0 ≤ T n := div_nonneg (hI_nn n) (hMr_pos n).le
  have hprevM_nn (n : ℕ) : 0 ≤ prevM n := by
    by_cases hn : n = 0
    · simp [prevM, hn]
    · simp only [prevM, hn, ↓reduceIte]
      exact (hMr_pos (n - 1)).le
  have hprevT_nn (n : ℕ) : 0 ≤ prevT n := by
    by_cases hn : n = 0 <;> simp [prevT, hn, hT_nn]
  have hγ_nn (n : ℕ) : 0 ≤ γ n := localGamma_nonneg _ _ _ _ _ _ _
  have hγ_mul_wr (n : ℕ) : γ n * wr n = br n ^ (1 / pr) * br n ^ (1 / q'r) := by
    simp only [γ, wr, br, pr, q'r]
    rw [localGamma_eq_div, div_mul_cancel₀ _ (hwr_pos n).ne', Real.rpow_add (hbr_pos n)]
  have hI_sum (n : ℕ) : I n = ∑ k ∈ Finset.Iic n, ∫ x in X_set k, ‖m x * f x‖ ∂μ := by
    have hint : IntegrableOn (fun x ↦ ‖m x * f x‖) (nestedUnion X_set n) μ :=
      (integrableOn_of_thm_main μ hp1 hpq hq_top hb hm hρ hloc hf hRHS n).norm
    simp only [I, nestedUnion_def]
    exact integral_biUnion_finset (Finset.Iic n) (fun k _ ↦ hXm k)
      (fun i _ j _ hij ↦ hXd hij) fun k hk ↦
        hint.mono_set (subset_biUnion_of_mem (u := X_set) hk)
  have hinc (n : ℕ) : Mr n * T n - prevM n * prevT n = ∫ x in X_set n, ‖m x * f x‖ ∂μ := by
    have hMT (k : ℕ) : Mr k * T k = I k := mul_div_cancel₀ (I k) (hMr_pos k).ne'
    cases n with
    | zero =>
        simp only [prevM, prevT, ↓reduceIte, zero_mul, sub_zero, hMT 0, hI_sum 0]
        have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
        rw [hIic0, Finset.sum_singleton]
    | succ k =>
        simp only [prevM, prevT, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          hMT (k + 1), hMT k, hI_sum (k + 1), hI_sum k]
        have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
          ext j
          simp [Nat.le_succ_iff, or_comm]
        rw [hIic, Finset.sum_insert (by simp)]
        ring
  have hblock_le (n : ℕ) : ∫ x in X_set n, ‖m x * f x‖ ∂μ ≤ wr n * F n := by
    have hint_eq := integral_norm_eq_lintegral_eNorm (f := fun x ↦ m x * f x)
      (μ := μ.restrict (X_set n)) (hm.restrict.mul hf.restrict)
    rw [hint_eq, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_lt_top (hwt n) (hFt n)).ne
      (setLIntegral_mul_le_weightSeq_mul_eLpNorm μ X_set hp1 hp_top hm hf n)
  have hT_mul_pow (n : ℕ) : T n * T n ^ (qr - 1) = T n ^ qr := by
    rcases eq_or_lt_of_le (hT_nn n) with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow hq0.ne']
    · calc T n * T n ^ (qr - 1) = T n ^ (1 : ℝ) * T n ^ (qr - 1) := by rw [Real.rpow_one]
        _ = T n ^ (1 + (qr - 1)) := (Real.rpow_add hpos 1 (qr - 1)).symm
        _ = T n ^ qr := by ring_nf
  have hq_exp : (qr - 1) * q'r = qr := by
    have hinv := hcq.inv_add_inv_eq_one
    field_simp [hq0.ne', hq'0.ne'] at hinv ⊢
    linarith
  let Φ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (ρ * γ n * Mr (n - 1) / qr) * T (n - 1) ^ qr
  have hΔ_le (n : ℕ) : Δ n ≤ Φ n - Φ (n + 1) := by
    have h1 : Δ n ≤ br n * T n ^ qr -
        ρ * γ n * (Mr n * T n - prevM n * prevT n) * T n ^ (qr - 1) := by
      simp only [Δ]
      have hfac_nn : 0 ≤ ρ * γ n * T n ^ (qr - 1) :=
        mul_nonneg (mul_nonneg hρ.le (hγ_nn n)) (Real.rpow_nonneg (hT_nn n) _)
      have hm_le := mul_le_mul_of_nonneg_left (hinc n ▸ hblock_le n) hfac_nn
      linarith
    have h2 : br n * T n ^ qr - ρ * γ n * (Mr n * T n - prevM n * prevT n) * T n ^ (qr - 1) =
        T n ^ qr * (br n - ρ * γ n * Mr n) + ρ * γ n * prevM n * (prevT n * T n ^ (qr - 1)) := by
      have hT := hT_mul_pow n
      calc br n * T n ^ qr - ρ * γ n * (Mr n * T n - prevM n * prevT n) * T n ^ (qr - 1)
          = br n * T n ^ qr - ρ * γ n * Mr n * (T n * T n ^ (qr - 1)) +
              ρ * γ n * prevM n * (prevT n * T n ^ (qr - 1)) := by ring
        _ = T n ^ qr * (br n - ρ * γ n * Mr n) +
              ρ * γ n * prevM n * (prevT n * T n ^ (qr - 1)) := by
            rw [hT]
            ring
    have hyoung : prevT n * T n ^ (qr - 1) ≤ prevT n ^ qr / qr + T n ^ qr / q'r := by
      have hy := Real.young_inequality_of_nonneg (hprevT_nn n)
        (Real.rpow_nonneg (hT_nn n) (qr - 1)) hcq
      rw [← Real.rpow_mul (hT_nn n), hq_exp] at hy
      exact hy
    have hcoeff : br n - ρ * γ n * Mr n + (1 / q'r) * ρ * γ n * prevM n ≤
        -(ρ * γ (n + 1) * Mr n / qr) := by
      have hln := hloc n
      rw [localConditionExpr_def] at hln
      change 1 / ρ ≤ (1 / qr) * ((Mr n * (γ n - γ (n + 1))) / br n) +
        (1 / q'r) * ((γ n * (Mr n - prevM n)) / br n) at hln
      have hmul_pos : 0 < ρ * br n := mul_pos hρ (hbr_pos n)
      have hln' := mul_le_mul_of_nonneg_left hln hmul_pos.le
      have hinv := hcq.inv_add_inv_eq_one
      have hbr_ne : br n ≠ 0 := (hbr_pos n).ne'
      have hρ_ne : ρ ≠ 0 := hρ.ne'
      have hsimpL : ρ * br n * (1 / ρ) = br n := by field_simp
      have hsimpR : ρ * br n * ((1 / qr) * ((Mr n * (γ n - γ (n + 1))) / br n) +
          (1 / q'r) * ((γ n * (Mr n - prevM n)) / br n)) =
          ρ * (qr⁻¹ + q'r⁻¹) * γ n * Mr n - ρ * γ (n + 1) * Mr n / qr -
            (1 / q'r) * ρ * γ n * prevM n := by
        field_simp [hbr_ne, hq0.ne', hq'0.ne']
        ring
      rw [hsimpL, hsimpR, hinv, mul_one] at hln'
      linarith
    have hΦn : Φ n = (ρ * γ n * prevM n / qr) * prevT n ^ qr := by
      cases n with
      | zero => simp [Φ, prevM]
      | succ k => simp [Φ, prevM, prevT]
    have hΦsucc : Φ (n + 1) = (ρ * γ (n + 1) * Mr n / qr) * T n ^ qr := by
      simp [Φ]
    have hstep3 : T n ^ qr * (br n - ρ * γ n * Mr n) +
        ρ * γ n * prevM n * (prevT n * T n ^ (qr - 1)) ≤
        T n ^ qr * (br n - ρ * γ n * Mr n + (1 / q'r) * ρ * γ n * prevM n) +
          (ρ * γ n * prevM n / qr) * prevT n ^ qr := by
      have hm := mul_le_mul_of_nonneg_left hyoung (mul_nonneg (mul_nonneg hρ.le (hγ_nn n))
        (hprevM_nn n))
      linarith [show ρ * γ n * prevM n * (prevT n ^ qr / qr + T n ^ qr / q'r) =
        (1 / q'r) * ρ * γ n * prevM n * T n ^ qr +
          (ρ * γ n * prevM n / qr) * prevT n ^ qr by ring]
    have hstep4 : T n ^ qr * (br n - ρ * γ n * Mr n + (1 / q'r) * ρ * γ n * prevM n) ≤
        T n ^ qr * -(ρ * γ (n + 1) * Mr n / qr) :=
      mul_le_mul_of_nonneg_left hcoeff (Real.rpow_nonneg (hT_nn n) _)
    rw [hΦn, hΦsucc]
    linarith
  set R := (eHardyMeasureRHS μ X_set b p f).toReal
  have hR_nn : 0 ≤ R := ENNReal.toReal_nonneg
  let S : ℕ → ℝ := fun s ↦ ∑ n ∈ Finset.Iic s, br n * T n ^ qr
  have hS_bound (s : ℕ) : S s ≤ (ρ * R) ^ qr := by
    have hS_nn : 0 ≤ S s := Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hbr_pos n).le (Real.rpow_nonneg (hT_nn n) _)
    have htele : ∑ n ∈ Finset.Iic s, Δ n ≤ 0 := by
      have hrange : Finset.Iic s = Finset.range (s + 1) := by
        ext n
        simp
      calc ∑ n ∈ Finset.Iic s, Δ n
          ≤ ∑ n ∈ Finset.Iic s, (Φ n - Φ (n + 1)) := Finset.sum_le_sum fun n _ ↦ hΔ_le n
        _ = ∑ n ∈ Finset.range (s + 1), (Φ n - Φ (n + 1)) := by rw [hrange]
        _ = Φ 0 - Φ (s + 1) := Finset.sum_range_sub' Φ (s + 1)
        _ ≤ 0 := by
            have hΦ0 : Φ 0 = 0 := rfl
            have hΦs : 0 ≤ Φ (s + 1) := by
              simp only [Φ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hρ.le (hγ_nn (s + 1)))
                (hMr_pos s).le) hq0.le) (Real.rpow_nonneg (hT_nn s) _)
            linarith
    have hS_le_sum : S s ≤ ρ * ∑ n ∈ Finset.Iic s,
        (br n ^ (1 / pr) * F n) * (br n ^ (1 / q'r) * T n ^ (qr - 1)) := by
      have hsplit : ∑ n ∈ Finset.Iic s, Δ n = S s - ρ * ∑ n ∈ Finset.Iic s,
          (br n ^ (1 / pr) * F n) * (br n ^ (1 / q'r) * T n ^ (qr - 1)) := by
        simp only [S, Δ, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hgw := hγ_mul_wr n
        calc ρ * γ n * wr n * F n * T n ^ (qr - 1)
            = ρ * (γ n * wr n) * F n * T n ^ (qr - 1) := by ring
          _ = ρ * ((br n ^ (1 / pr) * F n) * (br n ^ (1 / q'r) * T n ^ (qr - 1))) := by
              rw [hgw]
              ring
      linarith
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Iic s) hcp
      (f := fun n ↦ br n ^ (1 / pr) * F n)
      (g := fun n ↦ br n ^ (1 / q'r) * T n ^ (qr - 1))
      (fun n _ ↦ mul_nonneg (Real.rpow_nonneg (hbr_pos n).le _) (hF_nn n))
      (fun n _ ↦ mul_nonneg (Real.rpow_nonneg (hbr_pos n).le _)
        (Real.rpow_nonneg (hT_nn n) _))
    have hfac1 : (∑ n ∈ Finset.Iic s, (br n ^ (1 / pr) * F n) ^ pr) ^ (1 / pr) ≤ R := by
      have hterm_eq (n : ℕ) : (br n ^ (1 / pr) * F n) ^ pr = br n * F n ^ pr := by
        rw [Real.mul_rpow (Real.rpow_nonneg (hbr_pos n).le _) (hF_nn n),
          ← Real.rpow_mul (hbr_pos n).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      simp_rw [hterm_eq]
      have hE : ENNReal.ofReal ((∑ n ∈ Finset.Iic s, br n * F n ^ pr) ^ (1 / pr)) ≤
          eHardyMeasureRHS μ X_set b p f := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun n _ ↦
          mul_nonneg (hbr_pos n).le (Real.rpow_nonneg (hF_nn n) _)) (one_div_pos.mpr hp0).le,
          ENNReal.ofReal_sum_of_nonneg fun n _ ↦
            mul_nonneg (hbr_pos n).le (Real.rpow_nonneg (hF_nn n) _),
          eHardyMeasureRHS_def, weightedSeqELpNorm_of_ne_top _ _ hp_top]
        refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hp0).le
        refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (sum_le_tsum (Finset.Iic s))
        rw [ENNReal.ofReal_mul (hbr_pos n).le, ← ENNReal.ofReal_rpow_of_nonneg (hF_nn n) hp0.le]
        simp only [br, F, pr, ENNReal.ofReal_toReal (hb n).2.ne,
          ENNReal.ofReal_toReal (hFt n).ne, le_refl]
      have hsum_nn : 0 ≤ (∑ n ∈ Finset.Iic s, br n * F n ^ pr) ^ (1 / pr) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦
          mul_nonneg (hbr_pos n).le (Real.rpow_nonneg (hF_nn n) _)) _
      have htr := ENNReal.toReal_mono hRHS.ne hE
      rwa [ENNReal.toReal_ofReal hsum_nn] at htr
    set r := p'r / q'r
    have hr1 : 1 ≤ r := by
      have hp_inv : 1 / qr ≤ 1 / pr := one_div_le_one_div_of_le hp0 hpr_le_qr
      have hinv_p : 1 / pr + 1 / p'r = 1 := by simpa [one_div] using hcp.inv_add_inv_eq_one
      have hinv_q : 1 / qr + 1 / q'r = 1 := by simpa [one_div] using hcq.inv_add_inv_eq_one
      have hq'_le_p' : q'r ≤ p'r :=
        (one_div_le_one_div hp'0 hq'0).mp (by linarith)
      exact (one_le_div hq'0).mpr hq'_le_p'
    have hfac2 : (∑ n ∈ Finset.Iic s, (br n ^ (1 / q'r) * T n ^ (qr - 1)) ^ p'r) ^ (1 / p'r) ≤
        S s ^ (1 - 1 / qr) := by
      have hterm2 (n : ℕ) : (br n ^ (1 / q'r) * T n ^ (qr - 1)) ^ p'r =
          (br n * T n ^ qr) ^ r := by
        rw [Real.mul_rpow (Real.rpow_nonneg (hbr_pos n).le _) (Real.rpow_nonneg (hT_nn n) _),
          Real.mul_rpow (hbr_pos n).le (Real.rpow_nonneg (hT_nn n) _),
          ← Real.rpow_mul (hbr_pos n).le, ← Real.rpow_mul (hT_nn n),
          ← Real.rpow_mul (hT_nn n)]
        have hexp1 : 1 / q'r * p'r = r := by simp [r, div_eq_mul_inv, mul_comm]
        have hexp2 : (qr - 1) * p'r = qr * r := by
          calc (qr - 1) * p'r = ((qr - 1) * q'r) * (p'r / q'r) := by field_simp [hq'0.ne']
            _ = qr * r := by rw [hq_exp]
        rw [hexp1, hexp2]
      simp_rw [hterm2]
      have hlr := sum_rpow_le_rpow_sum (Finset.Iic s)
        (fun n _ ↦ mul_nonneg (hbr_pos n).le (Real.rpow_nonneg (hT_nn n) qr)) hr1
      have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦
        Real.rpow_nonneg (mul_nonneg (hbr_pos n).le (Real.rpow_nonneg (hT_nn n) qr)) r)
        hlr (one_div_pos.mpr hp'0).le
      have hexp3 : r * (1 / p'r) = 1 - 1 / qr := by
        have hinv_q : 1 / qr + 1 / q'r = 1 := by simpa [one_div] using hcq.inv_add_inv_eq_one
        have hrr : r * (1 / p'r) = 1 / q'r := by
          dsimp only [r]
          field_simp [hp'0.ne', hq'0.ne']
        linarith
      rw [← Real.rpow_mul hS_nn, hexp3] at hrpow
      exact hrpow
    have hS_self : S s ≤ ρ * R * S s ^ (1 - 1 / qr) := by
      have hm := mul_le_mul hfac1 hfac2
        (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦
          Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hbr_pos n).le (1 / q'r))
            (Real.rpow_nonneg (hT_nn n) (qr - 1))) p'r) (1 / p'r)) hR_nn
      have hm2 := mul_le_mul_of_nonneg_left (hhold.trans hm) hρ.le
      linarith
    have hS_qinv : S s ^ (1 / qr) ≤ ρ * R := by
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · rw [← hS0, Real.zero_rpow (one_div_pos.mpr hq0).ne']
        exact mul_nonneg hρ.le hR_nn
      · have hdiv_pos : 0 < S s ^ (1 - 1 / qr) := Real.rpow_pos_of_pos hS_pos _
        have hdiv : S s / S s ^ (1 - 1 / qr) ≤ ρ * R :=
          (div_le_iff₀ hdiv_pos).mpr hS_self
        have hsub : S s / S s ^ (1 - 1 / qr) = S s ^ (1 / qr) := by
          calc S s / S s ^ (1 - 1 / qr)
              = S s ^ (1 : ℝ) / S s ^ (1 - 1 / qr) := by rw [Real.rpow_one]
            _ = S s ^ (1 - (1 - 1 / qr)) := (Real.rpow_sub hS_pos 1 (1 - 1 / qr)).symm
            _ = S s ^ (1 / qr) := by ring_nf
        rwa [hsub] at hdiv
    have hrpow_q := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) hS_qinv hq0.le
    rwa [← Real.rpow_mul hS_nn, one_div_mul_cancel hq0.ne', Real.rpow_one] at hrpow_q
  rw [eHardyMeasureLHS_def, weightedSeqELpNorm_of_ne_top _ _ hq_top]
  have hterm_le (n : ℕ) :
      b n * ((M n)⁻¹ * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ) ^ qr ≤
        ENNReal.ofReal (br n * T n ^ qr) := by
    have hnorm_le : ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ ≤ I n :=
      norm_integral_le_integral_norm _
    have henorm_le : ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ ≤ ENNReal.ofReal (I n) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    have hMinv : (M n)⁻¹ = ENNReal.ofReal (1 / Mr n) := by
      have hMeq : M n = ENNReal.ofReal (Mr n) := (ENNReal.ofReal_toReal (hM n).2.ne).symm
      rw [hMeq, one_div, ENNReal.ofReal_inv_of_pos (hMr_pos n)]
    have hprod_le : (M n)⁻¹ * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ ≤
        ENNReal.ofReal (T n) := by
      rw [hMinv]
      calc ENNReal.ofReal (1 / Mr n) * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ
          ≤ ENNReal.ofReal (1 / Mr n) * ENNReal.ofReal (I n) := by gcongr
        _ = ENNReal.ofReal (T n) := by
            rw [← ENNReal.ofReal_mul (one_div_pos.mpr (hMr_pos n)).le]
            simp [T, div_eq_inv_mul]
    rw [ENNReal.ofReal_mul (hbr_pos n).le, ENNReal.ofReal_toReal (hb n).2.ne,
      ← ENNReal.ofReal_rpow_of_nonneg (hT_nn n) hq0.le]
    have hrp := ENNReal.rpow_le_rpow hprod_le hq0.le
    gcongr
  have htsum_le : (∑' n, b n * ((M n)⁻¹ * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ) ^ qr) ≤
      ENNReal.ofReal ((ρ * R) ^ qr) := by
    refine ENNReal.tsum_le_of_sum_range_le fun k ↦ ?_
    cases k with
    | zero => simp
    | succ s =>
        have hrange : Finset.range (s + 1) = Finset.Iic s := by
          ext n
          simp
        rw [hrange]
        calc ∑ n ∈ Finset.Iic s,
              b n * ((M n)⁻¹ * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ) ^ qr
            ≤ ∑ n ∈ Finset.Iic s, ENNReal.ofReal (br n * T n ^ qr) :=
              Finset.sum_le_sum fun n _ ↦ hterm_le n
          _ = ENNReal.ofReal (S s) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦
                mul_nonneg (hbr_pos n).le (Real.rpow_nonneg (hT_nn n) _)]
          _ ≤ ENNReal.ofReal ((ρ * R) ^ qr) := ENNReal.ofReal_le_ofReal (hS_bound s)
  calc (∑' n, b n * ((M n)⁻¹ * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ) ^ qr) ^ (1 / qr)
      ≤ (ENNReal.ofReal ((ρ * R) ^ qr)) ^ (1 / qr) :=
        ENNReal.rpow_le_rpow htsum_le (one_div_pos.mpr hq0).le
    _ = ENNReal.ofReal (ρ * R) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (mul_nonneg hρ.le hR_nn) _)
          (one_div_pos.mpr hq0).le, ← Real.rpow_mul (mul_nonneg hρ.le hR_nn),
          mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ = ENNReal.ofReal ρ * eHardyMeasureRHS μ X_set b p f := by
        rw [ENNReal.ofReal_mul hρ.le, ENNReal.ofReal_toReal hRHS.ne]

/-- Unit-weight (`b ≡ 1`) corollary on a full measurable partition of `X`: under the local
sufficient condition, `eHardyMeasureLHS μ X_set 1 M q m f ≤ ENNReal.ofReal ρ * ‖f‖_{L^p(μ)}`. -/
theorem thm_main_b_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j)) (hXu : ⋃ k, X_set k = univ)
    {M : ℕ → ℝ≥0∞} (hM : ∀ n, 0 < M n ∧ M n < ∞)
    {m : X → ℂ} (hm : AEStronglyMeasurable m μ) (hw_pos : ∀ n, 0 < weightSeq μ X_set m p n)
    {ρ : ℝ} (hρ : 0 < ρ) (hloc : ∀ n, 1 / ρ ≤ localConditionExpr μ X_set 1 M p q m n)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eHardyMeasureLHS μ X_set 1 M q m f ≤ ENNReal.ofReal ρ * eLpNorm f p μ := by
  have hb1 : ∀ n : ℕ, 0 < (1 : ℕ → ℝ≥0∞) n ∧ (1 : ℕ → ℝ≥0∞) n < ∞ :=
    fun _ ↦ ⟨ zero_lt_one, ENNReal.one_lt_top ⟩
  rw [← eHardyMeasureRHS_one_eq_eLpNorm μ hXm hXd hXu hp1.le hf]
  exact thm_main μ hp1 hpq hq_top hXm hXd hb1 hM hm hw_pos hρ hloc hf

/-! ### Reduced Discrete Expression -/

/-- Reduced local-condition sequence
`p⁻¹ (w_n⁻¹ - w_{n+1}⁻¹) (∑_{k ≤ n} w_k) + (1 - p⁻¹)` for `p = q`, `b ≡ 1`, and cumulative block
weights `M_n = ∑_{k ≤ n} w_k`. -/
noncomputable def reducedLocalExpr (w : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  (1 / p) * (1 / w n - 1 / w (n + 1)) * (∑ k ∈ Finset.Iic n, w k) + (1 - 1 / p)

theorem reducedLocalExpr_def (w : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    reducedLocalExpr w p n =
      (1 / p) * (1 / w n - 1 / w (n + 1)) * (∑ k ∈ Finset.Iic n, w k) + (1 - 1 / p) := by
  rfl

/-- For any measure space `(X, μ)`, any sequence of sets `X_set : ℕ → Set X`, `b ≡ 1`, `p = q`
(`1 < p < ∞`), positive finite block norms `0 < weightSeq μ X_set m p k < ∞`, and cumulative
weights `M_n = ∑_{k ≤ n} w_k`, `localConditionExpr` simplifies identically to
`reducedLocalExpr (fun k ↦ (weightSeq μ X_set m p k).toReal) p.toReal n`. -/
theorem localConditionExpr_sum_weightSeq_eq_reduced {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) {X_set : ℕ → Set X} {m : X → 𝕜} {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hw_pos : ∀ k, 0 < weightSeq μ X_set m p k) (hw_top : ∀ k, weightSeq μ X_set m p k ≠ ∞)
    (n : ℕ) :
    localConditionExpr μ X_set 1 (fun k ↦ ∑ j ∈ Finset.Iic k, weightSeq μ X_set m p j)
        p p m n =
      reducedLocalExpr (fun k ↦ (weightSeq μ X_set m p k).toReal) p.toReal n := by
  set w : ℕ → ℝ := fun k ↦ (weightSeq μ X_set m p k).toReal
  have hw_real_pos (k : ℕ) : 0 < w k := ENNReal.toReal_pos (hw_pos k).ne' (hw_top k)
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hc : (p.toReal).HolderConjugate (ENNReal.conjExponent p).toReal :=
    (ENNReal.HolderConjugate.conjExponent hp1.le).toReal hpr
  have hconj : 1 / (ENNReal.conjExponent p).toReal = 1 - 1 / p.toReal := by
    have hinv := hc.inv_add_inv_eq_one
    simp only [one_div] at hinv ⊢
    linarith
  have hγ (k : ℕ) : localGamma μ X_set 1 p p m k = 1 / w k := by
    rw [localGamma_eq_div]
    simp [w]
  have hS_toReal (k : ℕ) :
      (∑ j ∈ Finset.Iic k, weightSeq μ X_set m p j).toReal = ∑ j ∈ Finset.Iic k, w j :=
    ENNReal.toReal_sum fun j _ ↦ hw_top j
  have hM_diff :
      (∑ j ∈ Finset.Iic n, weightSeq μ X_set m p j).toReal -
          (if n = 0 then (0 : ℝ)
            else (∑ j ∈ Finset.Iic (n - 1), weightSeq μ X_set m p j).toReal) = w n := by
    cases n with
    | zero =>
        simp only [↓reduceIte, sub_zero, hS_toReal 0]
        have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
        rw [hIic0, Finset.sum_singleton]
    | succ k =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          hS_toReal (k + 1), hS_toReal k]
        have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
          ext j
          simp [Nat.le_succ_iff, or_comm]
        rw [hIic, Finset.sum_insert (by simp)]
        ring
  rw [localConditionExpr_def, reducedLocalExpr_def, hγ n, hγ (n + 1), hM_diff, hconj, hS_toReal n]
  simp only [Pi.one_apply, ENNReal.toReal_one, div_one]
  rw [one_div_mul_cancel (hw_real_pos n).ne', mul_one]
  ring

/-- On `(ℕ, Measure.count)` with singleton partition `X_n = {n}` and positive weight `w_n`,
`weightSeq` evaluates for `1 < p` to `ENNReal.ofReal (w n)`. -/
theorem weightSeq_count_singleton {p : ℝ≥0∞} (hp1 : 1 < p) {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (n : ℕ) :
    weightSeq Measure.count (fun k ↦ ({k} : Set ℕ)) (fun k ↦ (w k : ℂ)) p n =
      ENNReal.ofReal (w n) := by
  have hm : AEStronglyMeasurable (fun k ↦ (w k : ℂ))
      (Measure.count.restrict ({n} : Set ℕ)) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [weightSeq_of_one_lt Measure.count _ hp1 hm]
  have hc : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp1.le
  have hqt : ENNReal.conjExponent p ≠ ∞ := fun h ↦
    hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one))
  have hq0 : 0 < (ENNReal.conjExponent p).toReal :=
    ENNReal.toReal_pos hc.symm.ne_zero hqt
  rw [lintegral_singleton, Measure.count_singleton, mul_one, ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (hw n)]

/-- Singleton-partition specialization on `(ℕ, Measure.count)`: for `b ≡ 1`, `p = q` (`1 < p < ∞`),
and cumulative weights `M_n = ENNReal.ofReal (∑_{k ≤ n} w_k)`, `localConditionExpr` simplifies to
`reducedLocalExpr w p.toReal n`. -/
theorem localConditionExpr_eq_reduced {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (n : ℕ) :
    localConditionExpr Measure.count (fun k ↦ ({k} : Set ℕ)) 1
        (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) p p (fun k ↦ (w k : ℂ)) n =
      reducedLocalExpr w p.toReal n := by
  have hw_eq (k : ℕ) :
      weightSeq Measure.count (fun j ↦ ({j} : Set ℕ)) (fun j ↦ (w j : ℂ)) p k =
        ENNReal.ofReal (w k) :=
    weightSeq_count_singleton hp1 hw k
  have hM_eq : (fun k ↦ ENNReal.ofReal (∑ j ∈ Finset.Iic k, w j)) =
      fun k ↦ ∑ j ∈ Finset.Iic k,
        weightSeq Measure.count (fun i ↦ ({i} : Set ℕ)) (fun i ↦ (w i : ℂ)) p j := by
    ext k
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (hw j).le]
    exact Finset.sum_congr rfl fun j _ ↦ (hw_eq j).symm
  have htoReal : (fun k ↦ (weightSeq Measure.count (fun j ↦ ({j} : Set ℕ))
        (fun j ↦ (w j : ℂ)) p k).toReal) = w := by
    ext k
    rw [hw_eq k, ENNReal.toReal_ofReal (hw k).le]
  rw [hM_eq, localConditionExpr_sum_weightSeq_eq_reduced Measure.count hp1 hp_top
    (fun k ↦ by rw [hw_eq k]; exact ENNReal.ofReal_pos.mpr (hw k))
    (fun k ↦ by rw [hw_eq k]; exact ENNReal.ofReal_ne_top) n, htoReal]

end Papers.arxiv_2606_24044
