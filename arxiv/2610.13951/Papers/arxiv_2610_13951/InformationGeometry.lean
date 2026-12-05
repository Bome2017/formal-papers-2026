module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2610_13951.HankelRank
public import Papers.arxiv_2610_13951.OperationalState

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Information Geometry of the First Return

Formalization in Lean under standard Lean axioms of Section 6 of Maxim V. Churilov, *Predictive
Holonomy and Minimal Completion of Coarse Dynamics* (`arXiv:2610.13951v1`), proving the local
`f`-divergence Hessian expansion and the curvature-depth scaling law for short-time predictive
holonomy.

## Main declarations

* `fisherNormSq`, `fisherNormSq_nonneg`, `fisherNormSq_eq_zero_iff`, `fisherNormSq_pos_of_ne_zero`:
  squared Fisher tangent norm `∑ i, v i ^ 2 / q i` at an interior probability vector `q`.
* `finiteFDiv`, `finiteFDiv_nonneg_of_convexOn`, `matrixPredictiveHolonomy_fDiv_toReal_eq`,
  `matrixPredictiveHolonomy_klDiv_toReal_eq`: finite-sum `f`-divergence and `toReal` bridges from
  `matrixPredictiveHolonomy` for `InformationTheory.fDiv` and `InformationTheory.klDiv`.
* `finiteFDiv_isBigO_sub_taylor`, `local_divergence_hessian`,
  `matrixPredictiveHolonomy_fDiv_isBigO`, `matrixPredictiveHolonomy_klDiv_isBigO`: local Fisher
  asymptotic expansion along displacement jets `(t^ℓ / ℓ!) v + O(t^{ℓ+1})`.
* `CoarseMarkovChain.responseMoment_eq_pow_effGenK_of_lt`,
  `CoarseMarkovChain.responseMoment_add_two_eq_of_memoryDepth_eq`,
  `CoarseMarkovChain.coarseProp_sub_exp_effGenK_isBigO`: propagator jet expansion at finite depth.
* `CoarseMarkovChain.curvature_depth_law_finiteFDiv`, `CoarseMarkovChain.curvature_depth_law_fDiv`,
  `CoarseMarkovChain.curvature_depth_law_klDiv`, `CoarseMarkovChain.curvature_depth_law_coeff_pos`,
  `CoarseMarkovChain.curvature_depth_law_klDiv_coeff_pos`,
  `CoarseMarkovChain.exists_interior_simplex_memoryMoment_mulVec_ne_zero`: `t^{2 d_⋆ + 4}`
  curvature-depth scaling of short-time predictive holonomy and positivity outside `ker M_{d_⋆}`.

## Source correspondence

`main.tex` (`arXiv:2610.13951v1`, Section 6, lines 609–684):
`\label{lem:fisher}`,
`\label{eq:depth-law}`.

## Formalization Notes

None.
-/

open Asymptotics Filter InformationTheory MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Nat Topology

public section

namespace Papers.arxiv_2610_13951

noncomputable section

/-! ### 1. Fisher tangent norm, finite `f`-divergence, and holonomy bridges -/

section FisherAndFiniteFDiv

/-- Squared Fisher tangent norm `‖v‖_{F(q)}^2 = ∑ i, v i ^ 2 / q i` at a reference vector `q`. -/
def fisherNormSq {α : Type*} [Fintype α] (q v : α → ℝ) : ℝ := ∑ i : α, v i ^ 2 / q i

/-- Definitional expansion of `fisherNormSq`. -/
theorem fisherNormSq_def {α : Type*} [Fintype α] (q v : α → ℝ) :
    fisherNormSq q v = ∑ i : α, v i ^ 2 / q i := by rfl

/-- The squared Fisher tangent norm of the zero vector vanishes. -/
@[simp, grind =] theorem fisherNormSq_zero_right {α : Type*} [Fintype α] (q : α → ℝ) :
    fisherNormSq q 0 = 0 := by simp [fisherNormSq_def]

/-- For an interior vector `q` (`∀ i, 0 < q i`), `fisherNormSq q v` is nonnegative. -/
theorem fisherNormSq_nonneg {α : Type*} [Fintype α] {q : α → ℝ} (hq : ∀ i, 0 < q i)
    (v : α → ℝ) : 0 ≤ fisherNormSq q v :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg (v i)) (hq i).le

/-- For an interior vector `q` (`∀ i, 0 < q i`), `fisherNormSq q v = 0` iff `v = 0`. -/
theorem fisherNormSq_eq_zero_iff {α : Type*} [Fintype α] {q : α → ℝ} (hq : ∀ i, 0 < q i)
    {v : α → ℝ} : fisherNormSq q v = 0 ↔ v = 0 := by
  rw [fisherNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ div_nonneg (sq_nonneg (v i)) (hq i).le]
  refine ⟨fun hv ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  exact (div_eq_zero_iff.mp (hv i (Finset.mem_univ i))).elim sq_eq_zero_iff.mp
    fun hqi ↦ absurd hqi (hq i).ne'

/-- For an interior vector `q` (`∀ i, 0 < q i`) and `v ≠ 0`, `0 < fisherNormSq q v`. -/
theorem fisherNormSq_pos_of_ne_zero {α : Type*} [Fintype α] {q : α → ℝ} (hq : ∀ i, 0 < q i)
    {v : α → ℝ} (hv : v ≠ 0) : 0 < fisherNormSq q v :=
  (fisherNormSq_nonneg hq v).lt_of_ne' (mt (fisherNormSq_eq_zero_iff hq).mp hv)

/-- Finite-dimensional `f`-divergence `D_f(p ‖ r) = ∑ i, r i * f (p i / r i)`. -/
def finiteFDiv {α : Type*} [Fintype α] (f : ℝ → ℝ) (p r : α → ℝ) : ℝ :=
  ∑ i : α, r i * f (p i / r i)

/-- Definitional expansion of `finiteFDiv`. -/
theorem finiteFDiv_def {α : Type*} [Fintype α] (f : ℝ → ℝ) (p r : α → ℝ) :
    finiteFDiv f p r = ∑ i : α, r i * f (p i / r i) := by rfl

/-- When `f 1 = 0`, `finiteFDiv f r r = 0` for every vector `r`. -/
@[simp, grind =] theorem finiteFDiv_self {α : Type*} [Fintype α] {f : ℝ → ℝ} (hf1 : f 1 = 0)
    (r : α → ℝ) : finiteFDiv f r r = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by by_cases hri : r i = 0 <;> simp [hri, hf1]

/-- Nonnegativity of `finiteFDiv f p r` on strictly positive probability vectors `p, r` when `f`
is convex on `(0, ∞)` and satisfies `f 1 = 0`. -/
theorem finiteFDiv_nonneg_of_convexOn {α : Type*} [Fintype α] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) {p r : α → ℝ}
    (hp : IsSimplexVec p) (hp_pos : ∀ i, 0 < p i) (hr : IsSimplexVec r) (hr_pos : ∀ i, 0 < r i) :
    0 ≤ finiteFDiv f p r := by
  rw [finiteFDiv_def]
  have hlower : ∀ i : α, fDivSubgrad f * (p i - r i) ≤ r i * f (p i / r i) := fun i ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (fDivSubgrad_spec hf hf1 (div_pos (hp_pos i) (hr_pos i))) (hr_pos i).le
    rwa [show r i * (fDivSubgrad f * (p i / r i - 1)) = fDivSubgrad f * (p i - r i) by
      field_simp [(hr_pos i).ne']] at hmul
  calc (0 : ℝ) = ∑ i, fDivSubgrad f * (p i - r i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hp.sum_eq_one, hr.sum_eq_one, sub_self,
          mul_zero]
    _ ≤ ∑ i, r i * f (p i / r i) := Finset.sum_le_sum fun i _ ↦ hlower i

/-- Real-valued bridge from measure-theoretic `matrixPredictiveHolonomy (fDiv f)` to `finiteFDiv`
for convex generators `f` on `(0, ∞)` with `f 1 = 0` and strictly positive probability vectors
`A *ᵥ q` and `B *ᵥ q`. -/
theorem matrixPredictiveHolonomy_fDiv_toReal_eq {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (A B : Matrix β α ℝ) (q : α → ℝ)
    (hAq : IsSimplexVec (A *ᵥ q)) (hAq_pos : ∀ i, 0 < (A *ᵥ q) i)
    (hBq : IsSimplexVec (B *ᵥ q)) (hBq_pos : ∀ i, 0 < (B *ᵥ q) i) :
    (matrixPredictiveHolonomy (fDiv f) A B q).toReal = finiteFDiv f (A *ᵥ q) (B *ᵥ q) := by
  rw [matrixPredictiveHolonomy_fDiv_eq_ofReal_sum_of_pos hf hf1 A B q hAq_pos hAq.sum_eq_one
    hBq_pos hBq.sum_eq_one, ← finiteFDiv_def]
  exact ENNReal.toReal_ofReal (finiteFDiv_nonneg_of_convexOn hf hf1 hAq hAq_pos hBq hBq_pos)

private lemma mul_log_ge_sub_one {t : ℝ} (ht : 0 ≤ t) : t - 1 ≤ t * Real.log t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · norm_num
  · have hmul := mul_le_mul_of_nonneg_left
      (Real.log_inv t ▸ Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)) ht_pos.le
    linarith [show t * (t⁻¹ - 1) = 1 - t by field_simp [ht_pos.ne']]

/-- Real-valued bridge from `matrixPredictiveHolonomy klDiv` to
`finiteFDiv (fun t ↦ t * Real.log t)` when `A *ᵥ q` and `B *ᵥ q` are probability vectors and
`B *ᵥ q` is strictly positive. -/
theorem matrixPredictiveHolonomy_klDiv_toReal_eq {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (A B : Matrix β α ℝ) (q : α → ℝ)
    (hAq : IsSimplexVec (A *ᵥ q)) (hBq : IsSimplexVec (B *ᵥ q)) (hBq_pos : ∀ i, 0 < (B *ᵥ q) i) :
    (matrixPredictiveHolonomy klDiv A B q).toReal =
      finiteFDiv (fun t ↦ t * Real.log t) (A *ᵥ q) (B *ᵥ q) := by
  rw [matrixPredictiveHolonomy_klDiv_eq_ofReal_sum A B q hAq.nonneg hAq.sum_eq_one hBq_pos
    hBq.sum_eq_one]
  have hsum_eq : ∑ i, (A *ᵥ q) i * Real.log ((A *ᵥ q) i / (B *ᵥ q) i) =
      finiteFDiv (fun t ↦ t * Real.log t) (A *ᵥ q) (B *ᵥ q) :=
    Finset.sum_congr rfl fun i _ ↦ by field_simp [(hBq_pos i).ne']
  have hnn : 0 ≤ ∑ i, (A *ᵥ q) i * Real.log ((A *ᵥ q) i / (B *ᵥ q) i) := by
    calc (0 : ℝ) = ∑ i, ((A *ᵥ q) i - (B *ᵥ q) i) := by
          rw [Finset.sum_sub_distrib, hAq.sum_eq_one, hBq.sum_eq_one, sub_self]
      _ ≤ ∑ i, (A *ᵥ q) i * Real.log ((A *ᵥ q) i / (B *ᵥ q) i) := Finset.sum_le_sum fun i _ ↦ by
          have hb := (hBq_pos i).ne'
          have hmul := mul_le_mul_of_nonneg_left
            (mul_log_ge_sub_one (div_nonneg (hAq.nonneg i) (hBq_pos i).le)) (hBq_pos i).le
          rwa [show (B *ᵥ q) i * ((A *ᵥ q) i / (B *ᵥ q) i - 1) = (A *ᵥ q) i - (B *ᵥ q) i by
              field_simp [hb],
            show (B *ᵥ q) i * ((A *ᵥ q) i / (B *ᵥ q) i * Real.log ((A *ᵥ q) i / (B *ᵥ q) i)) =
              (A *ᵥ q) i * Real.log ((A *ᵥ q) i / (B *ᵥ q) i) by field_simp [hb]] at hmul
  rw [ENNReal.toReal_ofReal hnn, hsum_eq]

end FisherAndFiniteFDiv

/-! ### 2. Local divergence Hessian -/

section LocalDivergenceHessian

private lemma exists_abs_sub_quadratic_taylor_one_le {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 1) (hf1 : f 1 = 0) :
    ∃ δ > 0, ∃ M ≥ 0, ∀ x : ℝ, |x - 1| < δ →
      |f x - (deriv f 1 * (x - 1) + 1 / 2 * deriv (deriv f) 1 * (x - 1) ^ 2)| ≤
        M * |x - 1| ^ 3 := by
  have hd3 : ContDiffAt ℝ 0 (deriv (deriv (deriv f))) 1 :=
    ((hf.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)
  have hcont3 : ContinuousAt (iteratedDeriv 3 f) 1 := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd3.continuousAt
  have hev_bd : ∀ᶠ s in 𝓝 (1 : ℝ), |iteratedDeriv 3 f s| ≤ |iteratedDeriv 3 f 1| + 1 := by
    filter_upwards [hcont3.tendsto (Metric.ball_mem_nhds _ zero_lt_one)] with s hs
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hs
    linarith [abs_sub_abs_le_abs_sub (iteratedDeriv 3 f s) (iteratedDeriv 3 f 1)]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hf.eventually (by simp)).and hev_bd)
  let C : ℝ := |iteratedDeriv 3 f 1| + 1
  refine ⟨δ, hδ_pos, C / 6, by positivity, fun x hx ↦ ?_⟩
  have hu : ∀ s ∈ Set.uIcc 1 x, s ∈ Metric.ball (1 : ℝ) δ := fun s hs ↦
    Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact (abs_sub_left_of_mem_uIcc hs).trans_lt hx)
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 2) (M := C) (x₀ := 1) (x := x)
    (fun s hs ↦ (hδ s (hu s hs)).1) (fun s hs ↦ (hδ s (hu s (Set.uIoo_subset_uIcc_self hs))).2)
  rw [TauCeti.taylorWithinEval_univ_two, hf1, zero_add] at hrem
  simpa [Nat.factorial] using hrem.trans_eq (by ring)

private lemma abs_finiteFDiv_sub_quad_le {α : Type*} [Fintype α] {f : ℝ → ℝ} {δ M : ℝ}
    (hδ : ∀ x : ℝ, |x - 1| < δ →
      |f x - (deriv f 1 * (x - 1) + 1 / 2 * deriv (deriv f) 1 * (x - 1) ^ 2)| ≤ M * |x - 1| ^ 3)
    {p r : α → ℝ} (hp : IsSimplexVec p) (hr : IsSimplexVec r)
    (hr_pos : ∀ i, 0 < r i) (hratio : ∀ i, |p i / r i - 1| < δ) :
    |finiteFDiv f p r - (deriv (deriv f) 1 / 2) * ∑ i : α, (p i - r i) ^ 2 / r i| ≤
      ∑ i : α, M * |p i - r i| ^ 3 / r i ^ 2 := by
  have hlin : ∑ i : α, r i * (deriv f 1 * (p i / r i - 1)) = 0 := by
    have ht : ∀ i : α, r i * (deriv f 1 * (p i / r i - 1)) = deriv f 1 * (p i - r i) :=
      fun i ↦ by field_simp [(hr_pos i).ne']
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, hp.sum_eq_one, hr.sum_eq_one, sub_self,
      mul_zero]
  have hquad : ∑ i : α, r i * (1 / 2 * deriv (deriv f) 1 * (p i / r i - 1) ^ 2) =
      (deriv (deriv f) 1 / 2) * ∑ i : α, (p i - r i) ^ 2 / r i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(hr_pos i).ne']
  have hdiff : finiteFDiv f p r - (deriv (deriv f) 1 / 2) * ∑ i : α, (p i - r i) ^ 2 / r i =
      ∑ i : α, r i * (f (p i / r i) -
        (deriv f 1 * (p i / r i - 1) + 1 / 2 * deriv (deriv f) 1 * (p i / r i - 1) ^ 2)) := by
    rw [finiteFDiv_def, ← hquad, ← sub_zero (∑ i, r i * f (p i / r i)), ← hlin,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_pos (hr_pos i)]
  refine (mul_le_mul_of_nonneg_left (hδ (p i / r i) (hratio i)) (hr_pos i).le).trans_eq ?_
  have hne : r i ≠ 0 := (hr_pos i).ne'
  rw [show p i / r i - 1 = (p i - r i) / r i by field_simp [hne], abs_div, abs_of_pos (hr_pos i),
    div_pow]
  field_simp [hne]

private lemma isBigO_pow_of_le {F : Filter ℝ} (hF : F ≤ 𝓝 0) {m n : ℕ} (hmn : m ≤ n) :
    (fun t : ℝ ↦ t ^ n) =O[F] fun t ↦ t ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hF (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simpa [abs_pow] using pow_le_pow_of_le_one (abs_nonneg t) ht.le hmn

private lemma isBigO_finset_sum {ι : Type*} (s : Finset ι) {E : Type*}
    [SeminormedAddCommGroup E] {F : Filter ℝ} {g : ℝ → ℝ} (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, f i =O[F] g) : (fun t ↦ ∑ i ∈ s, f i t) =O[F] g :=
  (IsBigO.sum hf).congr_left fun t ↦ Finset.sum_apply t s f

private lemma diff_isBigO_pow_of_jet {α : Type*} [Fintype α] {v : α → ℝ} {ℓ : ℕ}
    {F : Filter ℝ} (hF : F ≤ 𝓝 0) {p r : ℝ → α → ℝ}
    (hpr_diff : (fun t ↦ p t - r t - (t ^ ℓ / (ℓ.factorial : ℝ)) • v) =O[F]
      fun t ↦ t ^ (ℓ + 1)) :
    (fun t ↦ p t - r t) =O[F] fun t ↦ t ^ ℓ := by
  have hlead : (fun t : ℝ ↦ (t ^ ℓ / (ℓ.factorial : ℝ)) • v) =O[F] fun t ↦ t ^ ℓ :=
    isBigO_pi.mpr fun i ↦ ((isBigO_refl (fun t : ℝ ↦ t ^ ℓ) F).const_mul_left
      (v i / (ℓ.factorial : ℝ))).congr_left fun t ↦ by simp [Pi.smul_apply]; ring
  simpa [sub_add_cancel] using (hpr_diff.trans (isBigO_pow_of_le hF (Nat.le_succ ℓ))).add hlead

private lemma eventually_pos_and_finiteFDiv_sub_quad_isBigO {α : Type*} [Fintype α] {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 1) (hf1 : f 1 = 0) {q : α → ℝ} (hq : ∀ i, 0 < q i)
    {m : ℕ} (hm : 1 ≤ m) {F : Filter ℝ} (hF : F ≤ 𝓝 0) {p r : ℝ → α → ℝ}
    (hpr_prob : ∀ᶠ t in F, IsSimplexVec (p t) ∧ IsSimplexVec (r t))
    (hδ_vec : (fun t ↦ p t - r t) =O[F] fun t ↦ t ^ m) (hr_q : (fun t ↦ r t - q) =O[F] id) :
    (∀ᶠ t in F, (∀ i, 0 < p t i) ∧ (∀ i, q i / 2 ≤ r t i)) ∧
      (fun t ↦ finiteFDiv f (p t) (r t) -
        (deriv (deriv f) 1 / 2) * ∑ i : α, (p t i - r t i) ^ 2 / r t i) =O[F]
        fun t ↦ t ^ (3 * m) := by
  obtain ⟨δ, hδ_pos, M, hM_nn, hδ⟩ := exists_abs_sub_quadratic_taylor_one_le hf hf1
  have ht_lim : Tendsto (fun t : ℝ ↦ t) F (𝓝 0) := tendsto_id.mono_left hF
  have htm_lim : Tendsto (fun t : ℝ ↦ t ^ m) F (𝓝 0) := by
    simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hm)] using ht_lim.pow m
  have hδ_i : ∀ i, (fun t ↦ p t i - r t i) =O[F] fun t ↦ t ^ m := isBigO_pi.mp hδ_vec
  have hr_lim : ∀ i, Tendsto (fun t ↦ r t i) F (𝓝 (q i)) := fun i ↦ by
    have hi : (fun t ↦ r t i - q i) =O[F] fun t : ℝ ↦ t :=
      (isBigO_pi.mp hr_q i).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ rfl)
    simpa using (hi.trans_tendsto ht_lim).add_const (q i)
  have hev_r : ∀ᶠ t in F, ∀ i : α, q i / 2 ≤ r t i :=
    Filter.eventually_all.mpr fun i ↦ (hr_lim i).eventually (Ici_mem_nhds (half_lt_self (hq i)))
  have hev_p : ∀ᶠ t in F, ∀ i : α, 0 < p t i := Filter.eventually_all.mpr fun i ↦ by
    have hp_lim : Tendsto (fun t ↦ p t i) F (𝓝 (q i)) := by
      simpa using ((hδ_i i).trans_tendsto htm_lim).add (hr_lim i)
    exact hp_lim.eventually (Ioi_mem_nhds (hq i))
  have hev_ratio : ∀ᶠ t in F, ∀ i : α, |p t i / r t i - 1| < δ :=
    Filter.eventually_all.mpr fun i ↦ by
      have hq0 := Filter.Tendsto.div ((hδ_i i).trans_tendsto htm_lim) (hr_lim i) (hq i).ne'
      rw [zero_div] at hq0
      filter_upwards [hq0 (Metric.ball_mem_nhds 0 hδ_pos), hev_r] with t ht hr_half
      have hpos : 0 < r t i := (half_pos (hq i)).trans_le (hr_half i)
      rw [Set.mem_preimage, Pi.div_apply, Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rwa [show p t i / r t i - 1 = (p t i - r t i) / r t i by field_simp [hpos.ne']]
  refine ⟨hev_p.and hev_r, IsBigO.trans (IsBigO.of_bound 1 ?_)
    (isBigO_finset_sum Finset.univ (fun i t ↦ M * |p t i - r t i| ^ 3 / (q i / 2) ^ 2) fun i _ ↦
      (((show (fun t ↦ |p t i - r t i| ^ 3) =O[F] fun t ↦ (t ^ m) ^ 3 by
        simpa [Real.norm_eq_abs] using (hδ_i i).norm_left.pow 3).trans
        (IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by
          rw [← pow_mul, mul_comm m 3, one_mul]))).const_mul_left
        (M / (q i / 2) ^ 2)).congr_left fun t ↦ by ring)⟩
  filter_upwards [hpr_prob, hev_r, hev_ratio] with t ⟨hp_t, hr_t⟩ hr_half hrat
  have hr_pos : ∀ i, 0 < r t i := fun i ↦ (half_pos (hq i)).trans_le (hr_half i)
  have hsum_nn : 0 ≤ ∑ i : α, M * |p t i - r t i| ^ 3 / (q i / 2) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg hM_nn (pow_nonneg (abs_nonneg _) 3))
      (sq_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hsum_nn, one_mul]
  exact (abs_finiteFDiv_sub_quad_le hδ hp_t hr_t hr_pos hrat).trans (Finset.sum_le_sum fun i _ ↦
    div_le_div_of_nonneg_left (mul_nonneg hM_nn (pow_nonneg (abs_nonneg _) 3))
      (sq_pos_of_pos (half_pos (hq i))) (pow_le_pow_left₀ (half_pos (hq i)).le (hr_half i) 2))

/-- **Local divergence Hessian**: if `f` is `C^3` at `1` with `f 1 = 0`, `q` is an interior vector
(`∀ i, 0 < q i`), `1 ≤ ℓ`, and `p(t), r(t)` are eventually probability vectors along `F ≤ 𝓝 0`
satisfying `p(t) - r(t) = (t^ℓ / ℓ!) v + O(t^{ℓ+1})` and `r(t) - q = O(t)`, then
`D_f(p(t) ‖ r(t)) = (f''(1) / (2 (ℓ!)^2)) t^{2ℓ} ‖v‖_{F(q)}^2 + O(t^{2ℓ+1})`. -/
theorem finiteFDiv_isBigO_sub_taylor {α : Type*} [Fintype α] {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 1) (hf1 : f 1 = 0) {q v : α → ℝ} (hq : ∀ i, 0 < q i)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {F : Filter ℝ} (hF : F ≤ 𝓝 0) {p r : ℝ → α → ℝ}
    (hpr_prob : ∀ᶠ t in F, IsSimplexVec (p t) ∧ IsSimplexVec (r t))
    (hpr_diff : (fun t ↦ p t - r t - (t ^ ℓ / (ℓ.factorial : ℝ)) • v) =O[F]
      fun t ↦ t ^ (ℓ + 1))
    (hr_q : (fun t ↦ r t - q) =O[F] id) :
    (fun t ↦ finiteFDiv f (p t) (r t) -
      (deriv (deriv f) 1 / (2 * (ℓ.factorial : ℝ) ^ 2)) * t ^ (2 * ℓ) * fisherNormSq q v) =O[F]
      fun t ↦ t ^ (2 * ℓ + 1) := by
  have hδ_vec := diff_isBigO_pow_of_jet hF hpr_diff
  obtain ⟨hev_pr, hE1_3ℓ⟩ :=
    eventually_pos_and_finiteFDiv_sub_quad_isBigO hf hf1 hq hℓ hF hpr_prob hδ_vec hr_q
  have hδ_i : ∀ i, (fun t ↦ p t i - r t i) =O[F] fun t ↦ t ^ ℓ := isBigO_pi.mp hδ_vec
  have he_i : ∀ i,
      (fun t ↦ p t i - r t i - (t ^ ℓ / (ℓ.factorial : ℝ)) * v i) =O[F] fun t ↦ t ^ (ℓ + 1) :=
    fun i ↦ by simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using isBigO_pi.mp hpr_diff i
  have hr_i : ∀ i, (fun t ↦ r t i - q i) =O[F] fun t ↦ t ^ 1 := fun i ↦
    (isBigO_pi.mp hr_q i).congr' EventuallyEq.rfl (Eventually.of_forall fun t ↦ (pow_one t).symm)
  have hE1 := hE1_3ℓ.trans (isBigO_pow_of_le hF (by omega : 2 * ℓ + 1 ≤ 3 * ℓ))
  have hE2 : (fun t ↦ (deriv (deriv f) 1 / 2) *
      ∑ i : α, ((p t i - r t i) ^ 2 / r t i - (p t i - r t i) ^ 2 / q i)) =O[F]
      fun t ↦ t ^ (2 * ℓ + 1) := by
    refine (isBigO_finset_sum Finset.univ _ fun i _ ↦ ?_).const_mul_left (deriv (deriv f) 1 / 2)
    have hprod : (fun t ↦ (p t i - r t i) ^ 2 * (r t i - q i)) =O[F] fun t ↦ t ^ (2 * ℓ + 1) :=
      (((hδ_i i).pow 2).mul (hr_i i)).congr' EventuallyEq.rfl
        (Eventually.of_forall fun t ↦ by dsimp only; ring)
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hprod.const_mul_left (2 / q i ^ 2))
    filter_upwards [hev_pr] with t ⟨_, hr_half⟩
    have hr_pos : 0 < r t i := (half_pos (hq i)).trans_le (hr_half i)
    have hsq : 0 ≤ (p t i - r t i) ^ 2 := sq_nonneg (p t i - r t i)
    have halg : (p t i - r t i) ^ 2 / r t i - (p t i - r t i) ^ 2 / q i =
        -(p t i - r t i) ^ 2 * (r t i - q i) / (r t i * q i) := by
      field_simp [hr_pos.ne', (hq i).ne']; ring
    rw [one_mul, halg, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_nonneg hsq, abs_of_pos (mul_pos hr_pos (hq i)), abs_mul,
      abs_of_pos (div_pos zero_lt_two (sq_pos_of_pos (hq i))), abs_mul, abs_of_nonneg hsq]
    have hden : q i ^ 2 / 2 ≤ r t i * q i := by
      linarith [mul_le_mul_of_nonneg_right (hr_half i) (hq i).le]
    exact (div_le_div_of_nonneg_left (mul_nonneg hsq (abs_nonneg _))
      (div_pos (sq_pos_of_pos (hq i)) zero_lt_two) hden).trans_eq (by ring)
  have hE3 : (fun t ↦ (deriv (deriv f) 1 / 2) *
      ∑ i : α, ((p t i - r t i) ^ 2 / q i -
        ((t ^ ℓ / (ℓ.factorial : ℝ)) * v i) ^ 2 / q i)) =O[F]
      fun t ↦ t ^ (2 * ℓ + 1) := by
    refine (isBigO_finset_sum Finset.univ _ fun i _ ↦ ?_).const_mul_left (deriv (deriv f) 1 / 2)
    have ha_i : (fun t : ℝ ↦ (t ^ ℓ / (ℓ.factorial : ℝ)) * v i) =O[F] fun t ↦ t ^ ℓ :=
      ((isBigO_refl (fun t : ℝ ↦ t ^ ℓ) F).const_mul_left
        (v i / (ℓ.factorial : ℝ))).congr_left fun t ↦ by ring
    have hnum : (fun t ↦ (p t i - r t i) ^ 2 - ((t ^ ℓ / (ℓ.factorial : ℝ)) * v i) ^ 2) =O[F]
        fun t ↦ t ^ (2 * ℓ + 1) :=
      ((he_i i).mul ((hδ_i i).add ha_i)).congr'
        (Eventually.of_forall fun t ↦ by dsimp only; ring)
        (Eventually.of_forall fun t ↦ by dsimp only; ring)
    exact (hnum.const_mul_left (q i)⁻¹).congr_left fun t ↦ by ring
  refine ((hE1.add hE2).add hE3).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only
  have htel : (deriv (deriv f) 1 / 2) *
        ∑ i : α, ((p t i - r t i) ^ 2 / r t i - (p t i - r t i) ^ 2 / q i) +
      (deriv (deriv f) 1 / 2) *
        ∑ i : α, ((p t i - r t i) ^ 2 / q i - ((t ^ ℓ / (ℓ.factorial : ℝ)) * v i) ^ 2 / q i) =
      (deriv (deriv f) 1 / 2) * ∑ i : α, (p t i - r t i) ^ 2 / r t i -
        (deriv (deriv f) 1 / (2 * (ℓ.factorial : ℝ) ^ 2)) * t ^ (2 * ℓ) * fisherNormSq q v := by
    rw [fisherNormSq_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Local divergence Hessian** (unrestricted `ℓ : ℕ` form): if `p(t) → q` along `F ≤ 𝓝 0`,
`r(t) - q = O(t)`, and `p(t) - r(t) = (t^ℓ / ℓ!) v + O(t^{ℓ+1})`, then the quadratic Fisher
asymptotic expansion holds for every `ℓ : ℕ`. -/
theorem local_divergence_hessian {α : Type*} [Fintype α] {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 1) (hf1 : f 1 = 0) {q v : α → ℝ} (hq : ∀ i, 0 < q i)
    (ℓ : ℕ) {F : Filter ℝ} (hF : F ≤ 𝓝 0) {p r : ℝ → α → ℝ}
    (hpr_prob : ∀ᶠ t in F, IsSimplexVec (p t) ∧ IsSimplexVec (r t))
    (hp_lim : Tendsto p F (𝓝 q))
    (hpr_diff : (fun t ↦ p t - r t - (t ^ ℓ / (ℓ.factorial : ℝ)) • v) =O[F]
      fun t ↦ t ^ (ℓ + 1))
    (hr_q : (fun t ↦ r t - q) =O[F] id) :
    (fun t ↦ finiteFDiv f (p t) (r t) -
      (deriv (deriv f) 1 / (2 * (ℓ.factorial : ℝ) ^ 2)) * t ^ (2 * ℓ) * fisherNormSq q v) =O[F]
      fun t ↦ t ^ (2 * ℓ + 1) := by
  cases ℓ with
  | succ k =>
      exact finiteFDiv_isBigO_sub_taylor hf hf1 hq (Nat.succ_pos k) hF hpr_prob hpr_diff hr_q
  | zero =>
      by_cases hbot : F = ⊥
      · simp [hbot]
      have : F.NeBot := ⟨hbot⟩
      have ht_lim : Tendsto (fun t : ℝ ↦ t) F (𝓝 0) := tendsto_id.mono_left hF
      have hr_lim : Tendsto r F (𝓝 q) := tendsto_pi_nhds.mpr fun i ↦ by
        have hi : (fun t ↦ r t i - q i) =O[F] fun t : ℝ ↦ t :=
          (isBigO_pi.mp hr_q i).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ rfl)
        simpa using (hi.trans_tendsto ht_lim).add_const (q i)
      have hrem_lim : Tendsto (fun t ↦ p t - r t - v) F (𝓝 0) :=
        (show (fun t ↦ p t - r t - v) =O[F] fun t ↦ t by simpa using hpr_diff).trans_tendsto ht_lim
      have hv_zero : v = 0 := tendsto_const_nhds_iff.mp <| by
        simpa only [sub_zero] using ((by simpa using hp_lim.sub hr_lim :
          Tendsto (fun t ↦ p t - r t) F (𝓝 0)).sub hrem_lim).congr fun t ↦ by simp
      subst hv_zero
      have hδ1 : (fun t ↦ p t - r t) =O[F] fun t ↦ t ^ 1 := by simpa using hpr_diff
      obtain ⟨hev_pr, hrem⟩ := eventually_pos_and_finiteFDiv_sub_quad_isBigO hf hf1 hq
        le_rfl hF hpr_prob hδ1 hr_q
      have hquad : (fun t ↦ (deriv (deriv f) 1 / 2) * ∑ i : α, (p t i - r t i) ^ 2 / r t i) =O[F]
          fun t ↦ t ^ 2 := by
        refine (isBigO_finset_sum Finset.univ _ fun i _ ↦ ?_).const_mul_left (deriv (deriv f) 1 / 2)
        have hsq_O : (fun t ↦ (p t i - r t i) ^ 2) =O[F] fun t ↦ t ^ 2 := by
          simpa using (isBigO_pi.mp hδ1 i).pow 2
        refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hsq_O.const_mul_left (2 / q i))
        filter_upwards [hev_pr] with t ⟨_, hr_half⟩
        have hsq : 0 ≤ (p t i - r t i) ^ 2 := sq_nonneg (p t i - r t i)
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_nonneg hsq,
          abs_of_pos ((half_pos (hq i)).trans_le (hr_half i)), abs_mul,
          abs_of_pos (div_pos zero_lt_two (hq i)), abs_of_nonneg hsq]
        exact (div_le_div_of_nonneg_left hsq (half_pos (hq i)) (hr_half i)).trans_eq (by ring)
      simpa using ((show (fun t ↦ finiteFDiv f (p t) (r t)) =O[F] fun t ↦ t ^ 2 by
        simpa [sub_add_cancel] using
          (hrem.trans (isBigO_pow_of_le hF (by omega : 2 ≤ 3 * 1))).add hquad).trans
        (isBigO_pow_of_le hF (by omega : 1 ≤ 2)))

/-- Local Fisher asymptotic expansion of `(matrixPredictiveHolonomy (fDiv f) (A t) (B t) q).toReal`
along `F ≤ 𝓝 0` for convex `C^3`-at-`1` generators `f` with `f 1 = 0`. -/
theorem matrixPredictiveHolonomy_fDiv_isBigO {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ioi 0) f) (hf : ContDiffAt ℝ 3 f 1) (hf1 : f 1 = 0)
    {q₀ v : β → ℝ} (hq₀ : ∀ i, 0 < q₀ i) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {F : Filter ℝ} (hF : F ≤ 𝓝 0) {A B : ℝ → Matrix β α ℝ} {q : α → ℝ}
    (hAB_prob : ∀ᶠ t in F, IsSimplexVec (A t *ᵥ q) ∧ IsSimplexVec (B t *ᵥ q))
    (hAB_diff : (fun t ↦ A t *ᵥ q - B t *ᵥ q - (t ^ ℓ / (ℓ.factorial : ℝ)) • v) =O[F]
      fun t ↦ t ^ (ℓ + 1))
    (hB_q : (fun t ↦ B t *ᵥ q - q₀) =O[F] id) :
    (fun t ↦ (matrixPredictiveHolonomy (fDiv f) (A t) (B t) q).toReal -
      (deriv (deriv f) 1 / (2 * (ℓ.factorial : ℝ) ^ 2)) * t ^ (2 * ℓ) * fisherNormSq q₀ v) =O[F]
      fun t ↦ t ^ (2 * ℓ + 1) := by
  refine (finiteFDiv_isBigO_sub_taylor hf hf1 hq₀ hℓ hF hAB_prob hAB_diff hB_q).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hAB_prob, (eventually_pos_and_finiteFDiv_sub_quad_isBigO hf hf1 hq₀ hℓ hF
    hAB_prob (diff_isBigO_pow_of_jet hF hAB_diff) hB_q).1] with t ⟨hAq, hBq⟩ ⟨hAq_pos, hBq_half⟩
  rw [matrixPredictiveHolonomy_fDiv_toReal_eq hf_conv hf1 (A t) (B t) q hAq hAq_pos hBq
    fun i ↦ (half_pos (hq₀ i)).trans_le (hBq_half i)]

private lemma contDiffAt_three_mul_log_one :
    ContDiffAt ℝ 3 (fun s : ℝ ↦ s * Real.log s) 1 :=
  contDiffAt_id.mul (Real.contDiffAt_log.mpr one_ne_zero)

private lemma deriv_deriv_mul_log_one :
    deriv (deriv (fun s : ℝ ↦ s * Real.log s)) 1 = 1 := by
  have hev : deriv (fun s : ℝ ↦ s * Real.log s) =ᶠ[𝓝 (1 : ℝ)] fun s ↦ Real.log s + 1 := by
    filter_upwards [compl_singleton_mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with s hs
    exact (Real.hasDerivAt_mul_log hs).deriv
  rw [hev.deriv_eq]; simp [((Real.hasDerivAt_log one_ne_zero).add_const (1 : ℝ)).deriv]

/-- Local Fisher asymptotic expansion of `(matrixPredictiveHolonomy klDiv (A t) (B t) q).toReal`
along `F ≤ 𝓝 0`: the leading term is `(1 / (2 (ℓ!)^2)) t^{2ℓ} ‖v‖_{F(q₀)}^2`. -/
theorem matrixPredictiveHolonomy_klDiv_isBigO {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {q₀ v : β → ℝ} (hq₀ : ∀ i, 0 < q₀ i) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {F : Filter ℝ} (hF : F ≤ 𝓝 0) {A B : ℝ → Matrix β α ℝ} {q : α → ℝ}
    (hAB_prob : ∀ᶠ t in F, IsSimplexVec (A t *ᵥ q) ∧ IsSimplexVec (B t *ᵥ q))
    (hAB_diff : (fun t ↦ A t *ᵥ q - B t *ᵥ q - (t ^ ℓ / (ℓ.factorial : ℝ)) • v) =O[F]
      fun t ↦ t ^ (ℓ + 1))
    (hB_q : (fun t ↦ B t *ᵥ q - q₀) =O[F] id) :
    (fun t ↦ (matrixPredictiveHolonomy klDiv (A t) (B t) q).toReal -
      (1 / (2 * (ℓ.factorial : ℝ) ^ 2)) * t ^ (2 * ℓ) * fisherNormSq q₀ v) =O[F]
      fun t ↦ t ^ (2 * ℓ + 1) := by
  have hfin := finiteFDiv_isBigO_sub_taylor contDiffAt_three_mul_log_one (by simp)
    hq₀ hℓ hF hAB_prob hAB_diff hB_q
  rw [deriv_deriv_mul_log_one] at hfin
  refine hfin.congr' ?_ EventuallyEq.rfl
  filter_upwards [hAB_prob, (eventually_pos_and_finiteFDiv_sub_quad_isBigO
    contDiffAt_three_mul_log_one (by simp) hq₀ hℓ hF hAB_prob (diff_isBigO_pow_of_jet hF hAB_diff)
    hB_q).1] with t ⟨hAq, hBq⟩ ⟨_, hBq_half⟩
  rw [matrixPredictiveHolonomy_klDiv_toReal_eq (A t) (B t) q hAq hBq
    fun i ↦ (half_pos (hq₀ i)).trans_le (hBq_half i)]

end LocalDivergenceHessian

/-! ### 3. Curvature-depth law -/

namespace CoarseMarkovChain

section CurvatureDepthLaw

private def matrixEntryCLM {p r : Type*} (a : p) (b : r) : Matrix p r ℝ →L[ℝ] ℝ where
  toLinearMap := { toFun := fun Y ↦ Y a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  cont := continuous_apply_apply a b

@[simp] private lemma matrixEntryCLM_apply {p r : Type*} (a : p) (b : r) (Y : Matrix p r ℝ) :
    matrixEntryCLM a b Y = Y a b := rfl

private lemma contDiff_exp_smul_entry {q : Type*} [Fintype q] [DecidableEq q]
    (X : Matrix q q ℝ) (a b : q) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ NormedSpace.exp (t • X) a b) :=
  ((matrixEntryCLM a b).contDiff.comp (NormedSpace.contDiff_exp (𝕂 := ℝ))).comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight X).contDiff

private lemma iteratedDeriv_exp_smul_entry {q : Type*} [Fintype q] [DecidableEq q]
    (X : Matrix q q ℝ) (a b : q) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ NormedSpace.exp (t • X) a b) =
      fun t : ℝ ↦ (NormedSpace.exp (t • X) * X ^ n) a b := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]; ext t
      have hfn : (fun u : ℝ ↦ (NormedSpace.exp (u • X) * X ^ n) a b) =
          fun u : ℝ ↦ ∑ k : q, NormedSpace.exp (u • X) a k * (X ^ n) k b :=
        funext fun u ↦ by simp [Matrix.mul_apply]
      have hd : HasDerivAt (fun u : ℝ ↦ ∑ k : q, NormedSpace.exp (u • X) a k * (X ^ n) k b)
          (∑ k : q, (NormedSpace.exp (t • X) * X) a k * (X ^ n) k b) t :=
        HasDerivAt.fun_sum fun k _ ↦ ((matrixEntryCLM a k).hasFDerivAt.comp_hasDerivAt t
          (Matrix.hasDerivAt_exp_smul X t)).mul_const ((X ^ n) k b)
      rw [hfn, hd.deriv, show ∑ k : q, (NormedSpace.exp (t • X) * X) a k * (X ^ n) k b =
          ((NormedSpace.exp (t • X) * X) * X ^ n) a b by simp [Matrix.mul_apply]]
      simp [pow_succ', Matrix.mul_assoc]

private lemma isBigO_matrix_of_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {F : Filter ℝ} {Y : ℝ → Matrix m n ℝ} {g : ℝ → ℝ} (hY : ∀ a b, (fun t ↦ Y t a b) =O[F] g) :
    Y =O[F] g := by
  classical
  refine (isBigO_finset_sum Finset.univ (fun a t ↦ ∑ b : n, Matrix.single a b (Y t a b)) fun a _ ↦
    isBigO_finset_sum Finset.univ _ fun b _ ↦
      (IsBigO.of_bound ‖(Matrix.single a b (1 : ℝ) : Matrix m n ℝ)‖ (Eventually.of_forall fun t ↦ by
        rw [show Matrix.single a b (Y t a b) = Y t a b • Matrix.single a b (1 : ℝ) by
          ext i j; simp [Matrix.single], norm_smul, mul_comm])).trans (hY a b)).congr'
    (Eventually.of_forall fun t ↦ (Matrix.matrix_eq_sum_single (Y t)).symm) EventuallyEq.rfl

private lemma isBigO_mulVec_const {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {F : Filter ℝ} {Y : ℝ → Matrix m n ℝ} {g : ℝ → ℝ} (hY : Y =O[F] g) (q : n → ℝ) :
    (fun t ↦ Y t *ᵥ q) =O[F] g := by
  refine isBigO_pi.mpr fun i ↦ ?_
  rw [show (fun t ↦ (Y t *ᵥ q) i) = fun t ↦ ∑ j : n, Y t i j * q j from
    funext fun t ↦ by simp [Matrix.mulVec, dotProduct]]
  exact isBigO_finset_sum Finset.univ _ fun j _ ↦ (((IsBigO.of_bound 1 (Eventually.of_forall
    fun t ↦ by simpa using Matrix.norm_apply_le_l2_opNorm (Y t) i j)).trans hY).const_mul_left
    (q j)).congr_left fun t ↦ mul_comm _ _

private lemma exp_smul_mulVec_sub_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (q : n → ℝ) :
    (fun t : ℝ ↦ NormedSpace.exp (t • K) *ᵥ q - q) =O[𝓝 (0 : ℝ)] id := by
  refine isBigO_pi.mpr fun i ↦ ?_
  have hd : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • K) *ᵥ q) i)
      (((NormedSpace.exp ((0 : ℝ) • K) * K) *ᵥ q) i) 0 := by
    rw [show (fun t : ℝ ↦ (NormedSpace.exp (t • K) *ᵥ q) i) =
        fun t : ℝ ↦ ∑ j : n, NormedSpace.exp (t • K) i j * q j from
      funext fun t ↦ by simp [Matrix.mulVec, dotProduct]]
    simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦
      (((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt 0
        (Matrix.hasDerivAt_exp_smul K 0)).mul_const (q j))
  obtain ⟨c, hc⟩ := hd.isBigO_sub.bound
  exact IsBigO.of_bound c (by filter_upwards [hc] with t ht; simpa [Pi.sub_apply] using ht)

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (M : CoarseMarkovChain ι α)

/-- When `M.memoryDepth = d`, all response moments of order `< d + 2` coincide with `K ^ n`. -/
theorem responseMoment_eq_pow_effGenK_of_lt {d : ℕ} (hd : M.memoryDepth = (d : ℕ)) :
    ∀ n < d + 2, M.responseMoment n = M.effGenK ^ n := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
      rw [M.responseMoment_succ_eq_all n, ih (Nat.lt_of_succ_lt hn)]
      have hsum : ∑ j ∈ Finset.range n, M.memoryMoment j * M.responseMoment (n - 1 - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjn : j < n := Finset.mem_range.mp hj
          rw [M.memoryMoment_eq_zero_of_lt_memoryDepth
            (hd ▸ WithTop.coe_lt_coe.mpr (by omega : j < d)), Matrix.zero_mul]
      rw [hsum, add_zero, ← pow_succ']

/-- When `M.memoryDepth = d`, the first non-Markov response moment is `S_{d + 2} = K^{d + 2} + M_d`.
-/
theorem responseMoment_add_two_eq_of_memoryDepth_eq {d : ℕ} (hd : M.memoryDepth = (d : ℕ)) :
    M.responseMoment (d + 2) = M.effGenK ^ (d + 2) + M.memoryMoment d := by
  rw [M.responseMoment_succ_eq_all (d + 1),
    M.responseMoment_eq_pow_effGenK_of_lt hd (d + 1) (by omega), ← pow_succ',
    Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel]
  have hsum : ∑ j ∈ Finset.range d, M.memoryMoment j * M.responseMoment (d - j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [M.memoryMoment_eq_zero_of_lt_memoryDepth
        (hd ▸ WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj)), Matrix.zero_mul]
  rw [hsum, zero_add, Nat.sub_self, M.responseMoment_zero, Matrix.mul_one]

/-- **Propagator depth expansion**: if `M.memoryDepth = d`, then
`T_t - exp (t • K) = (t ^ (d + 2) / (d + 2)!) • M_d + O(t ^ (d + 3))` as `t → 0`. -/
theorem coarseProp_sub_exp_effGenK_isBigO {d : ℕ} (hd : M.memoryDepth = (d : ℕ)) :
    (fun t : ℝ ↦ M.coarseProp t - NormedSpace.exp (t • M.effGenK) -
      (t ^ (d + 2) / ((d + 2).factorial : ℝ)) • M.memoryMoment d) =O[𝓝 (0 : ℝ)]
      fun t ↦ t ^ (d + 3) := by
  refine isBigO_matrix_of_entry fun a b ↦ ?_
  let f₁ : ℝ → ℝ := fun t ↦ NormedSpace.exp (t • M.augmentedGen) (Sum.inl a) (Sum.inl b)
  let f₂ : ℝ → ℝ := fun t ↦ NormedSpace.exp (t • M.effGenK) a b
  let g : ℝ → ℝ := f₁ - f₂
  have hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
    contDiff_exp_smul_entry M.augmentedGen (Sum.inl a) (Sum.inl b)
  have hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂ := contDiff_exp_smul_entry M.effGenK a b
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf₁.sub hf₂
  have hderiv_zero : ∀ k : ℕ,
      iteratedDeriv k g 0 = M.responseMoment k a b - (M.effGenK ^ k) a b := fun k ↦ by
    have hk_le : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    change iteratedDeriv k (f₁ - f₂) 0 = _
    rw [iteratedDeriv_sub (hf₁.contDiffAt.of_le hk_le) (hf₂.contDiffAt.of_le hk_le),
      iteratedDeriv_exp_smul_entry M.augmentedGen (Sum.inl a) (Sum.inl b) k,
      iteratedDeriv_exp_smul_entry M.effGenK a b k]
    have haug := congrArg (fun X : Matrix α α ℝ ↦ X a b) (M.toBlocks₁₁_augmentedGen_pow k)
    simpa [Matrix.toBlocks₁₁, responseMoment_def] using
      congrArg (· - (M.effGenK ^ k) a b) haug
  have htaylor : ∀ t : ℝ, taylorWithinEval g (d + 2) Set.univ 0 t =
      (t ^ (d + 2) / ((d + 2).factorial : ℝ)) * M.memoryMoment d a b := fun t ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hlow : ∑ k ∈ Finset.range (d + 2),
        (((k.factorial : ℝ)⁻¹ * (t - 0) ^ k) • iteratedDerivWithin k g Set.univ 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [iteratedDerivWithin_univ, hderiv_zero k,
          M.responseMoment_eq_pow_effGenK_of_lt hd k (Finset.mem_range.mp hk), sub_self, smul_zero]
    rw [hlow, zero_add, iteratedDerivWithin_univ, hderiv_zero (d + 2),
      M.responseMoment_add_two_eq_of_memoryDepth_eq hd, Matrix.add_apply, add_sub_cancel_left,
      sub_zero, smul_eq_mul]
    ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1)
    (hg.continuous_iteratedDeriv (d + 3) (WithTop.coe_le_coe.mpr le_top)).continuousOn
  let C' : ℝ := max C 0
  refine IsBigO.of_bound (C' / ((d + 3).factorial : ℝ)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hu : ∀ s ∈ Set.uIcc 0 t, s ∈ Set.Icc (-1 : ℝ) 1 := fun s hs ↦
    abs_le.mp ((by simpa using abs_sub_left_of_mem_uIcc hs : |s| ≤ |t|).trans ht.le)
  have hd3_le : ((d + 2 + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := d + 2) (M := C') (x₀ := 0)
    (x := t) (fun s _ ↦ hg.contDiffAt.of_le hd3_le)
    (fun s hs ↦ (Real.norm_eq_abs _ ▸ hC s (hu s (Set.uIoo_subset_uIcc_self hs))).trans
      (le_max_left C 0))
  rw [htaylor t, sub_zero] at hrem
  have heq : (M.coarseProp t - NormedSpace.exp (t • M.effGenK) -
      (t ^ (d + 2) / ((d + 2).factorial : ℝ)) • M.memoryMoment d) a b =
      g t - (t ^ (d + 2) / ((d + 2).factorial : ℝ)) * M.memoryMoment d a b := by
    simp [g, f₁, f₂, M.coarseProp_eq_fromBlocks_exp t, Matrix.toBlocks₁₁]
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact hrem.trans_eq (by ring)

private lemma mulVec_diff_isBigO_of_memoryDepth_eq {d : ℕ} (hd : M.memoryDepth = (d : ℕ))
    (q : α → ℝ) (F : Filter ℝ) (hF : F ≤ 𝓝 0) :
    (fun t : ℝ ↦ M.coarseProp t *ᵥ q - NormedSpace.exp (t • M.effGenK) *ᵥ q -
      (t ^ (d + 2) / ((d + 2).factorial : ℝ)) • (M.memoryMoment d *ᵥ q)) =O[F]
      fun t ↦ t ^ (d + 3) :=
  (isBigO_mulVec_const ((M.coarseProp_sub_exp_effGenK_isBigO hd).mono hF) q).congr'
    (Eventually.of_forall fun t ↦ by ext i; simp [Matrix.sub_mulVec, Matrix.smul_mulVec])
    EventuallyEq.rfl

private lemma eventually_simplex_coarseProp_and_exp {q : α → ℝ} (hq : IsSimplexVec q) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), IsSimplexVec (M.coarseProp t *ᵥ q) ∧
      IsSimplexVec (NormedSpace.exp (t • M.effGenK) *ᵥ q) := by
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
  exact ⟨(M.coarseProp_isColStochastic ht).mulVec_isSimplexVec hq,
    (M.effGenK_isColMarkovGenerator.isColStochastic_exp_smul ht).mulVec_isSimplexVec hq⟩

private lemma rewrite_depth_exponents {g : ℝ → ℝ} {d : ℕ} {a b : ℝ}
    (h : (fun t ↦ g t - a * t ^ (2 * (d + 2)) * b) =O[𝓝[≥] (0 : ℝ)]
      fun t ↦ t ^ (2 * (d + 2) + 1)) :
    (fun t ↦ g t - a * t ^ (2 * d + 4) * b) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ (2 * d + 5) := by
  have h1 : 2 * (d + 2) = 2 * d + 4 := by omega
  have h2 : 2 * (d + 2) + 1 = 2 * d + 5 := by omega
  rwa [h2, h1] at h

/-- **Curvature-depth law for finite `f`-divergences**: when `M.memoryDepth = d`, `f` is `C^3` at
`1` with `f 1 = 0`, and `q` is an interior probability vector,
`finiteFDiv f (T_t q) (exp (t • K) q)` scales as
`(f''(1) / (2 ((d + 2)!)^2)) t ^ (2 d + 4) ‖M_d q‖_{F(q)}^2 + O(t ^ (2 d + 5))` along `𝓝[≥] 0`. -/
theorem curvature_depth_law_finiteFDiv {d : ℕ} (hd : M.memoryDepth = (d : ℕ))
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ 3 f 1) (hf1 : f 1 = 0)
    {q : α → ℝ} (hq : IsSimplexVec q) (hq_pos : ∀ i, 0 < q i) :
    (fun t : ℝ ↦ finiteFDiv f (M.coarseProp t *ᵥ q) (NormedSpace.exp (t • M.effGenK) *ᵥ q) -
      (deriv (deriv f) 1 / (2 * ((d + 2).factorial : ℝ) ^ 2)) * t ^ (2 * d + 4) *
        fisherNormSq q (M.memoryMoment d *ᵥ q)) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ (2 * d + 5) :=
  rewrite_depth_exponents (finiteFDiv_isBigO_sub_taylor hf hf1 hq_pos (by omega : 1 ≤ d + 2)
    nhdsWithin_le_nhds (M.eventually_simplex_coarseProp_and_exp hq)
    (M.mulVec_diff_isBigO_of_memoryDepth_eq hd q (𝓝[≥] 0) nhdsWithin_le_nhds)
    ((exp_smul_mulVec_sub_isBigO M.effGenK q).mono nhdsWithin_le_nhds))

/-- **Curvature-depth law for Csiszár `f`-divergences**: short-time asymptotic expansion of
`(matrixPredictiveHolonomy (fDiv f) (T_t) (exp (t • K)) q).toReal` along `𝓝[≥] 0` for any interior
probability vector `q`. -/
theorem curvature_depth_law_fDiv [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} (hd : M.memoryDepth = (d : ℕ))
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Ioi 0) f) (hf : ContDiffAt ℝ 3 f 1) (hf1 : f 1 = 0)
    {q : α → ℝ} (hq : IsSimplexVec q) (hq_pos : ∀ i, 0 < q i) :
    (fun t : ℝ ↦
      (matrixPredictiveHolonomy (fDiv f) (M.coarseProp t)
        (NormedSpace.exp (t • M.effGenK)) q).toReal -
        (deriv (deriv f) 1 / (2 * ((d + 2).factorial : ℝ) ^ 2)) * t ^ (2 * d + 4) *
          fisherNormSq q (M.memoryMoment d *ᵥ q)) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ (2 * d + 5) :=
  rewrite_depth_exponents (matrixPredictiveHolonomy_fDiv_isBigO hf_conv hf hf1 hq_pos
    (by omega : 1 ≤ d + 2) nhdsWithin_le_nhds (M.eventually_simplex_coarseProp_and_exp hq)
    (M.mulVec_diff_isBigO_of_memoryDepth_eq hd q (𝓝[≥] 0) nhdsWithin_le_nhds)
    ((exp_smul_mulVec_sub_isBigO M.effGenK q).mono nhdsWithin_le_nhds))

/-- **Curvature-depth law for Kullback–Leibler predictive holonomy**: for any interior probability
vector `q`, `(matrixPredictiveHolonomy klDiv (T_t) (exp (t • K)) q).toReal` scales as
`(1 / (2 ((d + 2)!)^2)) t ^ (2 d + 4) ‖M_d q‖_{F(q)}^2 + O(t ^ (2 d + 5))` along `𝓝[≥] 0`. -/
theorem curvature_depth_law_klDiv [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} (hd : M.memoryDepth = (d : ℕ))
    {q : α → ℝ} (hq : IsSimplexVec q) (hq_pos : ∀ i, 0 < q i) :
    (fun t : ℝ ↦
      (matrixPredictiveHolonomy klDiv (M.coarseProp t)
        (NormedSpace.exp (t • M.effGenK)) q).toReal -
        (1 / (2 * ((d + 2).factorial : ℝ) ^ 2)) * t ^ (2 * d + 4) *
          fisherNormSq q (M.memoryMoment d *ᵥ q)) =O[𝓝[≥] (0 : ℝ)] fun t ↦ t ^ (2 * d + 5) :=
  rewrite_depth_exponents (matrixPredictiveHolonomy_klDiv_isBigO hq_pos (by omega : 1 ≤ d + 2)
    nhdsWithin_le_nhds (M.eventually_simplex_coarseProp_and_exp hq)
    (M.mulVec_diff_isBigO_of_memoryDepth_eq hd q (𝓝[≥] 0) nhdsWithin_le_nhds)
    ((exp_smul_mulVec_sub_isBigO M.effGenK q).mono nhdsWithin_le_nhds))

/-- Strict positivity of the leading `f`-divergence curvature-depth coefficient
`(deriv (deriv f) 1 / (2 ((d + 2)!)^2)) * fisherNormSq q (M_d *ᵥ q)` whenever `0 < f''(1)` and
`q` is an interior vector outside `ker M_d`. -/
theorem curvature_depth_law_coeff_pos (d : ℕ) {f : ℝ → ℝ} (hf2 : 0 < deriv (deriv f) 1)
    {q : α → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_ker : M.memoryMoment d *ᵥ q ≠ 0) :
    0 < (deriv (deriv f) 1 / (2 * ((d + 2).factorial : ℝ) ^ 2)) *
      fisherNormSq q (M.memoryMoment d *ᵥ q) := by
  have hfac : (0 : ℝ) < ((d + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 2))
  exact mul_pos (div_pos hf2 (by positivity)) (fisherNormSq_pos_of_ne_zero hq_pos hq_ker)

/-- Strict positivity of the leading KL curvature-depth coefficient
`(1 / (2 ((d + 2)!)^2)) * fisherNormSq q (M_d *ᵥ q)` whenever `q` is an interior vector outside
`ker M_d`. -/
theorem curvature_depth_law_klDiv_coeff_pos (d : ℕ) {q : α → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_ker : M.memoryMoment d *ᵥ q ≠ 0) :
    0 < (1 / (2 * ((d + 2).factorial : ℝ) ^ 2)) * fisherNormSq q (M.memoryMoment d *ᵥ q) := by
  simpa [deriv_deriv_mul_log_one] using
    M.curvature_depth_law_coeff_pos d (f := fun s : ℝ ↦ s * Real.log s)
      (by rw [deriv_deriv_mul_log_one]; exact zero_lt_one) hq_pos hq_ker

/-- When `M.memoryDepth = d` is finite, there exists an interior probability vector `q` outside
`ker M_d` (`M.memoryMoment d *ᵥ q ≠ 0`). -/
theorem exists_interior_simplex_memoryMoment_mulVec_ne_zero {d : ℕ}
    (hd : M.memoryDepth = (d : ℕ)) :
    ∃ q : α → ℝ, IsSimplexVec q ∧ (∀ i, 0 < q i) ∧ M.memoryMoment d *ᵥ q ≠ 0 := by
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : α, M.memoryMoment d i₀ j₀ ≠ 0 := by
    by_contra! hall; exact M.memoryMoment_memoryDepth_ne_zero hd (Matrix.ext hall)
  have : Nonempty α := ⟨j₀⟩
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u : α → ℝ := fun _ ↦ 1 / (Fintype.card α : ℝ)
  have hu_pos : ∀ i, 0 < u i := fun _ ↦ div_pos zero_lt_one hcard
  have hu_prob : IsSimplexVec u := ⟨fun i ↦ (hu_pos i).le, by
    simp [u, Finset.sum_const, nsmul_eq_mul, hcard.ne']⟩
  by_cases hu_ker : M.memoryMoment d *ᵥ u ≠ 0
  · exact ⟨u, hu_prob, hu_pos, hu_ker⟩
  push Not at hu_ker
  let e₀ : α → ℝ := Pi.single j₀ (1 : ℝ)
  let q : α → ℝ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • e₀
  have hsingle : IsSimplexVec e₀ := isSimplexVec_single j₀
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by
    change 0 < (1 / 2 : ℝ) * u i + (1 / 2 : ℝ) * e₀ i
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hu_pos i),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hsingle.nonneg i)]
  have hq_prob : IsSimplexVec q := ⟨fun i ↦ (hq_pos i).le, by
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu_prob.sum_eq_one, hsingle.sum_eq_one]; norm_num⟩
  refine ⟨q, hq_prob, hq_pos, fun hzero ↦ hij ?_⟩
  have hval := congrFun hzero i₀
  rw [show M.memoryMoment d *ᵥ q = (1 / 2 : ℝ) • (M.memoryMoment d).col j₀ by
    simp [q, e₀, Matrix.mulVec_add, Matrix.mulVec_smul, hu_ker]] at hval
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] at hval
  linarith

end CurvatureDepthLaw

end CoarseMarkovChain

end

end Papers.arxiv_2610_13951
