module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03831.GaussianConcentration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sudakov--Fernique Comparison Inequality for Finite Gaussian Processes

Self-contained proof under standard Lean axioms of the finite-index **Sudakov--Fernique comparison
inequality** (`sudakov_fernique_fin`) via Gaussian rotation interpolation
`Z(θ) = cos θ • X + sin θ • Y` on the log-sum-exp smoothing
`F_β(z) = (1 / β) log ∑_j exp(β z_j)` and vector Gaussian integration by parts
(`integral_fderiv_mul_comp_affine_stdGaussian`).
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal ContDiff Topology RealInnerProductSpace

section SudakovFernique

private abbrev ESp' (ι : Type*) := EuclideanSpace ℝ ι

/-- Log-sum-exp smoothing `F_β(z) = (1 / β) * log (∑ j, exp (β * z j))` on `Fin L → ℝ`. -/
private noncomputable def lse (β : ℝ) {L : ℕ} (z : Fin L → ℝ) : ℝ :=
  (1 / β) * Real.log (∑ j : Fin L, Real.exp (β * z j))

/-- Softmax weights `p_j(z) = exp (β * z j) / ∑ l, exp (β * z l)`. -/
private noncomputable def softmax (β : ℝ) {L : ℕ} (z : Fin L → ℝ) (j : Fin L) : ℝ :=
  Real.exp (β * z j) / ∑ l : Fin L, Real.exp (β * z l)

private theorem sum_exp_pos {L : ℕ} (hL : 0 < L) (β : ℝ) (z : Fin L → ℝ) :
    0 < ∑ l : Fin L, Real.exp (β * z l) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

private theorem softmax_nonneg {L : ℕ} (hL : 0 < L) (β : ℝ) (z : Fin L → ℝ) (j : Fin L) :
    0 ≤ softmax β z j :=
  div_nonneg (Real.exp_pos _).le (sum_exp_pos hL β z).le

private theorem softmax_le_one {L : ℕ} (hL : 0 < L) (β : ℝ) (z : Fin L → ℝ) (j : Fin L) :
    softmax β z j ≤ 1 := by
  unfold softmax
  rw [div_le_one (sum_exp_pos hL β z)]
  exact Finset.single_le_sum (f := fun l : Fin L ↦ Real.exp (β * z l))
    (fun l _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)

private theorem sum_softmax {L : ℕ} (hL : 0 < L) (β : ℝ) (z : Fin L → ℝ) :
    ∑ j : Fin L, softmax β z j = 1 := by
  unfold softmax
  rw [← Finset.sum_div, div_self (sum_exp_pos hL β z).ne']

private theorem continuous_finset_sum_sf {α γ : Type*} [TopologicalSpace α] (s : Finset γ)
    (f : γ → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sup'_sf {α γ : Type*} [TopologicalSpace α] {s : Finset γ}
    (hs : s.Nonempty) (f : γ → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun x ↦ (t.cons a ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) :=
      funext fun x ↦ Finset.sup'_cons ht (fun i ↦ f i x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integrable_finset_sum_sf {α γ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset γ) (f : γ → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem softmax_quad_id {ι' : Type*} [Fintype ι'] {L : ℕ} (w : Fin L → ℝ)
    (hw_sum : ∑ j : Fin L, w j = 1) (v : Fin L → ESp' ι') :
    ∑ j : Fin L, ∑ k : Fin L, ⟪v j, v k⟫ * ((if j = k then w j else 0) - w j * w k) =
      (1 / 2) * ∑ j : Fin L, ∑ k : Fin L, ‖v j - v k‖ ^ 2 * (w j * w k) := by
  have hLHS : ∑ j : Fin L, ∑ k : Fin L,
        ⟪v j, v k⟫ * ((if j = k then w j else 0) - w j * w k) =
      (∑ j : Fin L, ‖v j‖ ^ 2 * w j) -
        ∑ j : Fin L, ∑ k : Fin L, ⟪v j, v k⟫ * (w j * w k) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, real_inner_self_eq_norm_sq]
  have hRHS : (1 / 2) * ∑ j : Fin L, ∑ k : Fin L, ‖v j - v k‖ ^ 2 * (w j * w k) =
      (∑ j : Fin L, ‖v j‖ ^ 2 * w j) -
        ∑ j : Fin L, ∑ k : Fin L, ⟪v j, v k⟫ * (w j * w k) := by
    have hexp : ∀ j k : Fin L, ‖v j - v k‖ ^ 2 * (w j * w k) =
        ‖v j‖ ^ 2 * (w j * w k) + ‖v k‖ ^ 2 * (w j * w k) -
          2 * (⟪v j, v k⟫ * (w j * w k)) := by
      intro j k; rw [norm_sub_sq_real]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin L, ∑ k : Fin L, ‖v j‖ ^ 2 * (w j * w k) =
        ∑ j : Fin L, ‖v j‖ ^ 2 * w j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : ∑ k : Fin L, ‖v j‖ ^ 2 * (w j * w k) =
          (‖v j‖ ^ 2 * w j) * ∑ k : Fin L, w k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [this, hw_sum, mul_one]
    have h2 : ∑ j : Fin L, ∑ k : Fin L, ‖v k‖ ^ 2 * (w j * w k) =
        ∑ k : Fin L, ‖v k‖ ^ 2 * w k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have : ∑ j : Fin L, ‖v k‖ ^ 2 * (w j * w k) =
          (‖v k‖ ^ 2 * w k) * ∑ j : Fin L, w j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hw_sum, mul_one]
    have h3 : ∑ j : Fin L, ∑ k : Fin L, 2 * (⟪v j, v k⟫ * (w j * w k)) =
        2 * ∑ j : Fin L, ∑ k : Fin L, ⟪v j, v k⟫ * (w j * w k) := by
      simp_rw [← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  rw [hLHS, hRHS]

private theorem continuous_softmax_comp {α : Type*} [TopologicalSpace α] {L : ℕ} (hL : 0 < L)
    (β : ℝ) {z : α → Fin L → ℝ} (hz : ∀ l, Continuous (fun x ↦ z x l)) (j : Fin L) :
    Continuous (fun x ↦ softmax β (z x) j) :=
  (Real.continuous_exp.comp (continuous_const.mul (hz j))).div
    (continuous_finset_sum_sf _ _ fun l _ ↦ Real.continuous_exp.comp (continuous_const.mul (hz l)))
    (fun x ↦ (sum_exp_pos hL β (z x)).ne')

private theorem integrable_softmax_cov {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {L : ℕ} (hL : 0 < L) (β : ℝ) {z : α → Fin L → ℝ} (hz : ∀ l, Continuous (fun x ↦ z x l))
    (j k : Fin L) :
    Integrable (fun x ↦ (if j = k then softmax β (z x) j else 0) -
      softmax β (z x) j * softmax β (z x) k) μ := by
  refine Integrable.of_bound ?_ 2 (ae_of_all _ fun x ↦ ?_)
  · have hj := continuous_softmax_comp hL β hz j
    have hk := continuous_softmax_comp hL β hz k
    by_cases hjk : j = k
    · subst hjk
      have hc : Continuous (fun x ↦ softmax β (z x) j - softmax β (z x) j * softmax β (z x) j) :=
        hj.sub (hj.mul hj)
      simpa using hc.aestronglyMeasurable
    · have hc : Continuous (fun x ↦ (0 : ℝ) - softmax β (z x) j * softmax β (z x) k) :=
        continuous_const.sub (hj.mul hk)
      simpa [hjk] using hc.aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have h1 : |if j = k then softmax β (z x) j else 0| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (softmax_nonneg hL β _ j)]; exact softmax_le_one hL β _ j
      · simp
    have h2 : |softmax β (z x) j * softmax β (z x) k| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (softmax_nonneg hL β _ j),
        abs_of_nonneg (softmax_nonneg hL β _ k)]
      nlinarith [softmax_nonneg hL β (z x) j, softmax_le_one hL β (z x) j,
        softmax_nonneg hL β (z x) k, softmax_le_one hL β (z x) k]
    linarith

private theorem integral_inner_mul_softmax_stdGaussian {ι : Type*} [Fintype ι]
    {L : ℕ} (hL : 0 < L) {β : ℝ} (hβ : 0 < β) (v : Fin L → ESp' ι) (c : ℝ)
    (w : Fin L → ℝ) (j : Fin L) :
    ∫ g, ⟪v j, g⟫ * softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j ∂(stdGaussian (ESp' ι)) =
      β * c * ∑ k : Fin L, ⟪v j, v k⟫ *
        ∫ g, ((if j = k then softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j else 0) -
          softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j *
            softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) k) ∂(stdGaussian (ESp' ι)) := by
  classical
  let μ := stdGaussian (ESp' ι)
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  set R : ℝ := Finset.univ.sup' hne (fun l ↦ ‖v l‖)
  have hR_nn : 0 ≤ R :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun l ↦ ‖v l‖) (Finset.mem_univ ⟨0, hL⟩))
  have hv_le : ∀ l, ‖v l‖ ≤ R := fun l ↦ Finset.le_sup' (fun r ↦ ‖v r‖) (Finset.mem_univ l)
  let f : ESp' ι → ℝ := fun g ↦ softmax β (fun l ↦ ⟪v l, g⟫ + w l) j
  have hf_eq : ∀ g : ESp' ι,
      softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j = f (0 + c • g) := fun g ↦ by
    simp only [f, zero_add, inner_smul_right]
  have hf_fderiv : ∀ g : ESp' ι,
      HasFDerivAt f
        (∑ k : Fin L, (β * ((if j = k then f g else 0) -
          f g * softmax β (fun l ↦ ⟪v l, g⟫ + w l) k)) • innerSL ℝ (v k)) g := by
    intro g
    set s := fun l : Fin L ↦ ⟪v l, g⟫ + w l
    have hnum : HasFDerivAt (fun x : ESp' ι ↦ Real.exp (β * (⟪v j, x⟫ + w j)))
        (Real.exp (β * s j) • (β • innerSL ℝ (v j))) g :=
      ((((innerSL ℝ (v j)).hasFDerivAt.add_const (w j)).const_mul β).exp)
    have hden : HasFDerivAt
        (fun x : ESp' ι ↦ ∑ k : Fin L, Real.exp (β * (⟪v k, x⟫ + w k)))
        (∑ k : Fin L, Real.exp (β * s k) • (β • innerSL ℝ (v k))) g :=
      HasFDerivAt.fun_sum fun k _ ↦
        (((innerSL ℝ (v k)).hasFDerivAt.add_const (w k)).const_mul β).exp
    have hS : ∑ l : Fin L, Real.exp (β * s l) ≠ 0 := (sum_exp_pos hL β s).ne'
    have hinv : HasFDerivAt
        (fun x : ESp' ι ↦ (∑ k : Fin L, Real.exp (β * (⟪v k, x⟫ + w k)))⁻¹)
        ((-((∑ l : Fin L, Real.exp (β * s l)) ^ 2)⁻¹) •
          ∑ k : Fin L, Real.exp (β * s k) • (β • innerSL ℝ (v k))) g :=
      (hasDerivAt_inv hS).comp_hasFDerivAt g hden
    have hdiv : HasFDerivAt f
        (Real.exp (β * s j) •
            ((-((∑ l : Fin L, Real.exp (β * s l)) ^ 2)⁻¹) •
              ∑ k : Fin L, Real.exp (β * s k) • (β • innerSL ℝ (v k))) +
          (∑ l : Fin L, Real.exp (β * s l))⁻¹ •
            (Real.exp (β * s j) • (β • innerSL ℝ (v j)))) g := by
      have hm := hnum.fun_mul hinv
      simpa only [f, softmax, div_eq_mul_inv] using hm
    refine hdiv.congr_fderiv ?_
    ext u
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, sum_apply, smul_eq_mul,
      innerSL_apply_apply, f, softmax]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, add_comm, sub_eq_add_neg]
    congr 1
    · change (∑ l, Real.exp (β * s l))⁻¹ * (Real.exp (β * s j) * (β * ⟪v j, u⟫)) =
        β * (Real.exp (β * s j) / ∑ l, Real.exp (β * s l)) * ⟪v j, u⟫
      field_simp [hS]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change Real.exp (β * s j) *
          (-((∑ l, Real.exp (β * s l)) ^ 2)⁻¹ * (Real.exp (β * s k) * (β * ⟪v k, u⟫))) =
        -(β * ((Real.exp (β * s j) / ∑ l, Real.exp (β * s l)) *
          (Real.exp (β * s k) / ∑ l, Real.exp (β * s l))) * ⟪v k, u⟫)
      field_simp [hS]
  have hf_c1 : ContDiff ℝ 1 f := by
    unfold f softmax
    refine ContDiff.div ?_ ?_ (fun x ↦ (sum_exp_pos hL β _).ne')
    · exact (contDiff_const.mul (((innerSL ℝ (v j)).contDiff).add contDiff_const)).exp
    · exact ContDiff.sum fun l _ ↦
        (contDiff_const.mul (((innerSL ℝ (v l)).contDiff).add contDiff_const)).exp
  have hf_A : ∀ x, |f x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (softmax_nonneg hL β _ j)]; exact softmax_le_one hL β _ j
  have hf_B : ∀ x, ‖fderiv ℝ f x‖ ≤ 2 * β * R := fun x ↦ by
    rw [(hf_fderiv x).fderiv]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k : Fin L,
        ‖(β * ((if j = k then f x else 0) -
          f x * softmax β (fun l ↦ ⟪v l, x⟫ + w l) k)) • innerSL ℝ (v k)‖ ≤
          β * R * ((if j = k then f x else 0) +
            f x * softmax β (fun l ↦ ⟪v l, x⟫ + w l) k) := fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, abs_mul, abs_of_pos hβ]
      have hnn1 : 0 ≤ (if j = k then f x else 0) := by
        split_ifs <;> [exact softmax_nonneg hL β _ j; exact le_rfl]
      have hnn2 : 0 ≤ f x * softmax β (fun l ↦ ⟪v l, x⟫ + w l) k :=
        mul_nonneg (softmax_nonneg hL β _ j) (softmax_nonneg hL β _ k)
      have h1 : |(if j = k then f x else 0) -
          f x * softmax β (fun l ↦ ⟪v l, x⟫ + w l) k| ≤
          (if j = k then f x else 0) + f x * softmax β (fun l ↦ ⟪v l, x⟫ + w l) k := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
      have h2 := mul_le_mul h1 (hv_le k) (norm_nonneg _) (add_nonneg hnn1 hnn2)
      have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
      linarith
    calc ∑ k : Fin L, _
        ≤ ∑ k : Fin L, β * R * ((if j = k then f x else 0) +
            f x * softmax β (fun l ↦ ⟪v l, x⟫ + w l) k) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = β * R * (f x + f x * ∑ k : Fin L, softmax β (fun l ↦ ⟪v l, x⟫ + w l) k) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = β * R * (2 * f x) := by rw [sum_softmax hL]; ring
      _ ≤ β * R * (2 * 1) := by
          have := softmax_le_one hL β (fun l ↦ ⟪v l, x⟫ + w l) j
          nlinarith [mul_nonneg hβ.le hR_nn]
      _ = 2 * β * R := by ring
  simp_rw [hf_eq]
  have hibp := integral_fderiv_mul_comp_affine_stdGaussian hf_c1 hf_A hf_B (innerSL ℝ (v j)) 0 c
  change ∫ g, innerSL ℝ (v j) g * f (0 + c • g) ∂μ = _
  rw [hibp]
  have hz_cont : ∀ l : Fin L, Continuous (fun g : ESp' ι ↦ c * ⟪v l, g⟫ + w l) := fun l ↦
    (continuous_const.mul (continuous_const.inner continuous_id)).add continuous_const
  have hcoord : ∀ i : ι,
      ∫ g, fderiv ℝ f (0 + c • g) (EuclideanSpace.single i 1) ∂μ =
        ∑ k : Fin L, (β * ⟪v k, EuclideanSpace.single i 1⟫) *
          ∫ g, ((if j = k then softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j else 0) -
            softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j *
              softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) k) ∂μ := by
    intro i
    have hpw : ∀ g : ESp' ι,
        fderiv ℝ f (0 + c • g) (EuclideanSpace.single i 1) =
          ∑ k : Fin L, (β * ⟪v k, EuclideanSpace.single i 1⟫) *
            ((if j = k then softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j else 0) -
              softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j *
                softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) k) := fun g ↦ by
      rw [(hf_fderiv (0 + c • g)).fderiv]
      simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfeq : f (0 + c • g) = softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j := (hf_eq g).symm
      have hseq : softmax β (fun l ↦ ⟪v l, 0 + c • g⟫ + w l) k =
          softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) k := by
        congr 1; ext l; simp [inner_smul_right]
      rw [hfeq, hseq]; ring
    simp_rw [hpw]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    · intro k _
      exact (integrable_softmax_cov hL β hz_cont j k).const_mul _
  change c * ∑ i : ι, innerSL ℝ (v j) (EuclideanSpace.single i 1) *
      ∫ g, fderiv ℝ f (0 + c • g) (EuclideanSpace.single i 1) ∂μ = _
  simp_rw [hcoord, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner_vv : ∑ i : ι, innerSL ℝ (v j) (EuclideanSpace.single i 1) *
      ⟪v k, EuclideanSpace.single i 1⟫ = ⟪v j, v k⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, mul_comm]
  have hpull : ∑ i : ι,
      c * (innerSL ℝ (v j) (EuclideanSpace.single i 1) *
        (β * ⟪v k, EuclideanSpace.single i 1⟫ *
          ∫ g, ((if j = k then softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j else 0) -
            softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j *
              softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) k) ∂μ)) =
      β * c * (∑ i : ι, innerSL ℝ (v j) (EuclideanSpace.single i 1) *
        ⟪v k, EuclideanSpace.single i 1⟫) *
        ∫ g, ((if j = k then softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j else 0) -
          softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) j *
            softmax β (fun l ↦ c * ⟪v l, g⟫ + w l) k) ∂μ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpull, hinner_vv]
  simp_rw [← hf_eq]
  ring

private theorem sup'_le_lse {L : ℕ} (hL : 0 < L) {β : ℝ} (hβ : 0 < β) (z : Fin L → ℝ) :
    Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ z ≤ lse β z := by
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  unfold lse
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ]
  have hle : Real.exp (β * z j) ≤ ∑ l : Fin L, Real.exp (β * z l) :=
    Finset.single_le_sum (f := fun l : Fin L ↦ Real.exp (β * z l))
      (fun l _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j)
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  linarith

private theorem lse_le_sup'_add {L : ℕ} (hL : 0 < L) {β : ℝ} (hβ : 0 < β) (z : Fin L → ℝ) :
    lse β z ≤ Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ z + Real.log L / β := by
  set M := Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ z
  have hsum_le : ∑ l : Fin L, Real.exp (β * z l) ≤ (L : ℝ) * Real.exp (β * M) := by
    calc ∑ l : Fin L, Real.exp (β * z l)
        ≤ ∑ _l : Fin L, Real.exp (β * M) := Finset.sum_le_sum fun l _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' z (Finset.mem_univ l)) hβ.le)
      _ = (L : ℝ) * Real.exp (β * M) := by simp
  have hlog := Real.log_le_log (sum_exp_pos hL β z) hsum_le
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [Real.log_mul hLpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  unfold lse
  have h1 : (1 / β) * Real.log (∑ j : Fin L, Real.exp (β * z j)) ≤
      (1 / β) * (Real.log L + β * M) := mul_le_mul_of_nonneg_left hlog (by positivity)
  have h2 : (1 / β) * (Real.log L + β * M) = M + Real.log L / β := by
    field_simp [hβ.ne']; ring
  linarith

/-- **Sudakov--Fernique Comparison Inequality** for finite Gaussian linear functionals:
if `a : Fin L → ℝ^{ι₁}` and `b : Fin L → ℝ^{ι₂}` (`0 < L`) satisfy
`‖a j - a k‖² ≤ ‖b j - b k‖²` for all `j, k`, then
`∫ g, max_j ⟪a j, g⟫ ∂(stdGaussian _) ≤ ∫ h, max_j ⟪b j, h⟫ ∂(stdGaussian _)`. -/
theorem sudakov_fernique_fin {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {L : ℕ} (hL : 0 < L)
    (a : Fin L → EuclideanSpace ℝ ι₁) (b : Fin L → EuclideanSpace ℝ ι₂)
    (hinc : ∀ j k : Fin L, ‖a j - a k‖ ^ 2 ≤ ‖b j - b k‖ ^ 2) :
    ∫ g, Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun j ↦ ⟪a j, g⟫)
        ∂(stdGaussian (EuclideanSpace ℝ ι₁)) ≤
      ∫ h, Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ (fun j ↦ ⟪b j, h⟫)
        ∂(stdGaussian (EuclideanSpace ℝ ι₂)) := by
  classical
  let μ₁ := stdGaussian (ESp' ι₁)
  let μ₂ := stdGaussian (ESp' ι₂)
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  set Ra : ℝ := Finset.univ.sup' hne (fun j ↦ ‖a j‖)
  set Rb : ℝ := Finset.univ.sup' hne (fun j ↦ ‖b j‖)
  have hRa_nn : 0 ≤ Ra :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ ⟨0, hL⟩))
  have hRb_nn : 0 ≤ Rb :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun j ↦ ‖b j‖) (Finset.mem_univ ⟨0, hL⟩))
  have ha_le : ∀ j, ‖a j‖ ≤ Ra := fun j ↦ Finset.le_sup' (fun l ↦ ‖a l‖) (Finset.mem_univ j)
  have hb_le : ∀ j, ‖b j‖ ≤ Rb := fun j ↦ Finset.le_sup' (fun l ↦ ‖b l‖) (Finset.mem_univ j)
  have hmax_a_int : Integrable
      (fun g : ESp' ι₁ ↦ Finset.univ.sup' hne (fun j ↦ ⟪a j, g⟫)) μ₁ := by
    have hc : Continuous (fun g : ESp' ι₁ ↦ Finset.univ.sup' hne (fun j ↦ ⟪a j, g⟫)) :=
      continuous_finset_sup'_sf hne _ fun j _ ↦ continuous_const.inner continuous_id
    have hdom : Integrable (fun g : ESp' ι₁ ↦ Ra * ‖g‖) μ₁ :=
      (IsGaussian.integrable_id (μ := μ₁)).norm.const_mul Ra
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h0 : ⟪a ⟨0, hL⟩, g⟫ ≤ Finset.univ.sup' hne (fun j ↦ ⟪a j, g⟫) :=
        Finset.le_sup' (fun j ↦ ⟪a j, g⟫) (Finset.mem_univ _)
      have h1 : |⟪a ⟨0, hL⟩, g⟫| ≤ Ra * ‖g‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (ha_le _) (norm_nonneg _))
      linarith [neg_abs_le ⟪a ⟨0, hL⟩, g⟫]
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (ha_le j) (norm_nonneg _)))
  have hmax_b_int : Integrable
      (fun h : ESp' ι₂ ↦ Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫)) μ₂ := by
    have hc : Continuous (fun h : ESp' ι₂ ↦ Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫)) :=
      continuous_finset_sup'_sf hne _ fun j _ ↦ continuous_const.inner continuous_id
    have hdom : Integrable (fun h : ESp' ι₂ ↦ Rb * ‖h‖) μ₂ :=
      (IsGaussian.integrable_id (μ := μ₂)).norm.const_mul Rb
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h0 : ⟪b ⟨0, hL⟩, h⟫ ≤ Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫) :=
        Finset.le_sup' (fun j ↦ ⟪b j, h⟫) (Finset.mem_univ _)
      have h1 : |⟪b ⟨0, hL⟩, h⟫| ≤ Rb * ‖h‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hb_le _) (norm_nonneg _))
      linarith [neg_abs_le ⟪b ⟨0, hL⟩, h⟫]
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hb_le j) (norm_nonneg _)))
  have hbeta : ∀ {β : ℝ}, 0 < β →
      ∫ g, Finset.univ.sup' hne (fun j ↦ ⟪a j, g⟫) ∂μ₁ ≤
        (∫ h, Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫) ∂μ₂) + Real.log L / β := by
    intro β hβ
    let Z : ℝ → ESp' ι₁ × ESp' ι₂ → Fin L → ℝ := fun θ p j ↦
      cos θ * ⟪a j, p.1⟫ + sin θ * ⟪b j, p.2⟫
    let φ : ℝ → ℝ := fun θ ↦ ∫ p, lse β (Z θ p) ∂(μ₁.prod μ₂)
    have hZ_abs : ∀ θ p j, |Z θ p j| ≤ Ra * ‖p.1‖ + Rb * ‖p.2‖ := fun θ p j ↦ by
      calc |cos θ * ⟪a j, p.1⟫ + sin θ * ⟪b j, p.2⟫|
          ≤ |cos θ * ⟪a j, p.1⟫| + |sin θ * ⟪b j, p.2⟫| := abs_add_le _ _
        _ = |cos θ| * |⟪a j, p.1⟫| + |sin θ| * |⟪b j, p.2⟫| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (Ra * ‖p.1‖) + 1 * (Rb * ‖p.2‖) := add_le_add
            (mul_le_mul (abs_cos_le_one θ) ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (ha_le j) (norm_nonneg _))) (abs_nonneg _) zero_le_one)
            (mul_le_mul (abs_sin_le_one θ) ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hb_le j) (norm_nonneg _))) (abs_nonneg _) zero_le_one)
        _ = Ra * ‖p.1‖ + Rb * ‖p.2‖ := by ring
    have hlse_int : ∀ θ, Integrable (fun p : ESp' ι₁ × ESp' ι₂ ↦ lse β (Z θ p)) (μ₁.prod μ₂) := by
      intro θ
      have hc : Continuous (fun p : ESp' ι₁ × ESp' ι₂ ↦ lse β (Z θ p)) := by
        unfold lse
        have hsum_c : Continuous (fun p : ESp' ι₁ × ESp' ι₂ ↦
            ∑ j : Fin L, Real.exp (β * Z θ p j)) :=
          continuous_finset_sum_sf _ _ fun j _ ↦ Real.continuous_exp.comp (continuous_const.mul
            ((continuous_const.mul (continuous_const.inner continuous_fst)).add
              (continuous_const.mul (continuous_const.inner continuous_snd))))
        exact continuous_const.mul (hsum_c.log fun p ↦ (sum_exp_pos hL β (Z θ p)).ne')
      have hdom : Integrable (fun p : ESp' ι₁ × ESp' ι₂ ↦
          Ra * ‖p.1‖ + Rb * ‖p.2‖ + |Real.log L / β|) (μ₁.prod μ₂) :=
        (((IsGaussian.integrable_id (μ := μ₁)).norm.const_mul Ra).comp_fst μ₂).add
          (((IsGaussian.integrable_id (μ := μ₂)).norm.const_mul Rb).comp_snd μ₁)
          |>.add (integrable_const _)
      refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hlo := sup'_le_lse hL hβ (Z θ p)
      have hhi := lse_le_sup'_add hL hβ (Z θ p)
      have hsup_le : Finset.univ.sup' hne (Z θ p) ≤ Ra * ‖p.1‖ + Rb * ‖p.2‖ :=
        Finset.sup'_le _ _ fun j _ ↦ (le_abs_self _).trans (hZ_abs θ p j)
      have hsup_ge : -(Ra * ‖p.1‖ + Rb * ‖p.2‖) ≤ Finset.univ.sup' hne (Z θ p) := by
        have h0 := Finset.le_sup' (Z θ p) (Finset.mem_univ (⟨0, hL⟩ : Fin L))
        linarith [neg_abs_le (Z θ p ⟨0, hL⟩), hZ_abs θ p ⟨0, hL⟩]
      refine ⟨?_, ?_⟩
      · linarith [abs_nonneg (Real.log L / β)]
      · linarith [le_abs_self (Real.log L / β)]
    have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ
        (∫ p, ∑ j : Fin L, softmax β (Z θ p) j *
          (-sin θ * ⟪a j, p.1⟫ + cos θ * ⟪b j, p.2⟫) ∂(μ₁.prod μ₂)) θ := by
      intro θ
      have hdom : Integrable (fun p : ESp' ι₁ × ESp' ι₂ ↦ Ra * ‖p.1‖ + Rb * ‖p.2‖) (μ₁.prod μ₂) :=
        (((IsGaussian.integrable_id (μ := μ₁)).norm.const_mul Ra).comp_fst μ₂).add
          (((IsGaussian.integrable_id (μ := μ₂)).norm.const_mul Rb).comp_snd μ₁)
      have hZ_cont : ∀ l : Fin L, Continuous (fun p : ESp' ι₁ × ESp' ι₂ ↦ Z θ p l) := fun l ↦
        (continuous_const.mul (continuous_const.inner continuous_fst)).add
          (continuous_const.mul (continuous_const.inner continuous_snd))
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ₁.prod μ₂)
        (F := fun t p ↦ lse β (Z t p))
        (F' := fun t p ↦ ∑ j : Fin L, softmax β (Z t p) j *
          (-sin t * ⟪a j, p.1⟫ + cos t * ⟪b j, p.2⟫))
        (x₀ := θ) (bound := fun p ↦ Ra * ‖p.1‖ + Rb * ‖p.2‖) (s := Set.univ) Filter.univ_mem
        (Filter.Eventually.of_forall fun t ↦ (hlse_int t).aestronglyMeasurable)
        (hlse_int θ)
        ((continuous_finset_sum_sf _ _ fun j _ ↦
          (continuous_softmax_comp hL β hZ_cont j).mul
            ((continuous_const.mul (continuous_const.inner continuous_fst)).add
              (continuous_const.mul (continuous_const.inner continuous_snd)))).aestronglyMeasurable)
        (ae_of_all _ fun p t _ ↦ by
          rw [Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ j : Fin L,
              |softmax β (Z t p) j * (-sin t * ⟪a j, p.1⟫ + cos t * ⟪b j, p.2⟫)| ≤
                softmax β (Z t p) j * (Ra * ‖p.1‖ + Rb * ‖p.2‖) := fun j ↦ by
            rw [abs_mul, abs_of_nonneg (softmax_nonneg hL β (Z t p) j)]
            refine mul_le_mul_of_nonneg_left ?_ (softmax_nonneg hL β (Z t p) j)
            calc |-sin t * ⟪a j, p.1⟫ + cos t * ⟪b j, p.2⟫|
                ≤ |-sin t * ⟪a j, p.1⟫| + |cos t * ⟪b j, p.2⟫| := abs_add_le _ _
              _ = |sin t| * |⟪a j, p.1⟫| + |cos t| * |⟪b j, p.2⟫| := by
                  rw [abs_mul, abs_mul, abs_neg]
              _ ≤ 1 * (Ra * ‖p.1‖) + 1 * (Rb * ‖p.2‖) := add_le_add
                  (mul_le_mul (abs_sin_le_one t) ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_right (ha_le j) (norm_nonneg _)))
                    (abs_nonneg _) zero_le_one)
                  (mul_le_mul (abs_cos_le_one t) ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_right (hb_le j) (norm_nonneg _)))
                    (abs_nonneg _) zero_le_one)
              _ = Ra * ‖p.1‖ + Rb * ‖p.2‖ := by ring
          calc ∑ j : Fin L, |softmax β (Z t p) j * (-sin t * ⟪a j, p.1⟫ + cos t * ⟪b j, p.2⟫)|
              ≤ ∑ j : Fin L, softmax β (Z t p) j * (Ra * ‖p.1‖ + Rb * ‖p.2‖) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
            _ = (∑ j : Fin L, softmax β (Z t p) j) * (Ra * ‖p.1‖ + Rb * ‖p.2‖) :=
                (Finset.sum_mul _ _ _).symm
            _ = Ra * ‖p.1‖ + Rb * ‖p.2‖ := by rw [sum_softmax hL, one_mul])
        hdom
        (ae_of_all _ fun p t _ ↦ by
          have hsum_d : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin L, Real.exp (β * Z s p j))
              (∑ j : Fin L, Real.exp (β * Z t p j) *
                (β * (-sin t * ⟪a j, p.1⟫ + cos t * ⟪b j, p.2⟫))) t := by
            refine HasDerivAt.fun_sum fun j _ ↦ ?_
            have hZj : HasDerivAt (fun s : ℝ ↦ Z s p j)
                (-sin t * ⟪a j, p.1⟫ + cos t * ⟪b j, p.2⟫) t :=
              ((hasDerivAt_cos t).mul_const _).add ((hasDerivAt_sin t).mul_const _)
            exact (hZj.const_mul β).exp
          have hlog_d := (hsum_d.log (sum_exp_pos hL β (Z t p)).ne').const_mul (1 / β)
          refine hlog_d.congr_deriv ?_
          unfold softmax
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hβ.ne', (sum_exp_pos hL β (Z t p)).ne'])
      exact h.2
    have hφ_deriv_nonneg : ∀ θ ∈ Set.Icc (0 : ℝ) (π / 2),
        0 ≤ ∫ p, ∑ j : Fin L, softmax β (Z θ p) j *
          (-sin θ * ⟪a j, p.1⟫ + cos θ * ⟪b j, p.2⟫) ∂(μ₁.prod μ₂) := by
      intro θ hθ
      have hsin_nn : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
      have hcos_nn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
      have hZ_cont : ∀ l : Fin L, Continuous (fun p : ESp' ι₁ × ESp' ι₂ ↦ Z θ p l) := fun l ↦
        (continuous_const.mul (continuous_const.inner continuous_fst)).add
          (continuous_const.mul (continuous_const.inner continuous_snd))
      have hint_a : ∀ j : Fin L, Integrable (fun p : ESp' ι₁ × ESp' ι₂ ↦
          ⟪a j, p.1⟫ * softmax β (Z θ p) j) (μ₁.prod μ₂) := fun j ↦ by
        have hc : Continuous (fun p : ESp' ι₁ × ESp' ι₂ ↦ ⟪a j, p.1⟫ * softmax β (Z θ p) j) :=
          (continuous_const.inner continuous_fst).mul (continuous_softmax_comp hL β hZ_cont j)
        refine (((IsGaussian.integrable_id (μ := μ₁)).norm.const_mul Ra).comp_fst μ₂).mono'
          hc.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_nonneg hL β (Z θ p) j)]
        calc |⟪a j, p.1⟫| * softmax β (Z θ p) j
            ≤ (Ra * ‖p.1‖) * 1 := mul_le_mul ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (ha_le j) (norm_nonneg _)))
                (softmax_le_one hL β _ j) (softmax_nonneg hL β _ j) (by positivity)
          _ = Ra * ‖p.1‖ := mul_one _
      have hint_b : ∀ j : Fin L, Integrable (fun p : ESp' ι₁ × ESp' ι₂ ↦
          ⟪b j, p.2⟫ * softmax β (Z θ p) j) (μ₁.prod μ₂) := fun j ↦ by
        have hc : Continuous (fun p : ESp' ι₁ × ESp' ι₂ ↦ ⟪b j, p.2⟫ * softmax β (Z θ p) j) :=
          (continuous_const.inner continuous_snd).mul (continuous_softmax_comp hL β hZ_cont j)
        refine (((IsGaussian.integrable_id (μ := μ₂)).norm.const_mul Rb).comp_snd μ₁).mono'
          hc.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_nonneg hL β (Z θ p) j)]
        calc |⟪b j, p.2⟫| * softmax β (Z θ p) j
            ≤ (Rb * ‖p.2‖) * 1 := mul_le_mul ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hb_le j) (norm_nonneg _)))
                (softmax_le_one hL β _ j) (softmax_nonneg hL β _ j) (by positivity)
          _ = Rb * ‖p.2‖ := mul_one _
      have hint_prod : ∀ j k : Fin L, Integrable (fun p : ESp' ι₁ × ESp' ι₂ ↦
          (if j = k then softmax β (Z θ p) j else 0) -
            softmax β (Z θ p) j * softmax β (Z θ p) k) (μ₁.prod μ₂) := fun j k ↦
        integrable_softmax_cov hL β hZ_cont j k
      have hibp_a : ∀ j : Fin L,
          ∫ p, ⟪a j, p.1⟫ * softmax β (Z θ p) j ∂(μ₁.prod μ₂) =
            β * cos θ * ∑ k : Fin L, ⟪a j, a k⟫ *
              ∫ p, (if j = k then softmax β (Z θ p) j else 0) -
                softmax β (Z θ p) j * softmax β (Z θ p) k ∂(μ₁.prod μ₂) := by
        intro j
        rw [integral_prod_symm _ (hint_a j)]
        have hslice : ∀ h : ESp' ι₂,
            ∫ g, ⟪a j, g⟫ * softmax β (Z θ (g, h)) j ∂μ₁ =
              β * cos θ * ∑ k : Fin L, ⟪a j, a k⟫ *
                ∫ g, (if j = k then softmax β (Z θ (g, h)) j else 0) -
                  softmax β (Z θ (g, h)) j * softmax β (Z θ (g, h)) k ∂μ₁ := fun h ↦
          integral_inner_mul_softmax_stdGaussian hL hβ a (cos θ) (fun l ↦ sin θ * ⟪b l, h⟫) j
        simp_rw [hslice, integral_const_mul]
        congr 1
        rw [integral_finsetSum _ (fun k _ ↦ (hint_prod j k).integral_prod_right.const_mul _)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, ← integral_prod_symm _ (hint_prod j k)]
      have hibp_b : ∀ j : Fin L,
          ∫ p, ⟪b j, p.2⟫ * softmax β (Z θ p) j ∂(μ₁.prod μ₂) =
            β * sin θ * ∑ k : Fin L, ⟪b j, b k⟫ *
              ∫ p, (if j = k then softmax β (Z θ p) j else 0) -
                softmax β (Z θ p) j * softmax β (Z θ p) k ∂(μ₁.prod μ₂) := by
        intro j
        rw [integral_prod _ (hint_b j)]
        have hslice : ∀ g : ESp' ι₁,
            ∫ h, ⟪b j, h⟫ * softmax β (Z θ (g, h)) j ∂μ₂ =
              β * sin θ * ∑ k : Fin L, ⟪b j, b k⟫ *
                ∫ h, (if j = k then softmax β (Z θ (g, h)) j else 0) -
                  softmax β (Z θ (g, h)) j * softmax β (Z θ (g, h)) k ∂μ₂ := fun g ↦ by
          have hZ_comm : ∀ h : ESp' ι₂,
              Z θ (g, h) = fun l ↦ sin θ * ⟪b l, h⟫ + cos θ * ⟪a l, g⟫ :=
            fun h ↦ by ext l; exact add_comm _ _
          simp_rw [hZ_comm]
          exact integral_inner_mul_softmax_stdGaussian hL hβ b (sin θ) (fun l ↦ cos θ * ⟪a l, g⟫) j
        simp_rw [hslice, integral_const_mul]
        congr 1
        rw [integral_finsetSum _ (fun k _ ↦ (hint_prod j k).integral_prod_left.const_mul _)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, ← integral_prod _ (hint_prod j k)]
      have hsplit : ∫ p, ∑ j : Fin L, softmax β (Z θ p) j *
          (-sin θ * ⟪a j, p.1⟫ + cos θ * ⟪b j, p.2⟫) ∂(μ₁.prod μ₂) =
          ∑ j : Fin L, (-sin θ * ∫ p, ⟪a j, p.1⟫ * softmax β (Z θ p) j ∂(μ₁.prod μ₂) +
            cos θ * ∫ p, ⟪b j, p.2⟫ * softmax β (Z θ p) j ∂(μ₁.prod μ₂)) := by
        have hpw : ∀ p, (∑ j : Fin L, softmax β (Z θ p) j *
            (-sin θ * ⟪a j, p.1⟫ + cos θ * ⟪b j, p.2⟫)) =
            ∑ j : Fin L, (-sin θ * (⟪a j, p.1⟫ * softmax β (Z θ p) j) +
              cos θ * (⟪b j, p.2⟫ * softmax β (Z θ p) j)) := fun p ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hpw]
        have hterm_int : ∀ j : Fin L, Integrable (fun p : ESp' ι₁ × ESp' ι₂ ↦
            -sin θ * (⟪a j, p.1⟫ * softmax β (Z θ p) j) +
              cos θ * (⟪b j, p.2⟫ * softmax β (Z θ p) j)) (μ₁.prod μ₂) := fun j ↦
          ((hint_a j).const_mul (-sin θ)).add ((hint_b j).const_mul (cos θ))
        rw [integral_finsetSum _ (fun j _ ↦ hterm_int j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_add ((hint_a j).const_mul (-sin θ)) ((hint_b j).const_mul (cos θ)),
          integral_const_mul, integral_const_mul]
      rw [hsplit]
      simp_rw [hibp_a, hibp_b]
      have hrecombine :
          (∑ j : Fin L, (-sin θ * (β * cos θ * ∑ k : Fin L, ⟪a j, a k⟫ *
              ∫ p, (if j = k then softmax β (Z θ p) j else 0) -
                softmax β (Z θ p) j * softmax β (Z θ p) k ∂(μ₁.prod μ₂)) +
            cos θ * (β * sin θ * ∑ k : Fin L, ⟪b j, b k⟫ *
              ∫ p, (if j = k then softmax β (Z θ p) j else 0) -
                softmax β (Z θ p) j * softmax β (Z θ p) k ∂(μ₁.prod μ₂)))) =
          β * sin θ * cos θ * ∫ p, ∑ j : Fin L, ∑ k : Fin L,
            (⟪b j, b k⟫ - ⟪a j, a k⟫) *
              ((if j = k then softmax β (Z θ p) j else 0) -
                softmax β (Z θ p) j * softmax β (Z θ p) k) ∂(μ₁.prod μ₂) := by
        rw [integral_finsetSum _ (fun j _ ↦ integrable_finset_sum_sf _ _ fun k _ ↦
          (hint_prod j k).const_mul _)]
        simp_rw [integral_finsetSum _ (fun k _ ↦ (hint_prod _ k).const_mul _),
          integral_const_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrecombine]
      refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ ?_)
      set w : Fin L → ℝ := fun j ↦ softmax β (Z θ p) j
      have hw_sum : ∑ j : Fin L, w j = 1 := sum_softmax hL β (Z θ p)
      have hdiff_eq :
          ∑ j : Fin L, ∑ k : Fin L,
            (⟪b j, b k⟫ - ⟪a j, a k⟫) * ((if j = k then w j else 0) - w j * w k) =
          (1 / 2) * ∑ j : Fin L, ∑ k : Fin L, (‖b j - b k‖ ^ 2 - ‖a j -
            a k‖ ^ 2) * (w j * w k) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, softmax_quad_id w hw_sum b,
          softmax_quad_id w hw_sum a, ← mul_sub]
      rw [hdiff_eq]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
      exact mul_nonneg (sub_nonneg.mpr (hinc j k))
        (mul_nonneg (softmax_nonneg hL β _ j) (softmax_nonneg hL β _ k))
    have hmono : MonotoneOn φ (Set.Icc 0 (π / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
        (fun θ _ ↦ (hφ_deriv θ).continuousAt.continuousWithinAt)
        (fun θ _ ↦ (hφ_deriv θ).differentiableAt.differentiableWithinAt)
        (fun θ hθ ↦ by rw [(hφ_deriv θ).deriv]; exact hφ_deriv_nonneg θ (interior_subset hθ))
    have h0_le : φ 0 ≤ φ (π / 2) :=
      hmono ⟨le_rfl, (div_pos Real.pi_pos zero_lt_two).le⟩
        ⟨(div_pos Real.pi_pos zero_lt_two).le, le_rfl⟩ (div_pos Real.pi_pos zero_lt_two).le
    have hφ0 : ∫ g, Finset.univ.sup' hne (fun j ↦ ⟪a j, g⟫) ∂μ₁ ≤ φ 0 := by
      have hl : ∫ p : ESp' ι₁ × ESp' ι₂, Finset.univ.sup' hne (fun j ↦ ⟪a j, p.1⟫) ∂(μ₁.prod μ₂) =
          ∫ g, Finset.univ.sup' hne (fun j ↦ ⟪a j, g⟫) ∂μ₁ := by
        have hmp := measurePreserving_fst (μ := μ₁) (ν := μ₂)
        have h1 : ∫ p : ESp' ι₁ × ESp' ι₂, Finset.univ.sup' hne (fun j ↦ ⟪a j, p.1⟫) ∂(μ₁.prod μ₂) =
            ∫ g, Finset.univ.sup' hne (fun j ↦ ⟪a j, g⟫) ∂((μ₁.prod μ₂).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable
            (hmp.map_eq.symm ▸ hmax_a_int.aestronglyMeasurable)).symm
        rw [h1, hmp.map_eq]
      rw [← hl]
      refine integral_mono (hmax_a_int.comp_fst μ₂) (hlse_int 0) fun p ↦ ?_
      have hZ0 : Z 0 p = fun j ↦ ⟪a j, p.1⟫ := by ext j; simp [Z]
      rw [hZ0]
      exact sup'_le_lse hL hβ _
    have hφ_pi2 : φ (π / 2) ≤
        (∫ h, Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫) ∂μ₂) + Real.log L / β := by
      have hr : ∫ p : ESp' ι₁ × ESp' ι₂, Finset.univ.sup' hne (fun j ↦ ⟪b j, p.2⟫) ∂(μ₁.prod μ₂) =
          ∫ h, Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫) ∂μ₂ := by
        have hmp := measurePreserving_snd (μ := μ₁) (ν := μ₂)
        have h1 : ∫ p : ESp' ι₁ × ESp' ι₂, Finset.univ.sup' hne (fun j ↦ ⟪b j, p.2⟫) ∂(μ₁.prod μ₂) =
            ∫ h, Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫) ∂((μ₁.prod μ₂).map Prod.snd) :=
          (integral_map measurable_snd.aemeasurable
            (hmp.map_eq.symm ▸ hmax_b_int.aestronglyMeasurable)).symm
        rw [h1, hmp.map_eq]
      have h1 : φ (π / 2) ≤ ∫ p : ESp' ι₁ × ESp' ι₂,
          (Finset.univ.sup' hne (fun j ↦ ⟪b j, p.2⟫) + Real.log L / β) ∂(μ₁.prod μ₂) := by
        refine integral_mono (hlse_int (π / 2)) ((hmax_b_int.comp_snd μ₁).add (integrable_const _))
          fun p ↦ ?_
        have hZ1 : Z (π / 2) p = fun j ↦ ⟪b j, p.2⟫ := by ext j; simp [Z]
        rw [hZ1]
        exact lse_le_sup'_add hL hβ _
      rw [integral_add (hmax_b_int.comp_snd μ₁) (integrable_const _), hr, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at h1
      exact h1
    linarith
  have hlim : Tendsto (fun n : ℕ ↦
      (∫ h, Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫) ∂μ₂) + Real.log L / ((n : ℝ) + 1))
      atTop (𝓝 (∫ h, Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫) ∂μ₂)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ Real.log (L : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := ∫ h, Finset.univ.sup' hne (fun j ↦ ⟪b j, h⟫) ∂μ₂)).add hdiv
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hbeta (by positivity))

end SudakovFernique

end Papers.arxiv_2604_03831
