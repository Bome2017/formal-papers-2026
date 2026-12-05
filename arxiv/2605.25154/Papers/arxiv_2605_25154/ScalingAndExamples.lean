module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, "Eigenvalues and
   eigenfunctions of the non-local dispersal with Neumann-type boundary condition and symmetric
   kernel", arXiv:2605.25154, https://arxiv.org/abs/2605.25154. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25154.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Scaling Limits, Interior Sphere Retained-Mass Bound, and Generalized Exponential Kernels

Formalizes Section 2.1–2.2 of `arXiv:2605.25154` (`main.tex`):
- Example 2.1 (`\label{ex:generalized_exponential}`, `main.tex:320-413`): `generalizedExpKernel`,
  `exists_generalizedExpKernel_normalized`, `generalizedExp_domainProperties1_of_le_one`,
  `generalizedExp_domainProperties1_of_one_lt`.
- Proposition 2.2 (`\label{prp:retained_mass_limit}`, `main.tex:417-471`):
  `UniformInteriorSphereCondition`, `retained_mass_liminf_ge_half`.
- Lemma 2.1 (`\label{lem:large_domain_gap}`, `main.tex:473-525`): `large_domain_gap`.
- Lemma 2.2 (`\label{lem:large_domain_gap_k}`, `main.tex:529-579`):
  `exists_isGeometricLipConst`, `large_domain_gap_k`.
-/
public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2605_25154

/-! ### Domain scaling helpers -/
section DomainScaling

private lemma isBoundedOpenDomain_smul {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) {lam : ℝ} (hlam : 0 < lam) : IsBoundedOpenDomain (lam • Ω) := by
  refine ⟨(Homeomorph.smulOfNeZero lam hlam.ne').isOpenMap Ω hΩ.isOpen, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := lam * R)).subset
      fun _ ⟨y, hy, h⟩ ↦ ?_
    rw [← h, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hy)) hlam.le
  · obtain ⟨x₀, hx₀⟩ := hΩ.nonempty; exact ⟨lam • x₀, smul_mem_smul_set hx₀⟩

private lemma closure_smul_eq {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {lam : ℝ} (hlam : 0 < lam) : closure (lam • Ω) = lam • closure Ω :=
  ((Homeomorph.smulOfNeZero lam hlam.ne').image_closure Ω).symm

private lemma volume_real_smul_eq {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {lam : ℝ} (hlam : 0 < lam) : volume.real (lam • Ω) = lam ^ n * volume.real Ω := by
  simp only [Measure.real, Measure.addHaar_smul_of_nonneg volume hlam.le Ω,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlam.le n)]

private lemma measurePreserving_smul_set {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ lam • y)
      (ENNReal.ofReal (lam ^ n) • volume.restrict Ω) (volume.restrict (lam • Ω)) := by
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin n) ↦ lam • y) :=
    (Homeomorph.smulOfNeZero lam hlam.ne').measurableEmbedding
  refine ⟨hemb.measurable, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hemb.measurable hS, smul_apply, Measure.restrict_apply (hemb.measurable hS),
    Measure.restrict_apply hS, smul_eq_mul,
    show S ∩ lam • Ω = lam • ((fun y : EuclideanSpace ℝ (Fin n) ↦ lam • y) ⁻¹' S ∩ Ω) by
      ext x; simp only [mem_smul_set, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨hxS, y, hyΩ, h⟩ ↦ ⟨y, ⟨h ▸ hxS, hyΩ⟩, h⟩,
        fun ⟨y, ⟨hyS, hyΩ⟩, h⟩ ↦ ⟨h ▸ hyS, y, hyΩ, h⟩⟩,
    Measure.addHaar_smul_of_nonneg volume hlam.le, finrank_euclideanSpace_fin]

private lemma integral_smul_set {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {lam : ℝ} (hlam : 0 < lam) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in lam • Ω, f x = lam ^ n * ∫ y in Ω, f (lam • y) := by
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin n) ↦ lam • y) :=
    (Homeomorph.smulOfNeZero lam hlam.ne').measurableEmbedding
  rw [← (measurePreserving_smul_set Ω hlam).map_eq, hemb.integral_map f,
    integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hlam.le n), smul_eq_mul]

private lemma memLp_two_of_continuousOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure Ω)) : MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf
  exact (memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩ.measurableSet) M
    (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx ↦ hM x (subset_closure hx))).mono_exponent
    le_top
end DomainScaling

/-! ### Example 2.1: Generalized exponential dispersal kernels -/

section GeneralizedExponential

/-- The 1D symmetric generalized exponential dispersal kernel `J_p(z) = C * exp (-lam * ‖z‖ ^ p)`
(Example 2.1, `\label{ex:generalized_exponential}`). -/
@[expose] def generalizedExpKernel (p lam C : ℝ) (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  C * Real.exp (-lam * ‖z‖ ^ p)

@[simp] theorem generalizedExpKernel_apply (p lam C : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    generalizedExpKernel p lam C z = C * Real.exp (-lam * ‖z‖ ^ p) := rfl

private def toEuclid1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
@[simp] private lemma toEuclid1_coord0 (x : EuclideanSpace ℝ (Fin 1)) : toEuclid1 (x 0) = x := by
  ext i; fin_cases i; rfl
private lemma norm_toEuclid1 (t : ℝ) : ‖toEuclid1 t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]; simp [toEuclid1, Real.sqrt_sq_eq_abs]
private lemma norm_euclid1_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma volume_preserving_toEuclid1 :
    MeasurePreserving toEuclid1 (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
private lemma measurableEmbedding_toEuclid1 : MeasurableEmbedding toEuclid1 := by
  refine ⟨fun a b h ↦ congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h,
    (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun _ ↦ measurable_id), ?_⟩
  intro s hs; rw [show toEuclid1 '' s = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' s by
    ext x; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun hx ↦ ⟨x 0, hx, toEuclid1_coord0 x⟩⟩]
  exact hs.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).measurable
private lemma integrable_euclid1_iff {f : EuclideanSpace ℝ (Fin 1) → ℝ} :
    Integrable f volume ↔ Integrable (fun t : ℝ ↦ f (toEuclid1 t)) volume :=
  (volume_preserving_toEuclid1.integrable_comp_emb measurableEmbedding_toEuclid1).symm
private lemma integral_euclid1 (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x, f x = ∫ t : ℝ, f (toEuclid1 t) := by
  calc ∫ x, f x = ∫ x, f x ∂volume.map toEuclid1 := by rw [volume_preserving_toEuclid1.map_eq]
    _ = ∫ t : ℝ, f (toEuclid1 t) := measurableEmbedding_toEuclid1.integral_map f
private lemma setIntegral_euclid1 (S : Set ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x in toEuclid1 '' S, f x = ∫ t in S, f (toEuclid1 t) := by
  calc ∫ x in toEuclid1 '' S, f x = ∫ x in toEuclid1 '' S, f x ∂volume.map toEuclid1 := by
        rw [volume_preserving_toEuclid1.map_eq]
    _ = ∫ t in S, f (toEuclid1 t) := by
        rw [measurableEmbedding_toEuclid1.setIntegral_map f (toEuclid1 '' S),
          preimage_image_eq S measurableEmbedding_toEuclid1.injective]
private lemma volume_image_toEuclid1 (S : Set ℝ) : volume (toEuclid1 '' S) = volume S := by
  conv_lhs => rw [← volume_preserving_toEuclid1.map_eq]
  rw [measurableEmbedding_toEuclid1.map_apply,
    preimage_image_eq S measurableEmbedding_toEuclid1.injective]

private lemma integrable_rpow_mul_exp_neg_rpow_real {p lam q : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (hq : 0 ≤ q) :
    Integrable (fun t : ℝ ↦ Real.exp (-lam * |t| ^ p) * |t| ^ q) volume := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((q + 2) / p)
  have hkp : q + 2 ≤ (k : ℝ) * p := (div_le_iff₀ hp).1 hk
  set C₀ : ℝ := 2 + 2 * (1 / lam) ^ k * (k.factorial : ℝ)
  refine (integrable_inv_one_add_sq.const_mul C₀).mono'
    (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le))).mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr hq)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg t) q)),
    ← one_div, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  have hpow_le : |t| ^ q * (1 + t ^ 2) ≤ 2 + 2 * (|t| ^ p) ^ k := by
    rw [mul_add, mul_one, show t ^ 2 = |t| ^ (2 : ℝ) by norm_cast; exact (sq_abs t).symm,
      ← Real.rpow_add' (abs_nonneg t) (by linarith)]
    rcases le_total |t| 1 with hle1 | hge1
    · have := Real.rpow_le_one (abs_nonneg t) hle1 hq
      have := Real.rpow_le_one (abs_nonneg t) hle1 (by linarith : 0 ≤ q + 2)
      linarith [mul_nonneg zero_le_two (pow_nonneg (Real.rpow_nonneg (abs_nonneg t) p) k)]
    · have hk_pow : |t| ^ ((k : ℝ) * p) = (|t| ^ p) ^ k := by
        rw [mul_comm, Real.rpow_mul (abs_nonneg t), Real.rpow_natCast]
      linarith [hk_pow ▸ Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : q ≤ (k : ℝ) * p),
        hk_pow ▸ Real.rpow_le_rpow_of_exponent_le hge1 hkp]
  have hexp_fact :
      (|t| ^ p) ^ k ≤ (1 / lam) ^ k * (k.factorial : ℝ) * Real.exp (lam * |t| ^ p) := by
    have hf1 := (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))).1
      (Real.pow_div_factorial_le_exp (lam * |t| ^ p) (by positivity) k)
    calc (|t| ^ p) ^ k = (1 / lam) ^ k * (lam * |t| ^ p) ^ k := by
          rw [← mul_pow, one_div, inv_mul_cancel_left₀ hlam.ne']
      _ ≤ (1 / lam) ^ k * (Real.exp (lam * |t| ^ p) * (k.factorial : ℝ)) := by gcongr
      _ = (1 / lam) ^ k * (k.factorial : ℝ) * Real.exp (lam * |t| ^ p) := by ring
  have hexp1 : Real.exp (-lam * |t| ^ p) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam.le) (Real.rpow_nonneg (abs_nonneg t) p))
  have hexp_inv : Real.exp (-lam * |t| ^ p) * Real.exp (lam * |t| ^ p) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-lam * |t| ^ p) * |t| ^ q * (1 + t ^ 2)
      = Real.exp (-lam * |t| ^ p) * (|t| ^ q * (1 + t ^ 2)) := by ring
    _ ≤ Real.exp (-lam * |t| ^ p) * (2 + 2 * (|t| ^ p) ^ k) :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ ≤ Real.exp (-lam * |t| ^ p) *
          (2 + 2 * ((1 / lam) ^ k * (k.factorial : ℝ) * Real.exp (lam * |t| ^ p))) := by gcongr
    _ = 2 * Real.exp (-lam * |t| ^ p) + 2 * (1 / lam) ^ k * (k.factorial : ℝ) := by
          linear_combination (2 * (1 / lam) ^ k * (k.factorial : ℝ)) * hexp_inv
    _ ≤ C₀ := by dsimp [C₀]; linarith [hexp1]

/-- For `p > 0` and `lam > 0`, there exists `C > 0` normalizing `generalizedExpKernel p lam C`
so that `KernelProperties (generalizedExpKernel p lam C)` holds
(`\label{ex:generalized_exponential}`). -/
theorem exists_generalizedExpKernel_normalized {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    ∃ C > 0, KernelProperties (generalizedExpKernel p lam C) := by
  let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Real.exp (-lam * ‖z‖ ^ p)
  have hf₀_cont : Continuous f₀ := Real.continuous_exp.comp
    (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hp.le))
  have hf₀_int : Integrable f₀ volume := by
    rw [integrable_euclid1_iff]; simpa [f₀, norm_toEuclid1] using
      integrable_rpow_mul_exp_neg_rpow_real hp hlam le_rfl
  have hf₀_pos : 0 < ∫ z, f₀ z := by
    rw [integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le) hf₀_int]
    exact IsOpen.measure_pos volume hf₀_cont.isOpen_support ⟨0, by simp [hp.ne']⟩
  refine ⟨(∫ z, f₀ z)⁻¹, inv_pos.2 hf₀_pos, hf₀_cont.const_mul _,
    ⟨fun z ↦ mul_nonneg (inv_nonneg.2 hf₀_pos.le) (Real.exp_pos _).le, by
      simp only [generalizedExpKernel_apply, norm_zero, Real.zero_rpow hp.ne', mul_zero,
        Real.exp_zero, mul_one, inv_pos]; exact hf₀_pos⟩,
    fun z ↦ by simp [norm_neg], ⟨hf₀_int.const_mul _, by
      simp only [generalizedExpKernel_apply]; change ∫ z, (∫ w, f₀ w)⁻¹ * f₀ z = 1
      rw [integral_const_mul, inv_mul_cancel₀ hf₀_pos.ne']⟩, ?_⟩
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ f₀ z * ‖z‖ ^ 2) volume := by
    rw [integrable_euclid1_iff]; simpa [f₀, norm_toEuclid1, sq_abs] using
      integrable_rpow_mul_exp_neg_rpow_real hp hlam (by norm_num : (0 : ℝ) ≤ 2)
  rw [show (fun z ↦ generalizedExpKernel p lam (∫ z, f₀ z)⁻¹ z * ‖z‖ ^ 2) =
    fun z ↦ (∫ z, f₀ z)⁻¹ * (f₀ z * ‖z‖ ^ 2) by ext z; dsimp [f₀]; ring]; exact h2.const_mul _

private lemma ball_zero_euclid1_eq {L : ℝ} :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) L = toEuclid1 '' Set.Ioo (-L) L := by
  ext x; simp only [Metric.mem_ball, dist_zero_right, norm_euclid1_eq, abs_lt, mem_image, mem_Ioo]
  exact ⟨fun hx ↦ ⟨x 0, hx, toEuclid1_coord0 x⟩, fun ⟨t, ht, h⟩ ↦ h ▸ ht⟩

private lemma isBoundedOpenDomain_ball_zero {n : ℕ} {L : ℝ} (hL : 0 < L) :
    IsBoundedOpenDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) L) :=
  ⟨Metric.isOpen_ball, Metric.isBounded_ball, ⟨0, Metric.mem_ball_self hL⟩⟩

private lemma continuous_exp_neg_rpow_abs {p lam C : ℝ} (hp : 0 < p) :
    Continuous (fun t : ℝ ↦ C * Real.exp (-lam * |t| ^ p)) :=
  (Real.continuous_exp.comp (continuous_const.mul
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le))).const_mul C

private lemma minLocalPotential_generalizedExp_ball {p lam C L : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (hC : 0 < C) (hL : 0 < L)
    (hJc : Continuous (generalizedExpKernel p lam C)) :
    minLocalPotential (generalizedExpKernel p lam C)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) L) =
      ∫ z in (0 : ℝ)..(2 * L), C * Real.exp (-lam * |z| ^ p) := by
  let J := generalizedExpKernel p lam C; let J₁ : ℝ → ℝ := fun t ↦ C * Real.exp (-lam * |t| ^ p)
  have hΩ := isBoundedOpenDomain_ball_zero (n := 1) hL
  have hJ₁_cont : Continuous J₁ := continuous_exp_neg_rpow_abs hp
  have hJ₁_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → J₁ b ≤ J₁ a := fun a b ha hab ↦ by
    dsimp [J₁]; rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonpos_left (Real.rpow_le_rpow ha hab hp.le) (neg_nonpos.2 hlam.le))) hC.le
  have hloc (x₀ : ℝ) : localPotential J (Metric.ball 0 L) (toEuclid1 x₀) =
      ∫ y in (-L)..L, J₁ (x₀ - y) := by
    rw [localPotential_def, ball_zero_euclid1_eq, setIntegral_euclid1,
      intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    have hsub : toEuclid1 x₀ - toEuclid1 y = toEuclid1 (x₀ - y) := by ext i; fin_cases i; rfl
    simp [J, J₁, hsub, norm_toEuclid1]
  have hL_mem : toEuclid1 L ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) L) := by
    rw [closure_ball _ hL.ne', Metric.mem_closedBall, dist_zero_right,
      norm_toEuclid1, abs_of_pos hL]
  refine le_antisymm ((minLocalPotential_le_localPotential hΩ hJc hL_mem).trans_eq ?_) ?_
  · rw [hloc L, intervalIntegral.integral_comp_sub_left J₁ L]
    simp only [sub_neg_eq_add, sub_self, two_mul, J₁]
  obtain ⟨x, hx, hmin⟩ := exists_mem_closure_localPotential_eq_min hΩ hJc
  rw [← hmin, ← toEuclid1_coord0 x, hloc (x 0)]
  rw [closure_ball _ hL.ne', Metric.mem_closedBall, dist_zero_right, norm_euclid1_eq] at hx
  obtain ⟨hxL, hxU⟩ := abs_le.1 hx
  rw [show ∫ y in (-L)..L, J₁ (x 0 - y) = ∫ z in (x 0 - L)..(x 0 + L), J₁ z by
      rw [intervalIntegral.integral_comp_sub_left J₁ (x 0)]; ring_nf,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hJ₁_cont.intervalIntegrable (x 0 - L) 0) (hJ₁_cont.intervalIntegrable 0 (x 0 + L)),
    show ∫ z in (x 0 - L)..0, J₁ z = ∫ z in (0 : ℝ)..(L - x 0), J₁ z by
      simpa [J₁, abs_neg] using intervalIntegral.integral_comp_neg J₁ (a := x 0 - L) (b := 0),
    (intervalIntegral.integral_add_adjacent_intervals (hJ₁_cont.intervalIntegrable 0 (L + x 0))
      (hJ₁_cont.intervalIntegrable (L + x 0) (2 * L))).symm,
    add_comm (∫ z in (0 : ℝ)..(L - x 0), J₁ z), show x 0 + L = L + x 0 by ring]
  have htail : ∫ z in (L + x 0)..(2 * L), J₁ z ≤ ∫ z in (0 : ℝ)..(L - x 0), J₁ z := by
    rw [show ∫ z in (L + x 0)..(2 * L), J₁ z = ∫ w in (0 : ℝ)..(L - x 0), J₁ (w + (L + x 0)) by
      simpa [sub_add_cancel, add_comm, add_left_comm, two_mul] using
        (intervalIntegral.integral_comp_add_right J₁ (L + x 0) (a := 0) (b := L - x 0)).symm]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((hJ₁_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (L - x 0))
      (hJ₁_cont.intervalIntegrable 0 (L - x 0)) fun w hw ↦
        hJ₁_anti w (w + (L + x 0)) hw.1 (by linarith)
  linarith

private lemma crossIntegral_generalizedExp_eq {p lam C L : ℝ} (hp : 0 < p) (hL : 0 < L) :
    let J := generalizedExpKernel p lam C; let J₁ : ℝ → ℝ := fun t ↦ C * Real.exp (-lam * |t| ^ p)
    let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := toEuclid1 '' Set.Ioc (-L) 0
    let Ω₂ : Set (EuclideanSpace ℝ (Fin 1)) := toEuclid1 '' Set.Ioo 0 L
    ∫ q in Ω₁ ×ˢ Ω₂, J (q.1 - q.2) =
      (∫ z in (0 : ℝ)..L, z * J₁ z) + ∫ z in L..(2 * L), (2 * L - z) * J₁ z := by
  intro J J₁ Ω₁ Ω₂; have hJ₁_cont : Continuous J₁ := continuous_exp_neg_rpow_abs hp
  let emb2 := Prod.map toEuclid1 toEuclid1
  have hemb2 : MeasurableEmbedding emb2 :=
    measurableEmbedding_toEuclid1.prodMap measurableEmbedding_toEuclid1
  have hmp2 : MeasurePreserving emb2 (volume.prod volume) volume := by
    rw [Measure.volume_eq_prod]; exact volume_preserving_toEuclid1.prod volume_preserving_toEuclid1
  have himg : emb2 '' (Set.Ioc (-L) 0 ×ˢ Set.Ioo 0 L) = Ω₁ ×ˢ Ω₂ := by
    ext ⟨u, v⟩; simp only [emb2, Prod.map, mem_image, mem_prod, Ω₁, Ω₂]
    exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩ ↦ let ⟨h1, h2⟩ := Prod.mk.inj h; ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩,
      fun ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ ↦ ⟨(a, b), ⟨ha, hb⟩, Prod.ext hae hbe⟩⟩
  have h1 : ∫ q in Ω₁ ×ˢ Ω₂, J (q.1 - q.2) =
      ∫ x in Set.Ioo (-L) 0, ∫ y in Set.Ioo 0 L, J₁ (y - x) := by
    have hc1 : Continuous toEuclid1 :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
    have hcont_diff : Continuous (fun q : ℝ × ℝ ↦ J ((emb2 q).1 - (emb2 q).2)) :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.rpow_const fun _ ↦ Or.inr hp.le))).const_mul C).comp
          ((hc1.comp continuous_fst).sub (hc1.comp continuous_snd))
    have hint_prod : IntegrableOn (fun q : ℝ × ℝ ↦ J ((emb2 q).1 - (emb2 q).2))
        (Set.Ioc (-L) 0 ×ˢ Set.Ioo 0 L) (volume.prod volume) :=
      (hcont_diff.continuousOn.integrableOn_compact
        ((isCompact_Icc : IsCompact (Set.Icc (-L) (0 : ℝ))).prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
    rw [← himg]; conv_lhs => rw [← hmp2.map_eq]
    rw [hemb2.setIntegral_map _ (emb2 '' _), preimage_image_eq _ hemb2.injective,
      ← Measure.prod_restrict, integral_prod _ (by rwa [Measure.prod_restrict]),
      setIntegral_congr_set (Ioo_ae_eq_Ioc : Set.Ioo (-L) (0 : ℝ) =ᵐ[volume] Set.Ioc (-L) 0)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
      setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    have hsub : toEuclid1 x - toEuclid1 y = toEuclid1 (x - y) := by ext i; fin_cases i; rfl
    simp [emb2, J, J₁, hsub, norm_toEuclid1, abs_sub_comm]
  rw [h1]; let T : Set (ℝ × ℝ) := { q | -L < q.1 ∧ q.1 < 0 ∧ -q.1 < q.2 ∧ q.2 < L - q.1 }
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_fst.neg measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))))
  have hT_int : Integrable (T.indicator (fun q : ℝ × ℝ ↦ J₁ q.2)) (volume.prod volume) :=
    (integrable_indicator_iff hT_meas).2
      (((hJ₁_cont.comp continuous_snd).continuousOn.integrableOn_compact
        ((isCompact_Icc : IsCompact (Set.Icc (-L) (0 : ℝ))).prod
          (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * L))))).mono_set
        (fun ⟨x, z⟩ ⟨hx1, hx2, hz1, hz2⟩ ↦ ⟨⟨hx1.le, hx2.le⟩, ⟨by linarith, by linarith⟩⟩))
  have hT_lhs : ∫ x in Set.Ioo (-L) 0, ∫ y in Set.Ioo 0 L, J₁ (y - x) =
      ∫ q in T, J₁ q.2 ∂(volume.prod volume) := by
    rw [← integral_indicator hT_meas, MeasureTheory.integral_prod _ hT_int]
    have hsplit : ∫ x, ∫ z, T.indicator (fun q : ℝ × ℝ ↦ J₁ q.2) (x, z) =
        ∫ x in Set.Ioo (-L) 0, ∫ z, T.indicator (fun q : ℝ × ℝ ↦ J₁ q.2) (x, z) := by
      rw [← integral_indicator measurableSet_Ioo]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioo (-L) 0
      · simp [hx]
      · have hx' : x ∉ Set.Ioo (-L) 0 := hx; simp only [mem_Ioo, not_and, not_lt] at hx
        simp [hx', fun z ↦ show T.indicator (fun q : ℝ × ℝ ↦ J₁ q.2) (x, z) = 0 by
          simp only [indicator_apply, ite_eq_right_iff]
          exact fun ⟨hx1, hx2, _⟩ ↦ absurd hx2 (not_lt.2 (hx hx1))]
    rw [hsplit]; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_comp_sub_right J₁ x, show (0 : ℝ) - x = -x by ring,
      intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hmem : (x, z) ∈ T ↔ z ∈ Set.Ioo (-x) (L - x) := by simp [T, hx.1, hx.2]
    by_cases hz : z ∈ Set.Ioo (-x) (L - x) <;> simp [hz, hmem]
  rw [hT_lhs, ← integral_indicator hT_meas, MeasureTheory.integral_prod_symm _ hT_int]
  have hunion : Set.Ioo 0 L ∪ Set.Ioo L (2 * L) =ᵐ[volume] Set.Ioo 0 (2 * L) := ae_eq_set.2
    ⟨by rw [sdiff_eq_empty.2 (union_subset (Ioo_subset_Ioo_right (by linarith))
        (Ioo_subset_Ioo_left hL.le))]; simp,
     measure_mono_null (fun z ⟨⟨h1, h2⟩, h3⟩ ↦ by
       simp only [mem_union, mem_Ioo, not_or] at h3
       by_contra hne
       rcases lt_or_gt_of_ne hne with hlt | hgt <;> [exact h3.1 ⟨h1, hlt⟩; exact h3.2 ⟨hgt, h2⟩])
       (measure_singleton L)⟩
  have h0_out : ∀ z ∉ Set.Ioo 0 (2 * L), ∫ x, T.indicator (fun q : ℝ × ℝ ↦ J₁ q.2) (x, z) = 0 := by
    intro z hz; simp only [mem_Ioo, not_and, not_lt] at hz
    simp [fun x ↦ show T.indicator (fun q : ℝ × ℝ ↦ J₁ q.2) (x, z) = 0 by
      simp only [indicator_apply, ite_eq_right_iff]; exact fun ⟨_, _, _, hz2⟩ ↦
        absurd hz2 (not_lt.2 (le_trans (by linarith [hz (by linarith)]) (by linarith)))]
  have hfib : Integrable (fun z ↦ ∫ x, T.indicator (fun r : ℝ × ℝ ↦ J₁ r.2) (x, z)) volume :=
    hT_int.integral_prod_right
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0_out, ← setIntegral_congr_set hunion,
    setIntegral_union (disjoint_left.2 fun _ h1 h2 ↦
      lt_asymm (Set.mem_Ioo.1 h1).2 (Set.mem_Ioo.1 h2).1)
      measurableSet_Ioo hfib.integrableOn hfib.integrableOn,
    intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Set.Ioo (0 : ℝ) L =ᵐ[volume] Set.Ioc 0 L),
    ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Set.Ioo L (2 * L) =ᵐ[volume] Set.Ioc L (2 * L))]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun (z : ℝ) hz ↦ ?_
    rw [show (fun x ↦ T.indicator (fun r : ℝ × ℝ ↦ J₁ r.2) (x, z)) =
        (Set.Ioo (-z) 0).indicator (fun _ ↦ J₁ z) by
          ext x; by_cases hx : x ∈ Set.Ioo (-z) 0 <;> simp [hx, T] <;> grind,
      integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [hz.1])]; ring
  · refine setIntegral_congr_fun measurableSet_Ioo fun (z : ℝ) hz ↦ ?_
    rw [show (fun x ↦ T.indicator (fun r : ℝ × ℝ ↦ J₁ r.2) (x, z)) =
        (Set.Ioo (-L) (L - z)).indicator (fun _ ↦ J₁ z) by
          ext x; by_cases hx : x ∈ Set.Ioo (-L) (L - z) <;> simp [hx, T] <;> grind,
      integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [hz.2])]; ring

private lemma domainProperties1_ball_split {J : EuclideanSpace ℝ (Fin 1) → ℝ} {L : ℝ} (hL : 0 < L)
    (hgap : (2 / L) * ∫ q in (toEuclid1 '' Set.Ioc (-L) 0) ×ˢ (toEuclid1 '' Set.Ioo 0 L),
      J (q.1 - q.2) < minLocalPotential J (Metric.ball 0 L)) :
    DomainProperties1 J (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) L) := by
  refine ⟨isBoundedOpenDomain_ball_zero hL, toEuclid1 '' Set.Ioc (-L) 0,
    toEuclid1 '' Set.Ioo 0 L, measurableEmbedding_toEuclid1.measurableSet_image.2 measurableSet_Ioc,
    measurableEmbedding_toEuclid1.measurableSet_image.2 measurableSet_Ioo, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    linarith [ha.2, hb.1, measurableEmbedding_toEuclid1.injective h]
  · rw [← image_union, Ioc_union_Ioo_eq_Ioo (by linarith) hL, ball_zero_euclid1_eq]
  · rw [volume_image_toEuclid1, volume_image_toEuclid1, Real.volume_Ioc, Real.volume_Ioo]; ring_nf
  · conv_lhs => rw [ball_zero_euclid1_eq]
    rw [Measure.real, volume_image_toEuclid1, ← Measure.real,
      Real.volume_real_Ioo_of_le (by linarith), show 4 / (L - -L) = 2 / L by ring]; exact hgap

/-- For `0 < p ≤ 1`, `generalizedExpKernel p lam C` satisfies `DomainProperties1` on `(-L, L)` for
every domain half-length `L > 0` and rate `lam > 0` (`\label{ex:generalized_exponential}`). -/
theorem generalizedExp_domainProperties1_of_le_one {p lam C L : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hlam : 0 < lam) (hC : 0 < C) (hL : 0 < L)
    (hJ : KernelProperties (generalizedExpKernel p lam C)) :
    DomainProperties1 (generalizedExpKernel p lam C)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) L) := by
  apply domainProperties1_ball_split hL
  rw [minLocalPotential_generalizedExp_ball hp hlam hC hL hJ.continuous,
    crossIntegral_generalizedExp_eq hp hL]
  let J₁ : ℝ → ℝ := fun t ↦ C * Real.exp (-lam * |t| ^ p)
  let F : ℝ → ℝ := fun u ↦ J₁ u + J₁ (2 * L - u)
  have hJ₁_cont : Continuous J₁ := continuous_exp_neg_rpow_abs hp
  have hJ₁_sub_cont : Continuous (fun u ↦ J₁ (2 * L - u)) :=
    hJ₁_cont.comp (continuous_const.sub continuous_id)
  have hF_cont : Continuous F := hJ₁_cont.add hJ₁_sub_cont
  have h1 : (∫ z in (0 : ℝ)..(2 * L), J₁ z) -
      (2 / L) * ((∫ z in (0 : ℝ)..L, z * J₁ z) + ∫ z in L..(2 * L), (2 * L - z) * J₁ z) =
      ∫ u in (0 : ℝ)..L, (1 - 2 * u / L) * F u := by
    have hlin (f : ℝ → ℝ) (hf : Continuous f) : (∫ u in (0 : ℝ)..L, (1 - 2 * u / L) * f u) =
        (∫ u in (0 : ℝ)..L, f u) - (2 / L) * ∫ u in (0 : ℝ)..L, u * f u := by
      have hc : Continuous (fun u : ℝ ↦ (2 / L) * (u * f u)) :=
        continuous_const.mul (continuous_id.mul hf)
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hf.intervalIntegrable 0 L) (hc.intervalIntegrable 0 L)]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    have hw : Continuous (fun u : ℝ ↦ 1 - 2 * u / L) :=
      continuous_const.sub ((continuous_const.mul continuous_id).div_const L)
    have hF_int : ∫ u in (0 : ℝ)..L, (1 - 2 * u / L) * F u =
        (∫ u in (0 : ℝ)..L, (1 - 2 * u / L) * J₁ u) +
          ∫ u in (0 : ℝ)..L, (1 - 2 * u / L) * J₁ (2 * L - u) := by
      rw [show (fun u ↦ (1 - 2 * u / L) * F u) =
          (fun u ↦ (1 - 2 * u / L) * J₁ u + (1 - 2 * u / L) * J₁ (2 * L - u)) by
        ext u; dsimp [F]; ring]
      exact intervalIntegral.integral_add ((hw.mul hJ₁_cont).intervalIntegrable 0 L)
        ((hw.mul hJ₁_sub_cont).intervalIntegrable 0 L)
    rw [hF_int, hlin J₁ hJ₁_cont, hlin (fun u ↦ J₁ (2 * L - u)) hJ₁_sub_cont,
      ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hJ₁_cont.intervalIntegrable (0 : ℝ) L) (hJ₁_cont.intervalIntegrable L (2 * L)),
      show ∫ z in L..(2 * L), J₁ z = ∫ u in (0 : ℝ)..L, J₁ (2 * L - u) by simp [two_mul],
      show ∫ z in L..(2 * L), (2 * L - z) * J₁ z = ∫ u in (0 : ℝ)..L, u * J₁ (2 * L - u) by
        simpa [two_mul, sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
          (fun z ↦ (2 * L - z) * J₁ z) (2 * L) (a := 0) (b := L)).symm]; ring
  have h2 : ∫ u in (0 : ℝ)..L, (1 - 2 * u / L) * F u =
      ∫ t in (0 : ℝ)..(L / 2), (2 * t / L) * (F (L / 2 - t) - F (L / 2 + t)) := by
    let g : ℝ → ℝ := fun u ↦ (1 - 2 * u / L) * F u; have hg_cont : Continuous g :=
      (continuous_const.sub ((continuous_const.mul continuous_id).div_const L)).mul hF_cont
    have hg_sub : Continuous (fun t ↦ g (L / 2 - t)) :=
      hg_cont.comp (continuous_const.sub continuous_id)
    have hg_add : Continuous (fun t ↦ g (L / 2 + t)) :=
      hg_cont.comp (continuous_const.add continuous_id)
    have hshift : ∫ u in (0 : ℝ)..L, g u = ∫ t in (-L / 2)..(L / 2), g (L / 2 - t) := by
      have h := intervalIntegral.integral_comp_sub_left g (L / 2) (a := -L / 2) (b := L / 2)
      rw [show L / 2 - -L / 2 = L by ring, sub_self] at h; exact h.symm
    have hneg : ∫ t in (-L / 2)..0, g (L / 2 - t) = ∫ t in (0 : ℝ)..(L / 2), g (L / 2 + t) := by
      have h := intervalIntegral.integral_comp_neg (fun t ↦ g (L / 2 - t)) (a := 0) (b := L / 2)
      rw [neg_zero, show -(L / 2) = -L / 2 by ring] at h; simpa [sub_neg_eq_add] using h.symm
    rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
        (hg_sub.intervalIntegrable (-L / 2) 0) (hg_sub.intervalIntegrable 0 (L / 2)),
      hneg, ← intervalIntegral.integral_add
        (hg_add.intervalIntegrable 0 (L / 2)) (hg_sub.intervalIntegrable 0 (L / 2))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp [g]
    rw [show 1 - 2 * (L / 2 + t) / L = -(2 * t / L) by field_simp; ring,
      show 1 - 2 * (L / 2 - t) / L = 2 * t / L by field_simp; ring]; ring
  have hF_anti : StrictAntiOn F (Set.Icc 0 L) := by
    let h : ℝ → ℝ := fun w ↦ w ^ (p - 1) * Real.exp (-lam * w ^ p)
    have hh_anti : StrictAntiOn h (Set.Ioi 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
        ((continuousOn_id.rpow_const fun _ hw ↦ Or.inl (ne_of_gt hw)).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_id.rpow_const fun _ ↦ Or.inr hp.le))).continuousOn) fun w hw ↦ ?_
      rw [interior_Ioi] at hw
      change deriv ((fun x : ℝ ↦ x ^ (p - 1)) * fun x : ℝ ↦ Real.exp (-lam * x ^ p)) w < 0
      rw [((Real.hasDerivAt_rpow_const (Or.inl hw.ne')).mul
        (((Real.hasDerivAt_rpow_const (Or.inl hw.ne')).const_mul (-lam)).exp)).deriv]
      have hpow_eq : w ^ (p - 1) * w ^ (p - 1) = w ^ (p - 1 - 1) * w ^ p := by
        rw [← Real.rpow_add hw, ← Real.rpow_add hw]; ring_nf
      rw [show (p - 1) * w ^ (p - 1 - 1) * Real.exp (-lam * w ^ p) +
          w ^ (p - 1) * (Real.exp (-lam * w ^ p) * (-lam * (p * w ^ (p - 1)))) =
          w ^ (p - 1 - 1) * Real.exp (-lam * w ^ p) * ((p - 1) - lam * p * w ^ p) by
          linear_combination -lam * p * Real.exp (-lam * w ^ p) * hpow_eq]
      exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hw _) (Real.exp_pos _))
        (by linarith [hp1, mul_pos (mul_pos hlam hp) (Real.rpow_pos_of_pos hw p)])
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 L) hF_cont.continuousOn fun z hz ↦ ?_
    rw [interior_Icc] at hz
    have hJ₁_deriv (w : ℝ) (hw : 0 < w) : HasDerivAt J₁ (-C * lam * p * h w) w := by
      have hd : HasDerivAt (fun x : ℝ ↦ C * Real.exp (-lam * x ^ p))
          (C * (Real.exp (-lam * w ^ p) * (-lam * (p * w ^ (p - 1))))) w :=
        (((Real.hasDerivAt_rpow_const (Or.inl hw.ne')).const_mul (-lam)).exp).const_mul C
      rw [show C * (Real.exp (-lam * w ^ p) * (-lam * (p * w ^ (p - 1)))) =
          -C * lam * p * h w by dsimp [h]; ring] at hd
      exact hd.congr_of_eventuallyEq
        ((eventually_gt_nhds hw).mono fun x hx ↦ by dsimp [J₁]; rw [abs_of_pos hx])
    have hdF : HasDerivAt F (C * lam * p * (h (2 * L - z) - h z)) z := by
      have h2L : HasDerivAt (fun u ↦ J₁ (2 * L - u)) (-(-C * lam * p * h (2 * L - z))) z := by
        simpa [Function.comp_def] using (hJ₁_deriv (2 * L - z) (by linarith [hz.2])).comp z
          ((hasDerivAt_id z).const_sub (2 * L))
      convert (hJ₁_deriv z hz.1).fun_add h2L using 1; ring
    rw [hdF.deriv]; exact mul_neg_of_pos_of_neg (by positivity)
      (sub_neg.2 (hh_anti hz.1 (show 0 < 2 * L - z by linarith [hz.2])
        (show z < 2 * L - z by linarith [hz.2])))
  have hint_pos : 0 < ∫ t in (0 : ℝ)..(L / 2), (2 * t / L) * (F (L / 2 - t) - F (L / 2 + t)) :=
    intervalIntegral.integral_pos (by linarith)
      (((continuous_const.mul continuous_id).div_const L).mul
        ((hF_cont.comp (continuous_const.sub continuous_id)).sub
          (hF_cont.comp (continuous_const.add continuous_id)))).continuousOn
      (fun t ht ↦ mul_nonneg (div_nonneg (mul_nonneg zero_le_two ht.1.le) hL.le) (sub_nonneg.2
        (hF_anti.antitoneOn ⟨by linarith [ht.2], by linarith [ht.1]⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1]))))
      ⟨L / 4, ⟨by linarith, by linarith⟩,
        mul_pos (div_pos (mul_pos zero_lt_two (div_pos hL (by norm_num))) hL)
          (sub_pos.2 (hF_anti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)))⟩
  linarith

private lemma integral_Ioi_eq_half_of_even {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hg_even : ∀ t, g (-t) = g t) : ∫ t in Set.Ioi (0 : ℝ), g t = (1 / 2) * ∫ t : ℝ, g t := by
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hg_int
  have hneg : ∫ t in (Set.Ioi (0 : ℝ))ᶜ, g t = ∫ t in Set.Ioi (0 : ℝ), g t := by
    rw [compl_Ioi, ← setIntegral_congr_set Iio_ae_eq_Iic,
      show Set.Iio (0 : ℝ) = Neg.neg ⁻¹' Set.Ioi 0 by ext t; simp,
      setIntegral_congr_fun (measurableSet_Ioi.preimage measurable_neg) fun t _ ↦ (hg_even t).symm]
    exact (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Ioi 0)
  rw [hneg] at hsplit; linarith

/-- For `1 < p`, there exists a threshold `η₀ > 0` such that `generalizedExpKernel p lam C`
satisfies `DomainProperties1` on `(-L, L)` whenever `η₀ < L * lam ^ (1 / p)`
(`\label{ex:generalized_exponential}`). -/
theorem generalizedExp_domainProperties1_of_one_lt {p : ℝ} (hp : 1 < p) :
    ∃ η₀ > 0, ∀ {lam C L : ℝ}, 0 < lam → 0 < C → 0 < L →
      KernelProperties (generalizedExpKernel p lam C) →
      η₀ < L * lam ^ (1 / p) →
      DomainProperties1 (generalizedExpKernel p lam C)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) L) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp; let Jtilde : ℝ → ℝ := fun u ↦ Real.exp (-|u| ^ p)
  have hJt_cont : Continuous Jtilde :=
    Real.continuous_exp.comp (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).neg
  have hJt_int : Integrable Jtilde volume := by
    simpa [Jtilde] using integrable_rpow_mul_exp_neg_rpow_real hp_pos zero_lt_one le_rfl
  have hJt_pos : 0 < ∫ u : ℝ, Jtilde u := by
    rw [integral_pos_iff_support_of_nonneg (fun u ↦ (Real.exp_pos _).le) hJt_int]
    exact IsOpen.measure_pos volume hJt_cont.isOpen_support
      ⟨0, by change Real.exp (-|(0 : ℝ)| ^ p) ≠ 0; simp [hp_pos.ne']⟩
  have hJt_abs_int : Integrable (fun u : ℝ ↦ Jtilde u * |u|) volume := by
    simpa [Jtilde] using integrable_rpow_mul_exp_neg_rpow_real hp_pos zero_lt_one zero_le_one
  set Itilde : ℝ := ∫ u : ℝ, Jtilde u; set mtilde₁ : ℝ := (∫ u : ℝ, Jtilde u * |u|) / Itilde
  have hlim_half : Tendsto (fun R : ℝ ↦ (∫ u in (0 : ℝ)..(2 * R), Jtilde u) / Itilde)
      atTop (𝓝 (1 / 2)) := by
    have hIoi := ((intervalIntegral_tendsto_integral_Ioi 0 hJt_int.integrableOn tendsto_id).comp
      (tendsto_id.const_mul_atTop two_pos)).div_const Itilde
    rw [integral_Ioi_eq_half_of_even hJt_int (fun t ↦ by simp [Jtilde, abs_neg])] at hIoi
    rwa [show (1 / 2 : ℝ) * (∫ u : ℝ, Jtilde u) / Itilde = 1 / 2 by
      dsimp [Itilde]; rw [mul_div_assoc, div_self hJt_pos.ne', mul_one]] at hIoi
  have hsub_lim : Tendsto (fun R : ℝ ↦ (∫ u in (0 : ℝ)..(2 * R), Jtilde u) / Itilde -
      mtilde₁ / R) atTop (𝓝 (1 / 2)) := by
    simpa [sub_zero] using hlim_half.sub ((tendsto_const_nhds (x := mtilde₁)).div_atTop tendsto_id)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hsub_lim).1 0 (by norm_num))
  refine ⟨max R₀ 1, by positivity, fun {lam C L} hlam hC hL hJ hη ↦ ?_⟩
  apply domainProperties1_ball_split hL
  rw [minLocalPotential_generalizedExp_ball hp_pos hlam hC hL hJ.continuous,
    crossIntegral_generalizedExp_eq hp_pos hL]
  let J₁ : ℝ → ℝ := fun t ↦ C * Real.exp (-lam * |t| ^ p); let s : ℝ := lam ^ (1 / p)
  have hs : 0 < s := Real.rpow_pos_of_pos hlam _; have hsp : s ^ p = lam := by
    dsimp [s]; rw [← Real.rpow_mul hlam.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hJ₁_scale (t : ℝ) : J₁ (s⁻¹ * t) = C * Jtilde t := by
    dsimp [J₁, Jtilde]; rw [abs_mul, abs_inv, abs_of_pos hs,
      Real.mul_rpow (inv_nonneg.2 hs.le) (abs_nonneg t), Real.inv_rpow hs.le, hsp,
      neg_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  have hC_rel : C * s⁻¹ = Itilde⁻¹ := by
    have h1 := hJ.integral_eq_one
    rw [integral_euclid1] at h1; simp only [generalizedExpKernel_apply, norm_toEuclid1] at h1
    have hsub := Measure.integral_comp_mul_left (fun t : ℝ ↦ J₁ t) s⁻¹
    simp only [hJ₁_scale, integral_const_mul, inv_inv, abs_of_pos hs, smul_eq_mul] at hsub
    rw [show ∫ t : ℝ, J₁ t = C * s⁻¹ * Itilde by
      rw [← mul_right_inj' hs.ne', ← hsub]; dsimp [Itilde]; field_simp] at h1
    exact eq_inv_of_mul_eq_one_left h1
  set η : ℝ := L * s
  have hlhs : ∫ z in (0 : ℝ)..(2 * L), J₁ z = (∫ u in (0 : ℝ)..(2 * η), Jtilde u) / Itilde := by
    have h1 := intervalIntegral.integral_comp_mul_left (fun t ↦ J₁ (s⁻¹ * t)) hs.ne'
      (a := 0) (b := 2 * L)
    rw [show (fun x : ℝ ↦ J₁ (s⁻¹ * (s * x))) = J₁ by
      ext x; rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul], mul_zero] at h1
    simp only [hJ₁_scale, intervalIntegral.integral_const_mul, smul_eq_mul] at h1
    rw [h1, show s * (2 * L) = 2 * η by dsimp [η]; ring,
      show s⁻¹ * (C * ∫ u in (0 : ℝ)..(2 * η), Jtilde u) =
        (C * s⁻¹) * ∫ u in (0 : ℝ)..(2 * η), Jtilde u by ring,
      hC_rel, div_eq_inv_mul, mul_comm]
  have hJ₁_int_abs : Integrable (fun z : ℝ ↦ J₁ z * |z|) volume := by
    convert (integrable_rpow_mul_exp_neg_rpow_real hp_pos hlam zero_le_one).const_mul C using 1
    ext z; dsimp [J₁]; simp only [Real.rpow_one]; ring
  have hcross_le : (2 / L) * ((∫ z in (0 : ℝ)..L, z * J₁ z) +
      ∫ z in L..(2 * L), (2 * L - z) * J₁ z) ≤ mtilde₁ / η := by
    have hJ₁_mul_cont : Continuous (fun z : ℝ ↦ z * J₁ z) :=
      continuous_id.mul (continuous_exp_neg_rpow_abs hp_pos)
    have h2L_le : ∫ z in L..(2 * L), (2 * L - z) * J₁ z ≤ ∫ z in L..(2 * L), z * J₁ z :=
      intervalIntegral.integral_mono_on (by linarith)
        (((continuous_const.sub continuous_id).mul
          (continuous_exp_neg_rpow_abs hp_pos)).intervalIntegrable L (2 * L))
        (hJ₁_mul_cont.intervalIntegrable L (2 * L)) fun z hz ↦
          mul_le_mul_of_nonneg_right (by linarith [hz.1]) (mul_nonneg hC.le (Real.exp_pos _).le)
    have hIoi_le : ∫ z in (0 : ℝ)..(2 * L), z * J₁ z ≤ ∫ z in Set.Ioi (0 : ℝ), z * J₁ z := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_set (hJ₁_int_abs.integrableOn.congr_fun
          (fun z hz ↦ by dsimp [J₁]; rw [abs_of_pos hz]; ring) measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi
          fun z hz ↦ mul_nonneg hz.le (mul_nonneg hC.le (Real.exp_pos _).le))
        Ioc_subset_Ioi_self.eventuallySubset
    have hhalf_m1 : ∫ z in Set.Ioi (0 : ℝ), z * J₁ z = (1 / 2) * ∫ z : ℝ, J₁ z * |z| := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
        show z * J₁ z = J₁ z * |z| by rw [abs_of_pos hz, mul_comm]]
      exact integral_Ioi_eq_half_of_even hJ₁_int_abs (fun t ↦ by simp [J₁, abs_neg])
    have hm1_scale : ∫ z : ℝ, J₁ z * |z| = s⁻¹ * mtilde₁ := by
      have hsub := Measure.integral_comp_mul_left (fun z : ℝ ↦ J₁ z * |z|) s⁻¹
      simp only [show (fun t : ℝ ↦ J₁ (s⁻¹ * t) * |s⁻¹ * t|) =
          fun t ↦ (C * s⁻¹) * (Jtilde t * |t|) by
            ext t; rw [hJ₁_scale, abs_mul, abs_inv, abs_of_pos hs]; ring,
        integral_const_mul, inv_inv, abs_of_pos hs, smul_eq_mul] at hsub
      rw [show ∫ z : ℝ, J₁ z * |z| = s⁻¹ * ((C * s⁻¹) * ∫ t : ℝ, Jtilde t * |t|) by
        rw [← mul_right_inj' hs.ne', ← hsub]; field_simp, hC_rel]
      dsimp [mtilde₁]; field_simp
    calc (2 / L) * ((∫ z in (0 : ℝ)..L, z * J₁ z) + ∫ z in L..(2 * L), (2 * L - z) * J₁ z)
        ≤ (2 / L) * ((∫ z in (0 : ℝ)..L, z * J₁ z) + ∫ z in L..(2 * L), z * J₁ z) := by gcongr
      _ = (2 / L) * ∫ z in (0 : ℝ)..(2 * L), z * J₁ z := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hJ₁_mul_cont.intervalIntegrable 0 L) (hJ₁_mul_cont.intervalIntegrable L (2 * L))]
      _ ≤ (2 / L) * ∫ z in Set.Ioi (0 : ℝ), z * J₁ z := by gcongr
      _ = (1 / L) * (s⁻¹ * mtilde₁) := by rw [hhalf_m1, hm1_scale]; ring
      _ = mtilde₁ / η := by dsimp [η]; field_simp
  have hpos := hR₀ η (le_trans (le_max_left R₀ 1) hη.le); change _ < _; rw [hlhs]; linarith

end GeneralizedExponential

/-! ### Proposition 2.2: Retained-mass asymptotic lower bound under interior sphere condition -/

section RetainedMassLimit

/-- Uniform interior sphere condition (`\label{prp:retained_mass_limit}`): there exists `r₀ > 0`
such that every point `x ∈ closure Ω₀` lies in the closure of an open ball `Metric.ball c r₀`
contained in `Ω₀` with `c ∈ Ω₀`. -/
@[expose] def UniformInteriorSphereCondition {n : ℕ}
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ r₀ > 0, ∀ x ∈ closure Ω₀, ∃ c ∈ Ω₀, Metric.ball c r₀ ⊆ Ω₀ ∧ x ∈ closure (Metric.ball c r₀)

private lemma integral_halfSpace_eq_half {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    ∫ z in {z : EuclideanSpace ℝ (Fin n) | 0 < ⟪z, p⟫_ℝ}, J z = 1 / 2 := by
  let Hpos : Set (EuclideanSpace ℝ (Fin n)) := {z | 0 < ⟪z, p⟫_ℝ}
  let Hneg : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪z, p⟫_ℝ < 0}
  let Hzero : Set (EuclideanSpace ℝ (Fin n)) := {z | ⟪z, p⟫_ℝ = 0}
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, p⟫_ℝ) :=
    continuous_id.inner continuous_const
  have hHzero_null : volume Hzero = 0 := by
    let kerSub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (innerSL ℝ p).toLinearMap
    rw [show Hzero = (kerSub : Set (EuclideanSpace ℝ (Fin n))) by
      ext z; simp [kerSub, Hzero, real_inner_comm]]
    refine Measure.addHaar_submodule volume kerSub fun htop ↦
      hp ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
    have hp_mem : p ∈ kerSub := by
      change p ∈ (kerSub : Set (EuclideanSpace ℝ (Fin n))); rw [htop]; trivial
    simpa [kerSub] using hp_mem
  have hcompl_eq : (Hpos ∪ Hneg)ᶜ = Hzero := by
    ext z
    simp only [mem_compl_iff, mem_union, Set.mem_ofPred_eq, Hpos, Hneg, Hzero, not_or, not_lt]
    exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
  have hneg_eq : ∫ z in Hneg, J z = ∫ z in Hpos, J z := by
    have hpre : Neg.neg ⁻¹' Hpos = Hneg := by ext z; simp [Hpos, Hneg, inner_neg_left]
    have h1 := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin n))).measurableEmbedding J Hpos
    simp_rw [hJ.symm, hpre] at h1; exact h1
  have hsplit := integral_add_compl (((isOpen_lt (continuous_const (y := (0 : ℝ))) hcont).union
    (isOpen_lt hcont (continuous_const (y := (0 : ℝ))))).measurableSet) hJ.integrable
  rw [setIntegral_union (disjoint_left.2 fun z h1 h2 ↦
      lt_asymm (show 0 < ⟪z, p⟫_ℝ from h1) (show ⟪z, p⟫_ℝ < 0 from h2))
      (isOpen_lt hcont (continuous_const (y := (0 : ℝ)))).measurableSet
      hJ.integrable.integrableOn hJ.integrable.integrableOn,
    hneg_eq, hcompl_eq, setIntegral_measure_zero J hHzero_null, add_zero, hJ.integral_eq_one]
    at hsplit; linarith

private lemma localPotential_eq_setIntegral_sub {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    localPotential J Ω x = ∫ z in {z | x - z ∈ Ω}, J z := by
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin n) ↦ x - z) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  rw [localPotential_def]; conv_lhs => rw [← hmp.map_eq]
  change ∫ y in Ω, J (x - y) ∂Measure.map (Homeomorph.subLeft x) volume = _
  rw [(Homeomorph.subLeft x).measurableEmbedding.setIntegral_map (fun y ↦ J (x - y)) Ω]
  simp only [Homeomorph.coe_subLeft, sub_sub_cancel]; rfl

private lemma interior_ball_shift_subset {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ : ℝ} (hr₀ : 0 < r₀) {x0 c : EuclideanSpace ℝ (Fin n)}
    (hball : Metric.ball c r₀ ⊆ Ω₀) (hx0 : x0 ∈ closure (Metric.ball c r₀))
    (e₀ : EuclideanSpace ℝ (Fin n)) (he₀ : ‖e₀‖ = 1) :
    ∃ p : EuclideanSpace ℝ (Fin n), ‖p‖ = r₀ / 2 ∧ ∀ y ∈ Metric.ball p (r₀ / 2), x0 - y ∈ Ω₀ := by
  have hdist : ‖x0 - c‖ ≤ r₀ := by
    have h1 := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx0
    rwa [Metric.mem_closedBall, dist_eq_norm] at h1
  by_cases hxc : x0 = c
  · refine ⟨(r₀ / 2) • e₀, by rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one],
      fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, hxc, sub_sub_cancel_left, norm_neg]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hny : ‖y‖ - ‖(r₀ / 2) • e₀‖ ≤ ‖y - (r₀ / 2) • e₀‖ := norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one] at hny; linarith
  · set d : EuclideanSpace ℝ (Fin n) := x0 - c
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    set p : EuclideanSpace ℝ (Fin n) := ((r₀ / 2) / ‖d‖) • d
    refine ⟨p, by dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hd_pos.ne'], fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; have hdp : d - p = ((‖d‖ - r₀ / 2) / ‖d‖) • d := by
      dsimp [p]; rw [sub_div, div_self hd_pos.ne', sub_smul, one_smul]
    have hdp_norm : ‖d - p‖ ≤ r₀ / 2 := by
      rw [hdp, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos,
        div_mul_cancel₀ _ hd_pos.ne', abs_le]; exact ⟨by linarith, by linarith⟩
    rw [show x0 - y - c = (d - p) - (y - p) by dsimp [d]; abel]
    linarith [norm_sub_le (d - p) (y - p)]

private lemma subseq_retained_mass_liminf_ge_half {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀)
    (hsphere : UniformInteriorSphereCondition Ω₀) {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_top : Tendsto lam atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (1 / 2 : ℝ≥0∞) ≤
      Filter.liminf (fun k ↦ ENNReal.ofReal (minLocalPotential J (lam (φ k) • Ω₀))) atTop := by
  obtain ⟨r₀, hr₀, hball_ex⟩ := hsphere
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, EuclideanSpace.single]
  choose x hxk hx_min using fun k ↦ exists_mem_closure_localPotential_eq_min
    (isBoundedOpenDomain_smul hΩ₀ (hlam_pos k)) hJ.continuous
  choose x0 hx0k hx0_eq using fun k ↦
    (by have h := hxk k; rwa [closure_smul_eq Ω₀ (hlam_pos k)] at h :
      ∃ x0 ∈ closure Ω₀, lam k • x0 = x k)
  choose c _ hc_ball hx0_cl using fun k ↦ hball_ex (x0 k) (hx0k k)
  choose p hp_norm hp_sub using fun k ↦ interior_ball_shift_subset hr₀ (hc_ball k) (hx0_cl k) e₀ he₀
  obtain ⟨p_lim, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (r₀ / 2)).tendsto_subseq (x := p)
      fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right, hp_norm k]
  have hp_lim_norm : ‖p_lim‖ = r₀ / 2 :=
    tendsto_nhds_unique hφ_lim.norm (tendsto_const_nhds.congr fun k ↦ (hp_norm (φ k)).symm)
  have hp_lim_ne : p_lim ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hp_lim_norm; linarith
  let D (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {z | x k - z ∈ lam k • Ω₀}
  have hD_meas (k : ℕ) : MeasurableSet (D k) :=
    ((isBoundedOpenDomain_smul hΩ₀ (hlam_pos k)).measurableSet).preimage
      (continuous_const.sub continuous_id).measurable
  let Hpos : Set (EuclideanSpace ℝ (Fin n)) := {z | 0 < ⟪z, p_lim⟫_ℝ}
  have hev_mem : ∀ z ∈ Hpos, ∀ᶠ k in atTop, z ∈ D (φ k) := by
    intro z hz; have hprod_lim : Tendsto (fun k ↦ lam (φ k) * ⟪z, p (φ k)⟫_ℝ) atTop atTop :=
      Tendsto.atTop_mul_pos hz (hlam_top.comp hφ_mono.tendsto_atTop)
        (tendsto_const_nhds.inner hφ_lim)
    filter_upwards [(tendsto_atTop.1 hprod_lim) (‖z‖ ^ 2 / 2 + 1)] with k hk
    have hball_k : z ∈ Metric.ball (lam (φ k) • p (φ k)) (lam (φ k) * (r₀ / 2)) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq_lt : ‖z - lam (φ k) • p (φ k)‖ ^ 2 < (lam (φ k) * (r₀ / 2)) ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg (hlam_pos (φ k)).le, hp_norm (φ k)]
        nlinarith [sq_nonneg (lam (φ k) * (r₀ / 2))]
      have hpos_rad : 0 < lam (φ k) * (r₀ / 2) := mul_pos (hlam_pos (φ k)) (by positivity)
      nlinarith [norm_nonneg (z - lam (φ k) • p (φ k))]
    have hy_ball : (lam (φ k))⁻¹ • z ∈ Metric.ball (p (φ k)) (r₀ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm] at hball_k ⊢
      rw [show (lam (φ k))⁻¹ • z - p (φ k) = (lam (φ k))⁻¹ • (z - lam (φ k) • p (φ k)) by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ (hlam_pos (φ k)).ne', one_smul],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hlam_pos (φ k)).le),
          inv_mul_lt_iff₀ (hlam_pos (φ k))]; linarith
    refine ⟨x0 (φ k) - (lam (φ k))⁻¹ • z, hp_sub (φ k) _ hy_ball, ?_⟩
    have hkx : lam (φ k) • x0 (φ k) = x (φ k) := hx0_eq (φ k)
    change lam (φ k) • (x0 (φ k) - (lam (φ k))⁻¹ • z) = x (φ k) - z
    rw [smul_sub, hkx, smul_smul, mul_inv_cancel₀ (hlam_pos (φ k)).ne', one_smul]
  let f (k : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ := ENNReal.ofReal ((D (φ k)).indicator J z)
  have hlhs_ge : (1 / 2 : ℝ≥0∞) ≤ ∫⁻ z, Filter.liminf (fun k ↦ f k z) atTop := by
    have hhalf_enn : ∫⁻ z in Hpos, ENNReal.ofReal (J z) = 1 / 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hJ.integrable.integrableOn
        (ae_of_all _ fun z ↦ hJ.nonneg z), integral_halfSpace_eq_half hJ hp_lim_ne]; simp
    calc (1 / 2 : ℝ≥0∞) = ∫⁻ z in Hpos, ENNReal.ofReal (J z) := hhalf_enn.symm
      _ ≤ ∫⁻ z in Hpos, Filter.liminf (fun k ↦ f k z) atTop :=
          setLIntegral_mono' (isOpen_lt (continuous_const (y := (0 : ℝ)))
            (continuous_id.inner continuous_const)).measurableSet fun z hz ↦ by
              have hev_eq : (fun k ↦ f k z) =ᶠ[atTop] fun _ ↦ ENNReal.ofReal (J z) :=
                (hev_mem z hz).mono fun k hk ↦ by dsimp [f]; rw [indicator_of_mem hk]
              rw [Filter.liminf_congr hev_eq, Filter.liminf_const]
      _ ≤ ∫⁻ z, Filter.liminf (fun k ↦ f k z) atTop := setLIntegral_le_lintegral Hpos _
  refine ⟨φ, hφ_mono, hlhs_ge.trans ((MeasureTheory.lintegral_liminf_le fun k ↦
    (hJ.continuous.measurable.indicator (hD_meas (φ k))).ennreal_ofReal).trans_eq ?_)⟩
  congr 1; ext k
  rw [show ∫⁻ z, f k z = ∫⁻ z, ENNReal.ofReal ((D (φ k)).indicator J z) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal (hJ.integrable.indicator (hD_meas (φ k)))
      (ae_of_all _ fun z ↦ indicator_nonneg (fun w _ ↦ hJ.nonneg w) z),
    integral_indicator (hD_meas (φ k)), ← localPotential_eq_setIntegral_sub, hx_min (φ k)]

private lemma minLocalPotential_nonneg_eventually {n : ℕ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : KernelProperties J) :
    ∀ᶠ lam : ℝ in atTop, 0 ≤ minLocalPotential J (lam • Ω₀) :=
  (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
    obtain ⟨x, _, hmin⟩ := exists_mem_closure_localPotential_eq_min
      (isBoundedOpenDomain_smul hΩ₀ hlam) hJ.continuous
    rw [← hmin]; exact localPotential_nonneg hJ _ _

/-- Proposition 2.2 (`\label{prp:retained_mass_limit}`): under the uniform interior sphere
condition, the minimum retained mass `min_{x ∈ closure (lam • Ω₀)} ∫_{lam • Ω₀} J(x - y) dy`
has `liminf` at least `1 / 2` as `lam → ∞`. -/
theorem retained_mass_liminf_ge_half {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : IsBoundedOpenDomain Ω₀) (hsphere : UniformInteriorSphereCondition Ω₀)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : KernelProperties J) :
    1 / 2 ≤ Filter.liminf (fun lam : ℝ ↦ minLocalPotential J (lam • Ω₀)) atTop := by
  by_cases hn : n = 0
  · subst hn; have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 :=
      volume_euclideanSpace_eq_dirac (Fin 0)
    have hJ0 : J 0 = 1 := by have h1 := hJ.integral_eq_one; rwa [hvol, integral_dirac] at h1
    have hev : ∀ᶠ lam : ℝ in atTop, minLocalPotential J (lam • Ω₀) = 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      have hΩ_eq : lam • Ω₀ = ({0} : Set (EuclideanSpace ℝ (Fin 0))) := by
        ext x; rw [Subsingleton.elim x 0]; simp only [mem_singleton_iff, iff_true]
        obtain ⟨y₀, hy₀⟩ := hΩ₀.nonempty; rw [Subsingleton.elim y₀ 0] at hy₀
        exact ⟨0, hy₀, smul_zero lam⟩
      rw [hΩ_eq]; simp [minLocalPotential_def, localPotential_def, hvol, hJ0]
    rw [Filter.liminf_congr hev, Filter.liminf_const]; norm_num
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
    by_contra hlt; push Not at hlt
    set L_inf : ℝ := Filter.liminf (fun lam : ℝ ↦ minLocalPotential J (lam • Ω₀)) atTop
    set c : ℝ := (L_inf + 1 / 2) / 2
    have hbdd_above : IsBoundedUnder (· ≤ ·) atTop
        (fun lam : ℝ ↦ minLocalPotential J (lam • Ω₀)) :=
      ⟨1, (eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
        obtain ⟨x, _, hmin⟩ := exists_mem_closure_localPotential_eq_min
          (isBoundedOpenDomain_smul hΩ₀ hlam) hJ.continuous
        change minLocalPotential J (lam • Ω₀) ≤ 1; rw [← hmin]; exact localPotential_le_one hJ _ _⟩
    have hfreq : ∃ᶠ lam : ℝ in atTop, 0 < lam ∧ minLocalPotential J (lam • Ω₀) < c :=
      ((Filter.frequently_lt_of_liminf_lt hbdd_above.isCoboundedUnder_ge
        (by dsimp [c]; linarith)).and_eventually (eventually_gt_atTop 0)).mono
          fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    choose lam_seq hlam_ge hlam_prop using fun k : ℕ ↦ Filter.frequently_atTop.1 hfreq (k : ℝ)
    obtain ⟨φ, _, hge⟩ := subseq_retained_mass_liminf_ge_half hn1 hΩ₀ hsphere hJ
      (fun k ↦ (hlam_prop k).1) (tendsto_atTop_mono (fun k ↦ hlam_ge k) tendsto_natCast_atTop_atTop)
    have hc_nonneg : 0 ≤ c := by
      have hL0 := Filter.le_liminf_of_le hbdd_above.isCoboundedUnder_ge
        (minLocalPotential_nonneg_eventually hΩ₀ hJ)
      dsimp [c]; linarith
    have hcontra := hge.trans (Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall fun k ↦ ENNReal.ofReal_le_ofReal (hlam_prop (φ k)).2.le))
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
      ENNReal.ofReal_le_ofReal_iff hc_nonneg] at hcontra; dsimp [c] at hcontra; linarith

end RetainedMassLimit

/-! ### Lemma 2.1: Principal spectral gap and `DomainProperties2` on large scaled domains -/

section LargeDomainGap

private def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  { toLinearMap := { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 _) }

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le,
    show -(1 : ℝ) / 2 * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one]

private lemma exists_quarter_lt_minLocalPotential {n : ℕ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀)
    (hsphere : UniformInteriorSphereCondition Ω₀)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : KernelProperties J) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam > lam₀, 1 / 4 < minLocalPotential J (lam • Ω₀) := by
  obtain ⟨lam₁, hlam₁⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (retained_mass_liminf_ge_half hΩ₀ hsphere hJ))
    ⟨0, minLocalPotential_nonneg_eventually hΩ₀ hJ⟩)
  exact ⟨max lam₁ 1, by positivity,
    fun lam hlam ↦ hlam₁ lam (le_trans (le_max_left lam₁ 1) hlam.le)⟩

private lemma exists_threshold_sq_lt {lam₀ A B : ℝ} (hlam₀ : 0 < lam₀) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ lam_star : ℝ, 0 < lam_star ∧ ∀ lam > lam_star,
      lam₀ < lam ∧ A / lam ^ 2 < 1 / 4 ∧ B / lam ^ 2 < 1 / 4 := by
  refine ⟨max lam₀ (max (Real.sqrt (4 * A) + 1) (Real.sqrt (4 * B) + 1)), by positivity,
    fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  have hlt_sq {X : ℝ} (hX : 0 ≤ X) (hbound : Real.sqrt (4 * X) + 1 < lam) :
      X / lam ^ 2 < 1 / 4 := by
    have hsq : 4 * X < lam ^ 2 :=
      (Real.sq_sqrt (by linarith)).symm.trans_lt (sq_lt_sq.2 (by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hlam_pos]; linarith))
    rw [div_lt_div_iff₀ (sq_pos_of_pos hlam_pos) (by norm_num)]; linarith
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hlam,
    hlt_sq hA (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlam),
    hlt_sq hB (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlam)⟩

private lemma norm_domain_volume_eq {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀)
    {lam : ℝ} (hlam : 0 < lam) :
    ((volume.real (lam • Ω₀)) ^ (-(1 : ℝ) / (n : ℝ))) • (lam • Ω₀) =
      ((volume.real Ω₀) ^ (-(1 : ℝ) / (n : ℝ))) • Ω₀ ∧
    (volume.real (lam • Ω₀)) ^ ((2 : ℝ) / (n : ℝ)) =
      lam ^ 2 * (volume.real Ω₀) ^ ((2 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hvol_lam := volume_real_smul_eq Ω₀ hlam; refine ⟨?_, ?_⟩
  · rw [hvol_lam, smul_smul, Real.mul_rpow (pow_nonneg hlam.le n) hΩ₀.volume_real_pos.le,
      ← Real.rpow_natCast lam n, ← Real.rpow_mul hlam.le,
      show (n : ℝ) * (-(1 : ℝ) / (n : ℝ)) = -1 by field_simp,
      Real.rpow_neg_one, mul_right_comm, inv_mul_cancel₀ hlam.ne', one_mul]
  · rw [hvol_lam, Real.mul_rpow (pow_nonneg hlam.le n) hΩ₀.volume_real_pos.le,
      ← Real.rpow_natCast lam n, ← Real.rpow_mul hlam.le,
      show (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = (2 : ℕ) by push_cast; field_simp, Real.rpow_natCast]

private lemma setIntegral_sq_pos_of_continuousOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (closure Ω))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hf₀ : f x₀ ≠ 0) : 0 < ∫ x in Ω, (f x) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hint : IntegrableOn (fun x ↦ (f x) ^ 2) Ω volume :=
    ((hf.pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg (f x)) hint]
  refine lt_of_lt_of_le (((hf.mono subset_closure).isOpen_inter_preimage
    hΩ.isOpen isOpen_ne).measure_pos volume ⟨x₀, hx₀, hf₀⟩) (measure_mono ?_)
  rintro x ⟨hxΩ, hfx⟩; exact ⟨by simp [show f x ≠ 0 from hfx], hxΩ⟩

private lemma exists_coord_ne {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (i : Fin n) (c : ℝ) : ∃ x ∈ Ω, x i ≠ c := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty; by_cases h0 : x₀ i = c
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hx₀
    have hnorm_single : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]
    refine ⟨x₀ + (r / 2) • EuclideanSpace.single i 1, hball ?_, by simp [h0, hr.ne']⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hnorm_single, mul_one]; linarith
  · exact ⟨x₀, hx₀, h0⟩

private def scaledFn (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := lam ^ (-(n : ℝ) / 2) * u (lam⁻¹ • x)

private lemma continuousOn_scaledFn {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (closure Ω₀))
    {lam : ℝ} (hlam : 0 < lam) : ContinuousOn (scaledFn n u lam) (closure (lam • Ω₀)) := by
  refine continuousOn_const.mul (hu.comp (continuous_const_smul lam⁻¹).continuousOn fun x hx ↦ ?_)
  rw [closure_smul_eq Ω₀ hlam] at hx; rcases hx with ⟨y, hy, rfl⟩
  rwa [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

private lemma memLp_scaledFn {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : IsBoundedOpenDomain Ω₀) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure Ω₀)) {lam : ℝ} (hlam : 0 < lam) :
    MemLp (scaledFn n u lam) 2 (volume.restrict (lam • Ω₀)) :=
  memLp_two_of_continuousOn (isBoundedOpenDomain_smul hΩ₀ hlam) (continuousOn_scaledFn hu hlam)

private noncomputable def scaledLp {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : IsBoundedOpenDomain Ω₀) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure Ω₀)) {lam : ℝ} (hlam : 0 < lam) :
    Lp ℝ 2 (volume.restrict (lam • Ω₀)) :=
  (memLp_scaledFn hΩ₀ hu hlam).toLp (scaledFn n u lam)

private lemma coeFn_scaledLp {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : IsBoundedOpenDomain Ω₀) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure Ω₀)) {lam : ℝ} (hlam : 0 < lam) :
    (scaledLp hΩ₀ hu hlam : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (lam • Ω₀)]
      scaledFn n u lam :=
  (memLp_scaledFn hΩ₀ hu hlam).coeFn_toLp

private lemma norm_scaledLp_eq_one {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : IsBoundedOpenDomain Ω₀) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure Ω₀)) (hu_norm : ∫ y in Ω₀, (u y) ^ 2 = 1)
    {lam : ℝ} (hlam : 0 < lam) : ‖scaledLp hΩ₀ hu hlam‖ = 1 := by
  have : IsFiniteMeasure (volume.restrict (lam • Ω₀)) :=
    (isBoundedOpenDomain_smul hΩ₀ hlam).isFiniteMeasure
  have hsq : ‖scaledLp hΩ₀ hu hlam‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      show ∫ x in lam • Ω₀, ⟪scaledLp hΩ₀ hu hlam x, scaledLp hΩ₀ hu hlam x⟫_ℝ =
        ∫ x in lam • Ω₀, (scaledFn n u lam x) ^ 2 by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_scaledLp hΩ₀ hu hlam] with x hx; simp [inner, hx, sq],
      integral_smul_set Ω₀ hlam, show (fun y ↦ (scaledFn n u lam (lam • y)) ^ 2) =
        fun y ↦ (lam ^ (-(n : ℝ) / 2)) ^ 2 * (u y) ^ 2 by
        ext y; dsimp [scaledFn]; rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, mul_pow],
      integral_const_mul, hu_norm, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam,
      show (n : ℝ) + -(n : ℝ) / 2 * (2 : ℕ) = 0 by push_cast; ring, Real.rpow_zero]
  nlinarith [norm_nonneg (scaledLp hΩ₀ hu hlam)]

private lemma inner_scaledLp_eq {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : IsBoundedOpenDomain Ω₀) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (closure Ω₀)) {lam : ℝ} (hlam : 0 < lam)
    (w : Lp ℝ 2 (volume.restrict (lam • Ω₀))) :
    ⟪scaledLp hΩ₀ hu hlam, w⟫_ℝ = lam ^ ((n : ℝ) / 2) * ∫ y in Ω₀, u y * w (lam • y) := by
  have : IsFiniteMeasure (volume.restrict (lam • Ω₀)) :=
    (isBoundedOpenDomain_smul hΩ₀ hlam).isFiniteMeasure
  rw [L2.inner_def, show ∫ x in lam • Ω₀, ⟪scaledLp hΩ₀ hu hlam x, w x⟫_ℝ =
      ∫ x in lam • Ω₀, scaledFn n u lam x * w x by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_scaledLp hΩ₀ hu hlam] with x hx
        simp only [inner, RCLike.re_to_real, star_trivial, hx, mul_comm],
    integral_smul_set Ω₀ hlam, show (fun y ↦ scaledFn n u lam (lam • y) * w (lam • y)) =
      fun y ↦ lam ^ (-(n : ℝ) / 2) * (u y * w (lam • y)) by
      ext y; dsimp [scaledFn]; rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, mul_assoc],
    integral_const_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hlam,
    show (n : ℝ) + -(n : ℝ) / 2 = (n : ℝ) / 2 by ring]

private lemma energy_scaledLp_ge {n : ℕ} {Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : IsBoundedOpenDomain Ω₀) {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : KernelProperties J)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (closure Ω₀))
    (hu_lip : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, (u x - u y) ^ 2 ≤ 2 * C₀ * ‖x - y‖ ^ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    -(C₀ * volume.real Ω₀ * secondMoment J / lam ^ 2) ≤
      ⟪nonlocalNeumannOp J (lam • Ω₀) (scaledLp hΩ₀ hu hlam), scaledLp hΩ₀ hu hlam⟫_ℝ := by
  have hΩ_lam : IsBoundedOpenDomain (lam • Ω₀) := isBoundedOpenDomain_smul hΩ₀ hlam
  have : IsFiniteMeasure (volume.restrict (lam • Ω₀)) := hΩ_lam.isFiniteMeasure
  have hprod_eq : (volume.restrict (lam • Ω₀)).prod (volume.restrict (lam • Ω₀)) =
      volume.restrict ((lam • Ω₀) ×ˢ (lam • Ω₀)) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  let v := scaledLp hΩ₀ hu hlam; let f := scaledFn n u lam; let μ_lam := volume.restrict (lam • Ω₀)
  have hae1 : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂volume.restrict ((lam • Ω₀) ×ˢ (lam • Ω₀)), v p.1 = f p.1 := by
    rw [← hprod_eq]; exact (Measure.quasiMeasurePreserving_fst (μ := μ_lam) (ν := μ_lam)).ae
      (coeFn_scaledLp hΩ₀ hu hlam)
  have hae2 : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂volume.restrict ((lam • Ω₀) ×ˢ (lam • Ω₀)), v p.2 = f p.2 := by
    rw [← hprod_eq]; exact (Measure.quasiMeasurePreserving_snd (μ := μ_lam) (ν := μ_lam)).ae
      (coeFn_scaledLp hΩ₀ hu hlam)
  have hf_cont := continuousOn_scaledFn hu hlam
  have hdiff_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (f p.1 - f p.2) ^ 2) (closure (lam • Ω₀) ×ˢ closure (lam • Ω₀)) :=
    ((hf_cont.comp continuousOn_fst fun p (hp : p ∈ closure (lam • Ω₀) ×ˢ closure (lam • Ω₀)) ↦
      hp.1).sub
      (hf_cont.comp continuousOn_snd fun p (hp : p ∈ closure (lam • Ω₀) ×ˢ closure (lam • Ω₀)) ↦
        hp.2)).pow 2
  have hint_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        J (p.1 - p.2) * (f p.1 - f p.2) ^ 2) ((lam • Ω₀) ×ˢ (lam • Ω₀)) volume :=
    ((((hJ.continuous.comp (continuous_fst.sub continuous_snd)).continuousOn).mul
      hdiff_cont).integrableOn_compact
        (hΩ_lam.isCompact_closure.prod hΩ_lam.isCompact_closure)).mono_set
          (prod_mono subset_closure subset_closure)
  have hwt_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J (p.1 - p.2) * ‖p.1 - p.2‖ ^ 2) ((lam • Ω₀) ×ˢ (lam • Ω₀)) volume :=
    ((((hJ.continuous.comp (continuous_fst.sub continuous_snd)).mul
      ((continuous_fst.sub continuous_snd).norm.pow 2)).continuousOn).integrableOn_compact
        (hΩ_lam.isCompact_closure.prod hΩ_lam.isCompact_closure)).mono_set
          (prod_mono subset_closure subset_closure)
  let K : ℝ := 2 * C₀ * lam ^ (-(n : ℝ)) * lam⁻¹ ^ 2
  have hpt_le : ∀ p ∈ (lam • Ω₀) ×ˢ (lam • Ω₀),
      J (p.1 - p.2) * (f p.1 - f p.2) ^ 2 ≤ K * (J (p.1 - p.2) * ‖p.1 - p.2‖ ^ 2) := by
    rintro ⟨x, y⟩ ⟨⟨x₀, hx₀, rfl⟩, ⟨y₀, hy₀, rfl⟩⟩
    have hdiff : f (lam • x₀) - f (lam • y₀) = lam ^ (-(n : ℝ) / 2) * (u x₀ - u y₀) := by
      dsimp [f, scaledFn]; rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
        smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]; ring
    have hsq : (f (lam • x₀) - f (lam • y₀)) ^ 2 ≤ K * ‖lam • x₀ - lam • y₀‖ ^ 2 := by
      rw [hdiff, mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le,
        show -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) by push_cast; ring,
        ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
      exact (mul_le_mul_of_nonneg_left (hu_lip x₀ hx₀ y₀ hy₀) (Real.rpow_nonneg hlam.le _)).trans_eq
        (by dsimp [K]; field_simp)
    exact (mul_le_mul_of_nonneg_left hsq (hJ.nonneg _)).trans_eq (by ring)
  have hdom_prod : ∫ p in (lam • Ω₀) ×ˢ (lam • Ω₀), J (p.1 - p.2) * (f p.1 - f p.2) ^ 2 ≤
      K * (lam ^ n * volume.real Ω₀ * secondMoment J) := by
    have h1 := setIntegral_mono_on hint_prod (hwt_int.const_mul K)
      (hΩ_lam.measurableSet.prod hΩ_lam.measurableSet) hpt_le
    rw [integral_const_mul, ← hprod_eq] at h1
    have hwt_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        J (p.1 - p.2) * ‖p.1 - p.2‖ ^ 2) (μ_lam.prod μ_lam) := by rwa [hprod_eq]
    rw [MeasureTheory.integral_prod _ hwt_prod] at h1
    have houter : ∫ x in lam • Ω₀, ∫ y in lam • Ω₀, J (x - y) * ‖x - y‖ ^ 2 ≤
        ∫ _ in lam • Ω₀, secondMoment J :=
      setIntegral_mono_on (hwt_prod.integral_prod_left)
        (integrableOn_const (hs := hΩ_lam.volume_ne_top)) hΩ_lam.measurableSet fun x _ ↦
          (setIntegral_le_integral (by simpa using hJ.integrable_secondMoment.comp_sub_left x)
            (ae_of_all _ fun y ↦ mul_nonneg (hJ.nonneg _) (sq_nonneg _))).trans_eq
            (integral_sub_left_eq_self (fun z ↦ J z * ‖z‖ ^ 2) volume x)
    rw [setIntegral_const, smul_eq_mul, volume_real_smul_eq Ω₀ hlam] at houter
    rw [hprod_eq] at h1; exact h1.trans (mul_le_mul_of_nonneg_left houter (by positivity))
  rw [inner_nonlocalNeumannOp_self hΩ_lam hJ.continuous hJ.symm,
    show ∫ p in (lam • Ω₀) ×ˢ (lam • Ω₀), J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 =
      ∫ p in (lam • Ω₀) ×ˢ (lam • Ω₀), J (p.1 - p.2) * (f p.1 - f p.2) ^ 2 by
      refine integral_congr_ae ?_; filter_upwards [hae1, hae2] with p h1 h2; rw [h1, h2]]
  have halg : -(1 / 2 : ℝ) * (K * (lam ^ n * volume.real Ω₀ * secondMoment J)) =
      -(C₀ * volume.real Ω₀ * secondMoment J / lam ^ 2) := by
    dsimp [K]; rw [← Real.rpow_natCast lam n,
      show -(1 / 2 : ℝ) * (2 * C₀ * lam ^ (-(n : ℝ)) * lam⁻¹ ^ 2 *
        (lam ^ (n : ℝ) * volume.real Ω₀ * secondMoment J)) =
        -(C₀ * (lam ^ (-(n : ℝ)) * lam ^ (n : ℝ)) * volume.real Ω₀ * secondMoment J * lam⁻¹ ^ 2) by
          ring,
      ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]; field_simp
  linarith

/-- Lemma 2.1 (`\label{lem:large_domain_gap}`): for any bounded open domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 1`)
satisfying the uniform interior sphere condition and any kernel `J` satisfying `KernelProperties`,
there exists `lam_star > 0` such that for all `lam > lam_star`, `lam • Ω₀` exhibits both a strict
principal spectral gap `supContinuousSpectrum J (lam • Ω₀) < principalRayleighSup J (lam • Ω₀)`
and `DomainProperties2 J (lam • Ω₀)`. -/
theorem large_domain_gap {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀)
    (hsphere : UniformInteriorSphereCondition Ω₀)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : KernelProperties J) :
    ∃ lam_star : ℝ, 0 < lam_star ∧ ∀ lam > lam_star,
      supContinuousSpectrum J (lam • Ω₀) < principalRayleighSup J (lam • Ω₀) ∧
        DomainProperties2 J (lam • Ω₀) := by
  let xbar : EuclideanSpace ℝ (Fin n) := (volume.real Ω₀)⁻¹ • ∫ y in Ω₀, y
  have hxbar_int (i : Fin n) : ∫ y in Ω₀, (y i - xbar i) = 0 := by
    have : IsFiniteMeasure (volume.restrict Ω₀) := hΩ₀.isFiniteMeasure
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ y) (volume.restrict Ω₀) :=
      (continuous_id.continuousOn.integrableOn_compact hΩ₀.isCompact_closure).mono_set
        subset_closure
    change ∫ y in Ω₀, (coordCLM n i y - coordCLM n i xbar) = 0
    rw [integral_sub ((coordCLM n i).integrable_comp hint_y) (integrable_const _),
      setIntegral_const, smul_eq_mul, (coordCLM n i).integral_comp_comm hint_y]
    change (∫ y in Ω₀, y) i - volume.real Ω₀ * ((volume.real Ω₀)⁻¹ * (∫ y in Ω₀, y) i) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hΩ₀.volume_real_pos.ne', one_mul, sub_self]
  let I_cent (i : Fin n) : ℝ := ∫ y in Ω₀, (y i - xbar i) ^ 2
  obtain ⟨k, _, _⟩ := Finset.exists_max_image Finset.univ I_cent ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hIk_pos : 0 < I_cent k := by
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := exists_coord_ne hΩ₀ k (xbar k)
    exact setIntegral_sq_pos_of_continuousOn hΩ₀
      ((coordCLM n k).continuous.sub continuous_const).continuousOn hx₁ (sub_ne_zero.2 hx₁_ne)
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (I_cent k) ^ (-(1 : ℝ) / 2) * (y k - xbar k)
  have hu_cont : ContinuousOn u (closure Ω₀) :=
    continuousOn_const.mul ((coordCLM n k).continuous.sub continuous_const).continuousOn
  have hu_norm : ∫ y in Ω₀, (u y) ^ 2 = 1 := by
    simp only [u, mul_pow, integral_const_mul]
    change ((I_cent k) ^ (-(1 : ℝ) / 2)) ^ 2 * I_cent k = 1
    rw [rpow_neg_half_sq hIk_pos, inv_mul_cancel₀ hIk_pos.ne']
  have hu_lip : ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, (u x - u y) ^ 2 ≤ 2 * (1 / (2 * I_cent k)) * ‖x - y‖ ^ 2 := by
    intro x _ y _
    have h1 : |x k - y k| ≤ ‖x - y‖ := by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) k
    rw [show u x - u y = (I_cent k) ^ (-(1 : ℝ) / 2) * (x k - y k) by dsimp [u]; ring,
      mul_pow, rpow_neg_half_sq hIk_pos, show (I_cent k)⁻¹ = 2 * (1 / (2 * I_cent k)) by field_simp]
    exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      (by positivity)
  let Ω_norm : Set (EuclideanSpace ℝ (Fin n)) := ((volume.real Ω₀) ^ (-(1 : ℝ) / (n : ℝ))) • Ω₀
  have hΩ_norm : IsBoundedOpenDomain Ω_norm :=
    isBoundedOpenDomain_smul hΩ₀ (Real.rpow_pos_of_pos hΩ₀.volume_real_pos _)
  have hImax_pos : 0 < maxMomentOfInertia Ω_norm := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let xbar_norm : EuclideanSpace ℝ (Fin n) := (volume.real Ω_norm)⁻¹ • ∫ y in Ω_norm, y
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := exists_coord_ne hΩ_norm i₀ (xbar_norm i₀)
    exact lt_of_lt_of_le (setIntegral_sq_pos_of_continuousOn hΩ_norm
      ((coordCLM n i₀).continuous.sub continuous_const).continuousOn hx₁ (sub_ne_zero.2 hx₁_ne))
      (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)
  obtain ⟨lam₀, hlam₀, hquarter⟩ := exists_quarter_lt_minLocalPotential hΩ₀ hsphere hJ
  obtain ⟨lam_star, hlam_star, hthresh⟩ := exists_threshold_sq_lt (lam₀ := lam₀)
    (A := 1 / (2 * I_cent k) * volume.real Ω₀ * secondMoment J)
    (B := (1 / (volume.real Ω₀) ^ ((2 : ℝ) / (n : ℝ))) *
      (secondMoment J / (2 * maxMomentOfInertia Ω_norm))) hlam₀
    (mul_nonneg (mul_nonneg (by positivity) hΩ₀.volume_real_pos.le) (secondMoment_nonneg hJ))
    (mul_nonneg (one_div_nonneg.2 (Real.rpow_nonneg hΩ₀.volume_real_pos.le ((2 : ℝ) / (n : ℝ))))
      (div_nonneg (secondMoment_nonneg hJ) (by positivity)))
  refine ⟨lam_star, hlam_star, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_trans hlam_star hlam
  obtain ⟨hlam_gt0, hA_lt, hB_lt⟩ := hthresh lam hlam
  have hmin_gt := hquarter lam hlam_gt0; have hΩ_lam := isBoundedOpenDomain_smul hΩ₀ hlam_pos
  constructor
  · have hv_mem : scaledLp hΩ₀ hu_cont hlam_pos ∈ admissibleFirstSet (lam • Ω₀) := by
      refine ⟨norm_scaledLp_eq_one hΩ₀ hu_cont hu_norm hlam_pos, ?_⟩
      rw [setIntegral_congr_ae hΩ_lam.measurableSet
        ((ae_restrict_iff' hΩ_lam.measurableSet).1 (coeFn_scaledLp hΩ₀ hu_cont hlam_pos)),
        integral_smul_set Ω₀ hlam_pos,
        show (fun y ↦ scaledFn n u lam (lam • y)) = fun y ↦ lam ^ (-(n : ℝ) / 2) * u y by
          ext y; dsimp [scaledFn]; rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul],
        integral_const_mul]; simp only [u, integral_const_mul, hxbar_int k, mul_zero]
    have hray_ge := (energy_scaledLp_ge hΩ₀ hJ (by positivity) hu_cont hu_lip hlam_pos).trans
      (inner_le_principalRayleighSup hΩ_lam hJ hv_mem)
    rw [supContinuousSpectrum_eq_neg_minLocalPotential hΩ_lam hJ.continuous]
    linarith [neg_lt_neg hA_lt]
  · refine ⟨hΩ_lam, hn, ?_⟩; dsimp only
    obtain ⟨hΩ_eq, hpow2⟩ := norm_domain_volume_eq hn hΩ₀ hlam_pos
    rw [hΩ_eq, hpow2, show (1 / (lam ^ 2 * (volume.real Ω₀) ^ ((2 : ℝ) / (n : ℝ)))) *
      (secondMoment J / (2 * maxMomentOfInertia Ω_norm)) =
      ((1 / (volume.real Ω₀) ^ ((2 : ℝ) / (n : ℝ))) *
        (secondMoment J / (2 * maxMomentOfInertia Ω_norm))) / lam ^ 2 by ring]
    linarith [hB_lt, hmin_gt]

end LargeDomainGap

/-! ### Lemma 2.2: Geometric Lipschitz constant and higher-order spectral gaps -/

section LargeDomainGapK

private def monoBasis (n k : ℕ) (i₀ : Fin n) (m : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (x i₀) ^ (m : ℕ)

private def polySubspace (n k : ℕ) (i₀ : Fin n) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) :=
  Submodule.span ℝ (Set.range (monoBasis n k i₀))

private def polyLinComb (n k : ℕ) (i₀ : Fin n) (a : Fin (k + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ := ∑ m : Fin (k + 1), a m • monoBasis n k i₀ m

private lemma polyLinComb_eq_zero_of_eq_zero_on {n k : ℕ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀) (i₀ : Fin n)
    {a : Fin (k + 1) → ℝ} (hzero : ∀ x ∈ Ω₀, polyLinComb n k i₀ a x = 0) : a = 0 := by
  let P : Polynomial ℝ := ∑ m : Fin (k + 1), Polynomial.monomial (m : ℕ) (a m)
  obtain ⟨x₀, hx₀⟩ := hΩ₀.nonempty; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ₀.isOpen x₀ hx₀
  have hnorm_single : ‖(EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [EuclideanSpace.single]
  have hroots : Set.image (fun t : ℝ ↦ x₀ i₀ + t) (Set.Ioo (-r) r) ⊆ {z : ℝ | P.IsRoot z} := by
    rintro _ ⟨t, ht, rfl⟩; change P.IsRoot _; rw [Polynomial.IsRoot]; dsimp [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    have hx : x₀ + t • EuclideanSpace.single i₀ 1 ∈ Ω₀ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, hnorm_single, mul_one]; exact abs_lt.2 ht)
    simpa [polyLinComb, monoBasis, Finset.sum_apply, Polynomial.eval_monomial] using hzero _ hx
  have hP_zero : P = 0 := by
    by_contra hne; exact (Polynomial.finite_setOfPred_isRoot hne).not_infinite
      (((Set.Ioo_infinite (by linarith)).image (add_right_injective (x₀ i₀)).injOn).mono hroots)
  ext m; have hcoeff := congrArg (Polynomial.lcoeff ℝ (m : ℕ)) hP_zero
  rw [show P = ∑ j : Fin (k + 1), Polynomial.monomial (j : ℕ) (a j) from rfl,
    map_sum, map_zero, Finset.sum_eq_single m] at hcoeff
  · simpa using hcoeff
  · intro b _ hb; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hb]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma linearIndependent_monoBasis {n k : ℕ}
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀) (i₀ : Fin n) :
    LinearIndependent ℝ (monoBasis n k i₀) :=
  Fintype.linearIndependent_iff.2 fun a ha ↦
    congrFun (polyLinComb_eq_zero_of_eq_zero_on hΩ₀ i₀ fun x _ ↦ by
      simpa [polyLinComb] using congrFun ha x)

private lemma pow_sub_pow_abs_le (m : ℕ) {M s t : ℝ} (hM : 1 ≤ M) (hs : |s| ≤ M) (ht : |t| ≤ M) :
    |s ^ m - t ^ m| ≤ (m : ℝ) * M ^ m * |s - t| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsm : |s ^ m| ≤ M ^ m := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg s) hs m
    have hMm : M ^ m ≤ M ^ (m + 1) := pow_le_pow_right₀ hM (Nat.le_succ m)
    calc |s ^ (m + 1) - t ^ (m + 1)| = |(s - t) * s ^ m + t * (s ^ m - t ^ m)| := by ring_nf
      _ ≤ |s - t| * |s ^ m| + |t| * |s ^ m - t ^ m| := by
          simpa [abs_mul] using abs_add_le ((s - t) * s ^ m) (t * (s ^ m - t ^ m))
      _ ≤ |s - t| * M ^ m + M * ((m : ℝ) * M ^ m * |s - t|) := by gcongr
      _ ≤ |s - t| * M ^ (m + 1) + (m : ℝ) * M ^ (m + 1) * |s - t| := by
          rw [show M * ((m : ℝ) * M ^ m * |s - t|) = (m : ℝ) * M ^ (m + 1) * |s - t| by
            rw [pow_succ]; ring]; gcongr
      _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * |s - t| := by push_cast; ring

private lemma integrableOn_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    ∫ x in S, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x in S, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]; rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_polySubspace_lipConst {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀) (k : ℕ) :
    let i₀ : Fin n := ⟨0, by omega⟩
    ∃ C > 0, Module.finrank ℝ (polySubspace n k i₀) = k + 1 ∧
      (∀ u ∈ polySubspace n k i₀, ContinuousOn u (closure Ω₀)) ∧
      ∀ u ∈ polySubspace n k i₀, (∫ x in Ω₀, (u x) ^ 2) = 1 →
        ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, (u x - u y) ^ 2 ≤ 2 * C * ‖x - y‖ ^ 2 := by
  intro i₀; have hfinrank : Module.finrank ℝ (polySubspace n k i₀) = k + 1 := by
    rw [polySubspace, finrank_span_eq_card (linearIndependent_monoBasis hΩ₀ i₀), Fintype.card_fin]
  have hmem_iff (u) : u ∈ polySubspace n k i₀ ↔ ∃ a, polyLinComb n k i₀ a = u := by
    rw [polySubspace, Submodule.mem_span_range_iff_exists_fun]; rfl
  have hcont_mem : ∀ u ∈ polySubspace n k i₀, ContinuousOn u (closure Ω₀) := by
    intro u hu; obtain ⟨a, rfl⟩ := (hmem_iff u).1 hu
    rw [show polyLinComb n k i₀ a = ∑ m : Fin (k + 1), fun x ↦ a m * (coordCLM n i₀ x) ^ (m : ℕ) by
      ext x; simp [polyLinComb, monoBasis, Finset.sum_apply]; rfl]
    exact Finset.sum_induction _ (fun g ↦ ContinuousOn g (closure Ω₀))
      (fun _ _ h1 h2 ↦ h1.add h2) continuousOn_const
      fun m _ ↦ continuousOn_const.mul (((coordCLM n i₀).continuous.pow (m : ℕ)).continuousOn)
  let Q : (Fin (k + 1) → ℝ) → ℝ := fun a ↦ ∫ x in Ω₀, (polyLinComb n k i₀ a x) ^ 2
  have hQ_cont : Continuous Q := by
    have : IsFiniteMeasure (volume.restrict Ω₀) := hΩ₀.isFiniteMeasure
    have hQ_eq (a : Fin (k + 1) → ℝ) : Q a = ∑ m₁ : Fin (k + 1), ∑ m₂ : Fin (k + 1),
        a m₁ * a m₂ * ∫ x in Ω₀, monoBasis n k i₀ m₁ x * monoBasis n k i₀ m₂ x := by
      have hint (m₁ m₂ : Fin (k + 1)) :
          IntegrableOn (fun x ↦ a m₁ * a m₂ * (monoBasis n k i₀ m₁ x * monoBasis n k i₀ m₂ x))
            Ω₀ volume :=
        ((continuous_const.mul (((coordCLM n i₀).continuous.pow (m₁ : ℕ)).mul
          ((coordCLM n i₀).continuous.pow (m₂ : ℕ)))).continuousOn.integrableOn_compact
            hΩ₀.isCompact_closure).mono_set subset_closure
      dsimp [Q]; rw [show (fun x ↦ (polyLinComb n k i₀ a x) ^ 2) = fun x ↦ ∑ m₁ : Fin (k + 1),
          ∑ m₂ : Fin (k + 1), a m₁ * a m₂ * (monoBasis n k i₀ m₁ x * monoBasis n k i₀ m₂ x) by
        ext x; simp only [polyLinComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq,
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring,
        setIntegral_finset_sum Finset.univ fun m₁ _ ↦
          integrableOn_finset_sum Finset.univ fun m₂ _ ↦ hint m₁ m₂]
      exact Finset.sum_congr rfl fun m₁ _ ↦
        (setIntegral_finset_sum Finset.univ fun m₂ _ ↦ hint m₁ m₂).trans
          (Finset.sum_congr rfl fun m₂ _ ↦ integral_const_mul _ _)
    rw [show Q = ∑ m₁ : Fin (k + 1), ∑ m₂ : Fin (k + 1), fun a : Fin (k + 1) → ℝ ↦
        a m₁ * a m₂ * ∫ x in Ω₀, monoBasis n k i₀ m₁ x * monoBasis n k i₀ m₂ x by
      ext a; rw [hQ_eq]; simp [Finset.sum_apply]]
    exact Finset.sum_induction _ (fun g : (Fin (k + 1) → ℝ) → ℝ ↦ Continuous g)
      (fun _ _ h1 h2 ↦ h1.add h2) continuous_const fun m₁ _ ↦
        Finset.sum_induction _ (fun g : (Fin (k + 1) → ℝ) → ℝ ↦ Continuous g)
          (fun _ _ h1 h2 ↦ h1.add h2) continuous_const fun m₂ _ ↦
            ((continuous_apply m₁).mul (continuous_apply m₂)).mul continuous_const
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := (isCompact_sphere (0 : Fin (k + 1) → ℝ) 1).exists_isMinOn
    ⟨(Pi.single ⟨0, Nat.succ_pos k⟩ (1 : ℝ) : Fin (k + 1) → ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]⟩ hQ_cont.continuousOn
  have hm₀_pos : 0 < Q a₀ := by
    obtain ⟨x₁, hx₁, hfx₁⟩ : ∃ x ∈ Ω₀, polyLinComb n k i₀ a₀ x ≠ 0 := by
      by_contra hall; push Not at hall
      refine (fun h0 : a₀ = 0 ↦ ?_) (polyLinComb_eq_zero_of_eq_zero_on hΩ₀ i₀ hall)
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at ha₀_mem; norm_num at ha₀_mem
    exact setIntegral_sq_pos_of_continuousOn hΩ₀
      (hcont_mem _ (Submodule.sum_mem _ fun m _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))) hx₁ hfx₁
  obtain ⟨R, hR⟩ := hΩ₀.isBounded.subset_closedBall 0
  set M : ℝ := max R 1; have hM : 1 ≤ M := le_max_right R 1
  let L_tot : ℝ := ∑ m : Fin (k + 1), (m : ℝ) * M ^ (m : ℕ); set C : ℝ := L_tot ^ 2 / (2 * Q a₀) + 1
  refine ⟨C, by positivity, hfinrank, hcont_mem, fun u hu hu_norm x hx y hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (hmem_iff u).1 hu
  have ha_ne : a ≠ 0 := by intro h0; simp [h0, polyLinComb] at hu_norm
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.2 ha_ne; have ha_norm_sq : ‖a‖ ^ 2 ≤ (Q a₀)⁻¹ := by
    have hle : Q a₀ ≤ Q (‖a‖⁻¹ • a) := ha₀_min (by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 ha_norm_pos.le), inv_mul_cancel₀ ha_norm_pos.ne'])
    dsimp [Q] at hle; rw [show (fun z ↦ (polyLinComb n k i₀ (‖a‖⁻¹ • a) z) ^ 2) =
        fun z ↦ (‖a‖⁻¹) ^ 2 * (polyLinComb n k i₀ a z) ^ 2 by
      ext z; have hsum : polyLinComb n k i₀ (‖a‖⁻¹ • a) z = ‖a‖⁻¹ * polyLinComb n k i₀ a z := by
        simp only [polyLinComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum, mul_pow], integral_const_mul, hu_norm, mul_one, inv_pow] at hle
    exact (le_inv_comm₀ (sq_pos_of_pos ha_norm_pos) hm₀_pos).2 hle
  have hcoordM {z} (hz : z ∈ Ω₀) : |z i₀| ≤ M := by
    have := mem_closedBall_zero_iff.1 (hR hz)
    have := (by simpa using PiLp.norm_apply_le z i₀ : |z i₀| ≤ ‖z‖); linarith [le_max_left R 1]
  have hdiff_abs : |polyLinComb n k i₀ a x - polyLinComb n k i₀ a y| ≤ L_tot * ‖a‖ * ‖x - y‖ := by
    rw [show polyLinComb n k i₀ a x - polyLinComb n k i₀ a y =
      ∑ m : Fin (k + 1), a m * (monoBasis n k i₀ m x - monoBasis n k i₀ m y) by
        simp only [polyLinComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
    calc |∑ m : Fin (k + 1), a m * (monoBasis n k i₀ m x - monoBasis n k i₀ m y)|
        ≤ ∑ m : Fin (k + 1), |a m * (monoBasis n k i₀ m x - monoBasis n k i₀ m y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin (k + 1), ‖a‖ * ((m : ℝ) * M ^ (m : ℕ) * ‖x - y‖) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_; rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm a m)
            ((pow_sub_pow_abs_le (m : ℕ) hM (hcoordM hx) (hcoordM hy)).trans
              (mul_le_mul_of_nonneg_left
                (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i₀) (by positivity)))
            (abs_nonneg _) (norm_nonneg a)
      _ = L_tot * ‖a‖ * ‖x - y‖ := by
          dsimp [L_tot]; simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  calc (polyLinComb n k i₀ a x - polyLinComb n k i₀ a y) ^ 2
      = |polyLinComb n k i₀ a x - polyLinComb n k i₀ a y| ^ 2 := (sq_abs _).symm
    _ ≤ (L_tot * ‖a‖ * ‖x - y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
    _ = L_tot ^ 2 * ‖a‖ ^ 2 * ‖x - y‖ ^ 2 := by ring
    _ ≤ L_tot ^ 2 * (Q a₀)⁻¹ * ‖x - y‖ ^ 2 := by gcongr
    _ ≤ 2 * C * ‖x - y‖ ^ 2 := by
        dsimp [C]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        linarith [show L_tot ^ 2 * (Q a₀)⁻¹ = 2 * (L_tot ^ 2 / (2 * Q a₀)) by field_simp]

private lemma exists_ortho_witness {n k : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : KernelProperties J) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hfinrank₀ : Module.finrank ℝ (polySubspace n k ⟨0, by omega⟩) = k + 1)
    (hcont₀ : ∀ u ∈ polySubspace n k ⟨0, by omega⟩, ContinuousOn u (closure Ω₀))
    (hlip₀ : ∀ u ∈ polySubspace n k ⟨0, by omega⟩, (∫ x in Ω₀, (u x) ^ 2) = 1 →
      ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, (u x - u y) ^ 2 ≤ 2 * C₀ * ‖x - y‖ ^ 2)
    {lam : ℝ} (hlam_pos : 0 < lam) {j : ℕ} (hjk : j ≤ k)
    (prev : Fin j → Lp ℝ 2 (volume.restrict (lam • Ω₀))) :
    ∃ v ∈ admissibleOrthoSet (lam • Ω₀) prev, -(C₀ * volume.real Ω₀ * secondMoment J / lam ^ 2) ≤
        ⟪nonlocalNeumannOp J (lam • Ω₀) v, v⟫_ℝ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have : IsFiniteMeasure (volume.restrict (lam • Ω₀)) :=
    (isBoundedOpenDomain_smul hΩ₀ hlam_pos).isFiniteMeasure
  have hmem_int (i : Fin j) (w : polySubspace n k i₀) :
      Integrable (fun y ↦ w.1 y * prev i (lam • y)) (volume.restrict Ω₀) := by
    obtain ⟨M, hM⟩ := hΩ₀.isCompact_closure.exists_bound_of_continuousOn (hcont₀ w.1 w.2)
    exact ((MeasureTheory.integrable_smul_measure
        (ENNReal.ofReal_pos.2 (pow_pos hlam_pos n)).ne' ENNReal.ofReal_ne_top).1
      (((measurePreserving_smul_set Ω₀ hlam_pos).integrable_comp_emb
        (Homeomorph.smulOfNeZero lam hlam_pos.ne').measurableEmbedding).2
        ((Lp.memLp (prev i)).integrable one_le_two))).bdd_mul
      ((hcont₀ w.1 w.2).mono subset_closure |>.aestronglyMeasurable hΩ₀.measurableSet)
      (ae_restrict_of_forall_mem hΩ₀.measurableSet fun y hy ↦ hM y (subset_closure hy))
  let T : polySubspace n k i₀ →ₗ[ℝ] (Fin j → ℝ) :=
    { toFun := fun u i ↦ ∫ y in Ω₀, u.1 y * prev i (lam • y)
      map_add' := fun u₁ u₂ ↦ by
        ext i; simp only [Submodule.coe_add, Pi.add_apply, add_mul]
        exact integral_add (hmem_int i u₁) (hmem_int i u₂)
      map_smul' := fun r u ↦ by
        ext i; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, integral_const_mul] }
  have : Module.Finite ℝ (polySubspace n k i₀) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hfin : Module.finrank ℝ (polySubspace n k i₀) = k + 1 := hfinrank₀
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    have hle_j : Module.finrank ℝ (LinearMap.range T) ≤ j :=
      (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin]); omega
  have : Nontrivial (LinearMap.ker T) := Module.nontrivial_of_finrank_pos (R := ℝ) hker_pos
  obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : LinearMap.ker T)
  have hu₀_norm_pos : 0 < ∫ y in Ω₀, (u₀.1.1 y) ^ 2 := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 u₀.1.2
    obtain ⟨x₁, hx₁, hfx₁⟩ : ∃ x ∈ Ω₀, u₀.1.1 x ≠ 0 := by
      by_contra hall; push Not at hall
      refine hu₀_ne (Subtype.ext (Subtype.ext (by simp [← ha,
        polyLinComb_eq_zero_of_eq_zero_on hΩ₀ i₀ (fun x hx ↦ ha ▸ hall x hx)])))
    exact setIntegral_sq_pos_of_continuousOn hΩ₀ (hcont₀ u₀.1.1 u₀.1.2) hx₁ hfx₁
  let c_norm : ℝ := (∫ y in Ω₀, (u₀.1.1 y) ^ 2) ^ (-(1 : ℝ) / 2)
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ c_norm * u₀.1.1 y
  have hu_mem : u ∈ polySubspace n k i₀ := Submodule.smul_mem _ c_norm u₀.1.2
  have hu_norm : ∫ y in Ω₀, (u y) ^ 2 = 1 := by
    simp only [u, mul_pow, integral_const_mul]; dsimp [c_norm]
    rw [rpow_neg_half_sq hu₀_norm_pos, inv_mul_cancel₀ hu₀_norm_pos.ne']
  refine ⟨scaledLp hΩ₀ (hcont₀ u hu_mem) hlam_pos,
    ⟨norm_scaledLp_eq_one hΩ₀ (hcont₀ u hu_mem) hu_norm hlam_pos, fun i ↦ ?_⟩,
    energy_scaledLp_ge hΩ₀ hJ hC₀ (hcont₀ u hu_mem) (hlip₀ u hu_mem hu_norm) hlam_pos⟩
  rw [inner_scaledLp_eq hΩ₀ (hcont₀ u hu_mem) hlam_pos (prev i),
    show (fun y ↦ u y * prev i (lam • y)) = fun y ↦ c_norm * (u₀.1.1 y * prev i (lam • y)) by
      ext y; dsimp [u]; ring, integral_const_mul]
  have hTi : T u₀.1 i = 0 := congrFun ((LinearMap.mem_ker).1 u₀.2) i
  change lam ^ ((n : ℝ) / 2) * (c_norm * T u₀.1 i) = 0; rw [hTi, mul_zero, mul_zero]

/-- Lemma 2.2 (`\label{lem:large_domain_gap_k}`, geometric constant): for every bounded open
domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 1`) and every mode index `k : ℕ`, there exists `C > 0` such that
`IsGeometricLipConst k Ω₀ C` holds. -/
theorem exists_isGeometricLipConst {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀) (k : ℕ) :
    ∃ C > 0, IsGeometricLipConst k Ω₀ C := by
  obtain ⟨C, hC, hfinrank, hcont, hlip⟩ := exists_polySubspace_lipConst hn hΩ₀ k
  refine ⟨C, hC, hC, polySubspace n k ⟨0, by omega⟩, hfinrank, ?_, hcont, hlip⟩
  intro u hu hzero; obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
  rw [polyLinComb_eq_zero_of_eq_zero_on hΩ₀ ⟨0, by omega⟩ hzero]; simp

/-- Lemma 2.2 (`\label{lem:large_domain_gap_k}`, higher spectral gaps): for any bounded open
domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 1`) satisfying the uniform interior sphere condition, any kernel `J`
satisfying `KernelProperties`, and any `k ≥ 1`, there exists `lam_star > 0` such that for all
`lam > lam_star`, `DomainProperties3 J (lam • Ω₀) k` holds and for every `1 ≤ j ≤ k` and every
`prev : Fin j → Lp ℝ 2 (volume.restrict (lam • Ω₀))`, `supContinuousSpectrum J (lam • Ω₀) <
orthoRayleighSup J (lam • Ω₀) prev` (and for `j = 1`, `supContinuousSpectrum J (lam • Ω₀) <
principalRayleighSup J (lam • Ω₀)`). -/
theorem large_domain_gap_k {n : ℕ} (hn : 1 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsBoundedOpenDomain Ω₀)
    (hsphere : UniformInteriorSphereCondition Ω₀)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : KernelProperties J) {k : ℕ} (hk : 1 ≤ k) :
    ∃ lam_star : ℝ, 0 < lam_star ∧ ∀ lam > lam_star, DomainProperties3 J (lam • Ω₀) k ∧
        (∀ (j : ℕ), 1 ≤ j → j ≤ k →
          ∀ prev : Fin j → Lp ℝ 2 (volume.restrict (lam • Ω₀)),
            supContinuousSpectrum J (lam • Ω₀) < orthoRayleighSup J (lam • Ω₀) prev) ∧
        supContinuousSpectrum J (lam • Ω₀) < principalRayleighSup J (lam • Ω₀) := by
  obtain ⟨C₀, hC₀, hfinrank₀, hcont₀, hlip₀⟩ := exists_polySubspace_lipConst hn hΩ₀ k
  obtain ⟨C_norm, hC_norm, hlip_norm⟩ := exists_isGeometricLipConst hn
    (isBoundedOpenDomain_smul hΩ₀ (Real.rpow_pos_of_pos hΩ₀.volume_real_pos (-(1 : ℝ) / n))) k
  obtain ⟨lam₀, hlam₀, hquarter⟩ := exists_quarter_lt_minLocalPotential hΩ₀ hsphere hJ
  obtain ⟨lam_star, hlam_star, hthresh⟩ := exists_threshold_sq_lt (lam₀ := lam₀)
    (A := C₀ * volume.real Ω₀ * secondMoment J)
    (B := C_norm * (secondMoment J / (volume.real Ω₀) ^ ((2 : ℝ) / (n : ℝ)))) hlam₀
    (mul_nonneg (mul_nonneg hC₀.le hΩ₀.volume_real_pos.le) (secondMoment_nonneg hJ))
    (mul_nonneg hC_norm.le (div_nonneg (secondMoment_nonneg hJ)
      (Real.rpow_nonneg hΩ₀.volume_real_pos.le ((2 : ℝ) / (n : ℝ)))))
  refine ⟨lam_star, hlam_star, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_trans hlam_star hlam
  obtain ⟨hlam_gt0, hA_lt, hB_lt⟩ := hthresh lam hlam
  have hmin_gt := hquarter lam hlam_gt0; have hΩ_lam := isBoundedOpenDomain_smul hΩ₀ hlam_pos
  have hortho_gap : ∀ (j : ℕ), 1 ≤ j → j ≤ k →
      ∀ prev : Fin j → Lp ℝ 2 (volume.restrict (lam • Ω₀)),
        supContinuousSpectrum J (lam • Ω₀) < orthoRayleighSup J (lam • Ω₀) prev := by
    intro j _ hjk prev; obtain ⟨v, hv_mem, hv_en⟩ :=
      exists_ortho_witness hn hΩ₀ hJ hC₀ hfinrank₀ hcont₀ hlip₀ hlam_pos hjk prev
    have hray_ge := hv_en.trans (inner_le_orthoRayleighSup hΩ_lam hJ hv_mem)
    rw [supContinuousSpectrum_eq_neg_minLocalPotential hΩ_lam hJ.continuous]
    linarith [neg_lt_neg hA_lt]
  refine ⟨?_, hortho_gap, ?_⟩
  · refine ⟨hΩ_lam, hn, hk, ?_⟩; dsimp only
    obtain ⟨hΩ_eq, hpow2⟩ := norm_domain_volume_eq hn hΩ₀ hlam_pos
    rw [hΩ_eq, hpow2]; refine ⟨C_norm, hlip_norm, ?_⟩
    rw [show C_norm * (secondMoment J / (lam ^ 2 * (volume.real Ω₀) ^ ((2 : ℝ) / (n : ℝ)))) =
      (C_norm * (secondMoment J / (volume.real Ω₀) ^ ((2 : ℝ) / (n : ℝ)))) / lam ^ 2 by ring]
    linarith [hB_lt, hmin_gt]
  · let prev₀ : Fin 1 → Lp ℝ 2 (volume.restrict (lam • Ω₀)) :=
      fun _ ↦ trivialEigenfunction (lam • Ω₀)
    obtain ⟨v₀, hv₀_mem, _⟩ :=
      exists_ortho_witness hn hΩ₀ hJ hC₀ hfinrank₀ hcont₀ hlip₀ hlam_pos hk prev₀
    have hray_eq : orthoRayleighSup J (lam • Ω₀) prev₀ = principalRayleighSup J (lam • Ω₀) :=
      le_antisymm (csSup_le ⟨_, ⟨⟨v₀, hv₀_mem⟩, rfl⟩⟩ fun _ ⟨⟨v, hv⟩, h⟩ ↦ h ▸
        inner_le_principalRayleighSup hΩ_lam hJ
          ⟨hv.1, (inner_trivialEigenfunction_eq_zero_iff hΩ_lam v).1 (hv.2 0)⟩)
        (csSup_le ⟨_, ⟨⟨v₀, hv₀_mem.1,
          (inner_trivialEigenfunction_eq_zero_iff hΩ_lam v₀).1 (hv₀_mem.2 0)⟩, rfl⟩⟩
          fun _ ⟨⟨v, hv⟩, h⟩ ↦ h ▸ inner_le_orthoRayleighSup hΩ_lam hJ ⟨hv.1, fun i ↦ by
            fin_cases i; exact (inner_trivialEigenfunction_eq_zero_iff hΩ_lam v).2 hv.2⟩)
    rw [← hray_eq]; exact hortho_gap 1 le_rfl hk prev₀
end LargeDomainGapK
end Papers.arxiv_2605_25154
