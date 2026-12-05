module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.Defs
public import CslibFrontier.Foundations.Probability.Multilinear.Basic
public import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.SmoothTests
import CslibFrontier.Foundations.Probability.LevyDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `p`-Biased Hypercontractivity, Paley–Zygmund, and `C³` Lindeberg Invariance

This module proves the `p`-biased analytic machinery needed for Appendix B of Demian Banakh and
Katzper Michno, *Boolean PCSPs through the lens of Fourier Analysis* (`arXiv:2604.22742`):

* Generalized non-symmetric Bonami `(2, 4)`-hypercontractivity for independent mean-`0`,
  unit-variance random variables with bounded fourth moment (`HasBiasedMoments`), yielding
  **Theorem B.3** (`biased_hypercontractivity_2_4`) and **Corollary B.4**
  (`biased_two_function_hypercontractivity`).
* **Theorem B.5** (`paley_zygmunt` and `paley_zygmunt_dist`): the Paley–Zygmund inequality.
* The `C³` Lindeberg replacement principle for non-symmetric `HasBiasedMoments` ensembles,
  specialized to `ε`-regular multilinear polynomials (`biased_regular_cdf_upper_bound`,
  `biased_regular_cdf_lower_bound`).
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Moment condition for possibly asymmetric standardized variables -/

/-- A real probability law `μ` has standardized first two moments and fourth moment at most `M`.
Unlike symmetric invariance hypotheses (`E[z³] = 0`), this holds for `p`-biased characters
`χ^{(p)}` for every `p ∈ (0, 1)` as well as for the standard Gaussian `𝒩(0, 1)`. -/
structure HasBiasedMoments (M : ℝ) (μ : Measure ℝ) : Prop where
  memLp_four : MemLp id 4 μ
  integral_id : ∫ z, z ∂μ = 0
  integral_sq : ∫ z, z ^ 2 ∂μ = 1
  integral_pow_four_le : ∫ z, z ^ 4 ∂μ ≤ M

theorem HasBiasedMoments.mono {M M' : ℝ} {μ : Measure ℝ} (h : HasBiasedMoments M μ)
    (hMM' : M ≤ M') : HasBiasedMoments M' μ where
  memLp_four := h.memLp_four
  integral_id := h.integral_id
  integral_sq := h.integral_sq
  integral_pow_four_le := h.integral_pow_four_le.trans hMM'

theorem HasBiasedMoments.nonneg {M : ℝ} {μ : Measure ℝ} (h : HasBiasedMoments M μ) : 0 ≤ M :=
  le_trans (integral_nonneg fun _ => by positivity) h.integral_pow_four_le

theorem HasBiasedMoments.integral_abs_pow_three_le {M : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : HasBiasedMoments M μ) :
    ∫ z, |z| ^ 3 ∂μ ≤ √M := by
  have hsq := sq_integral_abs_pow_three_le h.memLp_four
  rw [h.integral_sq, one_mul] at hsq
  have h0 : 0 ≤ ∫ z, |z| ^ 3 ∂μ := integral_nonneg fun _ => by positivity
  exact (pow_le_pow_iff_left₀ h0 (Real.sqrt_nonneg M) two_ne_zero).1
    (hsq.trans (h.integral_pow_four_le.trans_eq (Real.sq_sqrt h.nonneg).symm))

theorem HasBiasedMoments.sq_integral_pow_three_le {M : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : HasBiasedMoments M μ) :
    (∫ z, z ^ 3 ∂μ) ^ 2 ≤ M := by
  have h1 : |∫ z, z ^ 3 ∂μ| ≤ ∫ z, |z| ^ 3 ∂μ := by
    refine (abs_integral_le_integral_abs).trans_eq ?_
    congr 1; funext z; exact abs_pow z 3
  have h2 := h1.trans h.integral_abs_pow_three_le
  calc (∫ z, z ^ 3 ∂μ) ^ 2 = |∫ z, z ^ 3 ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (√M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = M := Real.sq_sqrt h.nonneg

/-- Standard Gaussian `𝒩(0, 1)` satisfies `HasBiasedMoments M` for every `M ≥ 3`. -/
theorem hasBiasedMoments_gaussianReal {M : ℝ} (hM : 3 ≤ M) :
    HasBiasedMoments M (gaussianReal 0 1) where
  memLp_four := by exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 4
  integral_id := integral_id_gaussianReal
  integral_sq := integral_sq_gaussianReal
  integral_pow_four_le := by rw [integral_pow_four_gaussianReal]; linarith

/-! ### The `p`-biased character law on `ℝ` and its product measure -/

/-- The law of the `p`-biased Fourier character `χ^{(p)}(b)` (`b ~ μ_p`) as a measure on `ℝ`. -/
noncomputable def biasedChiMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (biasedChiSingle p true) +
    ENNReal.ofReal (1 - p) • Measure.dirac (biasedChiSingle p false)

theorem isProbabilityMeasure_biasedChiMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (biasedChiMeasure p) := by
  constructor
  simp only [biasedChiMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1),
    add_sub_cancel, ENNReal.ofReal_one]

theorem integral_biasedChiMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ z, f z ∂biasedChiMeasure p =
      p * f (biasedChiSingle p true) + (1 - p) * f (biasedChiSingle p false) := by
  have hint1 : Integrable f (ENNReal.ofReal p • Measure.dirac (biasedChiSingle p true)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac (biasedChiSingle p false)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [biasedChiMeasure, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.2 hp1),
    smul_eq_mul, smul_eq_mul]

private theorem finset_sum_measure_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (t : Set α) :
    (∑ b ∈ s, μ b) t = ∑ b ∈ s, μ b t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, FunLike.coe_add, Pi.add_apply, ih]

/-- The product of `p`-biased character measures equals the discrete mixture over `{0, 1}^ι`
weighted by `bernoulliWeight p`. -/
theorem pi_biasedChiMeasure_eq_sum_dirac {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure.pi (fun _ : ι => biasedChiMeasure p) =
      ∑ x : ι → Bool, ENNReal.ofReal (bernoulliWeight p x) •
        Measure.dirac (fun i => biasedChiSingle p (x i)) := by
  have := isProbabilityMeasure_biasedChiMeasure hp0 hp1
  refine Measure.pi_eq (μ := fun _ : ι => biasedChiMeasure p) fun s hs => ?_
  rw [finset_sum_measure_apply]
  have hterm (x : ι → Bool) :
      (ENNReal.ofReal (bernoulliWeight p x) • Measure.dirac (fun i => biasedChiSingle p (x i)))
          (Set.univ.pi s) =
        ∏ i : ι, (ENNReal.ofReal (if x i = true then p else 1 - p) *
          (s i).indicator 1 (biasedChiSingle p (x i))) := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), bernoulliWeight]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by split_ifs <;> linarith)]
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases hmem : (fun i => biasedChiSingle p (x i)) ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i _ => by
        rw [Set.indicator_of_mem (hmem i (Set.mem_univ i))]; rfl
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_univ_pi, not_forall] at hmem
      obtain ⟨i₀, hi₀⟩ := hmem
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [Set.indicator_of_notMem hi₀])
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun i b => ENNReal.ofReal (if b = true then p else 1 - p) *
      (s i).indicator 1 (biasedChiSingle p b))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, biasedChiMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (hs i), Measure.dirac_apply' _ (hs i)]
  simp

private theorem integral_finset_sum_measure_aux {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (μ : β → Measure α) (f : α → ℝ)
    (hf : ∀ b ∈ s, Integrable f (μ b)) :
    ∫ a, f a ∂(∑ b ∈ s, μ b) = ∑ b ∈ s, ∫ a, f a ∂μ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have h1 : Integrable f (μ b) := hf b (Finset.mem_insert_self b s)
    have h2 : Integrable f (∑ c ∈ s, μ c) := by
      have : ∀ t : Finset β, (∀ c ∈ t, Integrable f (μ c)) → Integrable f (∑ c ∈ t, μ c) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert c t hc iht =>
          intro hct
          rw [Finset.sum_insert hc]
          exact (hct c (Finset.mem_insert_self c t)).add_measure
            (iht fun d hd => hct d (Finset.mem_insert_of_mem hd))
      exact this s fun c hc => hf c (Finset.mem_insert_of_mem hc)
    rw [integral_add_measure h1 h2, ih fun c hc => hf c (Finset.mem_insert_of_mem hc)]

theorem integral_pi_biasedChiMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : (ι → ℝ) → ℝ) :
    ∫ z, F z ∂Measure.pi (fun _ : ι => biasedChiMeasure p) =
      distExpect (bernoulliWeight p) (fun x => F (fun i => biasedChiSingle p (x i))) := by
  have := isProbabilityMeasure_biasedChiMeasure hp0 hp1
  rw [pi_biasedChiMeasure_eq_sum_dirac hp0 hp1, integral_finset_sum_measure_aux]
  · simp only [distExpect_eq_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (bernoulliWeight_nonneg hp0 hp1 x), smul_eq_mul]
  · intro x _
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem measureReal_pi_biasedChiMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Set (ι → ℝ)) :
    (Measure.pi fun _ : ι => biasedChiMeasure p).real s =
      bernoulliProb p (fun x => (fun i => biasedChiSingle p (x i)) ∈ s) := by
  classical
  have := isProbabilityMeasure_biasedChiMeasure hp0 hp1
  rw [bernoulliProb_eq_sum, Finset.sum_filter, Measure.real,
    pi_biasedChiMeasure_eq_sum_dirac hp0 hp1, finset_sum_measure_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases h : (fun i => biasedChiSingle p (x i)) ∈ s
    · simp [h, ENNReal.toReal_ofReal (bernoulliWeight_nonneg hp0 hp1 x)]
    · simp [h]
  · intro x _
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- `biasedChiMeasure p` satisfies `HasBiasedMoments (p * (1 - p))⁻¹` for every `p ∈ (0, 1)`. -/
theorem hasBiasedMoments_biasedChiMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasBiasedMoments (p * (1 - p))⁻¹ (biasedChiMeasure p) := by
  have := isProbabilityMeasure_biasedChiMeasure hp0.le hp1.le
  have h_prod_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have h1m : 0 < 1 - p := sub_pos.2 hp1
  have hchi_t : biasedChiSingle p true = √((1 - p) / p) := by
    simp only [biasedChiSingle_eq, bitVal]
    rw [Real.sqrt_mul hp0.le, Real.sqrt_div h1m.le]
    have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
    have hs1 : √(1 - p) ≠ 0 := (Real.sqrt_pos.2 h1m).ne'
    field_simp [hsp, hs1]
    exact (Real.sq_sqrt h1m.le).symm
  have hchi_f : biasedChiSingle p false = -√(p / (1 - p)) := by
    simp only [biasedChiSingle_eq, bitVal, Bool.false_eq_true, ↓reduceIte]
    rw [Real.sqrt_mul hp0.le, Real.sqrt_div hp0.le]
    have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
    have hs1 : √(1 - p) ≠ 0 := (Real.sqrt_pos.2 h1m).ne'
    field_simp [hsp, hs1]
    rw [Real.sq_sqrt hp0.le]; ring
  have hsq_t : biasedChiSingle p true ^ 2 = (1 - p) / p := by
    rw [hchi_t, Real.sq_sqrt (div_nonneg h1m.le hp0.le)]
  have hsq_f : biasedChiSingle p false ^ 2 = p / (1 - p) := by
    rw [hchi_f, neg_sq, Real.sq_sqrt (div_nonneg hp0.le h1m.le)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `MemLp id 4 (biasedChiMeasure p)` via `MemLp.of_bound`
    let M₀ : ℝ := max |biasedChiSingle p true| |biasedChiSingle p false|
    refine MemLp.of_bound aestronglyMeasurable_id M₀ ?_
    rw [ae_iff, biasedChiMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have ht : ¬ (biasedChiSingle p true ∈ {a : ℝ | ¬ ‖id a‖ ≤ M₀}) := by
      simp [M₀, Real.norm_eq_abs]
    have hf : ¬ (biasedChiSingle p false ∈ {a : ℝ | ¬ ‖id a‖ ≤ M₀}) := by
      simp [M₀, Real.norm_eq_abs]
    rw [Measure.dirac_apply, Measure.dirac_apply,
      Set.indicator_of_notMem ht, Set.indicator_of_notMem hf]
    simp
  · -- `∫ z = 0`
    change ∫ z, id z ∂biasedChiMeasure p = 0
    rw [integral_biasedChiMeasure hp0.le hp1.le id, id_eq, id_eq, hchi_t, hchi_f]
    have h1 : p * √((1 - p) / p) = √(p * (1 - p)) := by
      rw [Real.sqrt_div h1m.le, Real.sqrt_mul hp0.le]
      have hsp : √p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
      field_simp [hsp]
      nlinarith [Real.sq_sqrt hp0.le]
    have h2 : (1 - p) * √(p / (1 - p)) = √(p * (1 - p)) := by
      rw [Real.sqrt_div hp0.le, Real.sqrt_mul hp0.le]
      have hsp : √(1 - p) ≠ 0 := (Real.sqrt_pos.2 h1m).ne'
      field_simp [hsp]
      nlinarith [Real.sq_sqrt h1m.le]
    linarith
  · -- `∫ z^2 = 1`
    rw [integral_biasedChiMeasure hp0.le hp1.le (fun z => z ^ 2), hsq_t, hsq_f]
    field_simp [hp0.ne', h1m.ne']
    ring
  · -- `∫ z^4 ≤ (p * (1 - p))⁻¹`
    rw [integral_biasedChiMeasure hp0.le hp1.le (fun z => z ^ 4)]
    have h4t : biasedChiSingle p true ^ 4 = ((1 - p) / p) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq_t]
    have h4f : biasedChiSingle p false ^ 4 = (p / (1 - p)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq_f]
    rw [h4t, h4f]
    have hnum : (1 - p) ^ 3 + p ^ 3 ≤ 1 := by nlinarith [sq_nonneg p, sq_nonneg (1 - p)]
    have heq : p * ((1 - p) / p) ^ 2 + (1 - p) * (p / (1 - p)) ^ 2 =
        ((1 - p) ^ 3 + p ^ 3) / (p * (1 - p)) := by
      field_simp [hp0.ne', h1m.ne']
    rw [heq, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hnum h_prod_pos.le

/-! ### Generalized Bonami `(2, 4)`-hypercontractivity (no `E[z³] = 0` required) -/

/-- General fourth-moment expansion of `e + z * d` for mean-`0`, unit-variance `z`. -/
private theorem integral_add_mul_pow_four_mean_zero {m : Measure ℝ} [IsProbabilityMeasure m]
    (hm : MemLp id 4 m) (h1 : ∫ z, z ∂m = 0) (h2 : ∫ z, z ^ 2 ∂m = 1) (e d : ℝ) :
    ∫ z, (e + z * d) ^ 4 ∂m =
      e ^ 4 + 6 * (e ^ 2 * d ^ 2) + 4 * (e * d ^ 3) * (∫ z, z ^ 3 ∂m) +
        d ^ 4 * (∫ z, z ^ 4 ∂m) := by
  have hp (j : ℕ) (hj : j ≤ 4) : Integrable (fun z : ℝ => z ^ j) m := by
    have hmem : MemLp id (j : ℝ≥0∞) m := hm.mono_exponent (by exact_mod_cast hj)
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · have := hmem.integrable_norm_rpow (by exact_mod_cast hj0) (ENNReal.natCast_ne_top j)
      refine this.mono' (continuous_pow j).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      simp [Real.norm_eq_abs]
  have hexp : (fun z : ℝ => (e + z * d) ^ 4) = fun z =>
      e ^ 4 + (4 * e ^ 3 * d) * z + (6 * e ^ 2 * d ^ 2) * z ^ 2 +
        (4 * e * d ^ 3) * z ^ 3 + d ^ 4 * z ^ 4 := by
    funext z; ring
  rw [hexp]
  have i0 : Integrable (fun _ : ℝ => e ^ 4) m := integrable_const _
  have i1 : Integrable (fun z : ℝ => (4 * e ^ 3 * d) * z) m := by
    simpa using (hp 1 (by norm_num)).const_mul (4 * e ^ 3 * d)
  have i2 : Integrable (fun z : ℝ => (6 * e ^ 2 * d ^ 2) * z ^ 2) m :=
    (hp 2 (by norm_num)).const_mul _
  have i3 : Integrable (fun z : ℝ => (4 * e * d ^ 3) * z ^ 3) m :=
    (hp 3 (by norm_num)).const_mul _
  have i4 : Integrable (fun z : ℝ => d ^ 4 * z ^ 4) m := (hp 4 le_rfl).const_mul _
  rw [integral_add
      (f := fun z => e ^ 4 + 4 * e ^ 3 * d * z + 6 * e ^ 2 * d ^ 2 * z ^ 2 +
        4 * e * d ^ 3 * z ^ 3)
      (g := fun z => d ^ 4 * z ^ 4) (((i0.add i1).add i2).add i3) i4,
    integral_add
      (f := fun z => e ^ 4 + 4 * e ^ 3 * d * z + 6 * e ^ 2 * d ^ 2 * z ^ 2)
      (g := fun z => 4 * e * d ^ 3 * z ^ 3) ((i0.add i1).add i2) i3,
    integral_add
      (f := fun z => e ^ 4 + 4 * e ^ 3 * d * z)
      (g := fun z => 6 * e ^ 2 * d ^ 2 * z ^ 2) (i0.add i1) i2,
    integral_add (f := fun _ => e ^ 4) (g := fun z => 4 * e ^ 3 * d * z) i0 i1,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [h1, h2]
  ring

/-- Real-number induction step for non-symmetric Bonami: using `4 |m₃| |W| ≤ 2 Z + 2 m₃² Y`
(from `W² ≤ Z Y`) and `C ≥ max 16 (m₄ + 2 m₃²)`. -/
private theorem bonami_step_nonSymm {C a₂ b₂ X Y Z W m₃ m₄ : ℝ} {k : ℕ}
    (hC16 : 16 ≤ C) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hX : X ≤ C ^ (k + 1) * a₂ ^ 2) (hYk : Y ≤ C ^ k * b₂ ^ 2)
    (hCS : Z ^ 2 ≤ X * Y) (hW : W ^ 2 ≤ Z * Y) (hm : m₄ + 2 * m₃ ^ 2 ≤ C) :
    X + 6 * Z + 4 * W * m₃ + Y * m₄ ≤ C ^ (k + 1) * (a₂ + b₂) ^ 2 := by
  have hC0 : 0 ≤ C := by linarith
  have hCk : 0 ≤ C ^ k := pow_nonneg hC0 k
  -- `4 * W * m₃ ≤ 2 * Z + 2 * m₃^2 * Y`
  have hWm : 4 * W * m₃ ≤ 2 * Z + 2 * m₃ ^ 2 * Y := by
    have h1 : (2 * W * m₃) ^ 2 ≤ (Z + m₃ ^ 2 * Y) ^ 2 := by
      have hsq : 4 * m₃ ^ 2 * W ^ 2 ≤ 4 * m₃ ^ 2 * (Z * Y) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
      nlinarith [sq_nonneg (Z - m₃ ^ 2 * Y)]
    have h2 : 2 * W * m₃ ≤ Z + m₃ ^ 2 * Y :=
      (le_abs_self _).trans (abs_le_of_sq_le_sq h1 (by positivity))
    linarith
  -- `4 * Z ≤ C ^ (k + 1) * a₂ * b₂`, using `16 ≤ C`
  have hZ4 : 4 * Z ≤ C ^ (k + 1) * a₂ * b₂ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (4 * Z) ^ 2 = 16 * Z ^ 2 := by ring
      _ ≤ 16 * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by
            gcongr; exact hCS.trans (by gcongr)
      _ ≤ C * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by gcongr
      _ = (C ^ (k + 1) * a₂ * b₂) ^ 2 := by ring
  have hYm : Y * (m₄ + 2 * m₃ ^ 2) ≤ (C ^ k * b₂ ^ 2) * C :=
    (mul_le_mul_of_nonneg_left hm hY).trans
      (mul_le_mul_of_nonneg_right hYk hC0)
  calc X + 6 * Z + 4 * W * m₃ + Y * m₄
      ≤ X + 8 * Z + Y * (m₄ + 2 * m₃ ^ 2) := by linarith
    _ ≤ C ^ (k + 1) * a₂ ^ 2 + 2 * (C ^ (k + 1) * a₂ * b₂) + (C ^ k * b₂ ^ 2) * C := by
          linarith
    _ = C ^ (k + 1) * (a₂ + b₂) ^ 2 := by ring

private theorem integral_multilinearEval_pow_four_le_nonSymm_aux {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {M : ℝ}
    (hμ : ∀ i, HasBiasedMoments M (μ i)) (T : Finset ι) :
    ∀ (k : ℕ) (c : Finset ι → ℝ), (∀ S, ¬ S ⊆ T → c S = 0) → (∀ S, k < #S → c S = 0) →
      ∫ z, multilinearEval c z ^ 4 ∂Measure.pi μ ≤
        (max 16 (3 * M)) ^ k * (∫ z, multilinearEval c z ^ 2 ∂Measure.pi μ) ^ 2 := by
  classical
  set C := max 16 (3 * M)
  have hC16 : 16 ≤ C := le_max_left _ _
  have hC3M : 3 * M ≤ C := le_max_right _ _
  induction T using Finset.induction_on with
  | empty =>
    intro k c hc _
    simp only [multilinearEval_of_forall_nonempty fun S hS => hc S (by
      simpa [subset_empty, nonempty_iff_ne_empty] using hS), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have : (1 : ℝ) ≤ C ^ k := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg (c ∅ ^ 2)]
  | insert a T _ ih =>
    intro k c hc hk
    have h4 (i : ι) : MemLp id 4 (μ i) := (hμ i).memLp_four
    have hint (c' : Finset ι → ℝ) {j : ℕ} (hj : j ≤ 4) :=
      integrable_multilinearEval_pow μ h4 c' hj
    set P := Measure.pi μ
    set E := multilinearEval (multilinearExpectCoeff c a)
    set D := multilinearEval (multilinearDerivCoeff c a)
    set m₃ := ∫ z, z ^ 3 ∂μ a
    set m₄ := ∫ z, z ^ 4 ∂μ a
    have hE4 : Integrable (fun v => E v ^ 4) P := hint _ le_rfl
    have hD4 : Integrable (fun v => D v ^ 4) P := hint _ le_rfl
    have hED : Integrable (fun v => E v ^ 2 * D v ^ 2) P := by
      refine ((hE4.add hD4).div_const 2).mono'
        ((((continuous_multilinearEval _).pow 2).mul
          ((continuous_multilinearEval _).pow 2)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
      nlinarith [sq_nonneg (E v ^ 2 - D v ^ 2)]
    have hED3 : Integrable (fun v => E v * D v ^ 3) P := by
      refine ((hED.add hD4).div_const 2).mono'
        (((continuous_multilinearEval _).mul
          ((continuous_multilinearEval _).pow 3)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, Pi.add_apply]
      have hsq : |E v * D v ^ 3| = |E v * D v| * D v ^ 2 := by
        rw [abs_mul, abs_pow, show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, sq_abs, abs_mul]
        ring
      rw [hsq]
      nlinarith [sq_nonneg (|E v * D v| - D v ^ 2), sq_abs (E v * D v)]
    rw [← integral_integral_update μ (hint c (j := 4) le_rfl) a,
      ← integral_integral_update μ (hint c (j := 2) (by norm_num)) a]
    simp_rw [multilinearEval_update c a,
      integral_add_mul_pow_four_mean_zero (h4 a) (hμ a).integral_id (hμ a).integral_sq,
      integral_add_mul_sq ((h4 a).mono_exponent (by norm_num)) (hμ a).integral_id,
      (hμ a).integral_sq, mul_one]
    change ∫ v, E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2) + 4 * (E v * D v ^ 3) * m₃ + D v ^ 4 * m₄ ∂P ≤
      C ^ k * (∫ v, E v ^ 2 + D v ^ 2 ∂P) ^ 2
    rw [integral_add (f := fun v => E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2) + 4 * (E v * D v ^ 3) * m₃)
        (g := fun v => D v ^ 4 * m₄)
        ((hE4.add (hED.const_mul 6)).add ((hED3.const_mul 4).mul_const m₃))
        (hD4.mul_const m₄),
      integral_add (f := fun v => E v ^ 4 + 6 * (E v ^ 2 * D v ^ 2))
        (g := fun v => 4 * (E v * D v ^ 3) * m₃)
        (hE4.add (hED.const_mul 6)) ((hED3.const_mul 4).mul_const m₃),
      integral_add (f := fun v => E v ^ 4) (g := fun v => 6 * (E v ^ 2 * D v ^ 2))
        hE4 (hED.const_mul 6),
      integral_const_mul, integral_mul_const, integral_const_mul, integral_mul_const,
      integral_add (f := fun v => E v ^ 2) (g := fun v => D v ^ 2)
        (hint _ (by norm_num)) (hint _ (by norm_num))]
    have hX := ih k _ (multilinearExpectCoeff_eq_zero_of_not_subset hc)
      (multilinearExpectCoeff_eq_zero_of_card_lt hk a)
    rcases k with _ | k
    · have hDz : D = 0 := funext fun v => by
        simp [D, multilinearDerivCoeff_eq_zero_of_degree_zero hk a]
      simpa [hDz] using hX
    · have hCS := sq_integral_mul_le (f := fun v => E v ^ 2) (g := fun v => D v ^ 2) (P := P)
        (by simpa only [← pow_mul] using hE4) (by simpa only [← pow_mul] using hD4) hED
      simp only [← pow_mul] at hCS
      have hW := sq_integral_mul_le (f := fun v => E v * D v) (g := fun v => D v ^ 2) (P := P)
        (by simpa only [mul_pow] using hED) (by simpa only [← pow_mul] using hD4)
        (hED3.congr (ae_of_all _ fun v => by ring))
      have hW_eq : ∫ v, (E v * D v) * D v ^ 2 ∂P = ∫ v, E v * D v ^ 3 ∂P :=
        integral_congr_ae (ae_of_all _ fun v => by ring)
      have hED_eq : ∫ v, (E v * D v) ^ 2 ∂P = ∫ v, E v ^ 2 * D v ^ 2 ∂P :=
        integral_congr_ae (ae_of_all _ fun v => by ring)
      simp only [← pow_mul, Nat.reduceMul] at hW
      rw [hW_eq, hED_eq] at hW
      have hm : m₄ + 2 * m₃ ^ 2 ≤ C := by
        have h4le : m₄ ≤ M := (hμ a).integral_pow_four_le
        have h3le : m₃ ^ 2 ≤ M := (hμ a).sq_integral_pow_three_le
        linarith
      exact bonami_step_nonSymm hC16 (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => by positivity)
        (integral_nonneg fun _ => by positivity) hX
        (ih k _ (multilinearDerivCoeff_eq_zero_of_not_subset hc)
          (multilinearDerivCoeff_eq_zero_of_card_lt hk a)) hCS hW hm

/-- **Generalized Bonami `(2, 4)`-hypercontractivity** for independent `HasBiasedMoments M`
variables (no third-moment symmetry needed). -/
theorem integral_multilinearEval_pow_four_le_of_hasBiasedMoments {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {M : ℝ}
    (hμ : ∀ i, HasBiasedMoments M (μ i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) :
    ∫ z, multilinearEval c z ^ 4 ∂Measure.pi μ ≤
      (max 16 (3 * M)) ^ k * (∑ S, c S ^ 2) ^ 2 := by
  rw [← integral_multilinearEval_sq μ (fun i => (hμ i).memLp_four)
    (fun i => (hμ i).integral_id) (fun i => (hμ i).integral_sq) c]
  exact integral_multilinearEval_pow_four_le_nonSymm_aux μ hμ univ k c
    (fun S hS => absurd (subset_univ S) hS) hc

/-- **Theorem B.3 (`p`-biased `(2, 4)`-hypercontractivity)**
(`appendix/s.ptfs-low-degree-concentration.tex:110-115`). -/
theorem biased_hypercontractivity_2_4 {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p : ℝ}, lam < p → p < 1 - lam →
      ∀ Q : Finset (Fin n) → ℝ, (∀ S, k < #S → Q S = 0) →
        distExpect (bernoulliWeight p)
            (fun x => multilinearEval Q (fun i => biasedChiSingle p (x i)) ^ 4) ≤
          C * (distExpect (bernoulliWeight p)
            (fun x => multilinearEval Q (fun i => biasedChiSingle p (x i)) ^ 2)) ^ 2 := by
  let M : ℝ := (lam * (1 - lam))⁻¹
  have hM_pos : 0 < M := inv_pos.2 (mul_pos hlam0 (by linarith))
  refine ⟨(max 16 (3 * M)) ^ k, by positivity, fun {n p} hlp hpl Q hdeg => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  have := isProbabilityMeasure_biasedChiMeasure hp0.le hp1.le
  have hpp : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  have hbm : ∀ _ : Fin n, HasBiasedMoments M (biasedChiMeasure p) := fun _ =>
    (hasBiasedMoments_biasedChiMeasure hp0 hp1).mono
      (inv_anti₀ (mul_pos hlam0 (by linarith)) hpp)
  have h4 := integral_multilinearEval_pow_four_le_of_hasBiasedMoments
    (fun _ : Fin n => biasedChiMeasure p) hbm hdeg
  have h2 := integral_multilinearEval_sq (fun _ : Fin n => biasedChiMeasure p)
    (fun i => (hbm i).memLp_four) (fun i => (hbm i).integral_id)
    (fun i => (hbm i).integral_sq) Q
  rw [integral_pi_biasedChiMeasure hp0.le hp1.le (fun z => multilinearEval Q z ^ 4)] at h4
  rw [integral_pi_biasedChiMeasure hp0.le hp1.le (fun z => multilinearEval Q z ^ 2)] at h2
  rwa [← h2] at h4

/-- **Corollary B.4 (Two-function hypercontractivity)**
(`appendix/s.ptfs-low-degree-concentration.tex:117-130`). -/
theorem biased_two_function_hypercontractivity {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p : ℝ}, lam < p → p < 1 - lam →
      ∀ P Q : Finset (Fin n) → ℝ,
        (∀ S, k < #S → P S = 0) → (∀ S, k < #S → Q S = 0) →
        distExpect (bernoulliWeight p)
            (fun x => multilinearEval P (fun i => biasedChiSingle p (x i)) ^ 2 *
              multilinearEval Q (fun i => biasedChiSingle p (x i)) ^ 2) ≤
          C * distExpect (bernoulliWeight p)
              (fun x => multilinearEval P (fun i => biasedChiSingle p (x i)) ^ 2) *
            distExpect (bernoulliWeight p)
              (fun x => multilinearEval Q (fun i => biasedChiSingle p (x i)) ^ 2) := by
  obtain ⟨C, hC, hhc⟩ := biased_hypercontractivity_2_4 hlam0 hlam1 k
  refine ⟨C, hC, fun {n p} hlp hpl P Q hP hQ => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  set fP : (Fin n → Bool) → ℝ := fun x => multilinearEval P (fun i => biasedChiSingle p (x i)) ^ 2
  set fQ : (Fin n → Bool) → ℝ := fun x => multilinearEval Q (fun i => biasedChiSingle p (x i)) ^ 2
  have hCS : (distExpect (bernoulliWeight p) (fun x => fP x * fQ x)) ^ 2 ≤
      distExpect (bernoulliWeight p) (fun x => fP x ^ 2) *
        distExpect (bernoulliWeight p) (fun x => fQ x ^ 2) := by
    simp only [distExpect_eq_sum]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => √(bernoulliWeight p x) * fP x) (fun x => √(bernoulliWeight p x) * fQ x)
    have hlhs : ∑ x : Fin n → Bool,
        (√(bernoulliWeight p x) * fP x) * (√(bernoulliWeight p x) * fQ x) =
        ∑ x : Fin n → Bool, bernoulliWeight p x * (fP x * fQ x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hnn := bernoulliWeight_nonneg hp0.le hp1.le x
      calc (√(bernoulliWeight p x) * fP x) * (√(bernoulliWeight p x) * fQ x)
          = (√(bernoulliWeight p x) * √(bernoulliWeight p x)) * (fP x * fQ x) := by ring
        _ = bernoulliWeight p x * (fP x * fQ x) := by rw [Real.mul_self_sqrt hnn]
    have hr1 : ∑ x : Fin n → Bool, (√(bernoulliWeight p x) * fP x) ^ 2 =
        ∑ x : Fin n → Bool, bernoulliWeight p x * fP x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
    have hr2 : ∑ x : Fin n → Bool, (√(bernoulliWeight p x) * fQ x) ^ 2 =
        ∑ x : Fin n → Bool, bernoulliWeight p x * fQ x ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
    rwa [hlhs, hr1, hr2] at h
  have hP4 : distExpect (bernoulliWeight p) (fun x => fP x ^ 2) ≤
      C * (distExpect (bernoulliWeight p) fP) ^ 2 := by
    simpa only [fP, ← pow_mul] using hhc hlp hpl P hP
  have hQ4 : distExpect (bernoulliWeight p) (fun x => fQ x ^ 2) ≤
      C * (distExpect (bernoulliWeight p) fQ) ^ 2 := by
    simpa only [fQ, ← pow_mul] using hhc hlp hpl Q hQ
  have hnnP : 0 ≤ distExpect (bernoulliWeight p) fP :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x) (sq_nonneg _)
  have hnnQ : 0 ≤ distExpect (bernoulliWeight p) fQ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x) (sq_nonneg _)
  have hnnPQ : 0 ≤ distExpect (bernoulliWeight p) (fun x => fP x * fQ x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine (pow_le_pow_iff_left₀ hnnPQ (by positivity) two_ne_zero).1 ?_
  calc (distExpect (bernoulliWeight p) (fun x => fP x * fQ x)) ^ 2
      ≤ distExpect (bernoulliWeight p) (fun x => fP x ^ 2) *
          distExpect (bernoulliWeight p) (fun x => fQ x ^ 2) := hCS
    _ ≤ (C * (distExpect (bernoulliWeight p) fP) ^ 2) *
          (C * (distExpect (bernoulliWeight p) fQ) ^ 2) :=
        mul_le_mul hP4 hQ4
          (Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)
            (sq_nonneg _)) (by positivity)
    _ = (C * distExpect (bernoulliWeight p) fP * distExpect (bernoulliWeight p) fQ) ^ 2 := by ring

/-! ### Theorem B.5: Paley–Zygmund inequality -/

/-- **Theorem B.5 (Paley–Zygmund inequality)**
(`appendix/s.ptfs-low-degree-concentration.tex:134-148`) for finite discrete probability
distributions. -/
theorem paley_zygmunt_fin {α : Type*} [Fintype α] {μ : α → ℝ} (hμ0 : ∀ a, 0 ≤ μ a)
    (hμ1 : ∑ a, μ a = 1) {X : α → ℝ} (hX0 : ∀ a, 0 ≤ X a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hX2 : 0 < ∑ a, μ a * X a ^ 2) :
    (1 - t) ^ 2 * (∑ a, μ a * X a) ^ 2 / (∑ a, μ a * X a ^ 2) ≤
      ∑ a with t * (∑ b, μ b * X b) < X a, μ a := by
  classical
  set E1 := ∑ a, μ a * X a
  set E2 := ∑ a, μ a * X a ^ 2
  set S := Finset.univ.filter fun a => t * E1 < X a
  set P := ∑ a ∈ S, μ a
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun a _ => mul_nonneg (hμ0 a) (hX0 a)
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun a _ => hμ0 a
  have hsplit : E1 = (∑ a ∈ S, μ a * X a) + ∑ a ∈ Finset.univ.filter (fun a => ¬ (t * E1 < X a)),
      μ a * X a := (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hle_part : ∑ a ∈ Finset.univ.filter (fun a => ¬ (t * E1 < X a)), μ a * X a ≤ t * E1 := by
    calc ∑ a ∈ Finset.univ.filter (fun a => ¬ (t * E1 < X a)), μ a * X a
        ≤ ∑ a ∈ Finset.univ.filter (fun a => ¬ (t * E1 < X a)), μ a * (t * E1) :=
          Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_left (not_lt.1 (Finset.mem_filter.1 ha).2) (hμ0 a)
      _ = (∑ a ∈ Finset.univ.filter (fun a => ¬ (t * E1 < X a)), μ a) * (t * E1) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ a, μ a) * (t * E1) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg hμ0) (by positivity)
      _ = t * E1 := by rw [hμ1, one_mul]
  have hCS : (∑ a ∈ S, μ a * X a) ^ 2 ≤ P * E2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun a => √(μ a)) (fun a => √(μ a) * X a)
    have hlhs : ∑ a ∈ S, √(μ a) * (√(μ a) * X a) = ∑ a ∈ S, μ a * X a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hμ0 a)]
    have hr1 : ∑ a ∈ S, (√(μ a)) ^ 2 = P := by
      refine Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hμ0 a)
    have hr2 : ∑ a ∈ S, (√(μ a) * X a) ^ 2 ≤ E2 := by
      calc ∑ a ∈ S, (√(μ a) * X a) ^ 2
          = ∑ a ∈ S, μ a * X a ^ 2 := Finset.sum_congr rfl fun a _ => by
              rw [mul_pow, Real.sq_sqrt (hμ0 a)]
        _ ≤ ∑ a, μ a * X a ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun a =>
              mul_nonneg (hμ0 a) (sq_nonneg _)
    rw [hlhs, hr1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hr2 hP_nn)
  have hge_part : (1 - t) * E1 ≤ ∑ a ∈ S, μ a * X a := by linarith
  have hsq : ((1 - t) * E1) ^ 2 ≤ P * E2 :=
    (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 ht1) hE1_nn) hge_part 2).trans hCS
  rw [div_le_iff₀ hX2]
  simpa [mul_pow] using hsq

/-! ### `C³` Non-Symmetric Lindeberg Invariance Principle -/

/-- One-coordinate `C³` replacement step for `HasBiasedMoments M` measures:
`|E_ν[ψ(a + s b)] - E_μ[ψ(a + s b)]| ≤ (√M / 3) * C * |b|³`. -/
private theorem HasBiasedMoments.abs_integral_sub_le_of_contDiff_three {M : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBiasedMoments M μ) (hν : HasBiasedMoments M ν)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C : ℝ} (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C) (a b : ℝ) :
    |∫ s, ψ (a + s * b) ∂ν - ∫ s, ψ (a + s * b) ∂μ| ≤ √M / 3 * C * |b| ^ 3 := by
  have h := abs_integral_sub_integral_le_of_moments (n := 2)
    (by exact_mod_cast hν.memLp_four.mono_exponent (by norm_num))
    (by exact_mod_cast hμ.memLp_four.mono_exponent (by norm_num)) ?_ hψ hC a b
  · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine h.trans ((mul_le_mul_of_nonneg_left
      (add_le_add hν.integral_abs_pow_three_le hμ.integral_abs_pow_three_le)
      (by positivity)).trans_eq ?_)
    rw [show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num [Nat.factorial]]
    ring
  · intro j hj
    interval_cases j
    · simp
    · simpa using hν.integral_id.trans hμ.integral_id.symm
    · rw [hν.integral_sq, hμ.integral_sq]

private theorem hasBiasedMoments_piecewise {ι : Type*} [DecidableEq ι] {M : ℝ} (s : Finset ι)
    {μ ν : ι → Measure ℝ} (hμ : ∀ i, HasBiasedMoments M (μ i))
    (hν : ∀ i, HasBiasedMoments M (ν i)) (i : ι) :
    HasBiasedMoments M (s.piecewise ν μ i) := by
  by_cases h : i ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ h]; exact hν i
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h]; exact hμ i

private theorem integrable_comp_multilinearEval_three {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 4 (μ i)) (c : Finset ι → ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C : ℝ} (hC : ∀ y, |iteratedDeriv 3 ψ y| ≤ C) :
    Integrable (fun z => ψ (multilinearEval c z)) (Measure.pi μ) :=
  integrable_comp_of_memLp (n := 2) hψ hC
    ((memLp_multilinearEval μ (p := 4) (by norm_num) (by exact_mod_cast hμ) c).mono_exponent
      (by norm_num))

private theorem integral_abs_multilinearDerivCoeff_pow_three_le_biased {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] {M : ℝ}
    (hP : ∀ i, HasBiasedMoments M (P i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (t : ι) :
    ∫ z, |multilinearEval (multilinearDerivCoeff c t) z| ^ 3 ∂Measure.pi P ≤
      (√(max 16 (3 * M))) ^ k * multilinearInfluence c t ^ ((3 : ℝ) / 2) := by
  set C := max 16 (3 * M)
  have hC1 : 1 ≤ C := le_trans (by norm_num) (le_max_left 16 (3 * M))
  have hC0 : 0 ≤ C := by linarith
  set D := multilinearEval (multilinearDerivCoeff c t)
  set I := multilinearInfluence c t
  have hI0 : 0 ≤ I := multilinearInfluence_nonneg c t
  have hm4 (i : ι) := (hP i).memLp_four
  have h2 : ∫ z, D z ^ 2 ∂Measure.pi P = I := by
    rw [integral_multilinearEval_sq P hm4 (fun i => (hP i).integral_id)
      (fun i => (hP i).integral_sq), ← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq]
  have h4 : ∫ z, D z ^ 4 ∂Measure.pi P ≤ C ^ k * I ^ 2 := by
    rcases k with _ | k
    · have hD0 := multilinearDerivCoeff_eq_zero_of_degree_zero hc t
      have hI0' : I = 0 := by
        rw [show I = multilinearInfluence c t from rfl,
          multilinearInfluence_eq_sum_multilinearDerivCoeff_sq, hD0]; simp
      simp [D, hD0, hI0']
    · have hbon := integral_multilinearEval_pow_four_le_of_hasBiasedMoments P hP
        (multilinearDerivCoeff_eq_zero_of_card_lt hc t)
      rw [← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq] at hbon
      refine hbon.trans ?_
      have : C ^ k ≤ C ^ (k + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hC0 k) hC1
      exact mul_le_mul_of_nonneg_right this (sq_nonneg I)
  have hD2 : Integrable (fun z => D z ^ 2) (Measure.pi P) :=
    integrable_multilinearEval_pow P hm4 _ (by norm_num)
  have hD4 : Integrable (fun z => D z ^ 4) (Measure.pi P) :=
    integrable_multilinearEval_pow P hm4 _ le_rfl
  have hD3 : Integrable (fun z => |D z| ^ 3) (Measure.pi P) :=
    integrable_abs_multilinearEval_pow P hm4 _ (by norm_num)
  have hCS := sq_integral_mul_le (P := Measure.pi P) (f := fun z => |D z|)
    (g := fun z => D z ^ 2) (by simpa using hD2) (by simpa only [← pow_mul] using hD4)
    (hD3.congr (ae_of_all _ fun z => by simp only; rw [← sq_abs (D z)]; ring))
  have h3 : ∫ z, |D z| * D z ^ 2 ∂Measure.pi P = ∫ z, |D z| ^ 3 ∂Measure.pi P := by
    congr 1 with z : 1; rw [← sq_abs (D z)]; ring
  simp only [sq_abs, ← pow_mul, Nat.reduceMul] at hCS
  rw [h3, h2] at hCS
  set L := ∫ z, |D z| ^ 3 ∂Measure.pi P
  have hL0 : 0 ≤ L := integral_nonneg fun _ => by positivity
  have hR0 : 0 ≤ (√C) ^ k * I ^ ((3 : ℝ) / 2) := by positivity
  have hRsq : ((√C) ^ k * I ^ ((3 : ℝ) / 2)) ^ 2 = C ^ k * I ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hC0,
      ← Real.rpow_mul_natCast hI0]
    norm_num
  refine (pow_le_pow_iff_left₀ hL0 hR0 two_ne_zero).1 ?_
  rw [hRsq]
  calc L ^ 2 ≤ I * ∫ z, D z ^ 4 ∂Measure.pi P := hCS
    _ ≤ I * (C ^ k * I ^ 2) := mul_le_mul_of_nonneg_left h4 hI0
    _ = C ^ k * I ^ 3 := by ring

/-- **`C³` Lindeberg Invariance Principle** for independent `HasBiasedMoments M` ensembles
(no third-moment symmetry needed). -/
theorem abs_integral_comp_multilinearEval_sub_le_of_contDiff_three_biased
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {M : ℝ}
    (hμ : ∀ i, HasBiasedMoments M (μ i)) (hν : ∀ i, HasBiasedMoments M (ν i))
    {k : ℕ} {c : Finset ι → ℝ} (hc : ∀ S, k < #S → c S = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {K : ℝ} (hK : ∀ y, |iteratedDeriv 3 ψ y| ≤ K) :
    |∫ z, ψ (multilinearEval c z) ∂Measure.pi μ - ∫ z, ψ (multilinearEval c z) ∂Measure.pi ν| ≤
      K * (√M / 3 * (√(max 16 (3 * M))) ^ k * ∑ t, multilinearInfluence c t ^ ((3 : ℝ) / 2)) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hint (s : Finset ι) :
      Integrable (fun z => ψ (multilinearEval c z)) (Measure.pi (s.piecewise ν μ)) := by
    have := isProbabilityMeasure_piecewise μ ν s
    exact integrable_comp_multilinearEval_three _
      (fun i => (hasBiasedMoments_piecewise s hμ hν i).memLp_four) c hψ hK
  rw [Finset.mul_sum, Finset.mul_sum]
  refine abs_integral_pi_sub_le_sum μ ν _ fun s t ht => ?_
  have := isProbabilityMeasure_piecewise μ ν s
  have hPm := hasBiasedMoments_piecewise s hμ hν
  rw [integral_pi_piecewise_insert_sub μ ν ht hint]
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _)
    ((integrable_abs_multilinearEval_pow _ (fun i => (hPm i).memLp_four) _ (j := 3)
      (by norm_num)).const_mul (√M / 3 * K))
    (ae_of_all _ fun v => by
      simp only [multilinearEval_update c t]
      exact (hμ t).abs_integral_sub_le_of_contDiff_three (hν t) hψ hK _ _))).trans ?_
  rw [integral_const_mul]
  have hD := integral_abs_multilinearDerivCoeff_pow_three_le_biased _ hPm hc t
  calc √M / 3 * K * ∫ z, |multilinearEval (multilinearDerivCoeff c t) z| ^ 3
          ∂Measure.pi (s.piecewise ν μ)
      ≤ √M / 3 * K * ((√(max 16 (3 * M))) ^ k * multilinearInfluence c t ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ = K * (√M / 3 * (√(max 16 (3 * M))) ^ k * multilinearInfluence c t ^ ((3 : ℝ) / 2)) := by
        ring

/-- For a normalized (`∑_{S ≠ ∅} Q_S² = 1`), `ε`-regular (`∑_i w_i⁴ ≤ ε² (∑_i w_i²)²`) degree-`k`
multilinear polynomial, Cauchy–Schwarz yields `∑_i (w_i²)^{3/2} ≤ k^{3/2} ε`. -/
theorem sum_multilinearInfluence_rpow_three_halves_le_of_regular {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} {Q : Finset ι → ℝ} (hdeg : ∀ S, k < #S → Q S = 0)
    (hnorm : ∑ S with S ≠ ∅, Q S ^ 2 = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hreg : ∑ i : ι, multilinearInfluence Q i ^ 2 ≤
      ε ^ 2 * (∑ i : ι, multilinearInfluence Q i) ^ 2) :
    ∑ i : ι, multilinearInfluence Q i ^ ((3 : ℝ) / 2) ≤ (k : ℝ) ^ ((3 : ℝ) / 2) * ε := by
  have hsum_le : ∑ i : ι, multilinearInfluence Q i ≤ (k : ℝ) := by
    rw [sum_multilinearInfluence]
    calc ∑ S : Finset ι, (#S : ℝ) * Q S ^ 2
        ≤ ∑ S : Finset ι, (k : ℝ) * (if S ≠ ∅ then Q S ^ 2 else 0) := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hS : S = ∅
          · subst hS; simp
          · simp only [hS, ne_eq, not_false_eq_true, ↓reduceIte]
            rcases le_or_gt #S k with hk | hk
            · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
            · rw [hdeg S hk]; simp
      _ = (k : ℝ) * ∑ S with S ≠ ∅, Q S ^ 2 := by rw [← Finset.mul_sum, Finset.sum_filter]
      _ = (k : ℝ) := by rw [hnorm, mul_one]
  have hsum_nn : 0 ≤ ∑ i : ι, multilinearInfluence Q i :=
    Finset.sum_nonneg fun i _ => multilinearInfluence_nonneg Q i
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => √(multilinearInfluence Q i)) (fun i => multilinearInfluence Q i)
  have hlhs : ∑ i : ι, √(multilinearInfluence Q i) * multilinearInfluence Q i =
      ∑ i : ι, multilinearInfluence Q i ^ ((3 : ℝ) / 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := multilinearInfluence_nonneg Q i
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hi (by norm_num)]
    norm_num
  have hr1 : ∑ i : ι, (√(multilinearInfluence Q i)) ^ 2 = ∑ i : ι, multilinearInfluence Q i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (multilinearInfluence_nonneg Q i)
  rw [hlhs, hr1] at hCS
  have hL0 : 0 ≤ ∑ i : ι, multilinearInfluence Q i ^ ((3 : ℝ) / 2) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (multilinearInfluence_nonneg Q i) _
  have hR0 : 0 ≤ (k : ℝ) ^ ((3 : ℝ) / 2) * ε := by positivity
  refine (pow_le_pow_iff_left₀ hL0 hR0 two_ne_zero).1 ?_
  have hRsq : ((k : ℝ) ^ ((3 : ℝ) / 2) * ε) ^ 2 = (k : ℝ) ^ 3 * ε ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
    norm_num
  rw [hRsq]
  calc (∑ i : ι, multilinearInfluence Q i ^ ((3 : ℝ) / 2)) ^ 2
      ≤ (∑ i : ι, multilinearInfluence Q i) * (∑ i : ι, multilinearInfluence Q i ^ 2) := hCS
    _ ≤ (∑ i : ι, multilinearInfluence Q i) *
          (ε ^ 2 * (∑ i : ι, multilinearInfluence Q i) ^ 2) :=
        mul_le_mul_of_nonneg_left hreg hsum_nn
    _ = (∑ i : ι, multilinearInfluence Q i) ^ 3 * ε ^ 2 := by ring
    _ ≤ (k : ℝ) ^ 3 * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsum_nn hsum_le 3) (sq_nonneg ε)

/-- Smoothed CDF comparison (upper and lower) between `Q(χ^{(p)})` and `Q(𝒩^n)` for `ε`-regular
normalized degree-`k` multilinear polynomials, with parameter `η > 0`. -/
theorem biased_regular_cdf_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {p : ℝ}, lam < p → p < 1 - lam →
      ∀ (Q : Finset (Fin n) → ℝ), (∀ S, k < #S → Q S = 0) →
        (∑ S with S ≠ ∅, Q S ^ 2 = 1) →
        ∀ {ε : ℝ}, 0 ≤ ε →
          (∑ i : Fin n, multilinearInfluence Q i ^ 2 ≤
            ε ^ 2 * (∑ i : Fin n, multilinearInfluence Q i) ^ 2) →
        ∀ (u : ℝ) {η : ℝ}, 0 < η →
          (Measure.pi fun _ : Fin n => biasedChiMeasure p).real
              {z | multilinearEval Q z ≤ u} ≤
            (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
              {z | multilinearEval Q z ≤ u + η} + K * ε / η ^ 3 ∧
          (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
              {z | multilinearEval Q z ≤ u - η} - K * ε / η ^ 3 ≤
            (Measure.pi fun _ : Fin n => biasedChiMeasure p).real
              {z | multilinearEval Q z ≤ u} := by
  let M : ℝ := max 3 (lam * (1 - lam))⁻¹
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  let B₀ : ℝ := √M / 3 * (√(max 16 (3 * M))) ^ k * max 1 ((k : ℝ) ^ ((3 : ℝ) / 2))
  let K : ℝ := 2 ^ 2 * (3 + 1) ^ 3 * B₀
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun {n p} hlp hpl Q hdeg hnorm {ε} hε hreg u {η} hη => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  have := isProbabilityMeasure_biasedChiMeasure hp0.le hp1.le
  have hpp : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  have hbm_chi : ∀ _ : Fin n, HasBiasedMoments M (biasedChiMeasure p) := fun _ =>
    (hasBiasedMoments_biasedChiMeasure hp0 hp1).mono
      ((inv_anti₀ (mul_pos hlam0 (by linarith)) hpp).trans (le_max_right 3 _))
  have hbm_g : ∀ _ : Fin n, HasBiasedMoments M (gaussianReal 0 1) := fun _ =>
    hasBiasedMoments_gaussianReal hM3
  have hsum3 := sum_multilinearInfluence_rpow_three_halves_le_of_regular hdeg hnorm hε hreg
  have htest (φ : ℝ → ℝ) (C : ℝ) (hφ : ContDiff ℝ 3 φ) (hC : ∀ y, |iteratedDeriv 3 φ y| ≤ C) :
      |∫ z, φ (multilinearEval Q z) ∂Measure.pi (fun _ : Fin n => biasedChiMeasure p) -
        ∫ z, φ (multilinearEval Q z) ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)| ≤
        C * (B₀ * ε) := by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine (abs_integral_comp_multilinearEval_sub_le_of_contDiff_three_biased
      _ _ hbm_chi hbm_g hdeg hφ hC).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc √M / 3 * (√(max 16 (3 * M))) ^ k * ∑ t, multilinearInfluence Q t ^ ((3 : ℝ) / 2)
        ≤ √M / 3 * (√(max 16 (3 * M))) ^ k * ((k : ℝ) ^ ((3 : ℝ) / 2) * ε) :=
          mul_le_mul_of_nonneg_left hsum3 (by positivity)
      _ ≤ √M / 3 * (√(max 16 (3 * M))) ^ k * (max 1 ((k : ℝ) ^ ((3 : ℝ) / 2)) * ε) := by
          gcongr; exact le_max_right _ _
      _ = B₀ * ε := by dsimp only [B₀]; ring
  have hmeas_chi : AEMeasurable (multilinearEval Q)
      (Measure.pi fun _ : Fin n => biasedChiMeasure p) :=
    (continuous_multilinearEval Q).measurable.aemeasurable
  have hmeas_g : AEMeasurable (multilinearEval Q)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    (continuous_multilinearEval Q).measurable.aemeasurable
  have hKeq : (2 : ℝ) ^ (3 - 1) * ((3 : ℕ) + 1 : ℝ) ^ 3 * (B₀ * ε) = K * ε := by
    dsimp only [K]; norm_num; ring
  constructor
  · have hup := measureReal_le_le_add_div_pow_of_forall_contDiff (m := 3)
      hmeas_chi hmeas_g htest u hη
    rwa [hKeq] at hup
  · have hlo := measureReal_le_le_add_div_pow_of_forall_contDiff (m := 3)
      hmeas_g hmeas_chi (fun φ C hφ hC => (abs_sub_comm _ _).trans_le (htest φ C hφ hC))
      (u - η) hη
    rw [sub_add_cancel, hKeq] at hlo
    linarith

end Papers.arxiv_2604_22742

