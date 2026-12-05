module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.CodewordSuccess
import Mathlib.Analysis.MeanInequalities
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Polylogarithmic-Input Rate Slack for Norm-Bounded Single-Codeword Success

This module complements `Papers.arxiv_2602_05790.CodewordSuccess` in the small-vector regime
$\|U^\top W\|_\infty^4 \le M_0 \ln n$: by softening the tilted Gaussian variances and means across
all coordinates ($v'_j = (1 + \lambda_j T)^{-(1 - \theta)}$ and $\mu'_j = (1 - \theta)\mu_j$ with
$\theta = 1 / (4 (\ln n)^2)$), the single-codeword success probability gains an explicit
$\Omega(n / (\ln n)^2)$ bit slack over $2^{-n R_\star}$, strictly dominating the
$O(\log_2 n)$ polynomial $\tau$-quantization grid overhead independently of $\beta$ in Theorem B.1.

## Main declarations

* `Papers.arxiv_2602_05790.codewordSuccessNormProb_ge_of_small_norm`
* `Papers.arxiv_2602_05790.codebook_success_norm_prob_ge_of_small_norm`

## Source correspondence

* `random_coding_general.tex` (`\label{thm:fixed_sigma}`, lines 28–40 and 208–323).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Elementary Analytic and Measure-Theoretic Helpers -/

private lemma log_le_inv_mul_rpow {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    Real.log x ≤ (1 / q) * x ^ q := by
  have hpow : 0 < x ^ q := Real.rpow_pos_of_pos hx q
  have h1 : Real.log (x ^ q) ≤ x ^ q - 1 := Real.log_le_sub_one_of_pos hpow
  rw [Real.log_rpow hx] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hq, mul_comm]; linarith

private lemma two_lt_log_of_ten_le {n : ℕ} (hn : 10 ≤ n) : (2 : ℝ) < Real.log (n : ℝ) := by
  have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hprod : Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hexp2 : Real.exp 2 < (n : ℝ) := by
    have hpow : Real.exp 2 = (Real.exp (1 / 4 : ℝ)) ^ (8 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h8 : (Real.exp (1 / 4 : ℝ)) ^ (8 : ℕ) ≤ (4 / 3 : ℝ) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp14 8
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show ((4 / 3 : ℝ) ^ (8 : ℕ)) < 10 by norm_num]
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) hexp2

private lemma exp_le_one_add_two_mul_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hprod : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : (1 - x) * Real.exp x ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le]
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by
    nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ 1 - 2 * x)]
  nlinarith [show 0 < 1 - x by linarith]

private lemma integrable_sum_and_integral_sum_cs {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]; exact ⟨ha'.add h1, by rw [integral_add ha' h1, h2]⟩

private lemma memLp_sum_finset_cs {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (p : ℝ≥0∞) (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_pow_gaussianReal_cs (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact ((memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow hk).mono'
      (by fun_prop) (.of_forall fun _ ↦ by simp)

private lemma z1d_memLp_and_var_cs (l a b : ℝ) :
    MemLp (fun x : ℝ ↦ l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x)) 2 (gaussianReal 0 1) ∧
    (∫ x : ℝ, l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x) ∂gaussianReal 0 1) = 0 ∧
    Var[fun x : ℝ ↦ l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x); gaussianReal 0 1] =
      l ^ 2 * (2 * b ^ 4 + 4 * a ^ 2 * b ^ 2) := by
  set γ := gaussianReal 0 1
  have hm0 : (∫ _ : ℝ, (1 : ℝ) ∂γ) = 1 := by simp [γ]
  have hm1 : (∫ x : ℝ, x ^ 1 ∂γ) = 0 := by simp [γ]
  have hm2 : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
    simpa [γ] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hm3 : (∫ x : ℝ, x ^ 3 ∂γ) = 0 := by
    simpa [centralMoment, γ] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have hm4 : (∫ x : ℝ, x ^ 4 ∂γ) = 3 := by
    simpa [γ] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  set c4 := l ^ 2 * b ^ 4; set c3 := -(4 * l ^ 2 * a * b ^ 3)
  set c2 := 4 * l ^ 2 * a ^ 2 * b ^ 2 - 2 * l ^ 2 * b ^ 4; set c1 := 4 * l ^ 2 * a * b ^ 3
  have hp4 := (integrable_pow_gaussianReal_cs 4).const_mul c4
  have hp3 := (integrable_pow_gaussianReal_cs 3).const_mul c3
  have hp2 := (integrable_pow_gaussianReal_cs 2).const_mul c2
  have hp1 := (integrable_pow_gaussianReal_cs 1).const_mul c1
  have hp0 : Integrable (fun _ : ℝ ↦ c4 * (1 : ℝ)) γ := (integrable_const 1).const_mul c4
  have hexp2 : (fun x : ℝ ↦ (l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x)) ^ 2) =
      fun x ↦ (((c4 * x ^ 4 + c3 * x ^ 3) + c2 * x ^ 2) + c1 * x ^ 1) + c4 * (1 : ℝ) := by
    ext x; simp only [c4, c3, c2, c1]; ring
  have hmem : MemLp (fun x : ℝ ↦ l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x)) 2 γ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (by rw [hexp2]; exact (((hp4.add hp3).add hp2).add hp1).add hp0)
  have hmean : (∫ x : ℝ, l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x) ∂γ) = 0 := by
    have hi2 := integrable_pow_gaussianReal_cs 2
    have hsub1 : Integrable (fun x : ℝ ↦ b ^ 2 * (x ^ 2 - 1)) γ :=
      (hi2.sub (integrable_const 1)).const_mul (b ^ 2)
    have hlin : Integrable (fun x : ℝ ↦ (2 * a * b) * x) γ :=
      (by simpa using integrable_pow_gaussianReal_cs 1 : Integrable (fun x : ℝ ↦ x) γ).const_mul _
    rw [integral_const_mul, integral_sub hsub1 hlin,
      show (fun x : ℝ ↦ b ^ 2 * (x ^ 2 - 1)) = fun x ↦ b ^ 2 * (x ^ 2 - 1) from rfl,
      integral_const_mul (b ^ 2) (fun x : ℝ ↦ x ^ 2 - 1) (μ := γ),
      integral_sub hi2 (integrable_const 1), integral_const_mul, hm2, hm0,
      show (∫ x : ℝ, x ∂γ) = 0 from by simp [γ]]; ring
  refine ⟨hmem, hmean, ?_⟩
  rw [variance_eq_sub hmem, hmean]
  change (∫ x : ℝ, (l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x)) ^ 2 ∂γ) - 0 ^ 2 = _
  rw [hexp2, integral_add (f := fun x : ℝ ↦ ((c4 * x ^ 4 + c3 * x ^ 3) + c2 * x ^ 2) + c1 * x ^ 1)
      (g := fun _ ↦ c4 * 1) (((hp4.add hp3).add hp2).add hp1) hp0,
    integral_add (f := fun x : ℝ ↦ (c4 * x ^ 4 + c3 * x ^ 3) + c2 * x ^ 2)
      (g := fun x ↦ c1 * x ^ 1) ((hp4.add hp3).add hp2) hp1,
    integral_add (f := fun x : ℝ ↦ c4 * x ^ 4 + c3 * x ^ 3) (g := fun x ↦ c2 * x ^ 2)
      (hp4.add hp3) hp2,
    integral_add (f := fun x : ℝ ↦ c4 * x ^ 4) (g := fun x ↦ c3 * x ^ 3) hp4 hp3,
    integral_const_mul c4, integral_const_mul c3, integral_const_mul c2,
    integral_const_mul c1, integral_const_mul c4, hm0, hm1, hm2, hm3, hm4]
  simp only [c4, c3, c2, c1]; ring

private lemma zsum_memLp_mean_var_cs {n : ℕ} (lam a b : Fin n → ℝ) :
    MemLp (fun g : Fin n → ℝ ↦ ∑ j : Fin n,
        lam j * (b j ^ 2 * (g j ^ 2 - 1) - 2 * a j * b j * g j))
      2 (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ∧
    (∫ g : Fin n → ℝ, (∑ j : Fin n, lam j * (b j ^ 2 * (g j ^ 2 - 1) - 2 * a j * b j * g j))
        ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 0 ∧
    Var[fun g : Fin n → ℝ ↦ ∑ j : Fin n, lam j * (b j ^ 2 * (g j ^ 2 - 1) - 2 * a j * b j * g j);
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 1] =
      ∑ j : Fin n, lam j ^ 2 * (2 * b j ^ 4 + 4 * a j ^ 2 * b j ^ 2) := by
  set X : Fin n → ℝ → ℝ := fun j x ↦ lam j * (b j ^ 2 * (x ^ 2 - 1) - 2 * a j * b j * x)
  have hX_mem : ∀ j : Fin n, MemLp (X j) 2 (gaussianReal 0 1) := fun j ↦
    (z1d_memLp_and_var_cs (lam j) (a j) (b j)).1
  have hcomp : ∀ j : Fin n, MemLp (fun g : Fin n → ℝ ↦ X j (g j)) 2
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := fun j ↦
    (hX_mem j).comp_measurePreserving (measurePreserving_eval _ j)
  obtain ⟨_, hZ_sum_int⟩ := integrable_sum_and_integral_sum_cs
    (P := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) Finset.univ
    (fun j (g : Fin n → ℝ) ↦ X j (g j)) fun j _ ↦ (hcomp j).integrable (by norm_num)
  refine ⟨memLp_sum_finset_cs (P := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) Finset.univ
      (fun j (g : Fin n → ℝ) ↦ X j (g j)) 2 fun j _ ↦ hcomp j, ?_, ?_⟩
  · rw [hZ_sum_int]; exact Finset.sum_eq_zero fun j _ ↦ by
      have hXc : Continuous (X j) := by simp only [X]; fun_prop
      have hev := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (measurable_pi_apply j).aemeasurable hXc.aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq] at hev
      rw [← hev]; exact (z1d_memLp_and_var_cs (lam j) (a j) (b j)).2.1
  · rw [show (fun g : Fin n → ℝ ↦ ∑ j : Fin n, X j (g j)) = ∑ j : Fin n, fun g ↦ X j (g j) by
        ext g; simp [Finset.sum_apply], variance_sum_pi hX_mem]
    exact Finset.sum_congr rfl fun j _ ↦ (z1d_memLp_and_var_cs (lam j) (a j) (b j)).2.2

private lemma pi_gaussianReal_eq_map_affine_cs {n : ℕ} (μ : Fin n → ℝ) (vNN : Fin n → ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun (g : Fin n → ℝ) j ↦ μ j + √(vNN j : ℝ) * g j) =
      Measure.pi fun j : Fin n ↦ gaussianReal (μ j) (vNN j) := by
  have hcoord : ∀ j : Fin n,
      (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ μ j + √(vNN j : ℝ) * x) =
        gaussianReal (μ j) (vNN j) := fun j ↦ by
    rw [show (fun x : ℝ ↦ μ j + √(vNN j : ℝ) * x) =
        (fun z : ℝ ↦ z + μ j) ∘ (fun x : ℝ ↦ √(vNN j : ℝ) * x) by funext x; simp [add_comm],
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1; · ring
    · exact NNReal.coe_injective (by simp [Real.sq_sqrt (NNReal.coe_nonneg (vNN j))])
  have : ∀ j : Fin n,
      SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ μ j + √(vNN j : ℝ) * x)) :=
    fun j ↦ by rw [hcoord j]; infer_instance
  simpa [hcoord] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1)
    (f := fun j (x : ℝ) ↦ μ j + √(vNN j : ℝ) * x)
    fun _ ↦ (by fun_prop : Measurable _).aemeasurable

private lemma binary_neg_entropy_ge_cs {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    -Real.log 2 ≤ q * Real.log q + (1 - q) * Real.log (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * q) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - q)) by positivity)
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq₀.ne'] at h1
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1q.ne'] at h2
  have hs₁ : q * ((2 * q)⁻¹ - 1) = 1 / 2 - q := by field_simp [hq₀.ne']
  have hs₂ : (1 - q) * ((2 * (1 - q))⁻¹ - 1) = 1 / 2 - (1 - q) := by field_simp [h1q.ne']
  nlinarith [mul_le_mul_of_nonneg_left h1 hq₀.le, mul_le_mul_of_nonneg_left h2 h1q.le]

private lemma log_measureReal_ge_of_klDiv_cs {Ω : Type*} [MeasurableSpace Ω] {Q P₀ : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] (hkl_fin : klDiv Q P₀ ≠ ∞)
    {E : Set Ω} (hE : MeasurableSet E) (hQE : 0 < Q.real E) :
    0 < P₀.real E ∧ -((klDiv Q P₀).toReal + Real.log 2) / Q.real E ≤ Real.log (P₀.real E) := by
  obtain ⟨hQP, hint_llr⟩ := klDiv_ne_top_iff.mp hkl_fin
  have hint_kl : Integrable (fun y ↦ klFun (Q.rnDeriv P₀ y).toReal) P₀ :=
    (integrable_klFun_rnDeriv_iff hQP).mpr hint_llr
  have hp_pos : 0 < P₀.real E := by
    by_contra! hle
    have hPE0 := (measureReal_eq_zero_iff (h := measure_ne_top P₀ E)).mp
      (le_antisymm hle measureReal_nonneg)
    linarith [(measureReal_eq_zero_iff (h := measure_ne_top Q E)).mpr (hQP hPE0)]
  refine ⟨hp_pos, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl_nn : 0 ≤ (klDiv Q P₀).toReal := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P₀) (s := Eᶜ)) with hp_c0 | hp_c_pos
  · have hc := measureReal_compl (μ := P₀) hE; simp only [probReal_univ] at hc
    rw [show P₀.real E = 1 by linarith, Real.log_one]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hQE.le
  · have hset_bound : ∀ A : Set Ω, MeasurableSet A → 0 < P₀.real A →
        Q.real A * Real.log (Q.real A / P₀.real A) + P₀.real A - Q.real A ≤
          ∫ y in A, klFun (Q.rnDeriv P₀ y).toReal ∂P₀ := fun A _ hpA ↦ by
      have hint_rn : Integrable (fun y ↦ (Q.rnDeriv P₀ y).toReal) P₀ :=
        Measure.integrable_toReal_rnDeriv
      have hset_rn : ∫ y in A, (Q.rnDeriv P₀ y).toReal ∂P₀ = Q.real A :=
        Measure.setIntegral_toReal_rnDeriv hQP A
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := Q) (s := A)) with hqA0 | hqA
      · rw [← hqA0]; simp only [zero_div, Real.log_zero, mul_zero, zero_add, sub_zero]
        have hae0 : (fun y ↦ (Q.rnDeriv P₀ y).toReal) =ᵐ[P₀.restrict A] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
            hint_rn.integrableOn).mp (hset_rn.trans hqA0.symm)
        have hae_kl : (fun y ↦ klFun (Q.rnDeriv P₀ y).toReal) =ᵐ[P₀.restrict A]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [hae0] with y hy
          change (Q.rnDeriv P₀ y).toReal = 0 at hy; rw [hy, klFun_zero]
        rw [integral_congr_ae hae_kl, setIntegral_const, smul_eq_mul, mul_one]
      · set r := Q.real A / P₀.real A; have hr : 0 < r := div_pos hqA hpA
        have htan : ∀ u : ℝ, 0 ≤ u → klFun r + Real.log r * (u - r) ≤ klFun u := fun u hu ↦ by
          rcases eq_or_lt_of_le hu with rfl | hu_pos
          · rw [klFun_zero, klFun_apply]; nlinarith
          · have hlog := Real.log_le_sub_one_of_pos (div_pos hr hu_pos)
            rw [Real.log_div hr.ne' hu_pos.ne'] at hlog
            have hs : u * (r / u - 1) = r - u := by field_simp [hu_pos.ne']
            rw [klFun_apply, klFun_apply]; nlinarith [mul_le_mul_of_nonneg_left hlog hu_pos.le]
        have hint_c : IntegrableOn (fun _ : Ω ↦ klFun r) A P₀ :=
          integrableOn_const (measure_ne_top _ _)
        have hint_s : IntegrableOn (fun y ↦ (Q.rnDeriv P₀ y).toReal - r) A P₀ :=
          hint_rn.integrableOn.sub (integrableOn_const (measure_ne_top _ _))
        have hle_int := setIntegral_mono_ae_restrict (hint_c.add (hint_s.const_mul _))
          hint_kl.integrableOn (.of_forall fun _ ↦ htan _ ENNReal.toReal_nonneg)
        change (∫ y in A, klFun r + Real.log r * ((Q.rnDeriv P₀ y).toReal - r) ∂P₀) ≤ _ at hle_int
        rw [integral_add hint_c (hint_s.const_mul _), integral_const_mul,
          integral_sub hint_rn.integrableOn (integrableOn_const (measure_ne_top _ _)),
          setIntegral_const, setIntegral_const, hset_rn] at hle_int
        simp only [smul_eq_mul, klFun_apply r] at hle_int
        have hpr : P₀.real A * r = Q.real A := by simp only [r]; field_simp [hpA.ne']
        linarith
    have hsum_kl : Q.real E * Real.log (Q.real E / P₀.real E) + P₀.real E - Q.real E +
        (Q.real Eᶜ * Real.log (Q.real Eᶜ / P₀.real Eᶜ) + P₀.real Eᶜ - Q.real Eᶜ) ≤
        (klDiv Q P₀).toReal := by
      rw [toReal_klDiv_eq_integral_klFun hQP, ← integral_add_compl hE hint_kl]
      linarith [hset_bound E hE hp_pos, hset_bound Eᶜ hE.compl hp_c_pos]
    have hP_sum : P₀.real E + P₀.real Eᶜ = 1 := by
      have hc := measureReal_compl (μ := P₀) hE; simp only [probReal_univ] at hc; linarith
    have hQ_sum : Q.real E + Q.real Eᶜ = 1 := by
      have hc := measureReal_compl (μ := Q) hE; simp only [probReal_univ] at hc; linarith
    have hd1 := Real.log_div hQE.ne' hp_pos.ne'
    rw [div_le_iff₀ hQE]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := Q) (s := Eᶜ)) with hq_c0 | hq_c_pos
    · have hq_c0' : Q.real Eᶜ = 0 := hq_c0.symm; have hq_e1 : Q.real E = 1 := by linarith
      rw [hq_e1, hq_c0'] at hsum_kl
      simp only [one_div, Real.log_inv, one_mul, zero_div, Real.log_zero, zero_mul] at hsum_kl
      rw [hq_e1]; linarith
    · have hlog_pc : Real.log (P₀.real Eᶜ) ≤ 0 := Real.log_nonpos hp_c_pos.le (by linarith)
      have hbin := binary_neg_entropy_ge_cs hQE (by linarith : Q.real E < 1)
      rw [show 1 - Q.real E = Q.real Eᶜ by linarith] at hbin
      rw [hd1, Real.log_div hq_c_pos.ne' hp_c_pos.ne'] at hsum_kl; nlinarith

/-! ### Softened Tilting in the Small-Norm Regime -/

private lemma softened_kl_div_le {n : ℕ} {Rstar : ℝ}
    {lam Wt : Fin n → ℝ} (hlam : ∀ j : Fin n, 0 ≤ lam j)
    (T τ θ : ℝ) (hT_pos : 0 < T) (hτ_pos : 0 < τ) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 16)
    (hτ_sq_eq : τ ^ 2 * (∑ j, lam j / (1 + lam j * T)) =
      T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2)
    (hrate_eq : ∑ j, Real.log (1 + lam j * T) = 2 * (n : ℝ) * Rstar * Real.log 2) :
    let vNN' : Fin n → ℝ≥0 := fun j ↦ Real.toNNReal (((1 + lam j * T)⁻¹) ^ (1 - θ))
    let μ' : Fin n → ℝ := fun j ↦ (1 - θ) * ((T / τ) * Wt j * lam j / (1 + lam j * T))
    let Q' : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ gaussianReal (μ' j) (vNN' j)
    let P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    klDiv Q' P₀ ≠ ∞ ∧
      (klDiv Q' P₀).toReal ≤ (1 - θ) * ((n : ℝ) * (Rstar * Real.log 2)) := by
  intro vNN' μ' Q' P₀
  set D_den := ∑ j : Fin n, lam j / (1 + lam j * T)
  set D_num := ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2
  set v : Fin n → ℝ := fun j ↦ (1 + lam j * T)⁻¹
  set v' : Fin n → ℝ := fun j ↦ (v j) ^ (1 - θ)
  set μ : Fin n → ℝ := fun j ↦ (T / τ) * Wt j * lam j / (1 + lam j * T)
  have h1p_ge1 : ∀ j : Fin n, 1 ≤ 1 + lam j * T := fun j ↦ by nlinarith only [hlam j, hT_pos]
  have hv_pos : ∀ j : Fin n, 0 < v j := fun j ↦ inv_pos.mpr (by linarith only [h1p_ge1 j])
  have hv'_pos : ∀ j : Fin n, 0 < v' j := fun j ↦ Real.rpow_pos_of_pos (hv_pos j) _
  have hvNN'_coe : ∀ j : Fin n, (vNN' j : ℝ) = v' j := fun j ↦ Real.coe_toNNReal _ (hv'_pos j).le
  have hvNN'_ne : ∀ j : Fin n, vNN' j ≠ 0 := fun j h0 ↦ by
    have := hvNN'_coe j; rw [h0, NNReal.coe_zero] at this; linarith only [hv'_pos j, this]
  have hkl_fin : klDiv Q' P₀ ≠ ∞ :=
    klDiv_pi_gaussianReal_ne_top μ' (fun _ ↦ 0) hvNN'_ne fun _ ↦ one_ne_zero
  refine ⟨hkl_fin, ?_⟩
  have hraw := toReal_klDiv_pi_gaussianReal μ' (fun _ : Fin n ↦ (0 : ℝ))
    hvNN'_ne fun _ ↦ one_ne_zero
  change (klDiv Q' P₀).toReal = _ at hraw; rw [hraw]
  have h1p_ne : ∀ j : Fin n, 1 + lam j * T ≠ 0 := fun j ↦ by linarith only [h1p_ge1 j]
  have hμ_sq_sum : ∑ j : Fin n, μ j ^ 2 = T * D_den := by
    have hrew : ∑ j : Fin n, μ j ^ 2 = (T ^ 2 / τ ^ 2) * D_num := by
      simp only [μ, D_num, Finset.mul_sum, div_pow, mul_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change τ ^ 2 * D_den = T * D_num at hτ_sq_eq
    rw [hrew, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hτ_pos.ne')]
    linear_combination T * hτ_sq_eq.symm
  have hv_sum : ∑ j : Fin n, (v j - 1) = -(T * D_den) := by
    simp only [v, D_den, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [h1p_ne j]; ring
  have hpt_kl : ∀ j : Fin n,
      Real.log (((1 : ℝ≥0) : ℝ) / (vNN' j : ℝ)) +
        ((vNN' j : ℝ) + (μ' j - 0) ^ 2) / ((1 : ℝ≥0) : ℝ) - 1 ≤
      (1 - θ) * (Real.log (1 + lam j * T) + (v j - 1) + μ j ^ 2) := fun j ↦ by
    simp only [NNReal.coe_one, div_one, sub_zero, one_div, hvNN'_coe j]
    have hlogv : Real.log (v' j)⁻¹ = (1 - θ) * Real.log (1 + lam j * T) := by
      rw [Real.log_inv, show v' j = (v j) ^ (1 - θ) from rfl, Real.log_rpow (hv_pos j),
        show v j = (1 + lam j * T)⁻¹ from rfl, Real.log_inv]; ring
    have hym : v' j ≤ (1 - θ) * v j + θ := by
      simpa [v', mul_one] using Real.geom_mean_le_arith_mean2_weighted (by linarith only [hθ_le])
        hθ_pos.le (hv_pos j).le zero_le_one (by ring)
    have hμ_le : μ' j ^ 2 ≤ (1 - θ) * μ j ^ 2 := by
      rw [show μ' j ^ 2 = (1 - θ) ^ 2 * μ j ^ 2 by simp only [μ']; ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hθ_pos, hθ_le]) (sq_nonneg _)
    have hv_comb : v' j - 1 ≤ (1 - θ) * (v j - 1) := by
      calc v' j - 1 ≤ (1 - θ) * v j + θ - 1 := by linarith only [hym]
        _ = (1 - θ) * (v j - 1) := by ring
    rw [hlogv]
    calc (1 - θ) * Real.log (1 + lam j * T) + (v' j + μ' j ^ 2) - 1
        = (1 - θ) * Real.log (1 + lam j * T) + (v' j - 1) + μ' j ^ 2 := by ring
      _ ≤ (1 - θ) * Real.log (1 + lam j * T) + (1 - θ) * (v j - 1) + (1 - θ) * μ j ^ 2 := by
          linarith only [hv_comb, hμ_le]
      _ = (1 - θ) * (Real.log (1 + lam j * T) + (v j - 1) + μ j ^ 2) := by ring
  have hsum_kl : ∑ j : Fin n,
      (Real.log (((1 : ℝ≥0) : ℝ) / (vNN' j : ℝ)) +
        ((vNN' j : ℝ) + (μ' j - 0) ^ 2) / ((1 : ℝ≥0) : ℝ) - 1) ≤
      (1 - θ) * (2 * ((n : ℝ) * (Rstar * Real.log 2))) := by
    calc _ ≤ ∑ j : Fin n, (1 - θ) * (Real.log (1 + lam j * T) + (v j - 1) + μ j ^ 2) :=
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt_kl j
      _ = (1 - θ) * (2 * ((n : ℝ) * (Rstar * Real.log 2))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hrate_eq, hv_sum,
          hμ_sq_sum]; ring
  exact (mul_le_mul_of_nonneg_left hsum_kl (by norm_num)).trans_eq (by ring)

private lemma softened_ha'_sq_le {w l T τ θ M₂ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 16)
    (h1p : 1 ≤ 1 + l * T) (hτ_ne : τ ≠ 0) (hw_le : w ^ 2 ≤ M₂) :
    (w - τ * ((1 - θ) * ((T / τ) * w * l / (1 + l * T)))) ^ 2 ≤
      (w / (1 + l * T)) ^ 2 + θ * M₂ := by
  have h1p_ne : 1 + l * T ≠ 0 := by linarith only [h1p]
  have h1 : τ * ((1 - θ) * ((T / τ) * w * l / (1 + l * T))) =
      (1 - θ) * (w * (l * T) / (1 + l * T)) := by
    field_simp [hτ_ne, h1p_ne]
  have ha'_eq : w - τ * ((1 - θ) * ((T / τ) * w * l / (1 + l * T))) =
      (1 - θ) * (w / (1 + l * T)) + θ * w := by
    rw [h1]; field_simp [h1p_ne]; ring
  have hconv : ((1 - θ) * (w / (1 + l * T)) + θ * w) ^ 2 ≤
      (1 - θ) * (w / (1 + l * T)) ^ 2 + θ * w ^ 2 := by
    have h0 : 0 ≤ θ * (1 - θ) * (w / (1 + l * T) - w) ^ 2 :=
      mul_nonneg (mul_nonneg hθ_pos.le (by linarith only [hθ_le])) (sq_nonneg _)
    linarith only [h0, show ((1 - θ) * (w / (1 + l * T)) + θ * w) ^ 2 =
      (1 - θ) * (w / (1 + l * T)) ^ 2 + θ * w ^ 2 -
        θ * (1 - θ) * (w / (1 + l * T) - w) ^ 2 by ring]
  rw [ha'_eq]
  exact hconv.trans (add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hθ_pos]))
    (mul_le_mul_of_nonneg_left hw_le hθ_pos.le))

private lemma softened_hrpow_small {n : ℕ} {θ x : ℝ} (hn_pos : 0 < (n : ℝ)) (hθ_pos : 0 < θ)
    (h2θ_log : 2 * θ * Real.log (n : ℝ) ≤ 1 / 2) (hx1 : 1 ≤ x) (hxn : x ≤ (n : ℝ) ^ 2) :
    x ^ θ ≤ 1 + 4 * θ * Real.log (n : ℝ) := by
  have h1 := Real.rpow_le_rpow (by linarith only [hx1]) hxn hθ_pos.le
  have h2 : ((n : ℝ) ^ 2) ^ θ = Real.exp (2 * θ * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le,
      Real.rpow_def_of_pos hn_pos]; congr 1; push_cast; ring
  rw [h2] at h1
  exact h1.trans ((exp_le_one_add_two_mul_of_le_half (by positivity) h2θ_log).trans_eq (by ring))

private lemma softened_hlam_bp_large {n : ℕ} {τ M₂ θ l x : ℝ} (hn_pos : 0 < (n : ℝ))
    (hn_ge1 : (1 : ℝ) ≤ (n : ℝ)) (hθ_le : θ ≤ 1 / 16)
    (hτ_sq_le : τ ^ 2 ≤ M₂) (hln : l ≤ (n : ℝ))
    (hx1 : 1 ≤ x) (hxn : (n : ℝ) ^ 2 < x) :
    l * (τ * √((x⁻¹) ^ (1 - θ))) ^ 2 ≤ M₂ / √(n : ℝ) := by
  have hx0 : 0 < x := by linarith only [hx1]
  have hM₂_nn : 0 ≤ M₂ := (sq_nonneg τ).trans hτ_sq_le
  have hv'_pos : 0 < (x⁻¹) ^ (1 - θ) := Real.rpow_pos_of_pos (inv_pos.mpr hx0) _
  have hv'_le : (x⁻¹) ^ (1 - θ) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.inv_rpow hx0.le, Real.rpow_neg hn_pos.le]
    have hpow : ((n : ℝ) ^ 2) ^ (1 - θ) ≤ x ^ (1 - θ) :=
      Real.rpow_le_rpow (sq_nonneg _) hxn.le (by linarith only [hθ_le])
    have hn2 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ ((n : ℝ) ^ 2) ^ (1 - θ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by push_cast; linarith only [hθ_le])
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) (hn2.trans hpow)
  calc l * (τ * √((x⁻¹) ^ (1 - θ))) ^ 2 = l * τ ^ 2 * (x⁻¹) ^ (1 - θ) := by
        rw [mul_pow, Real.sq_sqrt hv'_pos.le]; ring
    _ ≤ (n : ℝ) * M₂ * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul (mul_le_mul hln hτ_sq_le (sq_nonneg _) hn_pos.le) hv'_le hv'_pos.le
          (by positivity)
    _ = M₂ / √(n : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_comm (n : ℝ) M₂, mul_assoc]
        conv_rhs => rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
        conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; congr 2; norm_num

private lemma softened_mean_sq_le {n : ℕ} {Rstar η M₀ : ℝ} (hn_pos : 0 < (n : ℝ))
    (hn_ge1 : (1 : ℝ) ≤ (n : ℝ)) (hR : 0 < Rstar)
    (hM₀ : 0 < M₀) (hlogn_pos : 0 < Real.log (n : ℝ)) {lam Wt : Fin n → ℝ}
    (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (hWt_sq_le : ∀ j : Fin n, Wt j ^ 2 ≤ √(M₀ * Real.log (n : ℝ)))
    (T τ θ : ℝ) (hT_pos : 0 < T) (hτ_pos : 0 < τ) (hT_lb : 2 * Real.log 2 * Rstar ≤ T)
    (hτ_sq_le : τ ^ 2 ≤ √(M₀ * Real.log (n : ℝ))) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 16)
    (h2θ_log : 2 * θ * Real.log (n : ℝ) ≤ 1 / 2)
    (hτ_sq_eq : τ ^ 2 * (∑ j, lam j / (1 + lam j * T)) =
      T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2)
    (hD_eq : (n : ℝ) * rcDistortionVecParam lam Wt T = ∑ j, Wt j ^ 2 * lam j / (1 + lam j * T))
    (hmean_err :
      θ * √(M₀ * Real.log (n : ℝ)) +
          2 * θ * Real.log (n : ℝ) * √(M₀ * Real.log (n : ℝ)) / (Rstar * Real.log 2) +
          √(M₀ * Real.log (n : ℝ)) / √(n : ℝ) ≤ η / 2) :
    let v' : Fin n → ℝ := fun j ↦ ((1 + lam j * T)⁻¹) ^ (1 - θ)
    let μ' : Fin n → ℝ := fun j ↦ (1 - θ) * ((T / τ) * Wt j * lam j / (1 + lam j * T))
    let a' : Fin n → ℝ := fun j ↦ Wt j - τ * μ' j
    let b' : Fin n → ℝ := fun j ↦ τ * √(v' j)
    ∑ j : Fin n, lam j * (a' j ^ 2 + b' j ^ 2) ≤
      (n : ℝ) * (rcDistortionVecParam lam Wt T + η / 2) := by
  intro v' μ' a' b'
  set Rnat := Rstar * Real.log 2
  set M₂ := √(M₀ * Real.log (n : ℝ))
  set Dstar := rcDistortionVecParam lam Wt T
  set D_num := ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2
  set a : Fin n → ℝ := fun j ↦ Wt j / (1 + lam j * T)
  set b : Fin n → ℝ := fun j ↦ τ / √(1 + lam j * T)
  have h1p_ge1 : ∀ j : Fin n, 1 ≤ 1 + lam j * T := fun j ↦ by nlinarith only [hlam j, hT_pos]
  have h1p_pos : ∀ j : Fin n, 0 < 1 + lam j * T := fun j ↦ by linarith only [h1p_ge1 j]
  have h1p_ne : ∀ j : Fin n, 1 + lam j * T ≠ 0 := fun j ↦ (h1p_pos j).ne'
  have hv'_pos : ∀ j : Fin n, 0 < v' j := fun j ↦
    Real.rpow_pos_of_pos (inv_pos.mpr (h1p_pos j)) _
  have hab_mean : ∑ j : Fin n, lam j * (a j ^ 2 + b j ^ 2) = (n : ℝ) * Dstar := by
    have hb_sum : ∑ j : Fin n, lam j * b j ^ 2 = T * D_num := by
      rw [← hτ_sq_eq]; simp only [b, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (h1p_pos j).le]; ring
    simp_rw [mul_add, Finset.sum_add_distrib]; rw [hb_sum]
    simp only [a, div_pow, D_num, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ ↦ show lam j * (Wt j ^ 2 / (1 + lam j * T) ^ 2) +
        T * (Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) = Wt j ^ 2 * lam j / (1 + lam j * T) by
      field_simp [h1p_ne j]), hD_eq]
  have hlam_T_le : ∀ j : Fin n, lam j / (1 + lam j * T) ≤ 1 / (2 * Rnat) := fun j ↦
    ((div_le_div_iff₀ (h1p_pos j) hT_pos).mpr
      (by nlinarith only [hlam j, hT_pos])).trans
      ((one_div_le_one_div hT_pos (by positivity)).mpr (by simp only [Rnat]; linarith only [hT_lb]))
  have hb'_sq_eq : ∀ j : Fin n, b' j ^ 2 = b j ^ 2 * (1 + lam j * T) ^ θ := fun j ↦ by
    simp only [b', mul_pow, Real.sq_sqrt (hv'_pos j).le, b, div_pow,
      Real.sq_sqrt (h1p_pos j).le]
    rw [show v' j = (1 + lam j * T) ^ (-1 + θ) by
      dsimp only [v']; rw [Real.inv_rpow (h1p_pos j).le, ← Real.rpow_neg (h1p_pos j).le]
      ring_nf, Real.rpow_add (h1p_pos j), Real.rpow_neg_one]; ring
  have hpt : ∀ j : Fin n, lam j * (a' j ^ 2 + b' j ^ 2) ≤ lam j * (a j ^ 2 + b j ^ 2) +
      lam j * (θ * M₂) + 4 * θ * Real.log (n : ℝ) * (lam j * b j ^ 2) + M₂ / √(n : ℝ) := fun j ↦ by
    have hA : lam j * a' j ^ 2 ≤ lam j * a j ^ 2 + lam j * (θ * M₂) := by
      have ha := softened_ha'_sq_le hθ_pos hθ_le (h1p_ge1 j) hτ_pos.ne' (hWt_sq_le j)
      have := mul_le_mul_of_nonneg_left ha (hlam j); linarith only [this]
    have hB : lam j * b' j ^ 2 ≤
        lam j * b j ^ 2 + 4 * θ * Real.log (n : ℝ) * (lam j * b j ^ 2) + M₂ / √(n : ℝ) := by
      by_cases h1p : 1 + lam j * T ≤ (n : ℝ) ^ 2
      · have h1 := mul_le_mul_of_nonneg_left (softened_hrpow_small hn_pos hθ_pos h2θ_log
          (h1p_ge1 j) h1p) (mul_nonneg (hlam j) (sq_nonneg (b j)))
        rw [mul_assoc, ← hb'_sq_eq j, mul_add, mul_one, mul_comm (lam j * b j ^ 2)] at h1
        have hnn : 0 ≤ M₂ / √(n : ℝ) := by positivity
        linarith only [h1, hnn]
      · push Not at h1p
        have hlam_n : lam j ≤ (n : ℝ) :=
          hsum ▸ Finset.single_le_sum (fun i _ ↦ hlam i) (Finset.mem_univ j)
        have h1 := softened_hlam_bp_large hn_pos hn_ge1 hθ_le hτ_sq_le hlam_n (h1p_ge1 j) h1p
        have hnn1 : 0 ≤ lam j * b j ^ 2 := mul_nonneg (hlam j) (sq_nonneg _)
        have hnn2 : 0 ≤ 4 * θ * Real.log (n : ℝ) * (lam j * b j ^ 2) := by positivity
        linarith only [h1, hnn1, hnn2]
    linarith only [hA, hB]
  have hb_sum_ub : ∑ j : Fin n, lam j * b j ^ 2 ≤ (n : ℝ) * (M₂ / (2 * Rnat)) := by
    refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [show lam j * b j ^ 2 = τ ^ 2 * (lam j / (1 + lam j * T)) by
      simp only [b, div_pow, Real.sq_sqrt (h1p_pos j).le]; ring]
    exact (mul_le_mul hτ_sq_le (hlam_T_le j) (div_nonneg (hlam j) (h1p_pos j).le)
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hsum1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt j
  simp only [Finset.sum_add_distrib, hab_mean, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
  have hmul := mul_le_mul_of_nonneg_left hb_sum_ub (show 0 ≤ 4 * θ * Real.log (n : ℝ) by positivity)
  have h1 : 4 * θ * Real.log (n : ℝ) * ((n : ℝ) * (M₂ / (2 * Rnat))) =
      (n : ℝ) * (2 * θ * Real.log (n : ℝ) * M₂ / Rnat) := by ring
  rw [h1] at hmul
  have h2 := mul_le_mul_of_nonneg_left hmean_err hn_pos.le
  linarith only [hsum1, hmul, h2]

private lemma softened_var_sq_le {n : ℕ} {Rstar M₀ : ℝ} (hn_pos : 0 < (n : ℝ))
    (hn_ge1 : (1 : ℝ) ≤ (n : ℝ)) (hR : 0 < Rstar) (hlog2_pos : 0 < Real.log 2)
    (hM₀ : 0 < M₀) (hlogn_pos : 0 < Real.log (n : ℝ)) {lam Wt : Fin n → ℝ}
    (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (hWt_sq_le : ∀ j : Fin n, Wt j ^ 2 ≤ √(M₀ * Real.log (n : ℝ)))
    (T τ θ : ℝ) (hT_pos : 0 < T) (hτ_pos : 0 < τ) (hT_lb : 2 * Real.log 2 * Rstar ≤ T)
    (hτ_sq_le : τ ^ 2 ≤ √(M₀ * Real.log (n : ℝ))) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 16)
    (h2θ_log : 2 * θ * Real.log (n : ℝ) ≤ 1 / 2) :
    let Rnat := Rstar * Real.log 2
    let v' : Fin n → ℝ := fun j ↦ ((1 + lam j * T)⁻¹) ^ (1 - θ)
    let μ' : Fin n → ℝ := fun j ↦ (1 - θ) * ((T / τ) * Wt j * lam j / (1 + lam j * T))
    let a' : Fin n → ℝ := fun j ↦ Wt j - τ * μ' j
    let b' : Fin n → ℝ := fun j ↦ τ * √(v' j)
    ∑ j : Fin n, lam j ^ 2 * (2 * b' j ^ 4 + 4 * a' j ^ 2 * b' j ^ 2) ≤
      (n : ℝ) ^ (3 / 2 : ℝ) * (4 * (1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ)) := by
  intro Rnat v' μ' a' b'
  set M₂ := √(M₀ * Real.log (n : ℝ))
  have hM₂_pos : 0 < M₂ := by positivity
  have hM₂_sq : M₂ ^ 2 = M₀ * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  have hRnat_pos : 0 < Rnat := mul_pos hR hlog2_pos
  have h1p_ge1 : ∀ j : Fin n, 1 ≤ 1 + lam j * T := fun j ↦ by nlinarith only [hlam j, hT_pos]
  have h1p_pos : ∀ j : Fin n, 0 < 1 + lam j * T := fun j ↦ by linarith only [h1p_ge1 j]
  have hv'_pos : ∀ j : Fin n, 0 < v' j := fun j ↦
    Real.rpow_pos_of_pos (inv_pos.mpr (h1p_pos j)) _
  have hlam_T_le : ∀ j : Fin n, lam j / (1 + lam j * T) ≤ 1 / (2 * Rnat) := fun j ↦
    ((div_le_div_iff₀ (h1p_pos j) hT_pos).mpr
      (by nlinarith only [hlam j, hT_pos])).trans
      ((one_div_le_one_div hT_pos (by positivity)).mpr (by simp only [Rnat]; linarith only [hT_lb]))
  have hn_le_n32 : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hsqn_le_n32 : (n : ℝ) * √(n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
  have hterm : ∀ j : Fin n, lam j ^ 2 * (2 * b' j ^ 4 + 4 * a' j ^ 2 * b' j ^ 2) ≤
      4 * M₂ ^ 2 / Rnat ^ 2 + lam j * (2 * M₂ ^ 2 / Rnat) + 10 * √(n : ℝ) * M₂ ^ 2 := fun j ↦ by
    set a_j := Wt j / (1 + lam j * T)
    set b_j := τ / √(1 + lam j * T)
    have ha'_sq : a' j ^ 2 ≤ a_j ^ 2 + θ * M₂ :=
      softened_ha'_sq_le hθ_pos hθ_le (h1p_ge1 j) hτ_pos.ne' (hWt_sq_le j)
    have ha'2 : a' j ^ 2 ≤ 2 * M₂ := ha'_sq.trans (by
      have ha_le : a_j ^ 2 ≤ M₂ := by
        change (Wt j / (1 + lam j * T)) ^ 2 ≤ M₂; rw [div_pow]
        exact (div_le_self (sq_nonneg _)
          (by nlinarith only [h1p_ge1 j] : 1 ≤ (1 + lam j * T) ^ 2)).trans (hWt_sq_le j)
      have hθM : θ * M₂ ≤ M₂ := mul_le_of_le_one_left hM₂_pos.le (by linarith only [hθ_le])
      linarith only [ha_le, hθM])
    by_cases h1p : 1 + lam j * T ≤ (n : ℝ) ^ 2
    · have hb'_sq : b' j ^ 2 = b_j ^ 2 * (1 + lam j * T) ^ θ := by
        simp only [b', mul_pow, Real.sq_sqrt (hv'_pos j).le, b_j, div_pow,
          Real.sq_sqrt (h1p_pos j).le]
        rw [show v' j = (1 + lam j * T) ^ (-1 + θ) by
          dsimp only [v']; rw [Real.inv_rpow (h1p_pos j).le, ← Real.rpow_neg (h1p_pos j).le]
          ring_nf, Real.rpow_add (h1p_pos j), Real.rpow_neg_one]; ring
      have hb'2 : b' j ^ 2 ≤ 2 * b_j ^ 2 := by
        rw [hb'_sq]
        have hrp := softened_hrpow_small hn_pos hθ_pos h2θ_log (h1p_ge1 j) h1p
        have hle2 : (1 + lam j * T) ^ θ ≤ 2 := by linarith only [hrp, h2θ_log]
        exact (mul_le_mul_of_nonneg_left hle2 (sq_nonneg _)).trans_eq (mul_comm _ 2)
      have hb'4 : b' j ^ 4 ≤ 4 * b_j ^ 4 := by
        simpa [← pow_mul, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
          pow_le_pow_left₀ (sq_nonneg _) hb'2 2
      have hlam_r := hlam_T_le j
      have h1 : lam j ^ 2 * b_j ^ 4 ≤ M₂ ^ 2 / (4 * Rnat ^ 2) := by
        rw [show lam j ^ 2 * b_j ^ 4 = (τ ^ 2) ^ 2 * (lam j / (1 + lam j * T)) ^ 2 by
          have hb_sq : b_j ^ 2 = τ ^ 2 / (1 + lam j * T) := by
            simp only [b_j, div_pow, Real.sq_sqrt (h1p_pos j).le]
          rw [show b_j ^ 4 = (b_j ^ 2) ^ 2 by ring, hb_sq]; ring]
        exact (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hτ_sq_le 2)
          (pow_le_pow_left₀ (div_nonneg (hlam j) (h1p_pos j).le) hlam_r 2)
          (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      have h2 : lam j ^ 2 * a_j ^ 2 * b_j ^ 2 ≤ M₂ ^ 2 / (4 * Rnat ^ 2) := by
        have h1pi : (1 + lam j * T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (h1p_ge1 j)
        rw [show lam j ^ 2 * a_j ^ 2 * b_j ^ 2 =
            (Wt j ^ 2 * τ ^ 2) * (lam j / (1 + lam j * T)) ^ 2 * (1 + lam j * T)⁻¹ by
          simp only [a_j, b_j, div_pow, Real.sq_sqrt (h1p_pos j).le]; ring]
        exact ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (hWt_sq_le j) hτ_sq_le
          (sq_nonneg _) hM₂_pos.le) (pow_le_pow_left₀ (div_nonneg (hlam j)
            (h1p_pos j).le) hlam_r 2) (sq_nonneg _) (mul_nonneg hM₂_pos.le hM₂_pos.le))
          (inv_nonneg.mpr (h1p_pos j).le)).trans
          (mul_le_of_le_one_right (by positivity) h1pi)).trans_eq (by ring)
      have h3 : lam j ^ 2 * (θ * M₂) * b_j ^ 2 ≤ lam j * (M₂ ^ 2 / (4 * Rnat)) := by
        rw [show lam j ^ 2 * (θ * M₂) * b_j ^ 2 =
            lam j * (θ * (M₂ * τ ^ 2) * (lam j / (1 + lam j * T))) by
          simp only [b_j, div_pow, Real.sq_sqrt (h1p_pos j).le]; ring]
        refine mul_le_mul_of_nonneg_left ?_ (hlam j)
        have hm : M₂ * τ ^ 2 * (lam j / (1 + lam j * T)) ≤ M₂ ^ 2 / (2 * Rnat) :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hτ_sq_le hM₂_pos.le) hlam_r
            (div_nonneg (hlam j) (h1p_pos j).le) (mul_nonneg hM₂_pos.le hM₂_pos.le)).trans_eq
            (by ring)
        rw [mul_assoc θ]
        refine (mul_le_mul_of_nonneg_left hm hθ_pos.le).trans ?_
        rw [show M₂ ^ 2 / (4 * Rnat) = (1 / 2) * (M₂ ^ 2 / (2 * Rnat)) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith only [hθ_le]) (by positivity)
      have ha_prod : a' j ^ 2 * b' j ^ 2 ≤ (a_j ^ 2 + θ * M₂) * (2 * b_j ^ 2) :=
        mul_le_mul ha'_sq hb'2 (sq_nonneg _) (by positivity)
      have hsum_piece : lam j ^ 2 * (2 * b' j ^ 4 + 4 * a' j ^ 2 * b' j ^ 2) ≤
          8 * (lam j ^ 2 * b_j ^ 4) + 8 * (lam j ^ 2 * a_j ^ 2 * b_j ^ 2) +
            8 * (lam j ^ 2 * (θ * M₂) * b_j ^ 2) := by
        have hlin : 2 * b' j ^ 4 + 4 * a' j ^ 2 * b' j ^ 2 ≤
            8 * b_j ^ 4 + 8 * a_j ^ 2 * b_j ^ 2 + 8 * (θ * M₂) * b_j ^ 2 := by
          linarith only [hb'4, ha_prod]
        calc lam j ^ 2 * (2 * b' j ^ 4 + 4 * a' j ^ 2 * b' j ^ 2)
            ≤ lam j ^ 2 * (8 * b_j ^ 4 + 8 * a_j ^ 2 * b_j ^ 2 + 8 * (θ * M₂) * b_j ^ 2) :=
              mul_le_mul_of_nonneg_left hlin (sq_nonneg _)
          _ = 8 * (lam j ^ 2 * b_j ^ 4) + 8 * (lam j ^ 2 * a_j ^ 2 * b_j ^ 2) +
                8 * (lam j ^ 2 * (θ * M₂) * b_j ^ 2) := by ring
      have h123 : 8 * (lam j ^ 2 * b_j ^ 4) + 8 * (lam j ^ 2 * a_j ^ 2 * b_j ^ 2) +
          8 * (lam j ^ 2 * (θ * M₂) * b_j ^ 2) ≤
          4 * M₂ ^ 2 / Rnat ^ 2 + lam j * (2 * M₂ ^ 2 / Rnat) := by
        have h1' : 8 * (lam j ^ 2 * b_j ^ 4) ≤ 2 * M₂ ^ 2 / Rnat ^ 2 :=
          (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
        have h2' : 8 * (lam j ^ 2 * a_j ^ 2 * b_j ^ 2) ≤ 2 * M₂ ^ 2 / Rnat ^ 2 :=
          (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring)
        have h3' : 8 * (lam j ^ 2 * (θ * M₂) * b_j ^ 2) ≤ lam j * (2 * M₂ ^ 2 / Rnat) :=
          (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq (by ring)
        exact (add_le_add (add_le_add h1' h2') h3').trans_eq (by ring)
      have hnn : 0 ≤ 10 * √(n : ℝ) * M₂ ^ 2 := by positivity
      linarith only [hsum_piece, h123, hnn]
    · push Not at h1p
      have hlam_n : lam j ≤ (n : ℝ) :=
        hsum ▸ Finset.single_le_sum (fun i _ ↦ hlam i) (Finset.mem_univ j)
      have hb'n : lam j * b' j ^ 2 ≤ M₂ / √(n : ℝ) :=
        softened_hlam_bp_large hn_pos hn_ge1 hθ_le hτ_sq_le hlam_n (h1p_ge1 j) h1p
      have h1 : 2 * (lam j * b' j ^ 2) ^ 2 ≤ 2 * (M₂ ^ 2 / (n : ℝ)) := by
        have hsq := pow_le_pow_left₀ (mul_nonneg (hlam j) (sq_nonneg _)) hb'n 2
        rw [div_pow, Real.sq_sqrt hn_pos.le] at hsq; linarith only [hsq]
      have h1' : 2 * (M₂ ^ 2 / (n : ℝ)) ≤ 2 * √(n : ℝ) * M₂ ^ 2 := by
        have h1le : 1 / (n : ℝ) ≤ √(n : ℝ) :=
          (div_le_one hn_pos |>.mpr hn_ge1).trans (Real.one_le_sqrt.mpr hn_ge1)
        have hmul := mul_le_mul_of_nonneg_right h1le (sq_nonneg M₂)
        rw [one_div_mul_eq_div] at hmul; linarith only [hmul]
      have h2 : 4 * lam j * a' j ^ 2 * (lam j * b' j ^ 2) ≤ 8 * √(n : ℝ) * M₂ ^ 2 := by
        have h4lam : 4 * lam j ≤ 4 * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlam_n (by norm_num : (0 : ℝ) ≤ 4)
        have hmul := mul_le_mul (mul_le_mul h4lam ha'2 (sq_nonneg _) (by positivity)) hb'n
          (mul_nonneg (hlam j) (sq_nonneg _)) (by positivity)
        refine hmul.trans_eq ?_
        rw [mul_div_assoc', show (4 * (n : ℝ) * (2 * M₂) * M₂) / √(n : ℝ) =
          8 * ((n : ℝ) / √(n : ℝ)) * M₂ ^ 2 by ring, Real.div_sqrt]
      have hrew : lam j ^ 2 * (2 * b' j ^ 4 + 4 * a' j ^ 2 * b' j ^ 2) =
          2 * (lam j * b' j ^ 2) ^ 2 + 4 * lam j * a' j ^ 2 * (lam j * b' j ^ 2) := by ring
      have hnn1 : 0 ≤ 4 * M₂ ^ 2 / Rnat ^ 2 := by positivity
      have hnn2 : 0 ≤ lam j * (2 * M₂ ^ 2 / Rnat) :=
        mul_nonneg (hlam j) (div_nonneg (by positivity) hRnat_pos.le)
      linarith only [hrew, h1, h1', h2, hnn1, hnn2]
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, hsum]
  have hn1 : (n : ℝ) * (4 * M₂ ^ 2 / Rnat ^ 2) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (4 * M₂ ^ 2 / Rnat ^ 2) :=
    mul_le_mul_of_nonneg_right hn_le_n32 (by positivity)
  have hn2 : (n : ℝ) * (2 * M₂ ^ 2 / Rnat) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (4 * M₂ ^ 2 / Rnat) :=
    mul_le_mul hn_le_n32
      (div_le_div_of_nonneg_right (by linarith only [sq_nonneg M₂]) hRnat_pos.le)
      (by positivity) (by positivity)
  have hn3 : (n : ℝ) * (10 * √(n : ℝ) * M₂ ^ 2) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (20 * M₂ ^ 2) := by
    rw [show (n : ℝ) * (10 * √(n : ℝ) * M₂ ^ 2) =
      ((n : ℝ) * √(n : ℝ)) * (10 * M₂ ^ 2) by ring, hsqn_le_n32]
    exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg M₂])
      (Real.rpow_nonneg hn_pos.le _)
  calc (n : ℝ) * (4 * M₂ ^ 2 / Rnat ^ 2) + (n : ℝ) * (2 * M₂ ^ 2 / Rnat) +
        (n : ℝ) * (10 * √(n : ℝ) * M₂ ^ 2)
      ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (4 * M₂ ^ 2 / Rnat ^ 2) +
          (n : ℝ) ^ (3 / 2 : ℝ) * (4 * M₂ ^ 2 / Rnat) +
          (n : ℝ) ^ (3 / 2 : ℝ) * (20 * M₂ ^ 2) := by linarith only [hn1, hn2, hn3]
    _ = (n : ℝ) ^ (3 / 2 : ℝ) * (4 * (1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ)) := by
        rw [hM₂_sq]; ring

private lemma softened_second_moment_le {n : ℕ} (hn_pos : 0 < (n : ℝ)) (hn_ge1 : (1 : ℝ) ≤ (n : ℝ))
    {lam Wt : Fin n → ℝ} (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (T τ θ : ℝ) (hT_pos : 0 < T) (hτ_pos : 0 < τ) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 16)
    (hτ_sq_eq : τ ^ 2 * (∑ j, lam j / (1 + lam j * T)) =
      T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) :
    let vNN' : Fin n → ℝ≥0 := fun j ↦ Real.toNNReal (((1 + lam j * T)⁻¹) ^ (1 - θ))
    let μ' : Fin n → ℝ := fun j ↦ (1 - θ) * ((T / τ) * Wt j * lam j / (1 + lam j * T))
    let Q' : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ gaussianReal (μ' j) (vNN' j)
    Integrable (fun y : Fin n → ℝ ↦ ∑ j : Fin n, lam j * y j ^ 2) Q' ∧
      ∫ y : Fin n → ℝ, (∑ j : Fin n, lam j * y j ^ 2) ∂Q' ≤ 2 * (n : ℝ) ^ 2 := by
  intro vNN' μ' Q'
  set D_den := ∑ j : Fin n, lam j / (1 + lam j * T)
  set D_num := ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2
  set v : Fin n → ℝ := fun j ↦ (1 + lam j * T)⁻¹
  set v' : Fin n → ℝ := fun j ↦ (v j) ^ (1 - θ)
  set μ : Fin n → ℝ := fun j ↦ (T / τ) * Wt j * lam j / (1 + lam j * T)
  have h1p_ge1 : ∀ j : Fin n, 1 ≤ 1 + lam j * T := fun j ↦ by nlinarith only [hlam j, hT_pos]
  have hv_pos : ∀ j : Fin n, 0 < v j := fun j ↦ inv_pos.mpr (by linarith only [h1p_ge1 j])
  have hv_le1 : ∀ j : Fin n, v j ≤ 1 := fun j ↦ inv_le_one_of_one_le₀ (h1p_ge1 j)
  have hv'_pos : ∀ j : Fin n, 0 < v' j := fun j ↦ Real.rpow_pos_of_pos (hv_pos j) _
  have hv'_le1 : ∀ j : Fin n, v' j ≤ 1 := fun j ↦
    Real.rpow_le_one (hv_pos j).le (hv_le1 j) (by linarith only [hθ_le])
  have hvNN'_coe : ∀ j : Fin n, (vNN' j : ℝ) = v' j := fun j ↦ Real.coe_toNNReal _ (hv'_pos j).le
  have hint_j : ∀ j : Fin n, Integrable (fun y : Fin n → ℝ ↦ lam j * y j ^ 2) Q' := fun j ↦ by
    have h1d : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (μ' j) (vNN' j)) :=
      ((memLp_id_gaussianReal (μ := μ' j) (v := vNN' j) (2 : ℝ≥0)).integrable_norm_pow
        (by norm_num)).mono' (continuous_pow 2).aestronglyMeasurable (.of_forall fun _ ↦ by simp)
    exact ((measurePreserving_eval (fun j ↦ gaussianReal (μ' j) (vNN' j))
      j).integrable_comp_of_integrable h1d).const_mul (lam j)
  obtain ⟨hint_S, hint_eq_sum⟩ := integrable_sum_and_integral_sum_cs Finset.univ
    (fun j (y : Fin n → ℝ) ↦ lam j * y j ^ 2) fun j _ ↦ hint_j j
  refine ⟨hint_S, ?_⟩
  rw [hint_eq_sum]
  have hterm : ∀ j : Fin n, ∫ y : Fin n → ℝ, lam j * y j ^ 2 ∂Q' = lam j * (μ' j ^ 2 + v' j) :=
    fun j ↦ by
      rw [integral_const_mul]
      have hev := integral_map (μ := Q') (measurable_pi_apply j).aemeasurable
        (continuous_pow 2).aestronglyMeasurable
      rw [(measurePreserving_eval (fun j ↦ gaussianReal (μ' j) (vNN' j)) j).map_eq,
        TauCeti.Probability.integral_sq_gaussianReal (μ' j) (vNN' j), hvNN'_coe j] at hev
      change lam j * (∫ y : Fin n → ℝ, y j ^ 2 ∂Q') = _; rw [← hev]; ring
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hlam_le_n : ∀ j : Fin n, lam j ≤ (n : ℝ) := fun j ↦
    hsum ▸ Finset.single_le_sum (fun i _ ↦ hlam i) (Finset.mem_univ j)
  have hμ_sum : ∑ j : Fin n, μ j ^ 2 ≤ (n : ℝ) := by
    have hrew : ∑ j : Fin n, μ j ^ 2 = T * D_den := by
      have h1 : ∑ j : Fin n, μ j ^ 2 = (T ^ 2 / τ ^ 2) * D_num := by
        simp only [μ, D_num, Finset.mul_sum, div_pow, mul_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change τ ^ 2 * D_den = T * D_num at hτ_sq_eq
      rw [h1, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hτ_pos.ne')]
      linear_combination T * hτ_sq_eq.symm
    rw [hrew]; simp only [D_den, Finset.mul_sum]
    exact (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      show T * (lam j / (1 + lam j * T)) ≤ 1 by
        have h1p : 0 < 1 + lam j * T := by linarith only [h1p_ge1 j]
        calc T * (lam j / (1 + lam j * T)) = (T * lam j) / (1 + lam j * T) :=
              (mul_div_assoc _ _ _).symm
          _ ≤ 1 := (div_le_one h1p).mpr (by nlinarith only [hlam j, hT_pos])).trans_eq (by simp)
  have h1 : ∑ j : Fin n, lam j * μ' j ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hsub_sq : ∑ j : Fin n, lam j * μ' j ^ 2 ≤ ∑ j : Fin n, lam j * μ j ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (by rw [show μ' j ^ 2 = (1 - θ) ^ 2 * μ j ^ 2 by simp only [μ']; ring]
            exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [hθ_pos, hθ_le])) (hlam j)
    exact hsub_sq.trans ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (hlam_le_n j) (sq_nonneg (μ j))).trans
      ((Finset.mul_sum Finset.univ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hμ_sum hn_pos.le).trans_eq (sq _).symm)))
  have h2 : ∑ j : Fin n, lam j * v' j ≤ (n : ℝ) ^ 2 := by
    have hs1 : ∑ j : Fin n, lam j * v' j ≤ (n : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hlam j) (hv'_le1 j)).trans_eq hsum
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge1]
    linarith only [hs1, hn_sq]
  linarith only [h1, h2]

private lemma softened_tilted_log_prob_ge {n : ℕ} {Rstar η M₀ : ℝ} (hn : 10 ≤ n)
    (hR : 0 < Rstar) (hη : 0 < η) (hM₀ : 0 < M₀)
    {lam Wt : Fin n → ℝ} (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (hsmall_norm : ‖Wt‖ ^ 4 ≤ M₀ * Real.log (n : ℝ))
    (T τ : ℝ) (hT_pos : 0 < T) (hτ_pos : 0 < τ)
    (hT_lb : 2 * Real.log 2 * Rstar ≤ T) (hτ_le : τ ≤ ‖Wt‖)
    (hτ_sq_eq : τ ^ 2 * (∑ j, lam j / (1 + lam j * T)) =
      T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2)
    (hrate_eq : ∑ j, Real.log (1 + lam j * T) = 2 * (n : ℝ) * Rstar * Real.log 2)
    (hD_eq : (n : ℝ) * rcDistortionVecParam lam Wt T = ∑ j, Wt j ^ 2 * lam j / (1 + lam j * T))
    (hmean_err : let Rnat := Rstar * Real.log 2
      let M₂ := √(M₀ * Real.log (n : ℝ))
      let θ := 1 / (4 * (Real.log (n : ℝ)) ^ 2)
      θ * M₂ + 2 * θ * Real.log (n : ℝ) * M₂ / Rnat + M₂ / √(n : ℝ) ≤ η / 2)
    (htail_err : let Rnat := Rstar * Real.log 2
      let θ := 1 / (4 * (Real.log (n : ℝ)) ^ 2)
      let Cvar := 16 * (1 / Rnat ^ 2 + 1 / Rnat + 5)
      Cvar * M₀ * Real.log (n : ℝ) / (η ^ 2 * √(n : ℝ)) + 1 / (32768 * (n : ℝ)) ≤ θ / 4) :
    let Enorm : Set (Fin n → ℝ) :=
      {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
          (n : ℝ) * (rcDistortionVecParam lam Wt T + η) ∧
        ∑ j : Fin n, lam j * y j ^ 2 ≤ 65536 * (n : ℝ) ^ 3};
    let θ := 1 / (4 * (Real.log (n : ℝ)) ^ 2);
    let P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1;
    0 < P₀.real Enorm ∧
      -Real.log 2 * (n : ℝ) * Rstar * (1 - (3 / 4 : ℝ) * θ) - 2 * Real.log 2 ≤
        Real.log (P₀.real Enorm) := by
  intro Enorm θ P₀
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hlogn_gt2 : (2 : ℝ) < Real.log (n : ℝ) := two_lt_log_of_ten_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_gt2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Rnat := Rstar * Real.log 2
  set M₂ := √(M₀ * Real.log (n : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 16 := by
    rw [show θ = 1 / (4 * (Real.log (n : ℝ)) ^ 2) from rfl, div_le_div_iff₀ (by positivity)
      (by norm_num)]; nlinarith only [hlogn_gt2]
  have h2θ_log : 2 * θ * Real.log (n : ℝ) ≤ 1 / 2 := by
    rw [show 2 * θ * Real.log (n : ℝ) = 1 / (2 * Real.log (n : ℝ)) by
        simp only [θ]; field_simp [hlogn_pos.ne']; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hlogn_gt2]
  have hnorm_le_M₂ : ‖Wt‖ ^ 2 ≤ M₂ := by
    rw [← Real.sqrt_sq (sq_nonneg ‖Wt‖)]
    exact Real.sqrt_le_sqrt (by simpa [← pow_mul] using hsmall_norm)
  have hWt_sq_le : ∀ j : Fin n, Wt j ^ 2 ≤ M₂ := fun j ↦ by
    have ha := norm_le_pi_norm Wt j
    rw [Real.norm_eq_abs] at ha
    exact (sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using ha)).trans hnorm_le_M₂
  have hτ_sq_le : τ ^ 2 ≤ M₂ :=
    (sq_le_sq' (by linarith only [norm_nonneg Wt, hτ_pos]) hτ_le).trans hnorm_le_M₂
  set Dstar := rcDistortionVecParam lam Wt T
  set v' : Fin n → ℝ := fun j ↦ ((1 + lam j * T)⁻¹) ^ (1 - θ)
  set vNN' : Fin n → ℝ≥0 := fun j ↦ Real.toNNReal (v' j)
  set μ' : Fin n → ℝ := fun j ↦ (1 - θ) * ((T / τ) * Wt j * lam j / (1 + lam j * T))
  set Q' : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ gaussianReal (μ' j) (vNN' j)
  have : IsProbabilityMeasure Q' := inferInstance
  have h1p_ge1 : ∀ j : Fin n, 1 ≤ 1 + lam j * T := fun j ↦ by nlinarith only [hlam j, hT_pos]
  have hv'_pos : ∀ j : Fin n, 0 < v' j := fun j ↦
    Real.rpow_pos_of_pos (inv_pos.mpr (by linarith only [h1p_ge1 j])) _
  have hvNN'_coe : ∀ j : Fin n, (vNN' j : ℝ) = v' j := fun j ↦ Real.coe_toNNReal _ (hv'_pos j).le
  obtain ⟨hkl_fin, hkl_le⟩ := softened_kl_div_le hlam T τ θ hT_pos hτ_pos hθ_pos hθ_le
    hτ_sq_eq hrate_eq
  set E : Set (Fin n → ℝ) := {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤ (n : ℝ) * (Dstar + η)}
  set Tail : Set (Fin n → ℝ) := {y | 65536 * (n : ℝ) ^ 3 < ∑ j : Fin n, lam j * y j ^ 2}
  have hS_meas : Measurable fun y : Fin n → ℝ ↦ ∑ j : Fin n, lam j * y j ^ 2 :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).pow_const 2)
  have hE_meas : MeasurableSet E := measurableSet_le
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
      ((measurable_const.sub (measurable_const.mul (measurable_pi_apply j))).pow_const 2))
    measurable_const
  have hEnorm_meas : MeasurableSet Enorm :=
    hE_meas.inter (measurableSet_le hS_meas measurable_const)
  set a' : Fin n → ℝ := fun j ↦ Wt j - τ * μ' j
  set b' : Fin n → ℝ := fun j ↦ τ * √(v' j)
  have hmean_sum_le := softened_mean_sq_le hn_pos hn_ge1 hR hM₀ hlogn_pos hlam hsum
    hWt_sq_le T τ θ hT_pos hτ_pos hT_lb hτ_sq_le hθ_pos hθ_le h2θ_log hτ_sq_eq hD_eq hmean_err
  set Z'sum : (Fin n → ℝ) → ℝ := fun g ↦
    ∑ j : Fin n, lam j * (b' j ^ 2 * (g j ^ 2 - 1) - 2 * a' j * b' j * g j)
  have hZ_meas : Measurable Z'sum := Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_const.mul (((measurable_pi_apply j).pow_const 2).sub
      measurable_const)).sub (measurable_const.mul (measurable_pi_apply j)))
  obtain ⟨hZ_mem, hZ_mean, hZ_var_eq⟩ := zsum_memLp_mean_var_cs lam a' b'
  have hQ'E_pull : Q'.real E = P₀.real {g | ∑ j : Fin n, lam j * (a' j ^ 2 + b' j ^ 2) +
      Z'sum g ≤ (n : ℝ) * (Dstar + η)} := by
    change (Measure.pi fun j : Fin n ↦ gaussianReal (μ' j) (vNN' j)).real E = _
    have hmap_meas : Measurable fun (g : Fin n → ℝ) j ↦ μ' j + √(vNN' j : ℝ) * g j :=
      measurable_pi_iff.mpr fun j ↦
        measurable_const.add (measurable_const.mul (measurable_pi_apply j))
    rw [← pi_gaussianReal_eq_map_affine_cs μ' vNN', map_measureReal_apply hmap_meas hE_meas]
    congr 1; ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, Z'sum]
    have hcoord : ∀ j : Fin n, Wt j - τ * (μ' j + √(vNN' j : ℝ) * g j) = a' j - b' j * g j :=
      fun j ↦ by rw [hvNN'_coe j]; simp only [a', b']; ring
    have hsum_id : ∑ j : Fin n, lam j * (Wt j - τ * (μ' j + √(vNN' j : ℝ) * g j)) ^ 2 =
        (∑ j : Fin n, lam j * (a' j ^ 2 + b' j ^ 2)) +
          ∑ j : Fin n, lam j * (b' j ^ 2 * (g j ^ 2 - 1) - 2 * a' j * b' j * g j) := by
      have h1 : ∑ j : Fin n, lam j * (Wt j - τ * (μ' j + √(vNN' j : ℝ) * g j)) ^ 2 =
          ∑ j : Fin n, lam j * (a' j - b' j * g j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]
      rw [h1, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_id]
  have hvar_bd : Var[Z'sum; P₀] ≤
      (n : ℝ) ^ (3 / 2 : ℝ) * (4 * (1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ)) :=
    hZ_var_eq ▸ softened_var_sq_le hn_pos hn_ge1 hR hlog2_pos hM₀ hlogn_pos hlam hsum
      hWt_sq_le T τ θ hT_pos hτ_pos hT_lb hτ_sq_le hθ_pos hθ_le h2θ_log
  have hQ'E_compl : 1 - Q'.real E ≤
      16 * (1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ) / (η ^ 2 * √(n : ℝ)) := by
    rw [hQ'E_pull]
    have hsub : {g : Fin n → ℝ | Z'sum g ≤ (n : ℝ) * (η / 2)} ⊆
        {g | ∑ j : Fin n, lam j * (a' j ^ 2 + b' j ^ 2) + Z'sum g ≤ (n : ℝ) * (Dstar + η)} :=
      fun g (hg : Z'sum g ≤ (n : ℝ) * (η / 2)) ↦ by
        change ∑ j : Fin n, lam j * (a' j ^ 2 + b' j ^ 2) + Z'sum g ≤ (n : ℝ) * (Dstar + η)
        linarith only [hmean_sum_le, hg]
    have hc := measureReal_compl (μ := P₀) (measurableSet_le hZ_meas
      (measurable_const (a := (n : ℝ) * (η / 2))))
    rw [probReal_univ] at hc
    have hch_real : P₀.real {g | (n : ℝ) * (η / 2) ≤ |Z'sum g - P₀[Z'sum]|} ≤
        Var[Z'sum; P₀] / ((n : ℝ) * (η / 2)) ^ 2 := by
      rw [measureReal_def,
        ← ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Z'sum P₀) (sq_nonneg _))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (meas_ge_le_variance_div_sq hZ_mem (by positivity))
    have hcomp_lt : 1 - P₀.real {g | Z'sum g ≤ (n : ℝ) * (η / 2)} ≤
        P₀.real {g | (n : ℝ) * (η / 2) ≤ |Z'sum g - P₀[Z'sum]|} := by
      have heq_c : ({g : Fin n → ℝ | Z'sum g ≤ (n : ℝ) * (η / 2)})ᶜ =
          {g | (n : ℝ) * (η / 2) < Z'sum g} := by
        ext g; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      rw [heq_c] at hc; rw [← hc]
      exact measureReal_mono (fun g hg ↦ by
        simp only [Set.mem_ofPred_eq] at hg ⊢; rw [hZ_mean, sub_zero]
        exact hg.le.trans (le_abs_self _)) (measure_ne_top _ _)
    have h1 : 1 - P₀.real {g | ∑ j, lam j * (a' j ^ 2 + b' j ^ 2) + Z'sum g ≤
        (n : ℝ) * (Dstar + η)} ≤ 1 - P₀.real {g | Z'sum g ≤ (n : ℝ) * (η / 2)} :=
      sub_le_sub_left (measureReal_mono hsub (measure_ne_top _ _)) 1
    have hvar_div : Var[Z'sum; P₀] / ((n : ℝ) * (η / 2)) ^ 2 ≤
        16 * (1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ) / (η ^ 2 * √(n : ℝ)) := by
      refine (div_le_div_of_nonneg_right hvar_bd (sq_nonneg _)).trans_eq ?_
      have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) * √(n : ℝ) = (n : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
      have hpow_fac : (n : ℝ) ^ (3 / 2 : ℝ) * 4 / ((n : ℝ) * (η / 2)) ^ 2 =
          16 / (η ^ 2 * √(n : ℝ)) := by
        rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hn_pos.ne' (by positivity)))
          (mul_ne_zero (pow_ne_zero 2 hη.ne') (Real.sqrt_pos.mpr hn_pos).ne')]
        calc (n : ℝ) ^ (3 / 2 : ℝ) * 4 * (η ^ 2 * √(n : ℝ))
          _ = 4 * η ^ 2 * ((n : ℝ) ^ (3 / 2 : ℝ) * √(n : ℝ)) := by ring
          _ = 4 * η ^ 2 * (n : ℝ) ^ 2 := by rw [hn32]
          _ = 16 * ((n : ℝ) * (η / 2)) ^ 2 := by ring
      calc (n : ℝ) ^ (3 / 2 : ℝ) *
            (4 * (1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ)) /
            ((n : ℝ) * (η / 2)) ^ 2
        _ = ((n : ℝ) ^ (3 / 2 : ℝ) * 4 / ((n : ℝ) * (η / 2)) ^ 2) *
            ((1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ)) := by ring
        _ = (16 / (η ^ 2 * √(n : ℝ))) *
            ((1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ)) := by rw [hpow_fac]
        _ = 16 * (1 / Rnat ^ 2 + 1 / Rnat + 5) * M₀ * Real.log (n : ℝ) / (η ^ 2 * √(n : ℝ)) := by
            ring
    linarith only [h1, hcomp_lt, hch_real, hvar_div]
  obtain ⟨hint_S, hint_Q'⟩ := softened_second_moment_le hn_pos hn_ge1 hlam hsum T τ θ
    hT_pos hτ_pos hθ_pos hθ_le hτ_sq_eq
  have hQ'Tail_le : Q'.real Tail ≤ 1 / (32768 * (n : ℝ)) := by
    have hmarkov : 65536 * (n : ℝ) ^ 3 * Q'.real {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2} ≤
        2 * (n : ℝ) ^ 2 := by
      have hle_int : 65536 * (n : ℝ) ^ 3 *
          Q'.real {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2} ≤
          ∫ y : Fin n → ℝ, ∑ j : Fin n, lam j * y j ^ 2 ∂Q' := by
        calc 65536 * (n : ℝ) ^ 3 * Q'.real {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2}
          _ = ∫ _y in {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2},
                65536 * (n : ℝ) ^ 3 ∂Q' := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2}, ∑ j, lam j * y j ^ 2 ∂Q' :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_S.integrableOn
                (measurableSet_le measurable_const hS_meas) fun _ hω ↦ hω
          _ ≤ ∫ y, ∑ j, lam j * y j ^ 2 ∂Q' := setIntegral_le_integral hint_S
              (.of_forall fun _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (sq_nonneg _))
      exact hle_int.trans hint_Q'
    have hmono : Q'.real Tail ≤ Q'.real {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2} :=
      measureReal_mono (fun _ (hy : _ < _) ↦ le_of_lt hy) (measure_ne_top _ _)
    refine hmono.trans ?_; rw [le_div_iff₀ (by positivity)]
    calc Q'.real {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2} * (32768 * (n : ℝ))
      _ = (65536 * (n : ℝ) ^ 3 * Q'.real {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2}) /
            (2 * (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring
      _ ≤ (2 * (n : ℝ) ^ 2) / (2 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hmarkov (by positivity)
      _ = 1 := div_self (by positivity)
  have hQ'Enorm_ge : 1 - θ / 4 ≤ Q'.real Enorm := by
    have hsub : Enormᶜ ⊆ Eᶜ ∪ Tail := fun y hy ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Enorm, E, Tail, not_and,
        not_le] at hy ⊢
      by_cases h1 : ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤ (n : ℝ) * (Dstar + η)
      · exact Or.inr (hy h1)
      · exact Or.inl (lt_of_not_ge h1)
    have hc1 := measureReal_compl (μ := Q') hEnorm_meas
    have hc2 := measureReal_compl (μ := Q') hE_meas
    rw [probReal_univ] at hc1 hc2
    have hle := (measureReal_mono hsub (measure_ne_top Q' _)).trans (measureReal_union_le Eᶜ Tail)
    have hcomb : 1 - Q'.real Enorm ≤ (1 - Q'.real E) + Q'.real Tail := by
      linarith only [hc1, hc2, hle]
    linarith only [hcomb, hQ'E_compl, hQ'Tail_le, htail_err]
  have hQ'Enorm_half : (1 / 2 : ℝ) ≤ Q'.real Enorm := by linarith only [hQ'Enorm_ge, hθ_le]
  have hQ'Enorm_pos : 0 < Q'.real Enorm := by linarith only [hQ'Enorm_half]
  obtain ⟨hp_pos, hdpi⟩ := log_measureReal_ge_of_klDiv_cs hkl_fin hEnorm_meas hQ'Enorm_pos
  have hratio_kl : (1 - θ) / Q'.real Enorm ≤ 1 - (3 / 4 : ℝ) * θ := by
    rw [div_le_iff₀ hQ'Enorm_pos]
    nlinarith only [hQ'Enorm_ge, hθ_pos, hθ_le]
  have hterm1 : (klDiv Q' P₀).toReal / Q'.real Enorm ≤ (1 - (3 / 4 : ℝ) * θ) * ((n : ℝ) * Rnat) :=
    (div_le_div_of_nonneg_right hkl_le hQ'Enorm_pos.le).trans
      ((by rw [mul_div_right_comm] : (1 - θ) * ((n : ℝ) * Rnat) / Q'.real Enorm =
        ((1 - θ) / Q'.real Enorm) * ((n : ℝ) * Rnat)).trans_le
        (mul_le_mul_of_nonneg_right hratio_kl (by positivity)))
  have hterm2 : Real.log 2 / Q'.real Enorm ≤ 2 * Real.log 2 := by
    rw [div_le_iff₀ hQ'Enorm_pos]
    linarith only [mul_le_mul_of_nonneg_left hQ'Enorm_half hlog2_pos.le]
  rw [neg_div, neg_le] at hdpi
  have hRnat_eq : Real.log 2 * (n : ℝ) * Rstar * (1 - (3 / 4 : ℝ) * θ) =
      (1 - (3 / 4 : ℝ) * θ) * ((n : ℝ) * Rnat) := by simp only [Rnat]; ring
  have hupper : ((klDiv Q' P₀).toReal + Real.log 2) / Q'.real Enorm ≤
      Real.log 2 * (n : ℝ) * Rstar * (1 - (3 / 4 : ℝ) * θ) + 2 * Real.log 2 := by
    rw [add_div]; linarith only [hterm1, hterm2, hRnat_eq]
  exact ⟨hp_pos, by linarith only [hdpi, hupper]⟩

private lemma one_sub_le_one_sub_of_le {a b : ℝ} (h : a ≤ b) : 1 - b ≤ 1 - a := by linarith

private lemma measureReal_pi_exists_ge_of_single_cs {n M : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) {p_lb : ℝ}
    (hp : p_lb ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real S) :
    1 - Real.exp (-((M : ℝ) * p_lb)) ≤
      (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {C | ∃ i : Fin M, C i ∈ S} := by
  set μ₁ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set μM := Measure.pi fun _ : Fin M ↦ μ₁
  set Succ : Set (Fin M → EuclideanSpace ℝ (Fin n)) := {C | ∃ i : Fin M, C i ∈ S}
  have hSucc_meas : MeasurableSet Succ := by
    rw [show Succ = ⋃ i : Fin M, (fun C : Fin M → EuclideanSpace ℝ (Fin n) ↦ C i) ⁻¹' S by
      ext C; simp [Succ]]
    exact MeasurableSet.iUnion fun i ↦ hS.preimage (measurable_pi_apply i)
  have hfail_prob : μM.real Succᶜ = (1 - μ₁.real S) ^ M := by
    rw [show Succᶜ = Set.univ.pi fun _ : Fin M ↦ Sᶜ by ext C; simp [Succ],
      measureReal_def, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    congr 1; have hc := measureReal_compl (μ := μ₁) hS; rw [probReal_univ] at hc; exact hc
  have h1p_exp : (1 - μ₁.real S) ^ M ≤ Real.exp (-((M : ℝ) * μ₁.real S)) := by
    have hp_le1 : μ₁.real S ≤ 1 := measureReal_le_one
    refine (pow_le_pow_left₀ (a := 1 - μ₁.real S) (b := Real.exp (-(μ₁.real S))) (by linarith)
      (by linarith [Real.add_one_le_exp (-(μ₁.real S))]) M).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_le : Real.exp (-((M : ℝ) * μ₁.real S)) ≤ Real.exp (-((M : ℝ) * p_lb)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg M)))
  have hc := measureReal_compl (μ := μM) hSucc_meas; rw [probReal_univ] at hc
  change 1 - _ ≤ μM.real Succ; linarith

/-! ### Public Small-Norm Rate-Slack Theorems -/

/-- Single-codeword norm-bounded success probability with rate slack in the small-norm regime
$\|U^\top W\|_\infty^4 \le M_0 \ln n$: for fixed $R_\star, \eta, M_0 > 0$ and $p \ge 0$, for all
sufficiently large $n$, $p_{\mathrm{norm}} \ge 8 n^p 2^{-n R_\star}$. -/
theorem codewordSuccessNormProb_ge_of_small_norm
    {Rstar η M₀ p : ℝ} (hR : 0 < Rstar) (hη : 0 < η) (hM₀ : 0 < M₀) (hp : 0 ≤ p) :
    ∃ n₀ : ℕ, 10 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (W : EuclideanSpace ℝ (Fin n)) {SigmaX U : Matrix (Fin n) (Fin n) ℝ}
        {lam : Fin n → ℝ},
        U ∈ Matrix.orthogonalGroup (Fin n) ℝ →
        (∀ j : Fin n, 0 ≤ lam j) →
        (∑ j : Fin n, lam j = (n : ℝ)) →
        SigmaX = U * Matrix.diagonal lam * Uᵀ →
        ‖Uᵀ *ᵥ W.ofLp‖ ^ 4 ≤ M₀ * Real.log (n : ℝ) →
        8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar) ≤
            codewordSuccessNormProb W SigmaX lam U Rstar η ∧
          -Real.log 2 * (n : ℝ) * Rstar * (1 - 1 / (8 * (Real.log (n : ℝ)) ^ 2)) -
              2 * Real.log 2 ≤
            Real.log (codewordSuccessNormProb W SigmaX lam U Rstar η) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Rnat := Rstar * Real.log 2; have hRnat_pos : 0 < Rnat := mul_pos hR hlog2_pos
  set C1 : ℝ := √M₀ / 4 + √M₀ / (2 * Rnat)
  set A1 : ℝ := (6 * C1 / η) ^ 2
  set C2 : ℝ := 6 * √(4 * M₀) / η
  set Cvar : ℝ := 16 * (1 / Rnat ^ 2 + 1 / Rnat + 5)
  set C3 : ℝ := 16 * (8 ^ 3 * Cvar * M₀ / η ^ 2 + 64 / 32768)
  set C4 : ℝ := (512 * (5 + p / Real.log 2) + 1) * (8 / Rstar)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  have hC3_pos : 0 < C3 := by positivity
  have hC4_pos : 0 < C4 := by positivity
  set n₁ : ℕ := max 10 (Nat.ceil (max (Real.exp A1) (max (C2 ^ 8) (max (C3 ^ 8)
    (max (C4 ^ 2) (max (1 / Rstar) (Real.exp 1)))))))
  refine ⟨n₁ + 1, by omega, fun n hn W SigmaX U lam hU hlam hsum hSigma hsmall_norm ↦ ?_⟩
  have hn10 : 10 ≤ n := by omega
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hlogn_gt2 : (2 : ℝ) < Real.log (n : ℝ) := two_lt_log_of_ten_le hn10
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogn_le : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    simpa [one_div] using log_le_inv_mul_rpow (by norm_num : (0 : ℝ) < 1 / 8) hn_pos
  have hlogn_le14 : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    simpa [one_div] using log_le_inv_mul_rpow (by norm_num : (0 : ℝ) < 1 / 4) hn_pos
  have hceil_le : max (Real.exp A1) (max (C2 ^ 8) (max (C3 ^ 8)
      (max (C4 ^ 2) (max (1 / Rstar) (Real.exp 1))))) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 10 _).trans (by omega : n₁ ≤ n))
  have hnR : 1 ≤ (n : ℝ) * Rstar := (div_le_iff₀ hR).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hceil_le)))))
  have hlog_ge_A1 : A1 ≤ Real.log (n : ℝ) := by
    have hexp_le : Real.exp A1 ≤ (n : ℝ) := (le_max_left _ _).trans hceil_le
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos A1) hexp_le
  have hn18_C2 : C2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hpow : C2 ^ (8 : ℕ) ≤ (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hceil_le
    have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast C2 8, ← Real.rpow_mul hC2_nn,
      show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hn18_C3 : C3 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hpow : C3 ^ (8 : ℕ) ≤ (n : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hceil_le
    have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast C3 8, ← Real.rpow_mul hC3_pos.le,
      show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hn58_C4 : C4 ≤ (n : ℝ) ^ (5 / 8 : ℝ) := by
    have hpow : C4 ^ (2 : ℕ) ≤ (n : ℝ) := ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hceil_le
    have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast C4 2, ← Real.rpow_mul hC4_pos.le,
      show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
  set Wt : Fin n → ℝ := Uᵀ *ᵥ W.ofLp
  set τ : ℝ := tauVec lam Wt Rstar
  set T : ℝ := rcParamOfRate lam Rstar
  have hT_pos : 0 < T := rcParamOfRate_pos hn_pos_nat hlam (hsum ▸ hn_pos) hR
  have hT_lb : 2 * Real.log 2 * Rstar ≤ T :=
    (rcParamOfRate_bounds_of_sum_eq_n hn_pos_nat hlam hsum hR).1
  set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  set E : Set (Fin n → ℝ) :=
    {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
      (n : ℝ) * (rcDistortionVecParam lam Wt T + η)}
  set Enorm : Set (Fin n → ℝ) :=
    {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
        (n : ℝ) * (rcDistortionVecParam lam Wt T + η) ∧
      ∑ j : Fin n, lam j * y j ^ 2 ≤ 65536 * (n : ℝ) ^ 3}
  have hcont₁ : Continuous fun c : EuclideanSpace ℝ (Fin n) ↦
      (1 / (n : ℝ)) * quadDistortion (U * Matrix.diagonal lam * Uᵀ) W (τ • c) := by
    have heq : (fun c : EuclideanSpace ℝ (Fin n) ↦
        (1 / (n : ℝ)) * quadDistortion (U * Matrix.diagonal lam * Uᵀ) W (τ • c)) = fun c ↦
        (1 / (n : ℝ)) * ⟪W - τ • c, LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (U * Matrix.diagonal lam * Uᵀ)) (W - τ • c)⟫ := by
      ext c; simp [quadDistortion_apply]
    rw [heq]; fun_prop
  have hcont₂ : Continuous fun c : EuclideanSpace ℝ (Fin n) ↦
      quadDistortion (U * Matrix.diagonal lam * Uᵀ) 0 c := by
    have heq : (fun c : EuclideanSpace ℝ (Fin n) ↦
        quadDistortion (U * Matrix.diagonal lam * Uᵀ) 0 c) = fun c ↦
        ⟪0 - c, LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (U * Matrix.diagonal lam * Uᵀ)) (0 - c)⟫ := by
      ext c; simp [quadDistortion_apply]
    rw [heq]; fun_prop
  have hpn_eq : codewordSuccessNormProb W SigmaX lam U Rstar η = P₀.real Enorm := by
    rw [codewordSuccessNormProb_apply, hSigma, tauMatrix_eq_tauVec_of_orthogonal_diagonal W hU hlam]
    have hmS : MeasurableSet {c : EuclideanSpace ℝ (Fin n) |
        (1 / (n : ℝ)) * quadDistortion (U * Matrix.diagonal lam * Uᵀ) W (τ • c) ≤
          rcDistortionVec lam Wt Rstar + η ∧
        quadDistortion (U * Matrix.diagonal lam * Uᵀ) 0 c ≤ 65536 * (n : ℝ) ^ 3} :=
      (measurableSet_le hcont₁.measurable measurable_const).inter
        (measurableSet_le hcont₂.measurable measurable_const)
    change (stdGaussian (EuclideanSpace ℝ (Fin n))).real _ = _
    rw [← map_orthogonal_pi_gaussianReal_eq_stdGaussian hU, map_measureReal_apply (by fun_prop) hmS]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Enorm,
      quadDistortion_orthogonal_diagonal, rcDistortionVec_def, one_div, inv_mul_le_iff₀ hn_pos,
      show Uᵀ *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp = 0 from mulVec_zero Uᵀ,
      Pi.zero_apply, zero_sub, neg_sq]
    have hpull_id : Uᵀ *ᵥ (τ • WithLp.toLp 2 (U *ᵥ y)).ofLp = τ • y := by
      change Uᵀ *ᵥ (τ • (U *ᵥ y)) = τ • y
      rw [mulVec_smul, mulVec_mulVec, orthogonalGroup_transpose_mul hU, one_mulVec]
    have hy_id : Uᵀ *ᵥ (WithLp.toLp 2 (U *ᵥ y)).ofLp = y := by
      change Uᵀ *ᵥ (U *ᵥ y) = y
      rw [mulVec_mulVec, orthogonalGroup_transpose_mul hU, one_mulVec]
    rw [hpull_id, hy_id]; simp only [Pi.smul_apply, smul_eq_mul]; rfl
  rw [hpn_eq]
  have hlog_slack : Real.log (8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar)) ≤
      -Real.log 2 * (n : ℝ) * Rstar * (1 - 1 / (8 * (Real.log (n : ℝ)) ^ 2)) -
        2 * Real.log 2 := by
    have hrpow3 : (Real.log (n : ℝ)) ^ 3 ≤ 512 * (n : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlogn_pos.le hlogn_le 3
      rw [mul_pow, show (8 : ℝ) ^ (3 : ℕ) = 512 by norm_num,
        ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 3, ← Real.rpow_mul hn_pos.le] at h1
      norm_num at h1; exact h1
    have hC4_prod : (5 + p / Real.log 2) * 512 ≤ (Rstar / 8) * (n : ℝ) ^ (5 / 8 : ℝ) := by
      have h1 : (5 + p / Real.log 2) * 512 ≤ (Rstar / 8) * C4 := by
        simp only [C4]; field_simp [hR.ne']; nlinarith only [hR, hp, hlog2_pos]
      exact h1.trans (mul_le_mul_of_nonneg_left hn58_C4 (by positivity))
    have hmul_n : (5 + p / Real.log 2) * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) * Rstar / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hrpow3 (by positivity : 0 ≤ 5 + p / Real.log 2)
      have h2 := mul_le_mul_of_nonneg_right hC4_prod (Real.rpow_nonneg hn_pos.le (3 / 8 : ℝ))
      have h38 : (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [mul_assoc (Rstar / 8), h38] at h2
      nlinarith only [h1, h2]
    have hlog_lhs : Real.log (8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar)) =
        3 * Real.log 2 + p * Real.log (n : ℝ) - Real.log 2 * (n : ℝ) * Rstar := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos p).ne',
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow,
        Real.log_rpow hn_pos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      push_cast; ring
    have hlog2_sq : 5 * Real.log 2 + p * Real.log (n : ℝ) ≤
        Real.log 2 * (n : ℝ) * Rstar / (8 * (Real.log (n : ℝ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
        nlinarith only [hlogn_gt2, sq_nonneg (Real.log (n : ℝ))]
      have h5 : (5 : ℝ) * Real.log 2 * (Real.log (n : ℝ)) ^ 2 ≤
          Real.log 2 * (5 * (Real.log (n : ℝ)) ^ 3) := by
        nlinarith only [hsq_le, hlog2_pos]
      have hp_eq : p * Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 2 =
          Real.log 2 * ((p / Real.log 2) * (Real.log (n : ℝ)) ^ 3) := by
        field_simp [hlog2_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left hmul_n hlog2_pos.le
      nlinarith only [h5, hp_eq, h2]
    rw [hlog_lhs]
    have hrhs : -Real.log 2 * (n : ℝ) * Rstar * (1 - 1 / (8 * (Real.log (n : ℝ)) ^ 2)) -
        2 * Real.log 2 = -Real.log 2 * (n : ℝ) * Rstar +
        Real.log 2 * (n : ℝ) * Rstar / (8 * (Real.log (n : ℝ)) ^ 2) - 2 * Real.log 2 := by ring
    linarith only [hlog2_sq, hrhs]
  have h1p : ∀ j : Fin n, 0 < 1 + lam j * T := fun j ↦
    by linarith only [mul_nonneg (hlam j) hT_pos.le]
  have hden_pos : 0 < ∑ j : Fin n, lam j / (1 + lam j * T) := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < lam j₀ := by
      by_contra! hall
      linarith only [Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hall j, hsum, hn_pos]
    have hden_nn : ∀ j : Fin n, 0 ≤ lam j / (1 + lam j * T) := fun j ↦
      div_nonneg (hlam j) (h1p j).le
    exact lt_of_lt_of_le (div_pos hj₀ (h1p j₀))
      (Finset.single_le_sum (fun j _ ↦ hden_nn j) (Finset.mem_univ j₀))
  have hD_nn : 0 ≤ rcDistortionVecParam lam Wt T := by
    rw [rcDistortionVecParam_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (hlam j)) (h1p j).le)
  set S₀ : (Fin n → ℝ) → ℝ := fun y ↦ ∑ j : Fin n, lam j * y j ^ 2
  have hS₀_half : (1 / 2 : ℝ) ≤ P₀.real {y : Fin n → ℝ | S₀ y ≤ (n : ℝ) * (1 + 8)} := by
    have hexp1 : Real.exp (-(1 / 8 : ℝ) * 8) ≤ 1 / 2 := by
      rw [show -(1 / 8 : ℝ) * 8 = -1 by norm_num, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos 1)).mpr
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hsub_tail : {y : Fin n → ℝ | (n : ℝ) * (1 + 8) < S₀ y} ⊆
        {y : Fin n → ℝ | (n : ℝ) * (1 + 8) ≤ ∑ j : Fin n, lam j * y j ^ 2} :=
      fun _ (hy : (n : ℝ) * (1 + 8) < S₀ _) ↦ le_of_lt hy
    have htail : P₀.real {y | (n : ℝ) * (1 + 8) < S₀ y} ≤ 1 / 2 :=
      ((measureReal_mono hsub_tail (measure_ne_top _ _)).trans
        (measureReal_weighted_chiSq_ge_le hn_pos_nat hlam hsum (by norm_num))).trans hexp1
    have hS₀_meas : Measurable S₀ := Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).pow_const 2)
    have hc0 := measureReal_compl (μ := P₀) (measurableSet_le hS₀_meas
      (measurable_const (a := (n : ℝ) * (1 + 8))))
    have hcompl_S₀ : ({y : Fin n → ℝ | S₀ y ≤ (n : ℝ) * (1 + 8)})ᶜ =
        {y | (n : ℝ) * (1 + 8) < S₀ y} := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [probReal_univ, hcompl_S₀] at hc0; rw [hc0] at htail; linarith only [htail]
  have hS₀_le_norm : ∀ y : Fin n → ℝ, S₀ y ≤ (n : ℝ) * (1 + 8) → S₀ y ≤ 65536 * (n : ℝ) ^ 3 :=
    fun y hy ↦ hy.trans (by nlinarith only [mul_le_mul_of_nonneg_left hn_ge1 hn_pos.le, hn_pos])
  have hhalf_wrap : ∀ {A : Set (Fin n → ℝ)}, (1 / 2 : ℝ) ≤ P₀.real A →
      0 < P₀.real A ∧
        -Real.log 2 * (n : ℝ) * Rstar * (1 - 1 / (8 * (Real.log (n : ℝ)) ^ 2)) -
          2 * Real.log 2 ≤ Real.log (P₀.real A) := fun {A} hA ↦ by
    have hlog_ge : -Real.log 2 ≤ Real.log (P₀.real A) := by
      have h := Real.log_le_log (by norm_num) hA; rwa [one_div, Real.log_inv] at h
    have hfac : 0 ≤ 1 - 1 / (8 * (Real.log (n : ℝ)) ^ 2) := by
      have : 1 / (8 * (Real.log (n : ℝ)) ^ 2) ≤ 1 / 32 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        nlinarith only [hlogn_gt2]
      linarith only [this]
    have hprod_nn : 0 ≤ Real.log 2 * (n : ℝ) * Rstar * (1 - 1 / (8 * (Real.log (n : ℝ)) ^ 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hlog2_pos.le hn_pos.le) hR.le) hfac
    exact ⟨by linarith only [hA], by linarith only [hlog_ge, hprod_nn, hlog2_pos]⟩
  have hcore_both : 0 < P₀.real Enorm ∧
      -Real.log 2 * (n : ℝ) * Rstar * (1 - 1 / (8 * (Real.log (n : ℝ)) ^ 2)) -
        2 * Real.log 2 ≤ Real.log (P₀.real Enorm) := by
    rcases eq_or_lt_of_le (tauVec_nonneg lam Wt Rstar) with hτ0 | hτ_pos
    · have hτ_eq := (tauVec_def lam Wt Rstar).symm.trans hτ0.symm
      have hnum0 : T * ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp hτ_eq with h1 | h2
        · exact (Real.sqrt_eq_zero (mul_nonneg hT_pos.le (Finset.sum_nonneg fun j _ ↦
            div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))).mp h1
        · exact absurd h2 (Real.sqrt_pos.mpr hden_pos).ne'
      have hsum_num0 := (mul_eq_zero.mp hnum0).resolve_left hT_pos.ne'
      have hall0 : ∀ j : Fin n, lam j * Wt j ^ 2 = 0 := fun j ↦ by
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).mp hsum_num0
          j (Finset.mem_univ j)
        have hmul0 := (div_eq_zero_iff.mp hj0).resolve_right (pow_ne_zero 2 (h1p j).ne')
        rcases mul_eq_zero.mp hmul0 with hw0 | hl0
        · simp [sq_eq_zero_iff.mp hw0]
        · simp [sq_eq_zero_iff.mp hl0]
      have hτ_z : τ = 0 := hτ0.symm
      have hE_univ : E = Set.univ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, E]
        rw [Finset.sum_eq_zero fun j _ ↦ by rw [hτ_z, zero_mul, sub_zero, hall0 j]]
        exact mul_nonneg hn_pos.le (add_nonneg hD_nn hη.le)
      exact hhalf_wrap (hS₀_half.trans (measureReal_mono (fun y hy ↦
        ⟨show y ∈ E from hE_univ ▸ Set.mem_univ y, hS₀_le_norm y hy⟩) (measure_ne_top _ _)))
    · by_cases hsmall_wt : ‖Wt‖ ^ 2 ≤ η / 20
      · have hsub_Enorm : {y : Fin n → ℝ | S₀ y ≤ (n : ℝ) * (1 + 8)} ⊆ Enorm := fun y hy ↦ by
          simp only [Set.mem_ofPred_eq, S₀, Enorm] at hy ⊢
          have hτ_sq : τ ^ 2 ≤ η / 20 :=
            (sq_le_sq' (by linarith only [norm_nonneg Wt, tauVec_nonneg lam Wt Rstar])
              (tauVec_le_norm hlam Wt Rstar)).trans hsmall_wt
          have hsum_d : ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
              (n : ℝ) * (rcDistortionVecParam lam Wt T + η) := by
            have hterm : ∀ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
                (η / 10) * lam j + (η / 10) * (lam j * y j ^ 2) := fun j ↦ by
              have hWj : Wt j ^ 2 ≤ η / 20 := by
                have ha := norm_le_pi_norm Wt j
                rw [Real.norm_eq_abs] at ha
                exact (sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using ha)).trans hsmall_wt
              have hτy := mul_le_mul_of_nonneg_right hτ_sq (sq_nonneg (y j))
              nlinarith only [sq_nonneg (Wt j + τ * y j), hlam j, hWj, hτy]
            refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
            nlinarith only [mul_nonneg hn_pos.le hD_nn, hy, hn_pos, hη]
          exact ⟨hsum_d, hS₀_le_norm y hy⟩
        exact hhalf_wrap (hS₀_half.trans (measureReal_mono hsub_Enorm (measure_ne_top _ _)))
      · push Not at hsmall_wt
        have hτ_le : τ ≤ ‖Wt‖ := tauVec_le_norm hlam Wt Rstar
        have hτ_sq_eq : τ ^ 2 * (∑ j, lam j / (1 + lam j * T)) =
            T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2 := by
          rw [show τ = √(T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) /
              √(∑ j, lam j / (1 + lam j * T)) from tauVec_def lam Wt Rstar, div_pow,
            Real.sq_sqrt (mul_nonneg hT_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity)),
            Real.sq_sqrt hden_pos.le, div_mul_cancel₀ _ hden_pos.ne']
        have hrate_eq : ∑ j : Fin n, Real.log (1 + lam j * T) =
            2 * (n : ℝ) * Rstar * Real.log 2 := by
          have hrc := rcRateParam_rcParamOfRate hn_pos_nat hlam (hsum ▸ hn_pos) hR
          rw [rcRateParam_apply] at hrc; simp_rw [Real.logb, ← Finset.sum_div] at hrc
          field_simp [hn_pos.ne', hlog2_pos.ne'] at hrc; linarith only [hrc]
        have hD_eq : (n : ℝ) * rcDistortionVecParam lam Wt T =
            ∑ j : Fin n, Wt j ^ 2 * lam j / (1 + lam j * T) := by
          rw [rcDistortionVecParam_apply, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
        set L : ℝ := √(Real.log (n : ℝ))
        have hL_pos : 0 < L := Real.sqrt_pos.mpr hlogn_pos
        have hL_sq : L ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlogn_pos.le
        have hL_gt1 : 1 < L := by
          by_contra! hle
          have : L ^ 2 ≤ 1 := by nlinarith only [hL_pos, hle]
          linarith only [this, hL_sq, hlogn_gt2]
        have hC1_bound : C1 / L ≤ η / 6 := by
          have h1 : 6 * C1 / η ≤ L := Real.le_sqrt_of_sq_le hlog_ge_A1
          rw [div_le_iff₀ hL_pos]
          have h2 := (div_le_iff₀ hη).mp h1
          linarith only [h2]
        have hmean_err : let θ := 1 / (4 * (Real.log (n : ℝ)) ^ 2)
            let M₂ := √(M₀ * Real.log (n : ℝ))
            θ * M₂ + 2 * θ * Real.log (n : ℝ) * M₂ / Rnat + M₂ / √(n : ℝ) ≤ η / 2 := by
          intro θ M₂
          have hM₂_eq : M₂ = √M₀ * L := by
            simp only [M₂, L, Real.sqrt_mul hM₀.le]
          have hpart1 : θ * M₂ + 2 * θ * Real.log (n : ℝ) * M₂ / Rnat ≤ C1 / L := by
            have ht1 : θ * M₂ = √M₀ / (4 * L ^ 3) := by
              simp only [θ, hM₂_eq]; rw [← hL_sq]; field_simp [hL_pos.ne']
            have ht2 : 2 * θ * Real.log (n : ℝ) * M₂ / Rnat = √M₀ / (2 * Rnat * L) := by
              simp only [θ, hM₂_eq]; rw [← hL_sq]; field_simp [hL_pos.ne', hRnat_pos.ne']; norm_num
            have ht1_le : √M₀ / (4 * L ^ 3) ≤ √M₀ / (4 * L) := by
              refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_
              have hL_sq_ge1 : 1 ≤ L ^ 2 := by nlinarith only [hL_gt1]
              have hL_cube : L ≤ L ^ 3 := calc L = L * 1 := (mul_one L).symm
                _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq_ge1 hL_pos.le
                _ = L ^ 3 := by ring
              linarith only [hL_cube]
            have hsum_eq : √M₀ / (4 * L) + √M₀ / (2 * Rnat * L) = C1 / L := by
              simp only [C1]; field_simp [hL_pos.ne', hRnat_pos.ne']
            linarith only [ht1, ht2, ht1_le, hsum_eq]
          have hpart2 : M₂ / √(n : ℝ) ≤ η / 6 := by
            have hM₂_le : M₂ ≤ √(4 * M₀) * (n : ℝ) ^ (1 / 8 : ℝ) := by
              have h1 : M₀ * Real.log (n : ℝ) ≤ (4 * M₀) * (n : ℝ) ^ (1 / 4 : ℝ) := by
                have := mul_le_mul_of_nonneg_left hlogn_le14 hM₀.le; linarith only [this]
              refine (Real.sqrt_le_sqrt h1).trans_eq ?_
              rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 4 : ℝ)),
                ← Real.rpow_mul hn_pos.le]
              norm_num
            have hn38_le : (n : ℝ) ^ (1 / 8 : ℝ) / √(n : ℝ) ≤ 1 / (n : ℝ) ^ (1 / 8 : ℝ) := by
              rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos hn_pos _),
                one_mul, Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
              exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
            have hC2_div : √(4 * M₀) / (n : ℝ) ^ (1 / 8 : ℝ) ≤ η / 6 := by
              rw [div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
              have := (div_le_iff₀ hη).mp (show 6 * √(4 * M₀) / η ≤ (n : ℝ) ^ (1 / 8 : ℝ) from
                hn18_C2)
              linarith only [this]
            calc M₂ / √(n : ℝ)
              _ ≤ (√(4 * M₀) * (n : ℝ) ^ (1 / 8 : ℝ)) / √(n : ℝ) :=
                  div_le_div_of_nonneg_right hM₂_le (Real.sqrt_nonneg _)
              _ = √(4 * M₀) * ((n : ℝ) ^ (1 / 8 : ℝ) / √(n : ℝ)) := by ring
              _ ≤ √(4 * M₀) * (1 / (n : ℝ) ^ (1 / 8 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hn38_le (Real.sqrt_nonneg _)
              _ = √(4 * M₀) / (n : ℝ) ^ (1 / 8 : ℝ) := by ring
              _ ≤ η / 6 := hC2_div
          linarith only [hpart1, hC1_bound, hpart2, hη]
        have htail_err : let θ := 1 / (4 * (Real.log (n : ℝ)) ^ 2)
            Cvar * M₀ * Real.log (n : ℝ) / (η ^ 2 * √(n : ℝ)) + 1 / (32768 * (n : ℝ)) ≤
              θ / 4 := by
          intro θ
          have hrpow3 : (Real.log (n : ℝ)) ^ 3 ≤ 8 ^ 3 * (n : ℝ) ^ (3 / 8 : ℝ) := by
            have h1 := pow_le_pow_left₀ hlogn_pos.le hlogn_le 3
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 3,
              ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
              show (1 / 8 : ℝ) * 3 = 3 / 8 by norm_num] at h1
            exact h1
          have hrpow2 : (Real.log (n : ℝ)) ^ 2 ≤ 64 * (n : ℝ) ^ (1 / 4 : ℝ) := by
            have h1 := pow_le_pow_left₀ hlogn_pos.le hlogn_le 2
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2,
              ← Real.rpow_mul hn_pos.le] at h1
            norm_num at h1; exact h1
          have hfac3 : (Real.log (n : ℝ)) ^ 3 / √(n : ℝ) ≤ 8 ^ 3 / (n : ℝ) ^ (1 / 8 : ℝ) := by
            refine (div_le_div_of_nonneg_right hrpow3 (Real.sqrt_nonneg _)).trans ?_
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos hn_pos _),
              Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn_pos]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
              (by positivity)
          have hfac2 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ 64 / (n : ℝ) ^ (1 / 8 : ℝ) := by
            refine (div_le_div_of_nonneg_right hrpow2 hn_pos.le).trans ?_
            rw [div_le_div_iff₀ hn_pos (Real.rpow_pos_of_pos hn_pos _), mul_assoc,
              ← Real.rpow_add hn_pos]
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
              (by norm_num)
          have h16 : 16 * (Real.log (n : ℝ)) ^ 2 *
              (Cvar * M₀ * Real.log (n : ℝ) / (η ^ 2 * √(n : ℝ)) + 1 / (32768 * (n : ℝ))) ≤
              1 := by
            have h1 : 16 * (Real.log (n : ℝ)) ^ 2 *
                (Cvar * M₀ * Real.log (n : ℝ) / (η ^ 2 * √(n : ℝ)) + 1 / (32768 * (n : ℝ))) =
                16 * ((Cvar * M₀ / η ^ 2) * ((Real.log (n : ℝ)) ^ 3 / √(n : ℝ)) +
                  (1 / 32768) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) := by ring
            have h2 : 16 * ((Cvar * M₀ / η ^ 2) * ((Real.log (n : ℝ)) ^ 3 / √(n : ℝ)) +
                  (1 / 32768) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) ≤
                C3 / (n : ℝ) ^ (1 / 8 : ℝ) := by
              have hCvar_nn : 0 ≤ Cvar := by positivity
              have ha := mul_le_mul_of_nonneg_left hfac3 (show 0 ≤ Cvar * M₀ / η ^ 2 by positivity)
              have hb := mul_le_mul_of_nonneg_left hfac2 (by norm_num : (0 : ℝ) ≤ 1 / 32768)
              calc 16 * ((Cvar * M₀ / η ^ 2) * ((Real.log (n : ℝ)) ^ 3 / √(n : ℝ)) +
                    (1 / 32768) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
                _ ≤ 16 * ((Cvar * M₀ / η ^ 2) * (8 ^ 3 / (n : ℝ) ^ (1 / 8 : ℝ)) +
                      (1 / 32768) * (64 / (n : ℝ) ^ (1 / 8 : ℝ))) := by linarith only [ha, hb]
                _ = C3 / (n : ℝ) ^ (1 / 8 : ℝ) := by simp only [C3]; ring
            exact h1.trans_le (h2.trans ((div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr hn18_C3))
          rw [show θ / 4 = 1 / (16 * (Real.log (n : ℝ)) ^ 2) by simp only [θ]; ring,
            le_div_iff₀ (by positivity)]
          linarith only [h16]
        obtain ⟨hpos_st, hlog_st⟩ := softened_tilted_log_prob_ge hn10 hR hη hM₀ hlam hsum
          hsmall_norm T τ hT_pos hτ_pos hT_lb hτ_le hτ_sq_eq hrate_eq hD_eq hmean_err htail_err
        have hθ_cmp : 1 / (8 * (Real.log (n : ℝ)) ^ 2) ≤
            (3 / 4 : ℝ) * (1 / (4 * (Real.log (n : ℝ)) ^ 2)) := by
          rw [show (3 / 4 : ℝ) * (1 / (4 * (Real.log (n : ℝ)) ^ 2)) =
            3 / (16 * (Real.log (n : ℝ)) ^ 2) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [sq_nonneg (Real.log (n : ℝ))]
        have hcoeff : 0 ≤ Real.log 2 * (n : ℝ) * Rstar := by positivity
        have hmono_log : -Real.log 2 * (n : ℝ) * Rstar *
            (1 - 1 / (8 * (Real.log (n : ℝ)) ^ 2)) ≤
            -Real.log 2 * (n : ℝ) * Rstar *
              (1 - (3 / 4 : ℝ) * (1 / (4 * (Real.log (n : ℝ)) ^ 2))) := by
          nlinarith only [hθ_cmp, hcoeff]
        exact ⟨hpos_st, by linarith only [hlog_st, hmono_log]⟩
  refine ⟨?_, hcore_both.2⟩
  rw [← Real.exp_log hcore_both.1, ← Real.exp_log (by positivity :
    0 < 8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar))]
  exact Real.exp_le_exp.mpr (hlog_slack.trans hcore_both.2)

/-- Multi-codeword Gaussian codebook norm-bounded success probability with rate slack in the
small-norm regime $\|U^\top W\|_\infty^4 \le M_0 \ln n$. -/
theorem codebook_success_norm_prob_ge_of_small_norm
    {Rstar η M₀ p : ℝ} (hR : 0 < Rstar) (hη : 0 < η) (hM₀ : 0 < M₀) (hp : 0 ≤ p) :
    ∃ n₀ : ℕ, 10 ≤ n₀ ∧ ∀ n M : ℕ, n₀ ≤ n →
      ∀ (W : EuclideanSpace ℝ (Fin n)) {SigmaX U : Matrix (Fin n) (Fin n) ℝ}
        {lam : Fin n → ℝ},
        U ∈ Matrix.orthogonalGroup (Fin n) ℝ →
        (∀ j : Fin n, 0 ≤ lam j) →
        (∑ j : Fin n, lam j = (n : ℝ)) →
        SigmaX = U * Matrix.diagonal lam * Uᵀ →
        ‖Uᵀ *ᵥ W.ofLp‖ ^ 4 ≤ M₀ * Real.log (n : ℝ) →
        1 - Real.exp (-((M : ℝ) * (8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar)))) ≤
          (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
            {C | ∃ i : Fin M,
              (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • C i) ≤
                rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η ∧
              quadDistortion SigmaX 0 (C i) ≤ 65536 * (n : ℝ) ^ 3} := by
  obtain ⟨n₀, hn₀, hsingle⟩ := codewordSuccessNormProb_ge_of_small_norm (p := p) hR hη hM₀ hp
  refine ⟨n₀, hn₀, fun n M hn W SigmaX U lam hU hlam hsum hSigma hsmall ↦ ?_⟩
  set S : Set (EuclideanSpace ℝ (Fin n)) :=
    {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
        rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η ∧
      quadDistortion SigmaX 0 c ≤ 65536 * (n : ℝ) ^ 3}
  have hcont₁ : Continuous fun c : EuclideanSpace ℝ (Fin n) ↦
      (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) := by
    have heq : (fun c : EuclideanSpace ℝ (Fin n) ↦
        (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c)) = fun c ↦
        (1 / (n : ℝ)) * ⟪W - tauMatrix W SigmaX Rstar • c, LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin SigmaX) (W - tauMatrix W SigmaX Rstar • c)⟫ := by
      ext c; simp [quadDistortion_apply]
    rw [heq]; fun_prop
  have hcont₂ : Continuous fun c : EuclideanSpace ℝ (Fin n) ↦ quadDistortion SigmaX 0 c := by
    have heq : (fun c : EuclideanSpace ℝ (Fin n) ↦ quadDistortion SigmaX 0 c) = fun c ↦
        ⟪0 - c, LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin SigmaX) (0 - c)⟫ := by
      ext c; simp [quadDistortion_apply]
    rw [heq]; fun_prop
  have hS_meas : MeasurableSet S :=
    (measurableSet_le hcont₁.measurable measurable_const).inter
      (measurableSet_le hcont₂.measurable measurable_const)
  have hp_lb := (hsingle n hn W hU hlam hsum hSigma hsmall).1
  rw [codewordSuccessNormProb_apply] at hp_lb
  exact measureReal_pi_exists_ge_of_single_cs hS_meas hp_lb

end Papers.arxiv_2602_05790
