module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v2), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.WorstCaseInput
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.ConditionalProbability

/-!
# Fixed-Covariance Gaussian-Input Guarantee: Theorem C.1

This module formalizes the fixed-covariance Gaussian-input random-coding rate-distortion guarantee
(Theorem C.1) and its conditional-$E_{\mathcal{C}}$ formulation
(`\eqref{eq:thm_fixed_cond_result}`) from `arXiv:2602.05790v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_05790.codebookNormEvent`
* `Papers.arxiv_2602_05790.measureReal_codebookNormEvent_compl_le`
* `Papers.arxiv_2602_05790.measureReal_codebookNormEvent_compl_le_exp`
* `Papers.arxiv_2602_05790.goodGaussianCodebooks`
* `Papers.arxiv_2602_05790.measurableSet_goodGaussianCodebooks`
* `Papers.arxiv_2602_05790.universalScheme_fixed_sigma_gaussian_cond_with_map`
* `Papers.arxiv_2602_05790.universalScheme_fixed_sigma_gaussian_cond`
* `Papers.arxiv_2602_05790.fixed_sigma_gaussian_guarantee`

## Source correspondence

* `random_coding_gaussian.tex` (`\label{thm:fixed_sigma_G}`,
  `\eqref{eq:thm_fixed_cond_result}`, lines 23–32, 49–195).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Private Asymptotic and Conditioning Helpers -/

private lemma continuous_sum_fin_gfs {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_nat_mul_rpow_le_exp_rpow_gfs {A p b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p ≤ Real.exp (b * (n : ℝ) ^ q) := by
  have h0 : (fun x : ℝ ↦ A * x ^ p) =o[Filter.atTop] fun x ↦ Real.exp (b * x ^ q) := by
    refine (((isLittleO_rpow_exp_pos_mul_atTop (p / q) hb).comp_tendsto
      (tendsto_rpow_atTop hq)).const_mul_left A).congr' ?_ (.of_forall fun _ ↦ rfl)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply]; rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hq.ne']
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h0.bound zero_lt_one).mono fun x hx ↦ by
    have h1 := (le_abs_self _).trans hx
    rwa [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1)
  exact ⟨max 1 (Nat.ceil N), fun n hn ↦
    hN (n : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast le_trans (le_max_right _ _) hn))⟩

private lemma exists_nat_mul_rpow_le_two_rpow_gfs {A p a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p ≤ (2 : ℝ) ^ (a * (n : ℝ) ^ q) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_mul_rpow_le_exp_rpow_gfs (A := A) (p := p)
    (mul_pos ha (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hq
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).trans_eq
    (by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring)⟩

private lemma exists_nat_mul_rpow_mul_exp_neg_le_gfs {A p b q eps : ℝ}
    (hb : 0 < b) (hq : 0 < q) (heps : 0 < eps) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p * Real.exp (-(b * (n : ℝ) ^ q)) ≤ eps := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_mul_rpow_le_exp_rpow_gfs (A := A / eps) (p := p) hb hq
  exact ⟨n₀, fun n hn ↦ ((mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr
    (hn₀ n hn)) heps.le).trans_eq' (by rw [Real.exp_neg]; field_simp [heps.ne'])).trans_eq
    (mul_one eps)⟩

private lemma exists_nat_rpow_ge_gfs {A q : ℝ} (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A ≤ (n : ℝ) ^ q := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hq).eventually_ge_atTop A)
  exact ⟨Nat.ceil N, fun n hn ↦ hN (n : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast hn))⟩

private lemma rpow_two_mul_eq_sq_gfs {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : x ^ (2 * y) = (x ^ y) ^ 2 := by
  rw [← Real.rpow_natCast (x ^ y) 2, ← Real.rpow_mul hx, mul_comm y (2 : ℕ)]; norm_cast

private lemma mul_rpow_sub_one_le_half_gfs {n c q : ℝ} (hn : 0 < n) (hq : 2 * c ≤ n ^ q) :
    c * n ^ (-q) ≤ 1 / 2 := by
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn _)]; linarith

private lemma fixed_sigma_rpow_M_lb_gfs {n M_code : ℕ} {p Rstar eps0 γ : ℝ} (c₀ Cnorm : ℝ)
    (hn : 0 < (n : ℝ)) (hε : 0 < eps0)
    (h8np : (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) / (8 * (n : ℝ) ^ p) ≤ (M_code : ℝ))
    (h8np2 : 8 * (n : ℝ) ^ p ≤ (2 : ℝ) ^ (eps0 * (n : ℝ) ^ γ))
    (hc₀ : c₀ = 1 + (Rstar / eps0) * Cnorm) :
    (2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c₀ * (n : ℝ) ^ (γ - 1))) ≤
      (M_code : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar * (1 + Cnorm * (n : ℝ) ^ (γ - 1))) := by
  have hM_lb : (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0) - eps0 * (n : ℝ) ^ γ) ≤ (M_code : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn p)) h8np2).trans h8np
  have hpow : (n : ℝ) ^ γ = (n : ℝ) * (n : ℝ) ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]; rw [Real.rpow_add hn, Real.rpow_one]
  rw [show (n : ℝ) * eps0 * (1 - c₀ * (n : ℝ) ^ (γ - 1)) =
      ((n : ℝ) * (Rstar + eps0) - eps0 * (n : ℝ) ^ γ) + -(n : ℝ) * Rstar *
        (1 + Cnorm * (n : ℝ) ^ (γ - 1)) by rw [hpow, hc₀]; field_simp [hε.ne']; ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right hM_lb (by positivity)

private lemma one_sub_exp_neg_le_of_le_gfs {a b : ℝ} (h : a ≤ b) :
    1 - Real.exp (-a) ≤ 1 - Real.exp (-b) := by linarith [Real.exp_le_exp.mpr (neg_le_neg h)]

private lemma isProb_cond_of_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : (1 / 2 : ℝ) ≤ μ.real E) :
    IsProbabilityMeasure (μ[|E]) :=
  cond_isProbabilityMeasure fun h0 ↦ by
    have : μ.real E = 0 := by simp [measureReal_def, h0]
    linarith

/-! ### Bounded-Norm Codebook Event and Good Codebook Events -/

/-- Bounded-norm codebook event $E_{\mathcal{C}} = \{\forall i \in [M_{\mathrm{code}}], \|C_i\|_2
\le n^B\}$ (`random_coding_gaussian.tex`, lines 101 & 190). -/
def codebookNormEvent (n M_code : ℕ) (B : ℝ) : Set (Fin M_code → EuclideanSpace ℝ (Fin n)) :=
  {C | ∀ i : Fin M_code, ‖C i‖ ≤ (n : ℝ) ^ B}

theorem codebookNormEvent_def (n M_code : ℕ) (B : ℝ) :
    codebookNormEvent n M_code B = {C | ∀ i : Fin M_code, ‖C i‖ ≤ (n : ℝ) ^ B} := by rfl

@[simp]
theorem codebookNormEvent_apply (n M_code : ℕ) (B : ℝ)
    (C : Fin M_code → EuclideanSpace ℝ (Fin n)) :
    C ∈ codebookNormEvent n M_code B ↔ ∀ i : Fin M_code, ‖C i‖ ≤ (n : ℝ) ^ B := by rfl

theorem measurableSet_codebookNormEvent (n M_code : ℕ) (B : ℝ) :
    MeasurableSet (codebookNormEvent n M_code B) := by
  rw [show codebookNormEvent n M_code B =
      ⋂ i : Fin M_code, {C : Fin M_code → EuclideanSpace ℝ (Fin n) | ‖C i‖ ≤ (n : ℝ) ^ B} by
    ext C; simp [codebookNormEvent]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le (continuous_norm.comp (continuous_apply i)).measurable measurable_const

/-- Tail bound for the bounded-norm codebook event `codebookNormEvent`
(`random_coding_gaussian.tex`, line 102). -/
theorem measureReal_codebookNormEvent_compl_le (n M_code : ℕ) {R_ub B : ℝ}
    (hM : (M_code : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_ub)) :
    (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        (codebookNormEvent n M_code B)ᶜ ≤
      (2 : ℝ) ^ ((n : ℝ) * R_ub + (n : ℝ) / 2) * Real.exp (-(n : ℝ) ^ (2 * B) / 4) := by
  set μC := Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
  rw [show (codebookNormEvent n M_code B)ᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin M_code)),
      {C : Fin M_code → EuclideanSpace ℝ (Fin n) | (n : ℝ) ^ B < ‖C i‖} by
    ext C; simp [codebookNormEvent]]
  have hsum := (measureReal_biUnion_finset_le (μ := μC) Finset.univ fun i : Fin M_code ↦
      {C : Fin M_code → EuclideanSpace ℝ (Fin n) | (n : ℝ) ^ B < ‖C i‖}).trans
    ((Finset.sum_le_sum (g := fun _ : Fin M_code ↦
        (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-((n : ℝ) ^ B) ^ 2 / 4)) fun i _ ↦ by
      have hev := (measurePreserving_eval
        (fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) i).map_eq
      rw [show μC.real {C : Fin M_code → EuclideanSpace ℝ (Fin n) | (n : ℝ) ^ B < ‖C i‖} =
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | (n : ℝ) ^ B < ‖x‖} by
        rw [← hev, map_measureReal_apply (measurable_pi_apply i)
          (measurableSet_lt measurable_const continuous_norm.measurable)]; rfl]
      exact measureReal_norm_gt_stdGaussian_le (Real.rpow_nonneg (Nat.cast_nonneg n) B)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  rw [← rpow_two_mul_eq_sq_gfs (Nat.cast_nonneg n) B] at hsum
  exact ((hsum.trans (mul_le_mul_of_nonneg_right hM (by positivity))).trans_eq
    (by rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]))

/-- Exponential concentration of `codebookNormEvent` for `B > 10` (`random_coding_gaussian.tex`,
lines 101–104). -/
theorem measureReal_codebookNormEvent_compl_le_exp (R_ub : ℝ) {B : ℝ} (hB : 10 < B) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n M_code : ℕ, n₀ ≤ n → (M_code : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_ub) →
      let μC := Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
      μC.real (codebookNormEvent n M_code B)ᶜ ≤ (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B)) ∧
      μC.real (codebookNormEvent n M_code B)ᶜ ≤ Real.exp (-((n : ℝ) ^ B)) ∧
      (1 / 2 : ℝ) ≤ μC.real (codebookNormEvent n M_code B) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₀ : ℝ := Real.log 2 + max 0 ((R_ub + 1 / 2) * Real.log 2) + 1
  obtain ⟨n₁, hn₁⟩ := exists_nat_rpow_ge_gfs (A := 4 * C₀) (by linarith : 0 < B)
  refine ⟨max 1 n₁, by omega, fun n M_code hn hM ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h1_le_nB : 1 ≤ (n : ℝ) ^ B := Real.one_le_rpow hn_ge1 (by linarith)
  have hn_le_nB : (n : ℝ) ≤ (n : ℝ) ^ B := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : 1 ≤ B)
  have hlin : ((n : ℝ) * R_ub + (n : ℝ) / 2) * Real.log 2 ≤
      max 0 ((R_ub + 1 / 2) * Real.log 2) * (n : ℝ) ^ B :=
    ((mul_le_mul_of_nonneg_right (le_max_right 0 _) hn_pos.le).trans_eq' (by ring)).trans
      (mul_le_mul_of_nonneg_left hn_le_nB (le_max_left _ _))
  have hquad : C₀ * (n : ℝ) ^ B ≤ (n : ℝ) ^ (2 * B) / 4 := by
    rw [show (n : ℝ) ^ (2 * B) = (n : ℝ) ^ B * (n : ℝ) ^ B by
      rw [← Real.rpow_add hn_pos]; congr 1; ring]
    nlinarith [hn₁ n (le_trans (le_max_right _ _) hn), Real.rpow_nonneg hn_pos.le B]
  have hexp_le : (2 : ℝ) ^ ((n : ℝ) * R_ub + (n : ℝ) / 2) * Real.exp (-(n : ℝ) ^ (2 * B) / 4) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, show (1 / 2 : ℝ) =
      Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have := le_mul_of_one_le_right hlog2.le h1_le_nB
      simp only [C₀] at hquad; linarith)
  have hc1 := (measureReal_codebookNormEvent_compl_le n M_code hM).trans hexp_le
  have hc_sum := measureReal_compl (μ := Measure.pi fun _ : Fin M_code ↦
    stdGaussian (EuclideanSpace ℝ (Fin n))) (measurableSet_codebookNormEvent n M_code B)
  rw [probReal_univ] at hc_sum
  exact ⟨hc1, hc1.trans (mul_le_of_le_one_left (Real.exp_pos _).le (by norm_num)),
    by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hn_pos.le B))]⟩

/-- Good codebook event for a fixed covariance matrix `SigmaX`: integrability of the reconstructed
distortion together with the expected-distortion bound
`1/n E_W[d_{SigmaX}(W, Wh)] ≤ rcDistortion (symmSpectrum SigmaX) Rstar + eta0`. -/
noncomputable def goodGaussianCodebooks (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar eta0 : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    Set (Fin M_code → EuclideanSpace ℝ (Fin n)) :=
  {cbook |
    Integrable (fun w ↦ quadDistortion SigmaX w
        (universalCodebookReconstruct n M_code K hM α Rstar cbook w SigmaX))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
    (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w
        (universalCodebookReconstruct n M_code K hM α Rstar cbook w SigmaX)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      rcDistortion (symmSpectrum SigmaX) Rstar + eta0}

theorem goodGaussianCodebooks_def (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar eta0 : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    goodGaussianCodebooks n M_code K hM α Rstar eta0 SigmaX =
      {cbook |
        Integrable (fun w ↦ quadDistortion SigmaX w
            (universalCodebookReconstruct n M_code K hM α Rstar cbook w SigmaX))
          (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
        (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w
            (universalCodebookReconstruct n M_code K hM α Rstar cbook w SigmaX)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
          rcDistortion (symmSpectrum SigmaX) Rstar + eta0} := by rfl

@[simp]
theorem goodGaussianCodebooks_apply (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar eta0 : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (cbook : Fin M_code → EuclideanSpace ℝ (Fin n)) :
    cbook ∈ goodGaussianCodebooks n M_code K hM α Rstar eta0 SigmaX ↔
      Integrable (fun w ↦ quadDistortion SigmaX w
          (universalCodebookReconstruct n M_code K hM α Rstar cbook w SigmaX))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w
          (universalCodebookReconstruct n M_code K hM α Rstar cbook w SigmaX)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        rcDistortion (symmSpectrum SigmaX) Rstar + eta0 := by rfl

theorem measurableSet_goodGaussianCodebooks (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar eta0 : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    MeasurableSet (goodGaussianCodebooks n M_code K hM α Rstar eta0 SigmaX) := by
  set μW := stdGaussian (EuclideanSpace ℝ (Fin n))
  set F : EuclideanSpace ℝ (Fin n) × (Fin M_code → EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦
    quadDistortion SigmaX p.1 (universalCodebookReconstruct n M_code K hM α Rstar p.2 p.1 SigmaX)
  have hF_meas : Measurable F := (continuous_quadDistortion_pair SigmaX).measurable.comp
    (measurable_fst.prodMk (measurable_universalCodebookReconstruct n M_code K hM α Rstar SigmaX))
  have hint_set : MeasurableSet
      {cbook : Fin M_code → EuclideanSpace ℝ (Fin n) | Integrable (fun w ↦ F (w, cbook)) μW} := by
    have heq : {cbook : Fin M_code → EuclideanSpace ℝ (Fin n) |
        Integrable (fun w ↦ F (w, cbook)) μW} = {cbook | (∫⁻ w, ‖F (w, cbook)‖ₑ ∂μW) < ⊤} := by
      ext cbook; exact ⟨fun h ↦ h.hasFiniteIntegral, fun h ↦
        ⟨(hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, h⟩⟩
    exact heq ▸ measurableSet_lt ((hF_meas.eNorm).lintegral_prod_left') measurable_const
  exact hint_set.inter (measurableSet_le (measurable_const.mul
    (hF_meas.stronglyMeasurable.integral_prod_left' (μ := μW)).measurable) measurable_const)

private noncomputable def gaussianFailPair (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar eta0 : ℝ) (SigmaX U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × (Fin M_code → EuclideanSpace ℝ (Fin n))) :=
  {p | ‖Uᵀ *ᵥ p.1.ofLp‖ ≤ (n : ℝ) ^ α ∧ rcDistortionVec lam (Uᵀ *ᵥ p.1.ofLp) Rstar + eta0 / 2 <
    (1 / (n : ℝ)) * quadDistortion SigmaX p.1
      (universalCodebookReconstruct n M_code K hM α Rstar p.2 p.1 SigmaX)}

private lemma measurableSet_gaussianFailPair (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar eta0 : ℝ) (SigmaX U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    MeasurableSet (gaussianFailPair n M_code K hM α Rstar eta0 SigmaX U lam) := by
  have hEW : MeasurableSet {p : EuclideanSpace ℝ (Fin n) ×
      (Fin M_code → EuclideanSpace ℝ (Fin n)) | ‖Uᵀ *ᵥ p.1.ofLp‖ ≤ (n : ℝ) ^ α} :=
    measurableSet_le (by fun_prop) measurable_const
  have hV : Continuous fun p : EuclideanSpace ℝ (Fin n) ×
      (Fin M_code → EuclideanSpace ℝ (Fin n)) ↦ Uᵀ *ᵥ p.1.ofLp :=
    continuous_pi fun j ↦ continuous_sum_fin_gfs Finset.univ
      (fun (i : Fin n) (p : EuclideanSpace ℝ (Fin n) × (Fin M_code → EuclideanSpace ℝ (Fin n))) ↦
        (Uᵀ j i) * p.1.ofLp i)
      fun i _ ↦ continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_fst)
  have hrc : Measurable fun p : EuclideanSpace ℝ (Fin n) ×
      (Fin M_code → EuclideanSpace ℝ (Fin n)) ↦
      rcDistortionVec lam (Uᵀ *ᵥ p.1.ofLp) Rstar + eta0 / 2 := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) × (Fin M_code → EuclideanSpace ℝ (Fin n)) ↦
        rcDistortionVec lam (Uᵀ *ᵥ p.1.ofLp) Rstar + eta0 / 2) = fun p ↦ (1 / (n : ℝ)) *
        (∑ j : Fin n, ((Uᵀ *ᵥ p.1.ofLp) j) ^ 2 * lam j /
          (1 + lam j * rcParamOfRate lam Rstar)) + eta0 / 2 by
      ext p; rw [rcDistortionVec_def, rcDistortionVecParam_apply]]
    exact ((continuous_const.mul (continuous_sum_fin_gfs Finset.univ _ fun j _ ↦
      ((((continuous_apply j).comp hV).pow 2).mul continuous_const).div_const _)).add
      continuous_const).measurable
  exact hEW.inter (measurableSet_lt hrc (measurable_const.mul
    ((continuous_quadDistortion_pair SigmaX).measurable.comp (measurable_fst.prodMk
      (measurable_universalCodebookReconstruct n M_code K hM α Rstar SigmaX)))))

private lemma gaussian_cond_markov_fail_bound {n M_code K : ℕ} (hM_pos : 0 < M_code)
    {α Rstar eta0 B err₁ : ℝ} (herr₁_nn : 0 ≤ err₁)
    (SigmaX U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hsum_lam : ∑ i, lam i = (n : ℝ)) (hSigma_eq : SigmaX = U * Matrix.diagonal lam * Uᵀ)
    (hEC_half : (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin M_code ↦
      stdGaussian (EuclideanSpace ℝ (Fin n))).real (codebookNormEvent n M_code B))
    (herr₁ : ∀ w : EuclideanSpace ℝ (Fin n), IsAdmissibleWSigma α w SigmaX U lam →
      1 - err₁ ≤ (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {cbook | (1 / (n : ℝ)) * quadDistortion SigmaX w
            (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX) ≤
          rcDistortionVec lam (Uᵀ *ᵥ w.ofLp) Rstar + eta0 / 2}) :
    let μC := Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
    let μW := stdGaussian (EuclideanSpace ℝ (Fin n))
    let E_C := codebookNormEvent n M_code B
    let Fail := gaussianFailPair n M_code K hM_pos α Rstar eta0 SigmaX U lam
    (μC[|E_C]).real {cbook | Real.exp (-(n : ℝ)) < μW.real {w | (w, cbook) ∈ Fail}} ≤
      2 * err₁ / Real.exp (-(n : ℝ)) := by
  intro μC μW E_C Fail
  have hEC_meas := measurableSet_codebookNormEvent n M_code B
  have : IsProbabilityMeasure (μC[|E_C]) := isProb_cond_of_half hEC_half
  have hFail_meas := measurableSet_gaussianFailPair n M_code K hM_pos α Rstar eta0 SigmaX U lam
  have hslice_w : ∀ w : EuclideanSpace ℝ (Fin n),
      (μC[|E_C]).real {cbook | (w, cbook) ∈ Fail} ≤ 2 * err₁ := fun w ↦ by
    by_cases hw : ‖Uᵀ *ᵥ w.ofLp‖ ≤ (n : ℝ) ^ α
    · have hsucc := herr₁ w ((isAdmissibleWSigma_iff α w SigmaX U lam).mpr
        ⟨hU, hlam, hsum_lam, hSigma_eq, hw⟩)
      have hFc : MeasurableSet {cbook | (w, cbook) ∈ Fail} :=
        hFail_meas.preimage (measurable_const.prodMk measurable_id)
      have hc := measureReal_compl (μ := μC) hFc; rw [probReal_univ] at hc
      have hsub : {cbook | (1 / (n : ℝ)) * quadDistortion SigmaX w
          (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX) ≤
          rcDistortionVec lam (Uᵀ *ᵥ w.ofLp) Rstar + eta0 / 2} ⊆ {cbook | (w, cbook) ∈ Fail}ᶜ :=
        fun cbook hc1 hc2 ↦ (not_le_of_gt hc2.2) hc1
      have hcond_le : (μC[|E_C]).real {cbook | (w, cbook) ∈ Fail} ≤
          2 * μC.real {cbook | (w, cbook) ∈ Fail} := by
        rw [measureReal_def, cond_apply hEC_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ← measureReal_def, ← measureReal_def, inv_mul_eq_div, div_le_iff₀ (by linarith)]
        exact (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans
          (by nlinarith [measureReal_nonneg (μ := μC) (s := {cbook | (w, cbook) ∈ Fail})])
      have hfail_le : 1 - μC.real {cbook | (w, cbook) ∈ Fail} ≥ 1 - err₁ :=
        hc ▸ hsucc.trans (measureReal_mono (μ := μC) hsub (measure_ne_top μC _))
      linarith
    · rw [show {cbook | (w, cbook) ∈ Fail} = ∅ by ext cbook; simp [Fail, gaussianFailPair, hw],
        measureReal_empty]; positivity
  set pstar := Real.exp (-(n : ℝ)); have hpstar_pos : 0 < pstar := Real.exp_pos _
  have hfub : ∫⁻ cbook, μW ((fun w ↦ (w, cbook)) ⁻¹' Fail) ∂(μC[|E_C]) =
      ∫⁻ w, (μC[|E_C]) (Prod.mk w ⁻¹' Fail) ∂μW := by
    rw [← Measure.prod_apply_symm hFail_meas, Measure.prod_apply hFail_meas]
  have hle_lint : ∫⁻ w, (μC[|E_C]) (Prod.mk w ⁻¹' Fail) ∂μW ≤ ENNReal.ofReal (2 * err₁) :=
    (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (2 * err₁)) fun w ↦ by
      rw [show (μC[|E_C]) (Prod.mk w ⁻¹' Fail) = ENNReal.ofReal
        ((μC[|E_C]).real (Prod.mk w ⁻¹' Fail)) by rw [measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]]
      exact ENNReal.ofReal_le_ofReal (hslice_w w)).trans_eq (by simp)
  have hmark := mul_meas_ge_le_lintegral₀ (μ := μC[|E_C])
    (measurable_measure_prodMk_right (μ := μW) hFail_meas).aemeasurable (ENNReal.ofReal pstar)
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top (show ENNReal.ofReal pstar *
      (μC[|E_C]) {cbook | pstar ≤ μW.real {w | (w, cbook) ∈ Fail}} ≤ ENNReal.ofReal (2 * err₁) by
    rw [show {cbook | pstar ≤ μW.real {w | (w, cbook) ∈ Fail}} =
        {cbook | ENNReal.ofReal pstar ≤ μW ((fun w ↦ (w, cbook)) ⁻¹' Fail)} by
      ext cbook; simp only [Set.mem_ofPred_eq]
      rw [show μW ((fun w ↦ (w, cbook)) ⁻¹' Fail) = ENNReal.ofReal (μW.real
        {w | (w, cbook) ∈ Fail}) by rw [measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl,
        ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]]
    exact hmark.trans (hfub.symm ▸ hle_lint))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpstar_pos.le,
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htoR
  exact (measureReal_mono (show {cbook | Real.exp (-(n : ℝ)) < μW.real {w | (w, cbook) ∈ Fail}} ⊆
      {cbook | pstar ≤ μW.real {w | (w, cbook) ∈ Fail}} from fun cbook hc ↦ by
        simp only [Set.mem_ofPred_eq] at hc ⊢; exact le_of_lt hc)
    (measure_ne_top _ _)).trans ((le_div_iff₀ hpstar_pos).mpr (by linarith))

private lemma gaussian_cond_goodCodebook_of_event {n M_code K : ℕ} (hM_pos : 0 < M_code)
    {α Rstar eta0 B : ℝ} (hn_pos_nat : 0 < n) (hα₀ : 0 < α) (hα₁ : α < 1 / 4)
    (hη : 0 < eta0) (hB : 10 < B)
    (hn7 : 4 * (n : ℝ) ^ (3 * B) * Real.exp (-(n : ℝ)) ≤ eta0 / 6)
    (hn8 : 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp (-(n : ℝ) ^ (2 * α) / 4) ≤ eta0 / 6)
    (hn9 : 4 * (n : ℝ) ^ (2 * α + 2 * B + 1) * Real.exp (-(n : ℝ) ^ (2 * α) / 2) ≤ eta0 / 6)
    {SigmaX U : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (htr : SigmaX.trace = (n : ℝ))
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {cbook : Fin M_code → EuclideanSpace ℝ (Fin n)}
    (hcEC : cbook ∈ codebookNormEvent n M_code B)
    (hcFail : (stdGaussian (EuclideanSpace ℝ (Fin n))).real {w | (w, cbook) ∈
        gaussianFailPair n M_code K hM_pos α Rstar eta0 SigmaX U (symmSpectrum SigmaX)} ≤
      Real.exp (-(n : ℝ))) :
    cbook ∈ goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX := by
  set μW := stdGaussian (EuclideanSpace ℝ (Fin n))
  set lam := symmSpectrum SigmaX; have hlam := symmSpectrum_nonneg hSigma
  set Fail := gaussianFailPair n M_code K hM_pos α Rstar eta0 SigmaX U lam
  set E_W : Set (EuclideanSpace ℝ (Fin n)) := {w | ‖Uᵀ *ᵥ w.ofLp‖ ≤ (n : ℝ) ^ α}
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hEW_meas : MeasurableSet E_W := measurableSet_le (by fun_prop) measurable_const
  have hFailW_meas : MeasurableSet {w : EuclideanSpace ℝ (Fin n) | (w, cbook) ∈ Fail} :=
    (measurableSet_gaussianFailPair n M_code K hM_pos α Rstar eta0 SigmaX U lam).preimage
      (measurable_id.prodMk measurable_const)
  set recFn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ (1 / (n : ℝ)) * quadDistortion SigmaX w (recFn w)
  have hpt_bd : ∀ w, g w ≤ 2 * ‖w‖ ^ 2 + 2 * (n : ℝ) ^ (2 * α + 2 * B) := fun w ↦ by
    have hrec_norm : ‖recFn w‖ ≤ (n : ℝ) ^ (α + B) := by
      simp only [recFn, universalCodebookReconstruct_def]
      rw [norm_smul, Real.norm_of_nonneg (tauGridVal_nonneg n α K _), Real.rpow_add hn_pos]
      exact mul_le_mul (tauGridVal_le n α K _)
        ((codebookNormEvent_apply n M_code B cbook).mp hcEC _)
        (norm_nonneg _) (Real.rpow_nonneg hn_pos.le α)
    have hrec_sq : ‖recFn w‖ ^ 2 ≤ (n : ℝ) ^ (2 * α + 2 * B) := by
      simpa [← rpow_two_mul_eq_sq_gfs hn_pos.le (α + B),
        show 2 * (α + B) = 2 * α + 2 * B by ring]
        using pow_le_pow_left₀ (norm_nonneg _) hrec_norm 2
    calc g w ≤ (1 / (n : ℝ)) * (2 * (n : ℝ) * ‖w‖ ^ 2 + 2 * (n : ℝ) * ‖recFn w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (quadDistortion_le_trace_mul_norm_sq hSigma htr w _)
            (by positivity)
      _ = 2 * ‖w‖ ^ 2 + 2 * ‖recFn w‖ ^ 2 := by field_simp [hn_pos.ne']
      _ ≤ 2 * ‖w‖ ^ 2 + 2 * (n : ℝ) ^ (2 * α + 2 * B) := by gcongr
  have hdom_int : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
      2 * ‖w‖ ^ 2 + 2 * (n : ℝ) ^ (2 * α + 2 * B)) μW :=
    (((memLp_two_norm_sq_stdGaussian n).integrable (by norm_num)).const_mul 2).add
      (integrable_const _)
  have hf_meas : Measurable fun w ↦ quadDistortion SigmaX w (recFn w) :=
    (continuous_quadDistortion_pair SigmaX).measurable.comp (measurable_id.prodMk
      ((measurable_universalCodebookReconstruct n M_code K hM_pos α Rstar SigmaX).comp
        (measurable_id.prodMk measurable_const)))
  have hf_int_scaled : Integrable g μW := hdom_int.mono' (hf_meas.const_mul _).aestronglyMeasurable
    (.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (quadDistortion_nonneg hSigma _ _))]
      exact hpt_bd w)
  have hf_int : Integrable (fun w ↦ quadDistortion SigmaX w (recFn w)) μW := by
    simpa only [g, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] using
      hf_int_scaled.const_mul (n : ℝ)
  set A₁ := E_W \ {w | (w, cbook) ∈ Fail}; set A₂ := E_W ∩ {w | (w, cbook) ∈ Fail}
  have hsplit1 := (integral_add_compl hEW_meas hf_int_scaled).symm
  have hsplit2 : ∫ w in E_W, g w ∂μW = (∫ w in A₂, g w ∂μW) + ∫ w in A₁, g w ∂μW := by
    simpa only [A₁, A₂, Measure.restrict_restrict hFailW_meas,
      Measure.restrict_restrict hFailW_meas.compl, Set.inter_comm, Set.sdiff_eq] using
      (integral_add_compl (μ := μW.restrict E_W) hFailW_meas hf_int_scaled.integrableOn).symm
  obtain ⟨hrc_int, hrc_eq⟩ := integral_rcDistortionVec_stdGaussian hU lam Rstar
  have hI₁ : ∫ w in A₁, g w ∂μW ≤ rcDistortion lam Rstar + eta0 / 2 := by
    have hdom : Integrable (fun w ↦ rcDistortionVec lam (Uᵀ *ᵥ w.ofLp) Rstar + eta0 / 2) μW := by
      simpa only [Pi.add_def] using hrc_int.add (integrable_const (eta0 / 2))
    have hset := setIntegral_mono_on hf_int_scaled.integrableOn hdom.integrableOn
      (hEW_meas.diff hFailW_meas) fun w ⟨hwEW, hwFail⟩ ↦ by by_contra! hgt; exact hwFail ⟨hwEW, hgt⟩
    have hfull := setIntegral_le_integral (s := A₁) hdom (.of_forall fun w ↦ by
      have h1 : 0 ≤ rcDistortionVec lam (Uᵀ *ᵥ w.ofLp) Rstar := by
        rw [rcDistortionVec_def, rcDistortionVecParam_apply]; exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (hlam j))
            (by nlinarith [hlam j, rcParamOfRate_nonneg lam Rstar]))
      rw [Pi.zero_apply]; linarith)
    exact hset.trans (hfull.trans_eq (by
      rw [integral_add hrc_int (integrable_const _), integral_const, hrc_eq]; simp))
  have hI₂ : ∫ w in A₂, g w ∂μW ≤ eta0 / 6 := by
    have hpt_A2 : ∀ w ∈ A₂, g w ≤ 4 * (n : ℝ) ^ (3 * B) := fun w ⟨hwEW, _⟩ ↦ by
      have hw_sq : ‖w‖ ^ 2 ≤ (n : ℝ) ^ (2 * α + 1) := by
        rw [← sum_sq_mulVec_transpose_eq_norm_sq hU w]
        have hsum_le : ∑ j : Fin n, (Uᵀ *ᵥ w.ofLp) j ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ (2 * α) :=
          (Finset.sum_le_sum fun j _ ↦ by
            simpa [Real.norm_eq_abs, sq_abs, ← rpow_two_mul_eq_sq_gfs hn_pos.le α] using
              pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (Uᵀ *ᵥ w.ofLp) j).trans hwEW) 2)
            |>.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        exact hsum_le.trans_eq (by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos, add_comm])
      have hp1 := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : 2 * α + 1 ≤ 3 * B)
      have hp2 := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : 2 * α + 2 * B ≤ 3 * B)
      linarith [hpt_bd w]
    have hset := setIntegral_mono_on hf_int_scaled.integrableOn
      (integrableOn_const (measure_ne_top _ _)) (hEW_meas.inter hFailW_meas) hpt_A2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hset
    exact hset.trans ((mul_le_mul_of_nonneg_left
      ((measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans hcFail)
      (by positivity)).trans hn7)
  have hI₃ : ∫ w in E_Wᶜ, g w ∂μW ≤ eta0 / 3 := by
    have hset := setIntegral_mono_on hf_int_scaled.integrableOn hdom_int.integrableOn
      hEW_meas.compl fun w _ ↦ hpt_bd w
    have hind : ∫ w in E_Wᶜ, (2 * ‖w‖ ^ 2 + 2 * (n : ℝ) ^ (2 * α + 2 * B)) ∂μW =
        2 * ∫ w, ‖w‖ ^ 2 * (E_Wᶜ).indicator (fun _ ↦ (1 : ℝ)) w ∂μW +
          2 * (n : ℝ) ^ (2 * α + 2 * B) * μW.real E_Wᶜ := by
      rw [integral_add ((((memLp_two_norm_sq_stdGaussian n).integrable
          (by norm_num)).const_mul 2).integrableOn) (integrableOn_const (measure_ne_top _ _)),
        integral_const_mul, setIntegral_const, smul_eq_mul, ← integral_indicator hEW_meas.compl]
      refine congrArg₂ (· + ·) (congrArg (2 * ·) (integral_congr_ae (.of_forall fun w ↦
        by by_cases hw : w ∈ E_Wᶜ <;> simp [hw]))) (by ring)
    have hcs : ∫ w, ‖w‖ ^ 2 * (E_Wᶜ).indicator (fun _ ↦ (1 : ℝ)) w ∂μW ≤
        √(3 * (n : ℝ) ^ 2) * √(μW.real E_Wᶜ) := by
      have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (memLp_two_norm_sq_stdGaussian n)
        ((memLp_const (1 : ℝ) : MemLp _ 2 μW).indicator hEW_meas.compl.nullMeasurableSet)
      have h4 : ∫ w : EuclideanSpace ℝ (Fin n), (‖w‖ ^ 2) ^ 2 ∂μW ≤ 3 * (n : ℝ) ^ 2 := by
        simpa [show ∀ w : EuclideanSpace ℝ (Fin n), (‖w‖ ^ 2) ^ 2 = ‖w‖ ^ 4 from fun _ ↦ by ring]
          using integral_norm_pow_four_stdGaussian_le (n := n)
      have h1 : ∫ w : EuclideanSpace ℝ (Fin n),
          ((E_Wᶜ).indicator (fun _ ↦ (1 : ℝ)) w) ^ 2 ∂μW = μW.real E_Wᶜ := by
        rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ ((E_Wᶜ).indicator (fun _ ↦ (1 : ℝ)) w) ^ 2) =
          (E_Wᶜ).indicator (fun _ ↦ (1 : ℝ)) by ext w; by_cases hw : w ∈ E_Wᶜ <;> simp [hw],
          integral_indicator hEW_meas.compl, setIntegral_const, smul_eq_mul, mul_one]
      rw [h1] at hsq; rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul_of_nonneg_right h4 measureReal_nonneg))
    have hEWc_tail : μW.real E_Wᶜ ≤ 2 * (n : ℝ) * Real.exp (-(n : ℝ) ^ (2 * α) / 2) := by
      rw [show E_Wᶜ = {w : EuclideanSpace ℝ (Fin n) | (n : ℝ) ^ α < ‖Uᵀ *ᵥ w.ofLp‖} by
        ext w; simp [E_W]]
      have htail := measureReal_mulVec_pi_norm_gt_le hU (Real.rpow_nonneg hn_pos.le α)
      rwa [← rpow_two_mul_eq_sq_gfs hn_pos.le α] at htail
    have hsqrt_tail : √(μW.real E_Wᶜ) ≤ 2 * (n : ℝ) * Real.exp (-(n : ℝ) ^ (2 * α) / 4) := by
      have h1 : μW.real E_Wᶜ ≤ (2 * (n : ℝ) * Real.exp (-(n : ℝ) ^ (2 * α) / 4)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(n : ℝ) ^ (2 * α) / 4) =
          -(n : ℝ) ^ (2 * α) / 2 by push_cast; ring]
        exact hEWc_tail.trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le)
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hsqrt3 : √(3 * (n : ℝ) ^ 2) ≤ 2 * (n : ℝ) := (Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg (n : ℝ)])).trans_eq (Real.sqrt_sq (by positivity))
    have hterm_a : 2 * ∫ w, ‖w‖ ^ 2 * (E_Wᶜ).indicator (fun _ ↦ (1 : ℝ)) w ∂μW ≤ eta0 / 6 :=
      ((mul_le_mul_of_nonneg_left hcs (by norm_num)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul hsqrt3 hsqrt_tail (Real.sqrt_nonneg _)
          (by positivity)) (by norm_num)).trans_eq (by ring))).trans hn8
    have hterm_b : 2 * (n : ℝ) ^ (2 * α + 2 * B) * μW.real E_Wᶜ ≤ eta0 / 6 :=
      ((mul_le_mul_of_nonneg_left hEWc_tail (by positivity)).trans_eq (by
        rw [show 2 * (n : ℝ) ^ (2 * α + 2 * B) * (2 * (n : ℝ) * Real.exp (-(n : ℝ) ^ (2 * α) / 2))
          = 4 * ((n : ℝ) ^ (2 * α + 2 * B) * (n : ℝ) ^ (1 : ℝ)) *
            Real.exp (-(n : ℝ) ^ (2 * α) / 2) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hn_pos])).trans hn9
    rw [hind] at hset; linarith
  refine ⟨hf_int, ?_⟩
  rw [← integral_const_mul]; exact (show ∫ w, g w ∂μW ≤ rcDistortion lam Rstar + eta0 by linarith)

/-! ### Conditional-$E_{\mathcal{C}}$ Guarantee and Theorem C.1 -/

/-- Conditional-$E_{\mathcal{C}}$ guarantee (`\eqref{eq:thm_fixed_cond_result}`,
`random_coding_gaussian.tex`, lines 95–195) returning explicit `(C_map, M_code, K, Q)` so the
covering union bound in `UnionBound.lean` reuses the exact same codebook map and quantizer. -/
theorem universalScheme_fixed_sigma_gaussian_cond_with_map
    {α Rstar eps0 eta0 B p : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 4)
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hB : 10 < B) (hp : 2 * α + 5 ≤ p) :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < n₀ ∧ 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      let K := Nat.ceil ((n : ℝ) ^ p) + 1
      let M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
      ∃ (hM_pos : 0 < M_code) (C_map : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n))
        (hC_meas : Measurable C_map),
        (M_code * (K + 1) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        (volume.restrict (Set.Icc (0 : ℝ) 1)).map C_map =
          (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
        let Q := universalScheme n M_code K hM_pos α Rstar C_map hC_meas
        let μC := Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
        let E_C := codebookNormEvent n M_code B
        (1 / 2 : ℝ) ≤ μC.real E_C ∧ μC.real E_Cᶜ ≤ (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B)) ∧
        ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ, SigmaX.PosSemidef → SigmaX.trace = (n : ℝ) →
          1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ≤
            (μC[| E_C]).real (goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX) ∧
          (μC[| E_C]).real (goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX ∩ E_C) ≥
            1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ∧
          (∀ cbook ∈ goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX ∩ E_C,
            Integrable (fun w ↦ quadDistortion SigmaX w
                (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX))
              (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
            (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w
                (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
              rcDistortion (symmSpectrum SigmaX) Rstar + eta0) ∧
          ∀ s : ℝ, C_map s ∈ goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX →
            (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX s)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
              rcDistortion (symmSpectrum SigmaX) Rstar + eta0 := by
  obtain ⟨n₁, _, hn₁⟩ := universalScheme_fixed_sigma_poly_pi hR hε (half_pos hη) hα₀ hp
  obtain ⟨n₂, _, hn₂⟩ := measureReal_codebookNormEvent_compl_le_exp (Rstar + eps0) hB
  obtain ⟨n₃, hn₃⟩ :=
    exists_nat_mul_rpow_le_two_rpow_gfs (A := 8) (p := p) hε (by linarith : 0 < 4 * α)
  set Cnorm := codewordSuccessNormConst Rstar (eta0 / 4)
  set c₁ : ℝ := 1 + (Rstar / eps0) * Cnorm; set c : ℝ := c₁ + 1
  have hc_pos : 0 < c := by
    have := codewordSuccessNormConst_pos hR (by positivity : 0 < eta0 / 4); positivity
  obtain ⟨n₄, hn₄⟩ := exists_nat_rpow_ge_gfs (A := 2 * c₁) (by linarith : 0 < 1 - 4 * α)
  obtain ⟨n₅, hn₅⟩ := exists_nat_rpow_ge_gfs (A := 1 / eps0) (by linarith : 0 < 4 * α)
  obtain ⟨n₆, hn₆⟩ :=
    exists_nat_mul_rpow_le_two_rpow_gfs (A := 2 + 2 * Real.log 2) (p := 1) (half_pos hε) one_pos
  obtain ⟨n₇, hn₇⟩ := exists_nat_mul_rpow_mul_exp_neg_le_gfs (A := 4) (p := 3 * B) one_pos one_pos
    (by positivity : 0 < eta0 / 6)
  obtain ⟨n₈, hn₈⟩ := exists_nat_mul_rpow_mul_exp_neg_le_gfs (A := 8) (p := 2)
    (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 0 < 2 * α) (by positivity : 0 < eta0 / 6)
  obtain ⟨n₉, hn₉⟩ := exists_nat_mul_rpow_mul_exp_neg_le_gfs (A := 4) (p := 2 * α + 2 * B + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < 2 * α) (by positivity : 0 < eta0 / 6)
  refine ⟨max 2 (max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ (max n₇ (max n₈ n₉)))))))),
    c, by omega, hc_pos, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  set K := Nat.ceil ((n : ℝ) ^ p) + 1
  set M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
  obtain ⟨hM_pos, hprod_le, h8np, _, hpi⟩ := hn₁ n (by omega)
  obtain ⟨C_map, hC_meas, hC_map⟩ := exists_measurable_gaussianCodebookMap n M_code
  set μC := Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
  set E_C := codebookNormEvent n M_code B
  obtain ⟨hEC_compl_half, _, hEC_half⟩ := hn₂ n M_code (by omega)
    ((by exact_mod_cast Nat.le_mul_of_pos_right M_code (Nat.succ_pos K) :
      (M_code : ℝ) ≤ (M_code * (K + 1) : ℝ)).trans hprod_le)
  refine ⟨hM_pos, C_map, hC_meas, hprod_le, hC_map, hEC_half, hEC_compl_half,
    fun SigmaX hSigma htr ↦ ?_⟩
  have hEC_meas := measurableSet_codebookNormEvent n M_code B
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam := symmSpectrum SigmaX; have hlam := symmSpectrum_nonneg hSigma
  have hsum_lam : ∑ i : Fin n, lam i = (n : ℝ) :=
    (sum_symmSpectrum_eq_trace hSigma.isHermitian).trans htr
  set err₁ := Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c₁ * (n : ℝ) ^ (4 * α - 1))))
  have herr₁_bound : ∀ w : EuclideanSpace ℝ (Fin n), IsAdmissibleWSigma α w SigmaX U lam →
      1 - err₁ ≤ μC.real {cbook | (1 / (n : ℝ)) * quadDistortion SigmaX w
          (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX) ≤
        rcDistortionVec lam (Uᵀ *ᵥ w.ofLp) Rstar + eta0 / 2} := fun w hAdmW ↦ by
    have hsucc := hpi w SigmaX U lam hAdmW 0 le_rfl
    rw [show eta0 / 2 / 2 = eta0 / 4 by ring] at hsucc
    exact (one_sub_exp_neg_le_of_le_gfs (by
      simpa [sub_zero] using fixed_sigma_rpow_M_lb_gfs c₁ Cnorm hn_pos hε h8np
        (hn₃ n (by omega)) rfl)).trans (by simpa [Cnorm] using hsucc)
  have hmarkov := gaussian_cond_markov_fail_bound hM_pos (Real.exp_pos _).le SigmaX U lam
    hU hlam hsum_lam hSigma_eq hEC_half herr₁_bound
  have hprob_step1 : 2 * err₁ / Real.exp (-(n : ℝ)) ≤
      Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) := by
    have hc1_le : c₁ * (n : ℝ) ^ (4 * α - 1) ≤ 1 / 2 := by
      rw [show 4 * α - 1 = -(1 - 4 * α) by ring]
      exact mul_rpow_sub_one_le_half_gfs hn_pos (hn₄ n (by omega))
    have h2_ge_half : (2 : ℝ) ^ ((n : ℝ) * (eps0 / 2)) ≤
        (2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c₁ * (n : ℝ) ^ (4 * α - 1))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_nonneg hn_pos.le hε.le])
    have hn_log2 : (n : ℝ) + Real.log 2 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (eps0 / 2)) := by
      have h1 := hn₆ n (by omega); rw [Real.rpow_one, mul_comm (eps0 / 2)] at h1
      linarith [le_mul_of_one_le_right (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        (by exact_mod_cast hn_pos_nat : (1 : ℝ) ≤ (n : ℝ))]
    have hpow_split : (n : ℝ) ^ (4 * α) = (n : ℝ) * (n : ℝ) ^ (4 * α - 1) := by
      conv_lhs => rw [show (4 * α : ℝ) = 1 + (4 * α - 1) by ring]
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    have heps_n : 1 ≤ eps0 * (n : ℝ) ^ (4 * α) :=
      (mul_le_mul_of_nonneg_left (hn₅ n (by omega)) hε.le).trans_eq' (by field_simp [hε.ne'])
    have h2_c_ratio : (2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1))) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c₁ * (n : ℝ) ^ (4 * α - 1))) := by
      rw [show (n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)) = (n : ℝ) * eps0 *
          (1 - c₁ * (n : ℝ) ^ (4 * α - 1)) + -(eps0 * (n : ℝ) ^ (4 * α)) by
          rw [hpow_split]; simp only [c]; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2_le : (2 : ℝ) ^ (eps0 * (n : ℝ) ^ (4 * α)) ≥ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) heps_n
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2_le)
        (by positivity)).trans_eq (by ring)
    rw [show 2 * err₁ / Real.exp (-(n : ℝ)) = Real.exp (Real.log 2 +
        -(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c₁ * (n : ℝ) ^ (4 * α - 1))) + (n : ℝ)) by
      simp only [err₁]; rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
        div_eq_mul_inv, ← Real.exp_neg, neg_neg]]
    exact Real.exp_le_exp.mpr (by linarith)
  have h8' : 8 * (n : ℝ) ^ (2 : ℕ) * Real.exp (-(n : ℝ) ^ (2 * α) / 4) ≤ eta0 / 6 := by
    have h1 := hn₈ n (by omega)
    rwa [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) from by norm_cast,
      show -(1 / 4 * (n : ℝ) ^ (2 * α)) = -(n : ℝ) ^ (2 * α) / 4 by ring] at h1
  have h9' : 4 * (n : ℝ) ^ (2 * α + 2 * B + 1) * Real.exp (-(n : ℝ) ^ (2 * α) / 2) ≤
      eta0 / 6 := by
    have h1 := hn₉ n (by omega)
    rwa [show -(1 / 2 * (n : ℝ) ^ (2 * α)) = -(n : ℝ) ^ (2 * α) / 2 by ring] at h1
  have : IsProbabilityMeasure (μC[|E_C]) := isProb_cond_of_half hEC_half
  have hcond_good : 1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ≤
      (μC[|E_C]).real (goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX) := by
    set S_good := {cbook : Fin M_code → EuclideanSpace ℝ (Fin n) | cbook ∈ E_C ∧
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real {w | (w, cbook) ∈
        gaussianFailPair n M_code K hM_pos α Rstar eta0 SigmaX U lam} ≤ Real.exp (-(n : ℝ))}
    have hgood_sub : S_good ⊆ goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX :=
      fun cbook ⟨hcEC, hcFail⟩ ↦ gaussian_cond_goodCodebook_of_event hM_pos hn_pos_nat hα₀ hα₁
        hη hB (by simpa [Real.rpow_one] using hn₇ n (by omega)) h8' h9' hSigma htr hU hcEC hcFail
    have hstep_compl : (μC[|E_C]).real S_goodᶜ ≤ (μC[|E_C]).real
        {cbook | Real.exp (-(n : ℝ)) < (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {w | (w, cbook) ∈ gaussianFailPair n M_code K hM_pos α Rstar eta0 SigmaX U lam}} := by
      have heq : (μC[|E_C]).real S_goodᶜ = (μC[|E_C]).real (S_goodᶜ ∩ E_C) := by
        rw [Set.inter_comm S_goodᶜ E_C, measureReal_def, measureReal_def, cond_inter_self hEC_meas]
      exact heq ▸ measureReal_mono (fun cbook ⟨hc1, hc2⟩ ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le, S_good] at hc1 ⊢
        exact hc1 hc2) (measure_ne_top _ _)
    have hcompl_le := ((measureReal_mono (Set.compl_subset_compl.mpr hgood_sub)
      (measure_ne_top _ _)).trans hstep_compl).trans (hmarkov.trans hprob_step1)
    have hc_sum := measureReal_compl (μ := μC[|E_C])
      (measurableSet_goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX)
    rw [probReal_univ] at hc_sum; linarith
  have hcond_inter : (μC[|E_C]).real
      (goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX ∩ E_C) =
      (μC[|E_C]).real (goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX) := by
    rw [Set.inter_comm, measureReal_def, cond_inter_self hEC_meas, ← measureReal_def]
  refine ⟨hcond_good, hcond_inter.symm ▸ hcond_good, fun cbook hc ↦ hc.1, fun s hs ↦ ?_⟩
  rw [show (fun w ↦ quadDistortion SigmaX w
      ((universalScheme n M_code K hM_pos α Rstar C_map hC_meas).reconstruct w SigmaX s)) =
      fun w ↦ quadDistortion SigmaX w (universalCodebookReconstruct n M_code K hM_pos α Rstar
        (C_map s) w SigmaX) by ext w; rw [universalScheme_reconstruct_eq_codebook]]
  exact hs.2

/-- Conditional-$E_{\mathcal{C}}$ guarantee (`\eqref{eq:thm_fixed_cond_result}`,
`random_coding_gaussian.tex`, lines 95–195). -/
theorem universalScheme_fixed_sigma_gaussian_cond
    {α Rstar eps0 eta0 B p : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 4)
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hB : 10 < B) (hp : 2 * α + 5 ≤ p) :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < n₀ ∧ 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      let K := Nat.ceil ((n : ℝ) ^ p) + 1
      let M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
      ∃ (hM_pos : 0 < M_code) (C_map : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)),
        Measurable C_map ∧
        (M_code * (K + 1) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        (volume.restrict (Set.Icc (0 : ℝ) 1)).map C_map =
          (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
        let μC := Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
        let E_C := codebookNormEvent n M_code B
        ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ, SigmaX.PosSemidef → SigmaX.trace = (n : ℝ) →
          1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ≤
            (μC[| E_C]).real (goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX) ∧
          ∀ cbook ∈ goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX ∩ E_C,
            Integrable (fun w ↦ quadDistortion SigmaX w
                (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX))
              (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
            (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w
                (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook w SigmaX)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
              rcDistortion (symmSpectrum SigmaX) Rstar + eta0 := by
  obtain ⟨n₀, c, hn₀, hc, hmain⟩ :=
    universalScheme_fixed_sigma_gaussian_cond_with_map hα₀ hα₁ hR hε hη hB hp
  refine ⟨n₀, c, hn₀, hc, fun n hn ↦ ?_⟩
  obtain ⟨hM_pos, C_map, hC_meas, hprod_le, hC_map, _, _, hSigma_all⟩ := hmain n hn
  exact ⟨hM_pos, C_map, hC_meas, hprod_le, hC_map, fun SigmaX hSigma htr ↦
    ⟨(hSigma_all SigmaX hSigma htr).1, (hSigma_all SigmaX hSigma htr).2.2.1⟩⟩

/-- **Theorem C.1** (`\label{thm:fixed_sigma_G}`, `random_coding_gaussian.tex`, lines 23–32):
nonasymptotic fixed-covariance universal rate-distortion guarantee for standard Gaussian inputs
$W \sim \mathcal{N}(0, I_n)$. -/
theorem fixed_sigma_gaussian_guarantee {Rstar eps0 eta0 B : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hB : 0 < B) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (M : ℕ) (Q : SharedUniversalQuantizer n M),
        0 < M ∧ (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        ∀ SigmaX : Matrix (Fin n) (Fin n) ℝ, SigmaX.PosSemidef → SigmaX.trace = (n : ℝ) →
          1 - Real.exp (-((n : ℝ) ^ B)) ≤
            (volume.restrict (Set.Icc (0 : ℝ) 1)).real
              {s | (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w (Q.reconstruct w SigmaX s)
                  ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
                rcDistortion (symmSpectrum SigmaX) Rstar + eta0} := by
  set α : ℝ := 1 / 8; set B' : ℝ := B + 11; set p : ℝ := 2 * α + 5
  obtain ⟨n₁, c, hn₁_pos, _, hcond⟩ := universalScheme_fixed_sigma_gaussian_cond_with_map
    (α := α) (Rstar := Rstar) (eps0 := eps0) (eta0 := eta0) (B := B') (p := p)
    (by norm_num) (by norm_num) hR hε hη (by linarith [hB]) (le_refl p)
  obtain ⟨n₂, hn₂⟩ := exists_nat_rpow_ge_gfs (A := 2 * c) (q := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨n₃, hn₃⟩ := exists_nat_mul_rpow_le_two_rpow_gfs (A := 2) (p := B') (a := eps0 / 2)
    (q := 1) (half_pos hε) one_pos
  refine ⟨max n₁ (max n₂ n₃), lt_of_lt_of_le hn₁_pos (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set K := Nat.ceil ((n : ℝ) ^ p) + 1
  set M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
  obtain ⟨hM_pos, C_map, hC_meas, hprod_le, hC_map, hEC_half, hEC_compl, hSigma_all⟩ :=
    hcond n (by omega)
  refine ⟨M_code * (K + 1), universalScheme n M_code K hM_pos α Rstar C_map hC_meas,
    Nat.mul_pos hM_pos (Nat.succ_pos K), by exact_mod_cast hprod_le, fun SigmaX hSigma htr ↦ ?_⟩
  set μC := Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
  set E_C := codebookNormEvent n M_code B'
  set G := goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX
  have hG_meas := measurableSet_goodGaussianCodebooks n M_code K hM_pos α Rstar eta0 SigmaX
  have hEC_meas := measurableSet_codebookNormEvent n M_code B'
  obtain ⟨hcond_G, _, _⟩ := hSigma_all SigmaX hSigma htr
  have hc_le_half : c * (n : ℝ) ^ (4 * α - 1) ≤ 1 / 2 := by
    rw [show 4 * α - 1 = -(1 / 2 : ℝ) by simp [α]; norm_num]
    exact mul_rpow_sub_one_le_half_gfs hn_pos (hn₂ n (by omega))
  have h2_ge : Real.log 2 + (n : ℝ) ^ B' ≤ (2 : ℝ) ^ ((n : ℝ) * (eps0 / 2)) := by
    have h1 := hn₃ n (by omega)
    rw [Real.rpow_one, show (eps0 / 2) * (n : ℝ) = (n : ℝ) * (eps0 / 2) by ring] at h1
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      rw [← Real.log_exp 1]; exact (Real.log_lt_log (by norm_num) (by linarith)).le
    linarith [Real.one_le_rpow hn_ge1 (by linarith [hB] : 0 ≤ B')]
  have : IsProbabilityMeasure (μC[|E_C]) := isProb_cond_of_half hEC_half
  have hcond_compl_le : (μC[|E_C]).real Gᶜ ≤ (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B')) := by
    have hc_sum := measureReal_compl (μ := μC[|E_C]) hG_meas; rw [probReal_univ] at hc_sum
    have h2 : Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ≤
        (1 / 2 : ℝ) * Real.exp (-((n : ℝ) ^ B')) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add]
      exact Real.exp_le_exp.mpr ((neg_le_neg (h2_ge.trans (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith [mul_nonneg hn_pos.le hε.le])))).trans_eq
        (neg_add _ _))
    exact (hc_sum.trans_le ((sub_le_sub_left hcond_G 1).trans_eq (by ring))).trans h2
  have hcompl_total : μC.real Gᶜ ≤ Real.exp (-((n : ℝ) ^ B')) := by
    have hsub : Gᶜ ⊆ (E_C ∩ Gᶜ) ∪ E_Cᶜ := fun x hx ↦ by
      by_cases hxE : x ∈ E_C; exacts [Or.inl ⟨hxE, hx⟩, Or.inr hxE]
    have hmul : μC.real (E_C ∩ Gᶜ) ≤ (μC[|E_C]).real Gᶜ := by
      have htoR := congrArg ENNReal.toReal (cond_mul_eq_inter hEC_meas Gᶜ μC)
      rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def] at htoR
      rw [← htoR]; exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    linarith [(measureReal_mono hsub (measure_ne_top μC _)).trans
      (measureReal_union_le (μ := μC) _ _)]
  have hG_lb : 1 - Real.exp (-((n : ℝ) ^ B)) ≤ μC.real G := by
    have hexp_B := Real.exp_le_exp.mpr (neg_le_neg
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : B ≤ B')))
    have hc_sum := measureReal_compl (μ := μC) hG_meas; rw [probReal_univ] at hc_sum; linarith
  have hsub : C_map ⁻¹' G ⊆
      {s | (1 / (n : ℝ)) * ∫ w, quadDistortion SigmaX w
          ((universalScheme n M_code K hM_pos α Rstar C_map hC_meas).reconstruct w SigmaX s)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        rcDistortion (symmSpectrum SigmaX) Rstar + eta0} := fun s hs ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, goodGaussianCodebooks_apply] at hs ⊢
    rw [show (fun w ↦ quadDistortion SigmaX w
        ((universalScheme n M_code K hM_pos α Rstar C_map hC_meas).reconstruct w SigmaX s)) =
        fun w ↦ quadDistortion SigmaX w (universalCodebookReconstruct n M_code K hM_pos α Rstar
          (C_map s) w SigmaX) by ext w; rw [universalScheme_reconstruct_eq_codebook]]
    exact hs.2
  exact (hG_lb.trans_eq (by rw [← hC_map, map_measureReal_apply hC_meas hG_meas])).trans
    (measureReal_mono hsub (measure_ne_top _ _))

end Papers.arxiv_2602_05790
