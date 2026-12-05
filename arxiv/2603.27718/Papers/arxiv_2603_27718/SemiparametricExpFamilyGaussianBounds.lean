module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27718.SemiparametricExpFamilyGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Conditional Log-Expectation, Formal Refutations, and Bounds (Section 5 & Appendix C)

Proofs and formal refutations for `Lemma C.1`, `Proposition 5.1`, `Corollary 5.1`, and the
Gaussian case of `Proposition 5.2` from `arXiv:2603.27718v3` (`inducedRepl20261115.tex`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

private lemma treated_control_props {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (I_j : Finset (Fin n)) :
    let I₁ := @Finset.filter (Fin n) (fun i ↦ t i = 1) (Classical.decPred _) I_j
    let I₀ := @Finset.filter (Fin n) (fun i ↦ t i = 0) (Classical.decPred _) I_j
    Disjoint I₁ I₀ ∧ I₁ ∪ I₀ = I_j ∧ (I₁.card : ℝ) = gaussTreatedSum t I_j ∧
    (I₀.card : ℝ) = gaussControlSum t I_j ∧
    (∀ y, gaussBlockStatV t I_j y = ∑ i ∈ I₁, y i) ∧
    (∀ y, gaussBlockStatS I_j y - gaussBlockStatV t I_j y = ∑ i ∈ I₀, y i) ∧
    (∀ f : Fin n → ℝ, ∑ i ∈ I₁, f i = ∑ i ∈ I_j, t i * f i) ∧
    (∀ f : Fin n → ℝ, ∑ i ∈ I₀, f i = ∑ i ∈ I_j, (1 - t i) * f i) := by
  classical
  intro I₁ I₀; have ht' := (isBinaryTreatment_iff t).mp ht
  have hdisj : Disjoint I₁ I₀ := Finset.disjoint_left.mpr fun i h1 h0 ↦ by
    simp only [I₁, I₀, Finset.mem_filter] at h1 h0; linarith [h1.2, h0.2]
  have hunion : I₁ ∪ I₀ = I_j := by
    ext i; simp only [I₁, I₀, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi,
      fun hi ↦ (ht' i).elim (fun h0 ↦ Or.inr ⟨hi, h0⟩) (fun h1 ↦ Or.inl ⟨hi, h1⟩)⟩
  have hsum1 : ∀ f : Fin n → ℝ, ∑ i ∈ I₁, f i = ∑ i ∈ I_j, t i * f i := fun f ↦ by
    dsimp only [I₁]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ (ht' i).elim (fun h0 ↦ by simp [h0])
      (fun h1 ↦ by simp [h1])
  have hsum0 : ∀ f : Fin n → ℝ, ∑ i ∈ I₀, f i = ∑ i ∈ I_j, (1 - t i) * f i := fun f ↦ by
    dsimp only [I₀]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ (ht' i).elim (fun h0 ↦ by simp [h0])
      (fun h1 ↦ by simp [h1])
  have hc1 : (I₁.card : ℝ) = gaussTreatedSum t I_j := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, ← gaussTreatedSum_apply] using
      hsum1 (fun _ ↦ 1)
  have hc0 : (I₀.card : ℝ) = gaussControlSum t I_j := by
    have hR : (I₁.card : ℝ) + I₀.card = I_j.card := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion])
    rw [hc1] at hR; rw [gaussControlSum_apply]; linarith
  have hV : ∀ y, gaussBlockStatV t I_j y = ∑ i ∈ I₁, y i :=
    fun y ↦ by rw [gaussBlockStatV_apply, hsum1]
  refine ⟨hdisj, hunion, hc1, hc0, hV, fun y ↦ ?_, hsum1, hsum0⟩
  have hs : ∑ i ∈ I_j, y i = ∑ i ∈ I₁, y i + ∑ i ∈ I₀, y i := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [gaussBlockStatS_apply, hs, hV, add_sub_cancel_left]

private lemma gaussianPDFReal_div_eq {μ₁ μ₀ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ₁ v x / gaussianPDFReal μ₀ v x =
      Real.exp (((μ₁ - μ₀) / (v : ℝ)) * (x - μ₀) - (μ₁ - μ₀) ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  simp only [gaussianPDFReal_def]
  rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub]; congr 1; field_simp [hv_pos.ne']; ring

/-- Finite Gaussian evaluation of the printed RHS of `eqLemmaPart` (`Lemma C.1`, line 975). -/
noncomputable def literalLemmaApproxRHS {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (γ : Fin m → ℝ) (j : Fin m) (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  Real.exp (∑ i ∈ I_j, (h (x i) - γ j) * y i -
    ∑ i ∈ I_j, ((h (x i) - γ j) * (t i * β + γ j) + (h (x i) - γ j) ^ 2 / 2))

@[simp] theorem literalLemmaApproxRHS_apply {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (γ : Fin m → ℝ) (j : Fin m) (β : ℝ) (y : Fin n → ℝ) :
    literalLemmaApproxRHS t x h I_j γ j β y =
      Real.exp (∑ i ∈ I_j, (h (x i) - γ j) * y i -
        ∑ i ∈ I_j, ((h (x i) - γ j) * (t i * β + γ j) + (h (x i) - γ j) ^ 2 / 2)) := by rfl

/-- Finite Gaussian evaluation of the printed full-sample RHS of `eqLemma` (`Lemma C.1`, line 969).
-/
noncomputable def literalLemmaApproxFullRHS {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  Real.exp (∑ i : Fin n, (h (x i) - γ (block i)) * y i -
    ∑ j : Fin m, ∑ i ∈ partBlock block j,
      ((h (x i) - γ j) * (t i * β + γ j) + (h (x i) - γ j) ^ 2 / 2))

@[simp] theorem literalLemmaApproxFullRHS_apply {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) (y : Fin n → ℝ) :
    literalLemmaApproxFullRHS t x h block γ β y =
      Real.exp (∑ i : Fin n, (h (x i) - γ (block i)) * y i -
        ∑ j : Fin m, ∑ i ∈ partBlock block j,
          ((h (x i) - γ j) * (t i * β + γ j) + (h (x i) - γ j) ^ 2 / 2)) := by rfl

private lemma integral_exp_affine_mul_gaussianPDFReal (c τ μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, Real.exp (c + τ * x) * gaussianPDFReal μ v x =
      Real.exp (c + μ * τ + (v : ℝ) * τ ^ 2 / 2) := by
  rw [show (fun x ↦ Real.exp (c + τ * x) * gaussianPDFReal μ v x) =
      fun x ↦ Real.exp c * (gaussianPDFReal μ v x • Real.exp (τ * x)) from
      funext fun x ↦ by rw [smul_eq_mul, Real.exp_add]; ring,
    integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv (f := fun x ↦ Real.exp (τ * x))]
  change Real.exp c * mgf id (gaussianReal μ v) τ = _
  rw [mgf_id_gaussianReal, ← Real.exp_add]; congr 1; ring

private lemma log_integral_gaussianPDFReal_ratio_sq (m₀ Δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Real.log (∫ x, (gaussianPDFReal (m₀ + Δ) v x / gaussianPDFReal m₀ v x) *
        gaussianPDFReal (m₀ + Δ) v x) = Δ ^ 2 / (v : ℝ) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [show (fun x ↦ (gaussianPDFReal (m₀ + Δ) v x / gaussianPDFReal m₀ v x) *
        gaussianPDFReal (m₀ + Δ) v x) =
      fun x ↦ Real.exp (-(Δ / v) * m₀ - Δ ^ 2 / (2 * v) + (Δ / v) * x) *
        gaussianPDFReal (m₀ + Δ) v x from funext fun x ↦ by
      rw [gaussianPDFReal_div_eq hv x]; congr 2; ring,
    integral_exp_affine_mul_gaussianPDFReal _ _ _ hv, Real.log_exp]
  field_simp [hv_pos.ne']; ring

/-- Exact block conditional log-expectation `(gaussRegDeltaMu t x h I_j) ^ 2 / gaussCondVarReal`.
-/
theorem log_integral_gaussPartCondPDF_sq_div_eq {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s : ℝ) (hvar : 0 < gaussCondVarReal t I_j) :
    Real.log (∫ v, (gaussPartCondPDF t x h I_j β s v / gaussApproxPartCondPDF t I_j β s v) *
        gaussPartCondPDF t x h I_j β s v) =
      (gaussRegDeltaMu t x h I_j) ^ 2 / gaussCondVarReal t I_j := by
  have hv_ne : gaussCondVar t I_j ≠ 0 := by
    rw [gaussCondVar_apply, ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv_coe : (gaussCondVar t I_j : ℝ) = gaussCondVarReal t I_j := by
    rw [gaussCondVar_apply]; exact Real.coe_toNNReal _ hvar.le
  simp_rw [gaussPartCondPDF_apply, gaussApproxPartCondPDF_apply,
    show gaussPartCondMean t x h I_j β s =
    gaussApproxPartCondMean t I_j β s + gaussRegDeltaMu t x h I_j by
      simp only [gaussPartCondMean_apply, gaussApproxPartCondMean_apply]]
  rw [log_integral_gaussianPDFReal_ratio_sq _ _ hv_ne, hv_coe]

/-- Exact full-sample conditional log-expectation `(gaussFullDeltaMu) ^ 2 / gaussFullCondVarReal`.
-/
theorem log_integral_gaussFullCondPDF_sq_div_eq {n m : ℕ} {t : Fin n → ℝ}
    (ht : IsBinaryTreatment t) (x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m)
    (β : ℝ) (s : Fin m → ℝ) (hvar : 0 < gaussFullCondVarReal t block) :
    Real.log (∫ v, (gaussFullCondPDF t x h block β s v /
        gaussApproxFullCondPDF t block β s v) * gaussFullCondPDF t x h block β s v) =
      (gaussFullDeltaMu t x h block) ^ 2 / gaussFullCondVarReal t block := by
  have hv_coe := gaussFullCondVar_coe ht block
  have hv_ne : gaussFullCondVar t block ≠ 0 :=
    fun h0 ↦ by rw [h0, NNReal.coe_zero] at hv_coe; linarith
  simp_rw [gaussFullCondPDF_apply, gaussApproxFullCondPDF_apply, gaussFullCondMean_eq_add_deltaMu]
  rw [log_integral_gaussianPDFReal_ratio_sq _ _ hv_ne, hv_coe]

/-- Exact conditional KL divergence `E_{f^*}[log (f^*_{V_j | S_j} / f_{V_j | S_j}) | S_j = s]`.
-/
theorem integral_log_div_gaussPartCondPDF_eq {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s : ℝ) (hvar : 0 < gaussCondVarReal t I_j) :
    ∫ v, Real.log (gaussPartCondPDF t x h I_j β s v / gaussApproxPartCondPDF t I_j β s v) *
        gaussPartCondPDF t x h I_j β s v =
      (gaussRegDeltaMu t x h I_j) ^ 2 / (2 * gaussCondVarReal t I_j) := by
  have hv_ne : gaussCondVar t I_j ≠ 0 := by
    rw [gaussCondVar_apply, ne_eq, Real.toNNReal_eq_zero]; linarith
  set Δ := gaussRegDeltaMu t x h I_j; set σ2 := gaussCondVarReal t I_j
  set m₀ := gaussApproxPartCondMean t I_j β s
  rw [show (fun v ↦
        Real.log (gaussPartCondPDF t x h I_j β s v / gaussApproxPartCondPDF t I_j β s v) *
          gaussPartCondPDF t x h I_j β s v) =
      fun v ↦ gaussianPDFReal (m₀ + Δ) (gaussCondVar t I_j) v •
        (-(Δ / σ2) * m₀ - Δ ^ 2 / (2 * σ2) + (Δ / σ2) * v) from funext fun v ↦ by
      rw [gaussPartCondPDF_div_gaussApproxPartCondPDF_eq t x h I_j β s v hvar, Real.log_exp,
        gaussPartCondPDF_apply, smul_eq_mul,
        show gaussPartCondMean t x h I_j β s = m₀ + Δ by
          simp only [m₀, Δ, gaussPartCondMean_apply, gaussApproxPartCondMean_apply]]; ring,
    ← integral_gaussianReal_eq_integral_smul hv_ne (f := fun v ↦ _ + (Δ / σ2) * v)]
  have hint : Integrable (fun x : ℝ ↦ x) (gaussianReal (m₀ + Δ) (gaussCondVar t I_j)) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
    integral_id_gaussianReal]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp [hvar.ne']; ring

/-- Cauchy--Schwarz upper bound on the conditional Kullback--Leibler divergence. -/
theorem gauss_condLogExpectation_le {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (c : ℝ)
    (hvar : 0 < gaussCondVarReal t I_j) :
    (gaussRegDeltaMu t x h I_j) ^ 2 / (2 * gaussCondVarReal t I_j) ≤
      (1 / 2) * ∑ i ∈ I_j, (h (x i) - c) ^ 2 := by
  have hcard : 0 < I_j.card := by
    by_contra! h0; simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)] at hvar
  have hc : (I_j.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have ht' := (isBinaryTreatment_iff t).mp ht
  have hvar_eq : ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) ^ 2 =
      gaussCondVarReal t I_j := by
    have htsq : ∑ i ∈ I_j, t i ^ 2 = gaussTreatedSum t I_j := by
      rw [gaussTreatedSum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ (ht' i).elim (fun h0 ↦ by simp [h0])
        (fun h1 ↦ by simp [h1])
    have hmid : ∑ i ∈ I_j, 2 * t i * (gaussTreatedSum t I_j / (I_j.card : ℝ)) =
        2 * gaussTreatedSum t I_j ^ 2 / (I_j.card : ℝ) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← gaussTreatedSum_apply]; ring
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, htsq, hmid,
      Finset.sum_const, nsmul_eq_mul]
    rw [gaussCondVarReal_apply, gaussControlSum_apply]; field_simp [hc]; ring
  have hΔ_eq : gaussRegDeltaMu t x h I_j =
      ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * (h (x i) - c) := by
    have hzero : ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * c = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← gaussTreatedSum_apply]; field_simp [hc]; ring
    rw [gaussRegDeltaMu_apply]; simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hzero, sub_zero]
  rw [hΔ_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_j
    (fun i ↦ t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) (fun i ↦ h (x i) - c)
  rw [hvar_eq] at hcs; rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma holderOnWith_one_one_id : HolderOnWith 1 1 (id : ℝ → ℝ) (Icc 0 1) :=
  fun _ _ _ _ ↦ by simp

/-- Unified `n = 2, m = 1` Gaussian witness refuting `Lemma C.1` (`exp (-1/4) ≠ exp (-1/2)`) and
`Proposition 5.1` (`1/2 ≠ 1` conditionally, `5/4 ≠ 1` unconditionally at `s = 0`). -/
theorem two_point_counterexample_values :
    let t : Fin 2 → ℝ := ![1, 0]; let x : Fin 2 → ℝ := ![1, 0]
    let block : Fin 2 → Fin 1 := fun _ ↦ 0; let γ : Fin 1 → ℝ := ![0]
    let y : Fin 2 → ℝ := ![0, 0]; let I₀ := partBlock block 0
    IsBinaryTreatment t ∧ HolderOnWith 1 1 (id : ℝ → ℝ) (Icc 0 1) ∧
    IsEquallySpacedPartition 1 x block ∧ (∀ j : Fin 1, γ j = id ((j : ℝ) / ((1 : ℕ) : ℝ))) ∧
    0 < gaussTreatedSum t I₀ ∧ 0 < gaussControlSum t I₀ ∧
    gaussPartCondPDF t x id I₀ 0 (gaussBlockStatS I₀ y) (gaussBlockStatV t I₀ y) /
        gaussApproxPartCondPDF t I₀ 0 (gaussBlockStatS I₀ y) (gaussBlockStatV t I₀ y) =
      Real.exp (-1 / 4) ∧
    gaussFullCondPDF t x id block 0 (fun j ↦ gaussBlockStatS (partBlock block j) y)
          (∑ j, gaussBlockStatV t (partBlock block j) y) /
        gaussApproxFullCondPDF t block 0 (fun j ↦ gaussBlockStatS (partBlock block j) y)
          (∑ j, gaussBlockStatV t (partBlock block j) y) = Real.exp (-1 / 4) ∧
    literalLemmaApproxRHS t x id I₀ γ 0 0 y = Real.exp (-1 / 2) ∧
    literalLemmaApproxFullRHS t x id block γ 0 y = Real.exp (-1 / 2) ∧
    Real.log (∫ v, (gaussPartCondPDF t x id I₀ 0 0 v /
        gaussApproxPartCondPDF t I₀ 0 0 v) * gaussPartCondPDF t x id I₀ 0 0 v) = 1 / 2 ∧
    Real.log (∫ v, (gaussFullCondPDF t x id block 0 (fun _ ↦ 0) v /
        gaussApproxFullCondPDF t block 0 (fun _ ↦ 0) v) *
        gaussFullCondPDF t x id block 0 (fun _ ↦ 0) v) = 1 / 2 ∧
    Real.log (∫ y', (gaussPartCondPDF t x id I₀ 0 0 (gaussBlockStatV t I₀ y') /
        gaussApproxPartCondPDF t I₀ 0 0 (gaussBlockStatV t I₀ y'))
        ∂trueRegJointMeasure volume gaussianLocCarrier t x id 0) = 5 / 4 ∧
    (∑ i : Fin 2, (id (x i) - γ (block i)) ^ 2) = 1 := by
  intro t x block γ y; set I₀ := partBlock block 0
  have ht : IsBinaryTreatment t := by rw [isBinaryTreatment_iff]; intro i; fin_cases i <;> simp [t]
  have hpart : IsEquallySpacedPartition 1 x block := by
    rw [isEquallySpacedPartition_iff]; intro i; fin_cases i <;> simp [x, block]
  have hI₀ : I₀ = Finset.univ := by ext i; simp [I₀, mem_partBlock_iff, block]
  have hn1 : gaussTreatedSum t I₀ = 1 := by
    rw [gaussTreatedSum_apply, hI₀, Fin.sum_univ_two]; simp [t]
  have hc1 : gaussControlSum t I₀ = 1 := by
    rw [gaussControlSum_apply, hn1, hI₀, Finset.card_univ, Fintype.card_fin]; norm_num
  have hvar : gaussCondVarReal t I₀ = 1 / 2 := by
    rw [gaussCondVarReal_apply, hn1, hc1, hI₀, Finset.card_univ, Fintype.card_fin]; norm_num
  have hΔ : gaussRegDeltaMu t x id I₀ = 1 / 2 := by
    rw [gaussRegDeltaMu_apply, hI₀, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, ← hI₀,
      hn1]
    simp [t, x]; norm_num
  have hS : gaussBlockStatS I₀ y = 0 := by
    rw [gaussBlockStatS_apply, hI₀, Fin.sum_univ_two]; simp [y]
  have hV : gaussBlockStatV t I₀ y = 0 := by
    rw [gaussBlockStatV_apply, hI₀, Fin.sum_univ_two]; simp [t, y]
  have hm₀ : gaussApproxPartCondMean t I₀ 0 0 = 0 := by rw [gaussApproxPartCondMean_apply]; ring
  have hV_law : HasLaw (gaussBlockStatV t I₀) (gaussianReal 1 1)
      (trueRegJointMeasure volume gaussianLocCarrier t x id 0) := by
    have hl := (hasLaw_gaussBlockStats_true ht x id I₀ 0).1
    have hmu : ∑ i ∈ I₀, t i * (t i * 0 + id (x i)) = 1 := by
      rw [hI₀, Fin.sum_univ_two]; simp [t, x]
    rwa [hmu, show (gaussTreatedSum t I₀).toNNReal = 1 from by rw [hn1]; simp] at hl
  have hratio_fn : (fun y' ↦ gaussPartCondPDF t x id I₀ 0 0 (gaussBlockStatV t I₀ y') /
      gaussApproxPartCondPDF t I₀ 0 0 (gaussBlockStatV t I₀ y')) =
      (fun v : ℝ ↦ Real.exp (-1 / 4 + 1 * v)) ∘ gaussBlockStatV t I₀ := by
    ext y'; rw [Function.comp_apply,
      gaussPartCondPDF_div_gaussApproxPartCondPDF_eq t x id I₀ 0 0 _ (by linarith),
      hΔ, hvar, hm₀]; congr 1; ring
  refine ⟨ht, holderOnWith_one_one_id, hpart, fun j ↦ by fin_cases j; simp [γ],
    by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [Fin.sum_univ_two, x, γ, block]⟩
  · rw [hS, hV, gaussPartCondPDF_div_gaussApproxPartCondPDF_eq t x id I₀ 0 0 0 (by linarith),
      hΔ, hvar, hm₀]; norm_num
  · rw [show (fun j : Fin 1 ↦ gaussBlockStatS (partBlock block j) y) = fun _ ↦ 0 from
        funext fun j ↦ by fin_cases j; exact hS, Fin.sum_univ_one,
      show partBlock block 0 = I₀ from rfl, hV,
      gaussFullCondPDF_div_gaussApproxFullCondPDF_eq ht x id block 0 (fun _ ↦ 0) 0
        (by rw [gaussFullCondVarReal_apply, Fin.sum_univ_one]; exact by linarith),
      gaussFullDeltaMu_apply, gaussFullCondVarReal_apply, gaussApproxFullCondMean_apply,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, show partBlock block 0 = I₀ from rfl,
      hΔ, hvar, hm₀]; norm_num
  · rw [literalLemmaApproxRHS_apply, hI₀, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [x, y, γ]; norm_num
  · rw [literalLemmaApproxFullRHS_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      show partBlock block 0 = I₀ from rfl, hI₀, Fin.sum_univ_two]; simp [x, y, γ]; norm_num
  · rw [log_integral_gaussPartCondPDF_sq_div_eq t x id I₀ 0 0 (by linarith), hΔ, hvar]; norm_num
  · rw [log_integral_gaussFullCondPDF_sq_div_eq ht x id block 0 (fun _ ↦ 0)
        (by rw [gaussFullCondVarReal_apply, Fin.sum_univ_one]; exact by linarith),
      gaussFullDeltaMu_apply, gaussFullCondVarReal_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      show partBlock block 0 = I₀ from rfl, hΔ, hvar]; norm_num
  · rw [hratio_fn, hV_law.integral_comp (by fun_prop),
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal 1 1 _)]
    rw [integral_exp_affine_mul_gaussianPDFReal (-1 / 4) 1 1 one_ne_zero, Real.log_exp]; norm_num

/-- Formal refutation of `Lemma C.1` (`lemmaApproxError`, `eqLemmaPart`, line 975). -/
theorem not_lemmaApproxError_eqLemmaPart :
    ¬ ∀ (n m : ℕ), 0 < m → ∀ (t x : Fin n → ℝ) (h : ℝ → ℝ) (C α : ℝ≥0)
      (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) (y : Fin n → ℝ) (j : Fin m),
      IsBinaryTreatment t → HolderOnWith C α h (Icc 0 1) → α ∈ Ioc (0 : ℝ≥0) 1 →
      IsEquallySpacedPartition m x block → (∀ j', γ j' = h ((j' : ℝ) / m)) →
      0 < gaussTreatedSum t (partBlock block j) → 0 < gaussControlSum t (partBlock block j) →
      gaussPartCondPDF t x h (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
          (gaussBlockStatV t (partBlock block j) y) /
        gaussApproxPartCondPDF t (partBlock block j) β (gaussBlockStatS (partBlock block j) y)
          (gaussBlockStatV t (partBlock block j) y) =
      literalLemmaApproxRHS t x h (partBlock block j) γ j β y := by
  intro hf
  obtain ⟨ht, hh, hpart, hγ, hn, hc, hr_part, _, hlit_part, _, _⟩ := two_point_counterexample_values
  have heq := hf 2 1 zero_lt_one ![1, 0] ![1, 0] id 1 1 (fun _ ↦ 0) ![0] 0 ![0, 0] 0
    ht hh ⟨zero_lt_one, le_rfl⟩ hpart hγ hn hc
  rw [hr_part, hlit_part] at heq
  exact (Real.exp_lt_exp.mpr (by norm_num : (-1 / 2 : ℝ) < -1 / 4)).ne' heq

/-- Formal refutation of `Lemma C.1` (`lemmaApproxError`, `eqLemma`, line 969). -/
theorem not_lemmaApproxError_eqLemma :
    ¬ ∀ (n m : ℕ), 0 < m → ∀ (t x : Fin n → ℝ) (h : ℝ → ℝ) (C α : ℝ≥0)
      (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) (y : Fin n → ℝ),
      IsBinaryTreatment t → HolderOnWith C α h (Icc 0 1) → α ∈ Ioc (0 : ℝ≥0) 1 →
      IsEquallySpacedPartition m x block → (∀ j', γ j' = h ((j' : ℝ) / m)) →
      (∀ j, 0 < gaussTreatedSum t (partBlock block j) ∧
        0 < gaussControlSum t (partBlock block j)) →
      gaussFullCondPDF t x h block β (fun j ↦ gaussBlockStatS (partBlock block j) y)
          (∑ j, gaussBlockStatV t (partBlock block j) y) /
        gaussApproxFullCondPDF t block β (fun j ↦ gaussBlockStatS (partBlock block j) y)
          (∑ j, gaussBlockStatV t (partBlock block j) y) =
      literalLemmaApproxFullRHS t x h block γ β y := by
  intro hf
  obtain ⟨ht, hh, hpart, hγ, hn, hc, _, hr_full, _, hlit_full, _⟩ := two_point_counterexample_values
  have heq := hf 2 1 zero_lt_one ![1, 0] ![1, 0] id 1 1 (fun _ ↦ 0) ![0] 0 ![0, 0]
    ht hh ⟨zero_lt_one, le_rfl⟩ hpart hγ fun j ↦ by fin_cases j; exact ⟨hn, hc⟩
  rw [hr_full, hlit_full] at heq
  exact (Real.exp_lt_exp.mpr (by norm_num : (-1 / 2 : ℝ) < -1 / 4)).ne' heq

/-- Formal refutation of `Proposition 5.1` (`propApproxError2`, `eqApproxErrorPartition`, line 424).
-/
theorem not_propApproxError2_eqApproxErrorPartition :
    ¬ ∀ (n m : ℕ), 0 < m → ∀ (t x : Fin n → ℝ) (h : ℝ → ℝ) (C α : ℝ≥0)
      (block : Fin n → Fin m) (γ : Fin m → ℝ) (β s : ℝ) (j : Fin m),
      IsBinaryTreatment t → HolderOnWith C α h (Icc 0 1) → α ∈ Ioc (0 : ℝ≥0) 1 →
      IsEquallySpacedPartition m x block → (∀ j', γ j' = h ((j' : ℝ) / m)) →
      0 < gaussTreatedSum t (partBlock block j) → 0 < gaussControlSum t (partBlock block j) →
      Real.log (∫ v, (gaussPartCondPDF t x h (partBlock block j) β s v /
          gaussApproxPartCondPDF t (partBlock block j) β s v) *
          gaussPartCondPDF t x h (partBlock block j) β s v) =
        ∑ i ∈ partBlock block j, (h (x i) - γ j) ^ 2 := by
  intro hf
  obtain ⟨ht, hh, hpart, hγ, hn, hc, _, _, _, _, hcond_part, _, _, hrhs⟩ :=
    two_point_counterexample_values
  have heq := hf 2 1 zero_lt_one ![1, 0] ![1, 0] id 1 1 (fun _ ↦ 0) ![0] 0 0 0
    ht hh ⟨zero_lt_one, le_rfl⟩ hpart hγ hn hc
  rw [hcond_part, show partBlock (fun _ : Fin 2 ↦ (0 : Fin 1)) 0 = Finset.univ from by
    ext i; simp [mem_partBlock_iff], hrhs] at heq; norm_num at heq

/-- Formal refutation of `Proposition 5.1` (`propApproxError2`, `eqApproxError`, line 418). -/
theorem not_propApproxError2_eqApproxError :
    ¬ ∀ (n m : ℕ), 0 < m → ∀ (t x : Fin n → ℝ) (h : ℝ → ℝ) (C α : ℝ≥0)
      (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) (s : Fin m → ℝ),
      IsBinaryTreatment t → HolderOnWith C α h (Icc 0 1) → α ∈ Ioc (0 : ℝ≥0) 1 →
      IsEquallySpacedPartition m x block → (∀ j', γ j' = h ((j' : ℝ) / m)) →
      (∀ j, 0 < gaussTreatedSum t (partBlock block j) ∧
        0 < gaussControlSum t (partBlock block j)) →
      Real.log (∫ v, (gaussFullCondPDF t x h block β s v /
          gaussApproxFullCondPDF t block β s v) * gaussFullCondPDF t x h block β s v) =
        ∑ i : Fin n, (h (x i) - γ (block i)) ^ 2 := by
  intro hf
  obtain ⟨ht, hh, hpart, hγ, hn, hc, _, _, _, _, _, hcond_full, _, hrhs⟩ :=
    two_point_counterexample_values
  have heq := hf 2 1 zero_lt_one ![1, 0] ![1, 0] id 1 1 (fun _ ↦ 0) ![0] 0 (fun _ ↦ 0)
    ht hh ⟨zero_lt_one, le_rfl⟩ hpart hγ fun j ↦ by fin_cases j; exact ⟨hn, hc⟩
  rw [hcond_full, hrhs] at heq; norm_num at heq

/-! ### Audited `Corollary 5.1`, exact Gaussian `Proposition 5.2`, and non-vacuity -/

private lemma gaussCondVarReal_le_card_div_four {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) :
    gaussCondVarReal t I_j ≤ (I_j.card : ℝ) / 4 := by
  by_cases hc : I_j.card = 0
  · simp [gaussCondVarReal_apply, hc]
  · have hpos : (0 : ℝ) < I_j.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [gaussCondVarReal_apply, gaussControlSum_apply, div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [sq_nonneg ((I_j.card : ℝ) - 2 * gaussTreatedSum t I_j)]

private lemma sum_partBlock_card {n m : ℕ} (block : Fin n → Fin m) :
    ∑ j : Fin m, (partBlock block j).card = n := by
  have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin m)))
    (t := partBlock block) fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i ha hb ↦
      hab (by rw [← (mem_partBlock_iff block a i).mp ha, (mem_partBlock_iff block b i).mp hb])
  rw [show Finset.univ.biUnion (partBlock block) = (Finset.univ : Finset (Fin n)) from by
    ext i; simp [mem_partBlock_iff], Finset.card_univ, Fintype.card_fin] at h; exact h.symm

private lemma abs_gaussRegDeltaMu_le_of_partition {n m : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    {block : Fin n → Fin m} (hpart : IsEquallySpacedPartition m x block) (j : Fin m) :
    |gaussRegDeltaMu t x h (partBlock block j)| ≤
      gaussCondVarReal t (partBlock block j) * (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)) := by
  classical
  set I_j := partBlock block j
  by_cases hcard : I_j.card = 0
  · simp [Finset.card_eq_zero.mp hcard, gaussRegDeltaMu_apply, gaussCondVarReal_apply]
  have hpos : (0 : ℝ) < I_j.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  classical
  obtain ⟨hdisj, hunion, hc1, hc0, _, _, _, _⟩ := treated_control_props ht I_j
  let I₁ := I_j.filter fun i ↦ t i = 1
  let I₀ := I_j.filter fun i ↦ t i = 0
  have hpart' := (isEquallySpacedPartition_iff m x block).mp hpart
  have hcs : gaussTreatedSum t I_j + (I₀.card : ℝ) = (I_j.card : ℝ) := by
    rw [hc0, gaussControlSum_apply]; ring
  have hsum1 : ∑ i ∈ I₁, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * h (x i) =
      ((I₀.card : ℝ) / (I_j.card : ℝ)) * ∑ i ∈ I₁, h (x i) := by
    have hcs_ne : gaussTreatedSum t I_j + (I₀.card : ℝ) ≠ 0 := by rw [hcs]; exact hpos.ne'
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, ← hcs]; field_simp [hcs_ne]; ring
  have hsum0 : ∑ k ∈ I₀, (t k - gaussTreatedSum t I_j / (I_j.card : ℝ)) * h (x k) =
      -((I₁.card : ℝ) / (I_j.card : ℝ)) * ∑ k ∈ I₀, h (x k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2, hc1]; ring
  have hΔ : gaussRegDeltaMu t x h I_j =
      ((I_j.card : ℝ))⁻¹ * ∑ i ∈ I₁, ∑ k ∈ I₀, (h (x i) - h (x k)) := by
    rw [gaussRegDeltaMu_apply, ← hunion, Finset.sum_union hdisj, hunion, hsum1, hsum0]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hpos.ne']; ring
  have hmem : ∀ i ∈ I_j, x i ∈ Icc (0 : ℝ) 1 ∧ x i ∈ Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
    fun i hi ↦ by
      have hp := hpart' i; rw [(mem_partBlock_iff block j i).mp hi] at hp
      exact ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hp.1,
        le_trans hp.2 ((div_le_one hm_pos).mpr (by exact_mod_cast j.isLt))⟩, hp⟩
  have hpair : ∀ i ∈ I₁, ∀ k ∈ I₀, |h (x i) - h (x k)| ≤ (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)) := by
    intro i hi k hk
    obtain ⟨hxi_m, hxi_p⟩ := hmem i (Finset.mem_filter.mp hi).1
    obtain ⟨hxk_m, hxk_p⟩ := hmem k (Finset.mem_filter.mp hk).1
    have hdist : dist (x i) (x k) ≤ (m : ℝ)⁻¹ := by
      rw [Real.dist_eq, abs_le]
      have hsub : ((j : ℝ) + 1) / m - (j : ℝ) / m = (m : ℝ)⁻¹ := by field_simp [hm_pos.ne']; ring
      constructor <;> linarith [hxi_p.1, hxi_p.2, hxk_p.1, hxk_p.2]
    rw [← Real.dist_eq]
    calc dist (h (x i)) (h (x k)) ≤ (C : ℝ) * dist (x i) (x k) ^ (α : ℝ) := hh.dist_le hxi_m hxk_m
      _ ≤ (C : ℝ) * ((m : ℝ)⁻¹) ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg) C.coe_nonneg
      _ = (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)) := by rw [Real.inv_rpow hm_pos.le, Real.rpow_neg hm_pos.le]
  rw [hΔ, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hsum_abs : |∑ i ∈ I₁, ∑ k ∈ I₀, (h (x i) - h (x k))| ≤
      (I₁.card : ℝ) * (I₀.card : ℝ) * ((C : ℝ) * (m : ℝ) ^ (-(α : ℝ))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦
        Finset.sum_le_sum fun k hk ↦ hpair i hi k hk).trans (by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])))
  calc (I_j.card : ℝ)⁻¹ * |∑ i ∈ I₁, ∑ k ∈ I₀, (h (x i) - h (x k))|
      ≤ (I_j.card : ℝ)⁻¹ * ((I₁.card : ℝ) * (I₀.card : ℝ) * ((C : ℝ) * (m : ℝ) ^ (-(α : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hpos.le)
    _ = gaussCondVarReal t I_j * (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)) := by
          rw [gaussCondVarReal_apply, hc1, hc0]; ring

private lemma sq_div_var_le_of_bounds {Δ σ2 M : ℝ} (C : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) {α : ℝ≥0}
    (hσ_pos : 0 < σ2) (hσ_le : σ2 ≤ M / 4) (hΔ : |Δ| ≤ σ2 * (C : ℝ) * (m : ℝ) ^ (-(α : ℝ))) :
    Δ ^ 2 / σ2 ≤ ((C : ℝ) ^ 2 / 4) * (m : ℝ) ^ (-2 * (α : ℝ)) * M := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : Δ ^ 2 ≤ (σ2 * (C : ℝ) * (m : ℝ) ^ (-(α : ℝ))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  have hrp : ((m : ℝ) ^ (-(α : ℝ))) ^ 2 = (m : ℝ) ^ (-2 * (α : ℝ)) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ (-(α : ℝ))) 2, ← Real.rpow_mul hm_pos.le]; congr 1; ring
  calc Δ ^ 2 / σ2 ≤ (σ2 * (C : ℝ) * (m : ℝ) ^ (-(α : ℝ))) ^ 2 / σ2 :=
        div_le_div_of_nonneg_right hsq hσ_pos.le
    _ = σ2 * (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) := by
        rw [mul_pow, mul_pow, hrp]; field_simp [hσ_pos.ne']
    _ ≤ (M / 4) * (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) := by gcongr
    _ = ((C : ℝ) ^ 2 / 4) * (m : ℝ) ^ (-2 * (α : ℝ)) * M := by ring

private lemma rpow_neg_two_add_one (m : ℝ) (hm : 0 < m) (a : ℝ) :
    m⁻¹ * m ^ (-2 * a) = m ^ (-(2 * a + 1)) := by
  rw [← Real.rpow_neg_one m, ← Real.rpow_add hm]; congr 1; ring

private lemma gaussPart_sq_div_var_le {n m : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    {block : Fin n → Fin m} (hpart : IsEquallySpacedPartition m x block) (j : Fin m) :
    (gaussRegDeltaMu t x h (partBlock block j)) ^ 2 / gaussCondVarReal t (partBlock block j) ≤
      ((C : ℝ) ^ 2 / 4) * (m : ℝ) ^ (-2 * (α : ℝ)) * ((partBlock block j).card : ℝ) := by
  by_cases hvar : gaussCondVarReal t (partBlock block j) = 0
  · rw [hvar, div_zero]; positivity
  exact sq_div_var_le_of_bounds C hm (lt_of_le_of_ne (gaussCondVarReal_nonneg ht _) (Ne.symm hvar))
    (gaussCondVarReal_le_card_div_four t _) (abs_gaussRegDeltaMu_le_of_partition hm ht hh hpart j)

/-- Repaired full-sample `Corollary 5.1` (`eqFull`, line 445): without balanced-bin assumptions,
the true full-sample conditional log-expectation is bounded by `(C ^ 2 / 2) * m ^ (-2 * α) * n`. -/
theorem corollApproxError_eqFull_gaussian {n m : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    {block : Fin n → Fin m} (hpart : IsEquallySpacedPartition m x block)
    (β : ℝ) (s : Fin m → ℝ) (hvar : 0 < gaussFullCondVarReal t block) :
    Real.log (∫ v, (gaussFullCondPDF t x h block β s v /
        gaussApproxFullCondPDF t block β s v) * gaussFullCondPDF t x h block β s v) ≤
      ((C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [log_integral_gaussFullCondPDF_sq_div_eq ht x h block β s hvar]
  have habs_sum : |gaussFullDeltaMu t x h block| ≤
      gaussFullCondVarReal t block * (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)) := by
    rw [gaussFullDeltaMu_apply, gaussFullCondVarReal_apply, Finset.sum_mul, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ abs_gaussRegDeltaMu_le_of_partition hm ht hh hpart j)
  have hvar_sum : gaussFullCondVarReal t block ≤ (n : ℝ) / 4 := by
    rw [gaussFullCondVarReal_apply]
    exact (Finset.sum_le_sum fun j _ ↦ gaussCondVarReal_le_card_div_four t _).trans_eq
      (by rw [← Finset.sum_div, ← Nat.cast_sum, sum_partBlock_card])
  have hbound4 := sq_div_var_le_of_bounds C hm hvar hvar_sum habs_sum
  have h0 : 0 ≤ (C : ℝ) ^ 2 * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ) := by positivity
  linarith

private lemma sum_fin_two_mul (f : ℕ → ℝ) (r : ℕ) :
    ∑ i : Fin (2 * r), f i = ∑ k : Fin r, (f (2 * k) + f (2 * k + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hcong : ∑ i : Fin (2 * (r + 1)), f i = ∑ i : Fin (2 * r + 2), f i :=
      Fintype.sum_equiv (finCongr (Nat.mul_succ 2 r)) _ _ fun _ ↦ rfl
    rw [hcong, Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_castSucc]; simp [ih]

/-- Explicit unbalanced counterexample evaluating the single-block conditional KL discrepancy to
`n / (32 * m ^ 2)` and conditional log-expectation to `n / (16 * m ^ 2)`. -/
theorem corollApproxError_unbalanced_witness_eval {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (β s : ℝ) :
    let n := 2 * r
    let t : Fin n → ℝ := fun i ↦ if Even (i : ℕ) then 1 else 0
    let x : Fin n → ℝ := fun i ↦ if Even (i : ℕ) then 0 else (2 * (m : ℝ))⁻¹
    let block : Fin n → Fin m := fun _ ↦ ⟨0, hm⟩
    let I₀ := partBlock block ⟨0, hm⟩
    IsBinaryTreatment t ∧ HolderOnWith 1 1 (id : ℝ → ℝ) (Icc 0 1) ∧
    IsEquallySpacedPartition m x block ∧ 0 < gaussTreatedSum t I₀ ∧ 0 < gaussControlSum t I₀ ∧
    ∫ v, Real.log (gaussPartCondPDF t x id I₀ β s v / gaussApproxPartCondPDF t I₀ β s v) *
        gaussPartCondPDF t x id I₀ β s v = (n : ℝ) / (32 * (m : ℝ) ^ 2) ∧
    Real.log (∫ v, (gaussPartCondPDF t x id I₀ β s v / gaussApproxPartCondPDF t I₀ β s v) *
        gaussPartCondPDF t x id I₀ β s v) = (n : ℝ) / (16 * (m : ℝ) ^ 2) := by
  intro n t x block I₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht : IsBinaryTreatment t := by
    rw [isBinaryTreatment_iff]; intro i; dsimp [t]; split_ifs <;> simp
  have hpart : IsEquallySpacedPartition m x block := by
    rw [isEquallySpacedPartition_iff]; intro i; dsimp [x, block]
    rw [mem_Icc, Fin.val_mk, Nat.cast_zero, zero_div, zero_add, one_div]; split_ifs
    · exact ⟨le_rfl, inv_nonneg.mpr hm_pos.le⟩
    · exact ⟨inv_nonneg.mpr (by positivity), (inv_le_inv₀ (by positivity) hm_pos).mpr (by linarith)⟩
  have hI₀ : I₀ = Finset.univ := by ext i; simp [I₀, mem_partBlock_iff, block]
  have heven : ∀ k : ℕ, Even (2 * k) := fun k ↦ Nat.even_mul.mpr (Or.inl even_two)
  have hodd : ∀ k : ℕ, ¬ Even (2 * k + 1) :=
    fun k ↦ Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
  have hn1 : gaussTreatedSum t I₀ = r := by
    rw [gaussTreatedSum_apply, hI₀, sum_fin_two_mul (fun j ↦ if Even j then (1 : ℝ) else 0) r]
    simp [heven, hodd]
  have hcard : (I₀.card : ℝ) = 2 * r := by simp [hI₀, n]
  have hc1 : gaussControlSum t I₀ = r := by rw [gaussControlSum_apply, hcard, hn1]; ring
  have hvar : gaussCondVarReal t I₀ = r / 2 := by
    rw [gaussCondVarReal_apply, hn1, hc1, hcard]; field_simp [hr_pos.ne']
  have hΔ : gaussRegDeltaMu t x id I₀ = -(r : ℝ) / (4 * m) := by
    rw [gaussRegDeltaMu_apply, hI₀, show gaussTreatedSum t Finset.univ = r from by rw [← hI₀, hn1],
      show ((Finset.univ : Finset (Fin n)).card : ℝ) = 2 * r from by rw [← hI₀, hcard]]
    dsimp only [t, x, id_eq]
    rw [sum_fin_two_mul (fun j ↦ ((if Even j then (1 : ℝ) else 0) - (r : ℝ) / (2 * (r : ℝ))) *
      (if Even j then (0 : ℝ) else (2 * (m : ℝ))⁻¹)) r]
    simp only [heven, ↓reduceIte, mul_zero, zero_add, hodd, zero_sub]
    simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hr_pos.ne', hm_pos.ne']
    ring
  have hvar_pos : 0 < gaussCondVarReal t I₀ := by linarith
  refine ⟨ht, holderOnWith_one_one_id, hpart, by linarith, by linarith, ?_, ?_⟩
  · rw [integral_log_div_gaussPartCondPDF_eq t x id I₀ β s hvar_pos, hΔ, hvar,
      show (n : ℝ) =
        2 * (r : ℝ) by push_cast [n]; rfl]; field_simp [hr_pos.ne', hm_pos.ne']; norm_num
  · rw [log_integral_gaussPartCondPDF_sq_div_eq t x id I₀ β s hvar_pos, hΔ, hvar,
      show (n : ℝ) =
        2 * (r : ℝ) by push_cast [n]; rfl]; field_simp [hr_pos.ne', hm_pos.ne']; norm_num

/-- Refutation of `Corollary 5.1` (`eqPart`, line 451) without a balanced-bin hypothesis: the
single-block conditional log-expectation is not `O(m ^ (-3 * α) * n)` even for `n ≥ m`. -/
theorem not_corollApproxError_eqPart_without_balance :
    ¬ ∀ (C α : ℝ≥0) (h : ℝ → ℝ), HolderOnWith C α h (Icc 0 1) → α ∈ Ioc (0 : ℝ≥0) 1 →
      ∃ K : ℝ, ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → ∀ n : ℕ, m ≤ n → ∀ (t x : Fin n → ℝ)
      (block : Fin n → Fin m) (β s : ℝ) (j : Fin m),
      IsBinaryTreatment t → IsEquallySpacedPartition m x block →
      0 < gaussTreatedSum t (partBlock block j) → 0 < gaussControlSum t (partBlock block j) →
      Real.log (∫ v, (gaussPartCondPDF t x h (partBlock block j) β s v /
          gaussApproxPartCondPDF t (partBlock block j) β s v) *
          gaussPartCondPDF t x h (partBlock block j) β s v) ≤
        K * (m : ℝ) ^ (-3 * (α : ℝ)) * (n : ℝ) := by
  intro hf
  obtain ⟨K, M₀, hbound⟩ := hf 1 1 id holderOnWith_one_one_id ⟨zero_lt_one, le_rfl⟩
  obtain ⟨m, hmK⟩ := exists_nat_gt (max (max (M₀ : ℝ) 1) (16 * K))
  have hm1 : 1 ≤ m := by
    exact_mod_cast (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hmK).le
  have hmM : M₀ ≤ m := by
    exact_mod_cast (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hmK).le
  have hm_16K : 16 * K < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmK
  obtain ⟨ht, _, hpart, hn, hc, _, hlog⟩ :=
    corollApproxError_unbalanced_witness_eval (r := m) (m := m) hm1 hm1 0 0
  have hle := hbound m hmM (2 * m) (by omega) _ _ (fun _ ↦ ⟨0, hm1⟩) 0 0 ⟨0, hm1⟩ ht hpart hn hc
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  rw [hlog, NNReal.coe_one, show (-3 * (1 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hm_pos.le, Real.rpow_natCast] at hle
  have h1 := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ (m : ℝ) ^ 2 by positivity)
  have h2 : ((2 * m : ℕ) : ℝ) / (16 * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 = (m : ℝ) / 8 := by
    push_cast; field_simp [hm_pos.ne']; ring
  have h3 : K * ((m : ℝ) ^ 3)⁻¹ * ((2 * m : ℕ) : ℝ) * (m : ℝ) ^ 2 = K * 2 := by
    push_cast; field_simp [hm_pos.ne']
  linarith

/-- Sharp balanced-bin repair of `Corollary 5.1` (`eqPart`, line 451). -/
theorem corollApproxError_eqPart_balanced_gaussian {n m : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    (hα : α ∈ Ioc (0 : ℝ≥0) 1) {block : Fin n → Fin m}
    (hpart : IsEquallySpacedPartition m x block) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (j : Fin m)
    (hbal : ((partBlock block j).card : ℝ) ≤ C₀ * (n : ℝ) / (m : ℝ))
    (β s : ℝ) (hvar : 0 < gaussCondVarReal t (partBlock block j)) :
    Real.log (∫ v, (gaussPartCondPDF t x h (partBlock block j) β s v /
        gaussApproxPartCondPDF t (partBlock block j) β s v) *
        gaussPartCondPDF t x h (partBlock block j) β s v) ≤
      (C₀ * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) ∧
    (C₀ * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) ≤
      (C₀ * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-3 * (α : ℝ)) * (n : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog_le : Real.log (∫ v, (gaussPartCondPDF t x h (partBlock block j) β s v /
      gaussApproxPartCondPDF t (partBlock block j) β s v) *
      gaussPartCondPDF t x h (partBlock block j) β s v) ≤
      ((C : ℝ) ^ 2 / 4) * (m : ℝ) ^ (-2 * (α : ℝ)) * ((partBlock block j).card : ℝ) := by
    rw [log_integral_gaussPartCondPDF_sq_div_eq t x h _ β s hvar]
    exact gaussPart_sq_div_var_le hm ht hh hpart j
  have h1 : ((C : ℝ) ^ 2 / 4) * (m : ℝ) ^ (-2 * (α : ℝ)) * ((partBlock block j).card : ℝ) ≤
      (C₀ * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) := by
    calc ((C : ℝ) ^ 2 / 4) * (m : ℝ) ^ (-2 * (α : ℝ)) * ((partBlock block j).card : ℝ)
        ≤ ((C : ℝ) ^ 2 / 4) * (m : ℝ) ^ (-2 * (α : ℝ)) * (C₀ * (n : ℝ) / (m : ℝ)) := by gcongr
      _ = (C₀ * (C : ℝ) ^ 2 / 4) * ((m : ℝ)⁻¹ * (m : ℝ) ^ (-2 * (α : ℝ))) * (n : ℝ) := by ring
      _ = (C₀ * (C : ℝ) ^ 2 / 4) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) := by
            rw [rpow_neg_two_add_one _ hm_pos]
      _ ≤ (C₀ * (C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) := by
            have h0 : 0 ≤ C₀ * (C : ℝ) ^ 2 * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) := by
              positivity
            linarith
  refine ⟨hlog_le.trans h1, ?_⟩
  have hα1 : (α : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hα.2
  have hrpow : (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) ≤ (m : ℝ) ^ (-3 * (α : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  gcongr

/-- Exact Gaussian `Proposition 5.2` (`propReverse`, `eqLikApprox`, lines 462–468): uniform over
all `β : ℝ`, bounded in absolute value by `(C ^ 2 / 2) * m ^ (-(2 * α + 1)) * n ≤ ...`. -/
theorem propReverse_gaussian {n m : ℕ} (hm : 1 ≤ m) {t x : Fin n → ℝ}
    (ht : IsBinaryTreatment t) {C α : ℝ≥0} {h : ℝ → ℝ} (hh : HolderOnWith C α h (Icc 0 1))
    (hα : α ∈ Ioc (0 : ℝ≥0) 1) {block : Fin n → Fin m}
    (hpart : IsEquallySpacedPartition m x block)
    (hvar : ∀ j : Fin m, 0 < gaussCondVarReal t (partBlock block j)) (s : Fin m → ℝ) :
    (∀ β : ℝ,
      (m : ℝ)⁻¹ * ∑ j : Fin m, ∫ v,
        (Real.log (gaussApproxPartCondPDF t (partBlock block j) β (s j) v) -
          Real.log (gaussPartCondPDF t x h (partBlock block j) β (s j) v))
        ∂gaussianReal (gaussPartCondMean t x h (partBlock block j) β (s j))
          (gaussCondVar t (partBlock block j)) =
        -((m : ℝ)⁻¹ * ∑ j : Fin m,
          (gaussRegDeltaMu t x h (partBlock block j)) ^ 2 /
            (2 * gaussCondVarReal t (partBlock block j)))) ∧
    abs (-((m : ℝ)⁻¹ * ∑ j : Fin m,
        (gaussRegDeltaMu t x h (partBlock block j)) ^ 2 /
          (2 * gaussCondVarReal t (partBlock block j)))) ≤
      ((C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) ∧
    ((C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) ≤
      ((C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-3 * (α : ℝ)) * (n : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun β ↦ ?_, ?_, ?_⟩
  · rw [← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv_ne : gaussCondVar t (partBlock block j) ≠ 0 := by
      rw [gaussCondVar_apply, ne_eq, Real.toNNReal_eq_zero]; linarith [hvar j]
    simp_rw [show ∀ v, Real.log (gaussApproxPartCondPDF t (partBlock block j) β (s j) v) -
        Real.log (gaussPartCondPDF t x h (partBlock block j) β (s j) v) =
        -Real.log (gaussPartCondPDF t x h (partBlock block j) β (s j) v /
          gaussApproxPartCondPDF t (partBlock block j) β (s j) v) from fun v ↦ by
      rw [Real.log_div (by rw [gaussPartCondPDF_apply]; exact (gaussianPDFReal_pos _ _ _ hv_ne).ne')
        (by rw [gaussApproxPartCondPDF_apply]; exact (gaussianPDFReal_pos _ _ _ hv_ne).ne')]; ring,
      integral_neg, integral_gaussianReal_eq_integral_smul hv_ne, smul_eq_mul,
      mul_comm (gaussianPDFReal _ _ _), ← gaussPartCondPDF_apply,
      integral_log_div_gaussPartCondPDF_eq t x h (partBlock block j) β (s j) (hvar j)]
  · have hsum_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m,
        (gaussRegDeltaMu t x h (partBlock block j)) ^ 2 /
          (2 * gaussCondVarReal t (partBlock block j)) :=
      mul_nonneg (inv_nonneg.mpr hm_pos.le)
        (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (by linarith [hvar j]))
    rw [abs_neg, abs_of_nonneg hsum_nn]
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, (gaussRegDeltaMu t x h (partBlock block j)) ^ 2 /
            (2 * gaussCondVarReal t (partBlock block j))
        ≤ (m : ℝ)⁻¹ * ∑ j : Fin m,
            ((C : ℝ) ^ 2 / 8) * (m : ℝ) ^ (-2 * (α : ℝ)) * ((partBlock block j).card : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
              have hb := gaussPart_sq_div_var_le hm ht hh hpart j
              rw [div_mul_eq_div_div_swap]; linarith) (inv_nonneg.mpr hm_pos.le)
      _ = ((C : ℝ) ^ 2 / 8) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) := by
            rw [← Finset.mul_sum, ← Nat.cast_sum, sum_partBlock_card,
              show (m : ℝ)⁻¹ * (((C : ℝ) ^ 2 / 8) * (m : ℝ) ^ (-2 * (α : ℝ)) * (n : ℝ)) =
                ((C : ℝ) ^ 2 / 8) * ((m : ℝ)⁻¹ * (m : ℝ) ^ (-2 * (α : ℝ))) * (n : ℝ) by ring,
              rpow_neg_two_add_one _ hm_pos]
      _ ≤ ((C : ℝ) ^ 2 / 2) * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) := by
            have h0 : 0 ≤ (C : ℝ) ^ 2 * (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) * (n : ℝ) := by positivity
            linarith
  · have hα1 : (α : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hα.2
    have hrpow : (m : ℝ) ^ (-(2 * (α : ℝ) + 1)) ≤ (m : ℝ) ^ (-3 * (α : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    gcongr

/-- Joint non-vacuity of all standing and local hypotheses across Section 5 and Appendix C. -/
theorem semiparamExpFamily_standingHypotheses_nonempty :
    ∃ (n m : ℕ) (hm : 1 ≤ m) (t x : Fin n → ℝ) (C α : ℝ≥0) (h : ℝ → ℝ)
      (block : Fin n → Fin m) (γ : Fin m → ℝ) (C₀ : ℝ),
      1 < m ∧ IsBinaryTreatment t ∧ HolderOnWith C α h (Icc 0 1) ∧ α ∈ Ioc (0 : ℝ≥0) 1 ∧
      IsEquallySpacedPartition m x block ∧ 0 ≤ C₀ ∧
      (∀ j : Fin m, ((partBlock block j).card : ℝ) ≤ C₀ * (n : ℝ) / (m : ℝ)) ∧
      (∀ j : Fin m, 0 < gaussTreatedSum t (partBlock block j) ∧
        0 < gaussControlSum t (partBlock block j) ∧
        0 < gaussCondVarReal t (partBlock block j)) ∧
      (∀ j : Fin m, γ j = h ((j : ℝ) / m)) ∧
      gaussRegDeltaMu t x h (partBlock block ⟨0, hm⟩) ≠ 0 := by
  let t : Fin 4 → ℝ := ![1, 0, 1, 0]; let x : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]
  let block : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let γ : Fin 2 → ℝ := fun j ↦ id ((j : ℝ) / ((2 : ℕ) : ℝ))
  have ht : IsBinaryTreatment t := by rw [isBinaryTreatment_iff]; intro i; fin_cases i <;> simp [t]
  have hpart : IsEquallySpacedPartition 2 x block := by
    rw [isEquallySpacedPartition_iff]; intro i; fin_cases i <;> simp [x, block] <;> norm_num
  have hI₀ : partBlock block 0 = {0, 1} := by
    ext i; rw [mem_partBlock_iff]; fin_cases i <;> simp [block]
  have hI₁ : partBlock block 1 = {2, 3} := by
    ext i; rw [mem_partBlock_iff]; fin_cases i <;> simp [block]
  have hpos_pair : ∀ I : Finset (Fin 4), I.card = 2 → gaussTreatedSum t I = 1 →
      0 < gaussTreatedSum t I ∧ 0 < gaussControlSum t I ∧ 0 < gaussCondVarReal t I := by
    intro I hc hn
    have hc0 : gaussControlSum t I = 1 := by rw [gaussControlSum_apply, hn, hc]; norm_num
    have hv : gaussCondVarReal t I = 1 / 2 := by rw [gaussCondVarReal_apply, hn, hc0, hc]; norm_num
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨4, 2, by omega, t, x, 1, 1, id, block, γ, 1, by omega, ht, holderOnWith_one_one_id,
    ⟨zero_lt_one, le_rfl⟩, hpart, zero_le_one, ?_, ?_, fun _ ↦ rfl, ?_⟩
  · intro j; fin_cases j <;> simp [hI₀, hI₁] <;> norm_num
  · intro j; fin_cases j <;> dsimp
    · exact hpos_pair _ (by rw [hI₀]; decide) (by rw [hI₀]; simp [gaussTreatedSum_apply, t])
    · exact hpos_pair _ (by rw [hI₁]; decide) (by rw [hI₁]; simp [gaussTreatedSum_apply, t])
  · simp only [Fin.mk_zero, hI₀]
    have hn : gaussTreatedSum t {0, 1} = 1 := by simp [gaussTreatedSum_apply, t]
    rw [gaussRegDeltaMu_apply, Finset.sum_pair (by decide), hn]; simp [t, x]

end Papers.arxiv_2603_27718
