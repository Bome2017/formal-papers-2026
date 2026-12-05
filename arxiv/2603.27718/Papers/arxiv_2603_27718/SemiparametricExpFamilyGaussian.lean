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

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27718.SemiparametricExpFamilyDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Exact Gaussian Conditional Model, Case-2 Refutations, and Repairs (Section 5 & Appendix C)

Exact unit-variance Gaussian conditional model (`eqCondExp`) for Section 5 (`secExpFamilyReg`) and
Appendix C of `arXiv:2603.27718v3` (`inducedRepl20261115.tex`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Exact Gaussian marginal, independence, and conditional laws (`eqCondExp`) -/

private lemma hasLaw_sum_pi_gaussianReal {n : ℕ} (μ : Fin n → ℝ) (s : Finset (Fin n)) :
    HasLaw (fun y : Fin n → ℝ ↦ ∑ i ∈ s, y i) (gaussianReal (∑ i ∈ s, μ i) (s.card : ℝ≥0))
      (Measure.pi fun i ↦ gaussianReal (μ i) 1) := by
  classical
  have hind := iIndepFun_pi (μ := fun i ↦ gaussianReal (μ i) 1) (X := fun _ (y : ℝ) ↦ y)
    fun _ ↦ measurable_id.aemeasurable
  induction s using Finset.induction_on with
  | empty => exact ⟨aemeasurable_const, by simp [Measure.map_const, measure_univ]⟩
  | @insert a s ha ih =>
    have ha_law := (measurePreserving_eval (fun i ↦ gaussianReal (μ i) 1) a).hasLaw
    have hind_sa := (hind.indepFun_finsetSum_of_notMem (fun i ↦ measurable_pi_apply i) ha).symm
    change (fun y : Fin n → ℝ ↦ y a) ⟂ᵢ[Measure.pi fun i ↦ gaussianReal (μ i) 1]
      (∑ j ∈ s, fun y : Fin n → ℝ ↦ y j) at hind_sa
    rw [show (∑ j ∈ s, fun y : Fin n → ℝ ↦ y j) = fun y ↦ ∑ j ∈ s, y j from
      funext fun y ↦ Finset.sum_apply y s _] at hind_sa
    have hfun : (fun y : Fin n → ℝ ↦ ∑ i ∈ insert a s, y i) =
        (fun y ↦ y a) + (fun y ↦ ∑ i ∈ s, y i) := by
      ext y; simp only [Pi.add_apply, Finset.sum_insert ha]
    refine ⟨by rw [hfun]; exact ha_law.aemeasurable.add ih.aemeasurable, ?_⟩
    rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hind_sa ha_law ih,
      Finset.sum_insert ha, Finset.card_insert_of_notMem ha]; push_cast; congr 1; ring

private lemma indepFun_sum_disjoint_pi {n : ℕ} (μ : Fin n → ℝ) {s₁ s₀ : Finset (Fin n)}
    (hdisj : Disjoint s₁ s₀) :
    IndepFun (fun y : Fin n → ℝ ↦ ∑ i ∈ s₁, y i) (fun y : Fin n → ℝ ↦ ∑ i ∈ s₀, y i)
      (Measure.pi fun i ↦ gaussianReal (μ i) 1) := by
  have hind := iIndepFun_pi (μ := fun i ↦ gaussianReal (μ i) 1) (X := fun _ (y : ℝ) ↦ y)
    fun _ ↦ measurable_id.aemeasurable
  have hfs := hind.indepFun_finset s₁ s₀ hdisj fun i ↦ measurable_pi_apply i
  rw [show (fun y : Fin n → ℝ ↦ ∑ i ∈ s₁, y i) =
      (fun f : s₁ → ℝ ↦ ∑ i : s₁, f i) ∘ (fun y (i : s₁) ↦ y i) from
      funext fun y ↦ (Finset.sum_coe_sort s₁ y).symm,
    show (fun y : Fin n → ℝ ↦ ∑ i ∈ s₀, y i) =
      (fun f : s₀ → ℝ ↦ ∑ i : s₀, f i) ∘ (fun y (i : s₀) ↦ y i) from
      funext fun y ↦ (Finset.sum_coe_sort s₀ y).symm]
  exact hfs.comp (Finset.univ.measurable_sum fun i _ ↦ measurable_pi_apply i)
    (Finset.univ.measurable_sum fun i _ ↦ measurable_pi_apply i)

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

private lemma blockStats_pi_laws {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (η : Fin n → ℝ) (I_j : Finset (Fin n)) (β : ℝ) :
    let P := Measure.pi fun i ↦ gaussianReal (t i * β + η i) 1
    HasLaw (gaussBlockStatV t I_j)
      (gaussianReal (∑ i ∈ I_j, t i * (t i * β + η i)) (gaussTreatedSum t I_j).toNNReal) P ∧
    HasLaw (fun y ↦ gaussBlockStatS I_j y - gaussBlockStatV t I_j y)
      (gaussianReal (∑ i ∈ I_j, (1 - t i) * η i) (gaussControlSum t I_j).toNNReal) P ∧
    IndepFun (gaussBlockStatV t I_j) (fun y ↦ gaussBlockStatS I_j y - gaussBlockStatV t I_j y) P ∧
    HasLaw (gaussBlockStatS I_j)
      (gaussianReal (∑ i ∈ I_j, (t i * β + η i)) (I_j.card : ℝ≥0)) P := by
  classical
  obtain ⟨hdisj, _, hc1, hc0, hV, hW, hsum1, hsum0⟩ := treated_control_props ht I_j
  have ht' := (isBinaryTreatment_iff t).mp ht; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [funext hV, ← hsum1 _, show (gaussTreatedSum t I_j).toNNReal =
      (((I_j.filter fun i ↦ t i = 1).card : ℝ≥0)) from by
      rw [← hc1, Real.toNNReal_natCast]]; exact hasLaw_sum_pi_gaussianReal _ _
  · have hmu : ∑ i ∈ (I_j.filter fun i ↦ t i = 0),
        (t i * β + η i) = ∑ i ∈ I_j, (1 - t i) * η i := by
      rw [hsum0]; exact Finset.sum_congr rfl fun i _ ↦
        (ht' i).elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1])
    rw [funext hW, ← hmu, show (gaussControlSum t I_j).toNNReal =
      (((I_j.filter fun i ↦ t i = 0).card : ℝ≥0)) from by
      rw [← hc0, Real.toNNReal_natCast]]; exact hasLaw_sum_pi_gaussianReal _ _
  · rw [funext hW, funext hV]; exact indepFun_sum_disjoint_pi _ hdisj
  · rw [show gaussBlockStatS I_j = fun y ↦ ∑ i ∈ I_j, y i from funext (gaussBlockStatS_apply I_j)]
    exact hasLaw_sum_pi_gaussianReal _ I_j

private lemma localConst_block_sums {n m : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (j : Fin m) (β : ℝ) :
    ∑ i ∈ partBlock block j, t i * (t i * β + γ (block i)) =
      gaussTreatedSum t (partBlock block j) * (β + γ j) ∧
    ∑ i ∈ partBlock block j, (1 - t i) * γ (block i) =
      gaussControlSum t (partBlock block j) * γ j ∧
    ∑ i ∈ partBlock block j, (t i * β + γ (block i)) =
      gaussTreatedSum t (partBlock block j) * β + ((partBlock block j).card : ℝ) * γ j := by
  set I_j := partBlock block j; have ht' := (isBinaryTreatment_iff t).mp ht; refine ⟨?_, ?_, ?_⟩
  · rw [gaussTreatedSum_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦
      (ht' i).elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [(mem_partBlock_iff block j i).mp hi,
        h1])
  · rw [Finset.sum_congr rfl fun i hi ↦ by rw [(mem_partBlock_iff block j i).mp hi],
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← gaussTreatedSum_apply, ← gaussControlSum_apply]
  · rw [Finset.sum_add_distrib, show ∑ i ∈ I_j, t i * β = gaussTreatedSum t I_j * β from by
        rw [← Finset.sum_mul, gaussTreatedSum_apply],
      Finset.sum_congr rfl fun i hi ↦ by rw [(mem_partBlock_iff block j i).mp hi],
      Finset.sum_const, nsmul_eq_mul]

/-- Exact Gaussian marginal laws and `V_j ⟂ᵢ (S_j - V_j)` under `trueRegJointMeasure`. -/
theorem hasLaw_gaussBlockStats_true {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (β : ℝ) :
    let P := trueRegJointMeasure volume gaussianLocCarrier t x h β
    HasLaw (gaussBlockStatV t I_j)
      (gaussianReal (∑ i ∈ I_j, t i * (t i * β + h (x i))) (gaussTreatedSum t I_j).toNNReal) P ∧
    HasLaw (fun y ↦ gaussBlockStatS I_j y - gaussBlockStatV t I_j y)
      (gaussianReal (∑ i ∈ I_j, (1 - t i) * h (x i)) (gaussControlSum t I_j).toNNReal) P ∧
    IndepFun (gaussBlockStatV t I_j)
      (fun y ↦ gaussBlockStatS I_j y - gaussBlockStatV t I_j y) P ∧
    HasLaw (gaussBlockStatS I_j)
      (gaussianReal (∑ i ∈ I_j, (t i * β + h (x i))) (I_j.card : ℝ≥0)) P := by
  intro P; simp only [P, trueRegJointMeasure_def, spefMeasure_gaussianLoc,
    semiparamRegNatParam_apply]
  exact blockStats_pi_laws ht (fun i ↦ h (x i)) I_j β

/-- Exact Gaussian marginal laws and `V_j ⟂ᵢ (S_j - V_j)` under `localConstJointMeasure`. -/
theorem hasLaw_gaussBlockStats_localConst {n m : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (j : Fin m) (β : ℝ) :
    let I_j := partBlock block j
    let P := localConstJointMeasure volume gaussianLocCarrier t block γ β
    HasLaw (gaussBlockStatV t I_j)
      (gaussianReal (gaussTreatedSum t I_j * (β + γ j)) (gaussTreatedSum t I_j).toNNReal) P ∧
    HasLaw (fun y ↦ gaussBlockStatS I_j y - gaussBlockStatV t I_j y)
      (gaussianReal (gaussControlSum t I_j * γ j) (gaussControlSum t I_j).toNNReal) P ∧
    IndepFun (gaussBlockStatV t I_j) (fun y ↦ gaussBlockStatS I_j y - gaussBlockStatV t I_j y) P ∧
    HasLaw (gaussBlockStatS I_j)
      (gaussianReal (gaussTreatedSum t I_j * β + (I_j.card : ℝ) * γ j) (I_j.card : ℝ≥0)) P := by
  intro I_j P; dsimp only [I_j]
  obtain ⟨h1, h0, hS⟩ := localConst_block_sums ht block γ j β
  simpa only [P, localConstJointMeasure_def, spefMeasure_gaussianLoc, localConstNatParam_apply,
    h1, h0, hS] using blockStats_pi_laws ht (fun i ↦ γ (block i)) (partBlock block j) β

private lemma condMean_factorization_pi {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (η : Fin n → ℝ) (I_j : Finset (Fin n)) (β : ℝ)
    (hn : 0 < gaussTreatedSum t I_j) (hc : 0 < gaussControlSum t I_j) :
    let v₁ := (gaussTreatedSum t I_j).toNNReal; let v₀ := (gaussControlSum t I_j).toNNReal
    let μ₁ := ∑ i ∈ I_j, t i * (t i * β + η i); let μ₀ := ∑ i ∈ I_j, (1 - t i) * η i
    (∀ s : ℝ, ((v₁ : ℝ) / ((v₀ : ℝ) + v₁)) * s + ((v₀ : ℝ) * μ₁ - (v₁ : ℝ) * μ₀) /
        ((v₀ : ℝ) + v₁) =
          (gaussTreatedSum t I_j / (I_j.card : ℝ)) * s + gaussCondVarReal t I_j * β +
          ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * η i) ∧
      v₀ * v₁ / (v₀ + v₁) = gaussCondVar t I_j ∧
      μ₁ + μ₀ = ∑ i ∈ I_j, (t i * β + η i) ∧ v₀ + v₁ = (I_j.card : ℝ≥0) := by
  have ht' := (isBinaryTreatment_iff t).mp ht
  have hv₁ := Real.coe_toNNReal _ hn.le; have hv₀ := Real.coe_toNNReal _ hc.le
  have hsum_card : gaussControlSum t I_j + gaussTreatedSum t I_j = (I_j.card : ℝ) := by
    rw [gaussControlSum_apply]; ring
  have hcard_pos : (0 : ℝ) < (I_j.card : ℝ) := by linarith
  have hcard_eq : (gaussControlSum t I_j).toNNReal + (gaussTreatedSum t I_j).toNNReal =
      (I_j.card : ℝ≥0) := by ext; rw [NNReal.coe_add, hv₀, hv₁, hsum_card, NNReal.coe_natCast]
  have hvar_eq : (gaussControlSum t I_j).toNNReal * (gaussTreatedSum t I_j).toNNReal /
      ((gaussControlSum t I_j).toNNReal + (gaussTreatedSum t I_j).toNNReal) =
        gaussCondVar t I_j := by
    ext; rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, hv₀, hv₁, hsum_card,
      gaussCondVar_coe ht, gaussCondVarReal_apply]
  have hμ₁ : ∑ i ∈ I_j, t i * (t i * β + η i) =
      gaussTreatedSum t I_j * β + ∑ i ∈ I_j, t i * η i := by
    rw [gaussTreatedSum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (ht' i).elim (fun h0 ↦ by simp [h0])
      (fun h1 ↦ by simp [h1])
  have hμ_sum : ∑ i ∈ I_j, t i * (t i * β + η i) + ∑ i ∈ I_j, (1 - t i) * η i =
      ∑ i ∈ I_j, (t i * β + η i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (ht' i).elim (fun h0 ↦ by simp [h0])
      (fun h1 ↦ by simp [h1])
  refine ⟨fun s ↦ ?_, hvar_eq, hμ_sum, hcard_eq⟩
  rw [hv₁, hv₀, hsum_card, gaussCondVarReal_apply, hμ₁,
    show ∑ i ∈ I_j, (1 - t i) * η i = ∑ i ∈ I_j, η i - ∑ i ∈ I_j, t i * η i by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]]
  simp_rw [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
    ← Finset.mul_sum, gaussControlSum_apply]
  field_simp [hcard_pos.ne']; ring

/-- Exact joint PDF factorization of `(V_j, S_j - V_j)` under `trueRegJointMeasure`. -/
theorem jointPDF_gaussBlockStatV_S_true {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (β s v : ℝ)
    (hn : 0 < gaussTreatedSum t I_j) (hc : 0 < gaussControlSum t I_j) :
    gaussianPDFReal (∑ i ∈ I_j, t i * (t i * β + h (x i))) (gaussTreatedSum t I_j).toNNReal v *
        gaussianPDFReal (∑ i ∈ I_j, (1 - t i) * h (x i)) (gaussControlSum t I_j).toNNReal (s - v) =
      gaussianPDFReal (∑ i ∈ I_j, (t i * β + h (x i))) (I_j.card : ℝ≥0) s *
        gaussPartCondPDF t x h I_j β s v := by
  have hv₁ : (gaussTreatedSum t I_j).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv₀ : (gaussControlSum t I_j).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  obtain ⟨hmean, hvar, hμ, hcard⟩ := condMean_factorization_pi ht (fun i ↦ h (x i)) I_j β hn hc
  rw [gaussianPDFReal_prod_sum_factorization hv₀ hv₁ v s _ _, hmean s, hvar, hμ, hcard,
    gaussPartCondPDF_apply, gaussPartCondMean_apply, gaussRegDeltaMu_apply]

/-- Exact joint PDF factorization under `localConstJointMeasure` into marginal `S_j` and
`γ`-free `gaussApproxPartCondPDF`. -/
theorem jointPDF_gaussBlockStatV_S_localConst {n m : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (j : Fin m) (β s v : ℝ)
    (hn : 0 < gaussTreatedSum t (partBlock block j))
    (hc : 0 < gaussControlSum t (partBlock block j)) :
    gaussianPDFReal (gaussTreatedSum t (partBlock block j) * (β + γ j))
          (gaussTreatedSum t (partBlock block j)).toNNReal v *
        gaussianPDFReal (gaussControlSum t (partBlock block j) * γ j)
          (gaussControlSum t (partBlock block j)).toNNReal (s - v) =
      gaussianPDFReal (gaussTreatedSum t (partBlock block j) * β +
          ((partBlock block j).card : ℝ) * γ j) ((partBlock block j).card : ℝ≥0) s *
        gaussApproxPartCondPDF t (partBlock block j) β s v := by
  set I_j := partBlock block j
  have hv₁ : (gaussTreatedSum t I_j).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv₀ : (gaussControlSum t I_j).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hc_pos : (0 : ℝ) < (I_j.card : ℝ) := by have := gaussControlSum_apply t I_j; linarith
  obtain ⟨hμ₁, hμ₀, hS⟩ := localConst_block_sums ht block γ j β
  have hΔ : ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * γ (block i) = 0 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(mem_partBlock_iff block j i).mp hi],
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← gaussTreatedSum_apply]; field_simp [hc_pos.ne']; ring
  obtain ⟨hmean, hvar, hμ, hcard⟩ :=
    condMean_factorization_pi ht (fun i ↦ γ (block i)) I_j β hn hc
  have hms := hmean s; rw [hμ₁, hμ₀, hΔ, add_zero] at hms; rw [hμ₁, hμ₀, hS] at hμ
  rw [← hμ₁, ← hμ₀, gaussianPDFReal_prod_sum_factorization hv₀ hv₁ v s _ _, hμ₁, hμ₀, hms, hvar, hμ,
    hcard, gaussApproxPartCondPDF_apply, gaussApproxPartCondMean_apply]

private noncomputable def gaussAffineKernel (a b : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun s := gaussianReal (a * s + b) v
  measurable' := by
    have hm : Measurable fun s : ℝ ↦ gaussianReal (a * s + b) v :=
      measurable_gaussianReal.comp (f := fun s : ℝ ↦ (a * s + b, v))
        ((by fun_prop : Measurable fun s : ℝ ↦ a * s + b).prodMk measurable_const)
    exact hm

private lemma gaussAffineKernel_apply (a b : ℝ) (v : ℝ≥0) (s : ℝ) :
    gaussAffineKernel a b v s = gaussianReal (a * s + b) v := by
      rw [gaussAffineKernel, Kernel.coe_mk]

private instance (a b : ℝ) (v : ℝ≥0) : IsMarkovKernel (gaussAffineKernel a b v) :=
  ⟨fun s ↦ by rw [gaussAffineKernel_apply]; infer_instance⟩

/-- Conditional Gaussian Markov kernel for `V_j` given `S_j = s` under the true regression model. -/
noncomputable def gaussPartCondKernel {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β : ℝ) : Kernel ℝ ℝ :=
  gaussAffineKernel (gaussTreatedSum t I_j / (I_j.card : ℝ))
    (gaussCondVarReal t I_j * β + gaussRegDeltaMu t x h I_j) (gaussCondVar t I_j)

@[simp] theorem gaussPartCondKernel_apply {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s : ℝ) :
    gaussPartCondKernel t x h I_j β s =
      gaussianReal (gaussPartCondMean t x h I_j β s) (gaussCondVar t I_j) := by
  rw [gaussPartCondKernel, gaussAffineKernel_apply, gaussPartCondMean_apply]; congr 1; ring

instance instIsMarkovKernelGaussPartCondKernel {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β : ℝ) : IsMarkovKernel (gaussPartCondKernel t x h I_j β) := by
  dsimp only [gaussPartCondKernel]; infer_instance

/-- `γ`-free approximating conditional Gaussian Markov kernel for `V_j` given `S_j = s`. -/
noncomputable def gaussApproxPartCondKernel {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (β : ℝ) : Kernel ℝ ℝ :=
  gaussAffineKernel (gaussTreatedSum t I_j / (I_j.card : ℝ))
    (gaussCondVarReal t I_j * β) (gaussCondVar t I_j)

@[simp] theorem gaussApproxPartCondKernel_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (β s : ℝ) :
    gaussApproxPartCondKernel t I_j β s =
      gaussianReal (gaussApproxPartCondMean t I_j β s) (gaussCondVar t I_j) := by
  rw [gaussApproxPartCondKernel, gaussAffineKernel_apply, gaussApproxPartCondMean_apply]

instance instIsMarkovKernelGaussApproxPartCondKernel {n : ℕ} (t : Fin n → ℝ)
    (I_j : Finset (Fin n)) (β : ℝ) : IsMarkovKernel (gaussApproxPartCondKernel t I_j β) := by
  dsimp only [gaussApproxPartCondKernel]; infer_instance

private def condShearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toEquiv :=
    { toFun := fun p ↦ (p.2, p.1 - p.2), invFun := fun q ↦ (q.1 + q.2, q.1)
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp }
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma compProd_gaussAffineKernel_eq_withDensity {μ_s a b : ℝ} {v_s v_c : ℝ≥0}
    (hvs : v_s ≠ 0) (hvc : v_c ≠ 0) :
    (gaussianReal μ_s v_s) ⊗ₘ (gaussAffineKernel a b v_c) =
      (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal μ_s v_s p.1 * gaussianPDFReal (a * p.1 + b) v_c p.2)) := by
  let κ := gaussAffineKernel a b v_c
  have hm_dens : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal μ_s v_s p.1 * gaussianPDFReal (a * p.1 + b) v_c p.2)) := by
    exact ENNReal.measurable_ofReal.comp (((measurable_gaussianPDFReal μ_s v_s).comp
      measurable_fst).mul (measurable_uncurry_gaussianPDFReal.comp
        (f := fun p : ℝ × ℝ ↦ (a * p.1 + b, v_c, p.2))
        ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ a * p.1 + b).prodMk
          (measurable_const.prodMk measurable_snd))))
  ext A hA
  rw [Measure.compProd_apply hA, gaussianReal_of_var_ne_zero _ hvs,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF μ_s v_s)
      (κ.measurable_kernel_prodMk_left hA),
    withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hm_dens.indicator hA).aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  have hsec : MeasurableSet (Prod.mk s ⁻¹' A) := hA.preimage measurable_prodMk_left
  have hκs : κ s (Prod.mk s ⁻¹' A) =
      ∫⁻ v, (Prod.mk s ⁻¹' A).indicator (gaussianPDF (a * s + b) v_c) v := by
    rw [show κ s = gaussianReal (a * s + b) v_c from gaussAffineKernel_apply a b v_c s,
      gaussianReal_of_var_ne_zero _ hvc, withDensity_apply _ hsec, lintegral_indicator hsec]
  rw [Pi.mul_apply, hκs, ← lintegral_const_mul _ ((measurable_gaussianPDF (a * s + b) v_c).indicator
    hsec)]
  refine lintegral_congr fun v ↦ ?_
  by_cases hvA : (s, v) ∈ A
  · simp only [Set.indicator_of_mem (Set.mem_preimage.mpr hvA), Set.indicator_of_mem hvA,
      gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  · have hvsec : v ∉ Prod.mk s ⁻¹' A := hvA
    rw [Set.indicator_of_notMem hvsec, Set.indicator_of_notMem hvA, mul_zero]

private lemma hasCondDistrib_gaussian_sum_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V S : Ω → ℝ} {μ₁ μ₀ a b μ_S : ℝ} {v₁ v₀ v_S v_c : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₀ : v₀ ≠ 0) (hvS : v₀ + v₁ = v_S) (hμ : μ₁ + μ₀ = μ_S)
    (hvc : v₀ * v₁ / (v₀ + v₁) = v_c)
    (hm : ∀ s, ((v₁ : ℝ) / ((v₀ : ℝ) + v₁)) * s + ((v₀ : ℝ) * μ₁ - (v₁ : ℝ) * μ₀) /
        ((v₀ : ℝ) + v₁) = a * s + b)
    (hV : HasLaw V (gaussianReal μ₁ v₁) P) (hW : HasLaw (fun y ↦ S y - V y) (gaussianReal μ₀ v₀) P)
    (hVW : IndepFun V (fun y ↦ S y - V y) P) (hS : HasLaw S (gaussianReal μ_S v_S) P) :
    HasLaw (fun y ↦ (S y, V y)) ((volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal μ_S v_S p.1 * gaussianPDFReal (a * p.1 + b) v_c p.2))) P ∧
    HasCondDistrib V S (gaussAffineKernel a b v_c) P := by
  have hpair := hVW.hasLaw_prod hV hW
  have hmp : MeasurePreserving condShearEquiv (volume.prod volume) (volume.prod volume) := by
    have hskew := (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun v s ↦ s - v)
      (by fun_prop) (Eventually.of_forall fun v ↦ by
        simpa [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-v))
    simpa [condShearEquiv, Function.comp_def] using hskew.comp Measure.measurePreserving_swap
  have hprod_dens : (gaussianReal μ₁ v₁).prod (gaussianReal μ₀ v₀) =
      (volume.prod volume).withDensity (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal μ₁ v₁ q.1 * gaussianPDFReal μ₀ v₀ q.2)) := by
    rw [gaussianReal_of_var_ne_zero _ hv₁, gaussianReal_of_var_ne_zero _ hv₀,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
    exact withDensity_congr_ae (Eventually.of_forall fun q ↦
      (ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)).symm)
  have hm_prod : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal μ₁ v₁ q.1 * gaussianPDFReal μ₀ v₀ q.2)) :=
    ENNReal.measurable_ofReal.comp (((measurable_gaussianPDFReal _ _).comp measurable_fst).mul
      ((measurable_gaussianPDFReal _ _).comp measurable_snd))
  have hmap : P.map (fun y ↦ (S y, V y)) = (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal μ_S v_S p.1 * gaussianPDFReal (a * p.1 + b) v_c p.2)) := by
    rw [show (fun y ↦ (S y, V y)) = condShearEquiv.symm ∘ (fun y ↦ (V y, S y - V y)) from by
        ext y <;> simp [condShearEquiv],
      ← AEMeasurable.map_map_of_aemeasurable condShearEquiv.symm.measurable.aemeasurable
        hpair.aemeasurable, hpair.map_eq, hprod_dens]
    ext A hA
    rw [Measure.map_apply condShearEquiv.symm.measurable hA, withDensity_apply _ hA,
      withDensity_apply _ (condShearEquiv.symm.measurable hA), ← lintegral_indicator hA,
      ← lintegral_indicator (condShearEquiv.symm.measurable hA),
      ← hmp.lintegral_comp (hm_prod.indicator (condShearEquiv.symm.measurable hA))]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ A
    · have hpc : condShearEquiv p ∈ condShearEquiv.symm ⁻¹' A := by simp [hp]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpc]
      change ENNReal.ofReal (gaussianPDFReal μ₁ v₁ p.2 * gaussianPDFReal μ₀ v₀ (p.1 - p.2)) = _
      rw [gaussianPDFReal_prod_sum_factorization hv₀ hv₁ p.2 p.1 μ₁ μ₀, hm p.1, hvc, hμ, hvS]
    · have hpc : condShearEquiv p ∉ condShearEquiv.symm ⁻¹' A := by simp [hp]
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpc]
  have hlaw_sv : HasLaw (fun y ↦ (S y, V y)) _ P := ⟨hS.aemeasurable.prodMk hV.aemeasurable, hmap⟩
  have hvS_ne : v_S ≠ 0 := by rw [← hvS]; exact add_ne_zero.mpr (Or.inr hv₁)
  have hvc_ne : v_c ≠ 0 := by
    rw [← hvc, ne_eq, div_eq_zero_iff]; rintro (h | h)
    exacts [(mul_eq_zero.mp h).elim hv₀ hv₁, hvS_ne (hvS ▸ h)]
  refine ⟨hlaw_sv, ⟨hlaw_sv.aemeasurable, ?_⟩⟩
  rw [hlaw_sv.map_eq, hS.map_eq, compProd_gaussAffineKernel_eq_withDensity hvS_ne hvc_ne]

/-- Joint law of `(S_j, V_j)` and `V_j | S_j ~ gaussPartCondKernel` under `trueRegJointMeasure`.
-/
theorem hasCondDistrib_gaussBlockStatV_true {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n)) (β : ℝ)
    (hn : 0 < gaussTreatedSum t I_j) (hc : 0 < gaussControlSum t I_j) :
    HasLaw (fun y ↦ (gaussBlockStatS I_j y, gaussBlockStatV t I_j y))
      ((volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal (∑ i ∈ I_j, (t i * β + h (x i))) (I_j.card : ℝ≥0) p.1 *
          gaussPartCondPDF t x h I_j β p.1 p.2)))
      (trueRegJointMeasure volume gaussianLocCarrier t x h β) ∧
    HasCondDistrib (gaussBlockStatV t I_j) (gaussBlockStatS I_j)
      (gaussPartCondKernel t x h I_j β) (trueRegJointMeasure volume gaussianLocCarrier t x h β)
        := by
  rw [trueRegJointMeasure_def]; simp_rw [spefMeasure_gaussianLoc, semiparamRegNatParam_apply]
  have hv₁ : (gaussTreatedSum t I_j).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv₀ : (gaussControlSum t I_j).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  obtain ⟨hV, hW, hVW, hS⟩ := blockStats_pi_laws ht (fun i ↦ h (x i)) I_j β
  obtain ⟨hm, hvar, hμ, hcard⟩ := condMean_factorization_pi ht (fun i ↦ h (x i)) I_j β hn hc
  have hmain := hasCondDistrib_gaussian_sum_factor
    (a := gaussTreatedSum t I_j / (I_j.card : ℝ))
    (b := gaussCondVarReal t I_j * β + gaussRegDeltaMu t x h I_j)
    hv₁ hv₀ hcard hμ hvar (fun s ↦ by rw [hm s, ← gaussRegDeltaMu_apply]; ring) hV hW hVW hS
  simpa only [gaussPartCondPDF_apply, gaussPartCondMean_apply, gaussPartCondKernel,
    ← add_assoc] using hmain

/-- Joint law of `(S_j, V_j)` and `γ`-free `V_j | S_j ~ gaussApproxPartCondKernel` under
`localConstJointMeasure`. -/
theorem hasCondDistrib_gaussBlockStatV_localConst {n m : ℕ} {t : Fin n → ℝ}
    (ht : IsBinaryTreatment t) (block : Fin n → Fin m) (γ : Fin m → ℝ) (j : Fin m) (β : ℝ)
    (hn : 0 < gaussTreatedSum t (partBlock block j))
    (hc : 0 < gaussControlSum t (partBlock block j)) :
    HasLaw (fun y ↦ (gaussBlockStatS (partBlock block j) y,
        gaussBlockStatV t (partBlock block j) y))
      ((volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal (gaussTreatedSum t (partBlock block j) * β +
            ((partBlock block j).card : ℝ) * γ j) ((partBlock block j).card : ℝ≥0) p.1 *
          gaussApproxPartCondPDF t (partBlock block j) β p.1 p.2)))
      (localConstJointMeasure volume gaussianLocCarrier t block γ β) ∧
    HasCondDistrib (gaussBlockStatV t (partBlock block j)) (gaussBlockStatS (partBlock block j))
      (gaussApproxPartCondKernel t (partBlock block j) β)
      (localConstJointMeasure volume gaussianLocCarrier t block γ β) := by
  set I_j := partBlock block j
  have hv₁ : (gaussTreatedSum t I_j).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv₀ : (gaussControlSum t I_j).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hc_pos : (0 : ℝ) < (I_j.card : ℝ) := by have := gaussControlSum_apply t I_j; linarith
  obtain ⟨_, _, hS_sum⟩ := localConst_block_sums ht block γ j β
  have hΔ : ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * γ (block i) = 0 := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(mem_partBlock_iff block j i).mp hi],
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← gaussTreatedSum_apply]; field_simp [hc_pos.ne']; ring
  rw [localConstJointMeasure_def]; simp_rw [spefMeasure_gaussianLoc, localConstNatParam_apply]
  obtain ⟨hV, hW, hVW, hS⟩ := blockStats_pi_laws ht (fun i ↦ γ (block i)) I_j β
  obtain ⟨hm, hvar, hμ, hcard⟩ := condMean_factorization_pi ht (fun i ↦ γ (block i)) I_j β hn hc
  rw [hS_sum] at hμ hS
  have hmain := hasCondDistrib_gaussian_sum_factor
    (a := gaussTreatedSum t I_j / (I_j.card : ℝ)) (b := gaussCondVarReal t I_j * β)
    hv₁ hv₀ hcard hμ hvar (fun s ↦ by rw [hm s, hΔ, add_zero]) hV hW hVW hS
  simpa only [gaussApproxPartCondPDF_apply, gaussApproxPartCondMean_apply,
    gaussApproxPartCondKernel] using hmain

/-- Full-sample covariate bias `∑ j, gaussRegDeltaMu t x h (partBlock block j)`. -/
noncomputable def gaussFullDeltaMu {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) : ℝ := ∑ j : Fin m, gaussRegDeltaMu t x h (partBlock block j)

@[simp] theorem gaussFullDeltaMu_apply {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) :
    gaussFullDeltaMu t x h block = ∑ j : Fin m, gaussRegDeltaMu t x h (partBlock block j) := by rfl

/-- Real-valued full-sample conditional variance `∑ j, gaussCondVarReal t (partBlock block j)`. -/
noncomputable def gaussFullCondVarReal {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) : ℝ :=
  ∑ j : Fin m, gaussCondVarReal t (partBlock block j)

@[simp] theorem gaussFullCondVarReal_apply {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) :
    gaussFullCondVarReal t block = ∑ j : Fin m, gaussCondVarReal t (partBlock block j) := by rfl

/-- Nonnegative full-sample conditional variance `∑ j, gaussCondVar t (partBlock block j)`. -/
noncomputable def gaussFullCondVar {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) : ℝ≥0 :=
  ∑ j : Fin m, gaussCondVar t (partBlock block j)

@[simp] theorem gaussFullCondVar_apply {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) :
    gaussFullCondVar t block = ∑ j : Fin m, gaussCondVar t (partBlock block j) := by rfl

theorem gaussFullCondVar_coe {n m : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (block : Fin n → Fin m) : (gaussFullCondVar t block : ℝ) = gaussFullCondVarReal t block := by
  rw [gaussFullCondVar_apply, NNReal.coe_sum, gaussFullCondVarReal_apply]
  exact Finset.sum_congr rfl fun j _ ↦ gaussCondVar_coe ht (partBlock block j)

/-- True full-sample conditional mean of `V = ∑ j, V_j` given `(S₁, …, Sₘ) = s`. -/
noncomputable def gaussFullCondMean {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (s : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, gaussPartCondMean t x h (partBlock block j) β (s j)

@[simp] theorem gaussFullCondMean_apply {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (s : Fin m → ℝ) : gaussFullCondMean t x h block β s =
      ∑ j : Fin m, gaussPartCondMean t x h (partBlock block j) β (s j) := by rfl

/-- Approximating full-sample conditional mean of `V` given `(S₁, …, Sₘ) = s`, free of `γ`. -/
noncomputable def gaussApproxFullCondMean {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m)
    (β : ℝ) (s : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, gaussApproxPartCondMean t (partBlock block j) β (s j)

@[simp] theorem gaussApproxFullCondMean_apply {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m)
    (β : ℝ) (s : Fin m → ℝ) : gaussApproxFullCondMean t block β s =
      ∑ j : Fin m, gaussApproxPartCondMean t (partBlock block j) β (s j) := by rfl

lemma gaussFullCondMean_eq_add_deltaMu {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (s : Fin m → ℝ) :
    gaussFullCondMean t x h block β s =
      gaussApproxFullCondMean t block β s + gaussFullDeltaMu t x h block := by
  simp only [gaussFullCondMean_apply, gaussApproxFullCondMean_apply, gaussFullDeltaMu_apply,
    gaussPartCondMean_apply, gaussApproxPartCondMean_apply, Finset.sum_add_distrib]

/-- True full-sample conditional density `f^*_{V | S₁, …, Sₘ}(v | s; β, h)`. -/
noncomputable def gaussFullCondPDF {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (s : Fin m → ℝ) (v : ℝ) : ℝ :=
  gaussianPDFReal (gaussFullCondMean t x h block β s) (gaussFullCondVar t block) v

@[simp] theorem gaussFullCondPDF_apply {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (s : Fin m → ℝ) (v : ℝ) : gaussFullCondPDF t x h block β s v =
      gaussianPDFReal (gaussFullCondMean t x h block β s) (gaussFullCondVar t block) v := by rfl

/-- Approximating full-sample conditional density `f_{V | S₁, …, Sₘ}(v | s; β)`, free of `γ`. -/
noncomputable def gaussApproxFullCondPDF {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m)
    (β : ℝ) (s : Fin m → ℝ) (v : ℝ) : ℝ :=
  gaussianPDFReal (gaussApproxFullCondMean t block β s) (gaussFullCondVar t block) v

@[simp] theorem gaussApproxFullCondPDF_apply {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m)
    (β : ℝ) (s : Fin m → ℝ) (v : ℝ) : gaussApproxFullCondPDF t block β s v =
      gaussianPDFReal (gaussApproxFullCondMean t block β s) (gaussFullCondVar t block) v := by rfl

/-! ### Exact conditional density ratios, Proposition 5.1, and Case-2 refutations -/

private lemma gaussianPDFReal_div_eq {μ₁ μ₀ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ₁ v x / gaussianPDFReal μ₀ v x =
      Real.exp (((μ₁ - μ₀) / (v : ℝ)) * (x - μ₀) - (μ₁ - μ₀) ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  simp only [gaussianPDFReal_def]
  rw [mul_div_mul_left _ _ hsqrt_ne, ← Real.exp_sub]; congr 1; field_simp [hv_pos.ne']; ring

/-- Exact conditional density ratio within block `I_j`, repairing `eqLemmaPart` (`Lemma C.1`). -/
theorem gaussPartCondPDF_div_gaussApproxPartCondPDF_eq {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s v : ℝ) (hvar : 0 < gaussCondVarReal t I_j) :
    gaussPartCondPDF t x h I_j β s v / gaussApproxPartCondPDF t I_j β s v =
      Real.exp ((gaussRegDeltaMu t x h I_j / gaussCondVarReal t I_j) *
          (v - gaussApproxPartCondMean t I_j β s) -
        (gaussRegDeltaMu t x h I_j) ^ 2 / (2 * gaussCondVarReal t I_j)) := by
  have hv_ne : gaussCondVar t I_j ≠ 0 := by
    rw [gaussCondVar_apply, ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv_coe : (gaussCondVar t I_j : ℝ) = gaussCondVarReal t I_j := by
    rw [gaussCondVar_apply]; exact Real.coe_toNNReal _ hvar.le
  rw [gaussPartCondPDF_apply, gaussApproxPartCondPDF_apply, gaussianPDFReal_div_eq hv_ne v, hv_coe,
    show gaussPartCondMean t x h I_j β s - gaussApproxPartCondMean t I_j β s =
      gaussRegDeltaMu t x h I_j by
        simp only [gaussPartCondMean_apply, gaussApproxPartCondMean_apply]; ring]

/-- Exact full-sample conditional density ratio, repairing `eqLemma` (`Lemma C.1`). -/
theorem gaussFullCondPDF_div_gaussApproxFullCondPDF_eq {n m : ℕ} {t : Fin n → ℝ}
    (ht : IsBinaryTreatment t) (x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m)
    (β : ℝ) (s : Fin m → ℝ) (v : ℝ) (hvar : 0 < gaussFullCondVarReal t block) :
    gaussFullCondPDF t x h block β s v / gaussApproxFullCondPDF t block β s v =
      Real.exp ((gaussFullDeltaMu t x h block / gaussFullCondVarReal t block) *
          (v - gaussApproxFullCondMean t block β s) -
        (gaussFullDeltaMu t x h block) ^ 2 / (2 * gaussFullCondVarReal t block)) := by
  have hv_coe := gaussFullCondVar_coe ht block
  have hv_ne : gaussFullCondVar t block ≠ 0 :=
    fun h0 ↦ by rw [h0, NNReal.coe_zero] at hv_coe; linarith
  rw [gaussFullCondPDF_apply, gaussApproxFullCondPDF_apply, gaussianPDFReal_div_eq hv_ne v, hv_coe,
    gaussFullCondMean_eq_add_deltaMu, add_sub_cancel_left]

end Papers.arxiv_2603_27718
