module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.ClassVarModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Minimax Equivalence and Admissibility of `(BRE(1/2), Opt)`

Formalizes the binary-outcome minimax risk reduction, attainment by `(breDesign n, optEstimator
fStar)`, admissibility, and the bundled theorem `minimax_risk_reduction` corresponding to
`thm:minimax_risk_reduction` (lines 139–147 and 508–570) of `arXiv:2608.13822`.

## Source correspondence

* `main.tex`:
  - `thm:minimax_risk_reduction` (lines 139–147 and 508–570): `binaryMaxRisk_bre_opt`,
    `binaryMinimaxRisk_eq_reducedMinimaxRisk`, `isAdmissible_bre_opt`, `minimax_risk_reduction`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Papers.arxiv_2608_13822

namespace Papers.arxiv_2608_13822

/-! ### Binary Bayes-Risk Reduction and Minimax Lower Bound -/

private lemma binary_bayes_risk_reduction {n : ℕ} (A : Design n) (τHat : Estimator n)
    (G : PMF (Fin n → Fin 3)) :
    ∑ Δ : Fin n → Fin 3, (G Δ).toReal *
        ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
          (bayesModelPMF Δ P).toReal * experimentRisk A τHat P.1 =
      ∑ a : Fin n → Bool, (A a).toReal *
        ProbabilityTheory.finiteQuadBayesRisk (@iteObsPMF n) (@iteEstimand n) G
          (fun s ↦ τHat a (classVar a (boolToReal s))) := by
  have hexpand : ∀ Δ : Fin n → Fin 3,
      ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
          (bayesModelPMF Δ P).toReal * experimentRisk A τHat P.1 =
        ∑ a : Fin n → Bool, (A a).toReal *
          ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n)
            (fun s ↦ τHat a (classVar a (boolToReal s))) Δ := fun Δ ↦ by
    simp_rw [experimentRisk_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hswap : ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
          (bayesModelPMF Δ P).toReal *
            ((A a).toReal * (τHat a (observedOutcome P.1 a) - sate P.1) ^ 2) =
        (A a).toReal * ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
          (bayesModelPMF Δ P).toReal * (τHat a (observedOutcome P.1 a) - sate P.1) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap]
    congr 1
    let φ : {P : PotentialOutcomes n // IsBinaryOutcomes P} → Fin n → Bool :=
      fun P i ↦ decide (classVar a (observedOutcome P.1 a) i = 1)
    have hpt : ∀ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
        (bayesModelPMF Δ P).toReal * (τHat a (observedOutcome P.1 a) - sate P.1) ^ 2 =
          (bayesModelPMF Δ P).toReal *
            (τHat a (classVar a (boolToReal (φ P))) - iteEstimand Δ) ^ 2 := fun P ↦ by
      by_cases h0 : (bayesModelPMF Δ P).toReal = 0
      · simp [h0]
      · have hmem : P ∈ (bayesModelPMF Δ).support := by
          rw [PMF.mem_support_iff]
          intro hpmf
          exact h0 (by simp [hpmf])
        have hobs : classVar a (boolToReal (φ P)) = observedOutcome P.1 a := by
          rw [show boolToReal (φ P) = classVar a (observedOutcome P.1 a) from
            boolToReal_decide_classVar a (observedOutcome_isBinary a P.2),
            classVar_involutive]
        rw [hobs, sate_eq_iteEstimand_of_mem_bayesModelPMF hmem]
    simp_rw [hpt]
    rw [← Finset.sum_fiberwise Finset.univ φ, ProbabilityTheory.finiteQuadRisk_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfib : ∑ P ∈ Finset.univ.filter (fun P ↦ φ P = s),
          (bayesModelPMF Δ P).toReal *
            (τHat a (classVar a (boolToReal (φ P))) - iteEstimand Δ) ^ 2 =
        (∑ P ∈ Finset.univ.filter (fun P ↦ φ P = s), (bayesModelPMF Δ P).toReal) *
          (τHat a (classVar a (boolToReal s)) - iteEstimand Δ) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    rw [hfib, ← ENNReal.toReal_sum (fun P _ ↦ (bayesModelPMF Δ).apply_ne_top P)]
    congr 2
    have hmap := congrFun (congrArg DFunLike.coe (bayesModelPMF_map_classVar Δ a)) s
    rw [PMF.map_apply, tsum_fintype] at hmap
    rw [← hmap, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    split_ifs
    · rfl
    · rename_i h1 h2; exact False.elim (h2 h1.symm)
    · rename_i h1 h2; exact False.elim (h1 h2.symm)
    · rfl
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ProbabilityTheory.finiteQuadBayesRisk_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Δ _ ↦ by ring

/-- Binary risk range is bounded above for every procedure. -/
lemma binaryMaxRisk_bddAbove {n : ℕ} (A : Design n) (τHat : Estimator n) :
    BddAbove (Set.range fun P : {P : PotentialOutcomes n // IsBinaryOutcomes P} ↦
      experimentRisk A τHat P.1) :=
  Set.Finite.bddAbove (Set.finite_range _)

/-- Binary maximum risk is always nonnegative. -/
lemma binaryMaxRisk_nonneg {n : ℕ} (A : Design n) (τHat : Estimator n) :
    0 ≤ binaryMaxRisk A τHat := by
  rw [binaryMaxRisk_def]
  let P₀ : {P : PotentialOutcomes n // IsBinaryOutcomes P} :=
    ⟨fun _ ↦ (0, 0), (isBinaryOutcomes_iff _).mpr fun _ ↦ by simp⟩
  exact (experimentRisk_nonneg A τHat P₀.1).trans (le_ciSup (binaryMaxRisk_bddAbove A τHat) P₀)

/-- The reduced minimax risk lower-bounds the binary maximum risk of any `(A, τHat)`. -/
lemma reducedMinimaxRisk_le_binaryMaxRisk {n : ℕ} (A : Design n) (τHat : Estimator n) :
    reducedMinimaxRisk n ≤ binaryMaxRisk A τHat := by
  obtain ⟨G, hG⟩ := ProbabilityTheory.exists_finiteQuadLeastFavorablePrior
    (@iteObsPMF n) (@iteEstimand n)
  rw [← intermediateMinimaxRisk_def, intermediateMinimaxRisk_eq_reducedMinimaxRisk] at hG
  have hlow : reducedMinimaxRisk n ≤
      ∑ a : Fin n → Bool, (A a).toReal *
        ProbabilityTheory.finiteQuadBayesRisk (@iteObsPMF n) (@iteEstimand n) G
          (fun s ↦ τHat a (classVar a (boolToReal s))) := by
    calc reducedMinimaxRisk n
        = ∑ a : Fin n → Bool, (A a).toReal * reducedMinimaxRisk n := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (hG ▸ ProbabilityTheory.finiteQuadBayesRisk_posteriorMean_le _ _ G _)
          ENNReal.toReal_nonneg
  have hup : ∑ Δ : Fin n → Fin 3, (G Δ).toReal *
        ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
          (bayesModelPMF Δ P).toReal * experimentRisk A τHat P.1 ≤
      binaryMaxRisk A τHat := by
    calc _ ≤ ∑ Δ : Fin n → Fin 3, (G Δ).toReal *
          ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
            (bayesModelPMF Δ P).toReal * binaryMaxRisk A τHat := by
          refine Finset.sum_le_sum fun Δ _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum
            fun P _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
          rw [binaryMaxRisk_def]
          exact le_ciSup (binaryMaxRisk_bddAbove A τHat) P
      _ = _ := by
          simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  linarith [binary_bayes_risk_reduction A τHat G]

/-! ### Binary Minimax Equivalence and Attainment (`thm:minimax_risk_reduction`) -/

/-- Maximum binary risk of `(breDesign n, optEstimator fStar)` equals `reducedMinimaxRisk n`
when `fStar` is minimax optimal in the reduced binomial model (`thm:minimax_risk_reduction`). -/
theorem binaryMaxRisk_bre_opt (n : ℕ) {fStar : Fin (n + 1) → ℝ}
    (hf : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n) :
    binaryMaxRisk (breDesign n) (optEstimator fStar) = reducedMinimaxRisk n := by
  rw [binaryMaxRisk_def, ← hf]
  have hbdd : BddAbove (Set.range (reducedRisk fStar)) := Set.Finite.bddAbove (Set.finite_range _)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun P ↦ ?_
    let s : ReducedPoint n := iteToReduced (binaryToIte P.1)
    rw [experimentRisk_bre_opt fStar P.2 s (iteToReduced_binaryToIte_p P.1)
      (iteToReduced_binaryToIte_q P.1) (iteToReduced_binaryToIte_r P.2)]
    exact le_ciSup hbdd s
  · refine ciSup_le fun s ↦ ?_
    let P : PotentialOutcomes n := fun i ↦
      if i.1 < s.p then (1, 0) else if i.1 < s.p + s.q then (0, 1) else (0, 0)
    have hPbin : IsBinaryOutcomes P := (isBinaryOutcomes_iff _).mpr fun i ↦ by
      by_cases h1 : i.1 < s.p <;> by_cases h2 : i.1 < s.p + s.q <;> simp [P, h1, h2]
    have hp : s.p = (Finset.univ.filter fun i : Fin n ↦ P i = (1, 0)).card := by
      rw [← Finset.card_range s.p]
      refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi
          split_ifs at hi with h1 <;> [exact Finset.mem_range.mpr h1; simp at hi; simp at hi])
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; have := s.sum_eq; omega⟩,
          by simp [P, Finset.mem_range.mp hj], rfl⟩)).symm
    have hq : s.q = (Finset.univ.filter fun i : Fin n ↦ P i = (0, 1)).card := by
      rw [← Finset.card_range s.q]
      refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.1 - s.p)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi
          split_ifs at hi with h1 h2 <;>
            [simp at hi; exact Finset.mem_range.mpr (by omega); simp at hi])
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi₁ hi₂
          split_ifs at hi₁ with h1₁ <;> split_ifs at hi₂ with h1₂ <;> simp at hi₁ hi₂
          exact Fin.ext (by omega))
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          refine ⟨⟨s.p + j, by have := s.sum_eq; omega⟩, ?_, Nat.add_sub_cancel_left s.p j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_left_iff.mpr (fun h ↦ by omega)])).symm
    have hr : s.r = (Finset.univ.filter fun i : Fin n ↦ P i = (0, 0) ∨ P i = (1, 1)).card := by
      have hs' := (iteToReduced (binaryToIte P)).sum_eq
      rw [iteToReduced_binaryToIte_p, iteToReduced_binaryToIte_q,
        iteToReduced_binaryToIte_r hPbin, ← hp, ← hq] at hs'
      have := s.sum_eq
      omega
    rw [← experimentRisk_bre_opt fStar hPbin s hp hq hr]
    exact le_ciSup (binaryMaxRisk_bddAbove (breDesign n) (optEstimator fStar)) ⟨P, hPbin⟩

/-- Minimax risk equivalence for binary potential outcomes (`thm:minimax_risk_reduction`). -/
theorem binaryMinimaxRisk_eq_reducedMinimaxRisk (n : ℕ) :
    binaryMinimaxRisk n = reducedMinimaxRisk n := by
  rw [binaryMinimaxRisk_def]
  obtain ⟨fStar, hfStar, _⟩ := existsUnique_reduced_minimax_estimator n
  refine le_antisymm ?_ (le_ciInf fun A ↦ le_ciInf fun τHat ↦
    reducedMinimaxRisk_le_binaryMaxRisk A τHat)
  have hbddA : BddBelow (Set.range fun A : Design n ↦ ⨅ τHat : Estimator n,
      binaryMaxRisk A τHat) :=
    ⟨0, fun _ ⟨A, hA⟩ ↦ hA ▸ le_ciInf fun τHat ↦ binaryMaxRisk_nonneg A τHat⟩
  have hbddT : BddBelow (Set.range fun τHat : Estimator n ↦ binaryMaxRisk (breDesign n) τHat) :=
    ⟨0, fun _ ⟨τHat, hτ⟩ ↦ hτ ▸ binaryMaxRisk_nonneg (breDesign n) τHat⟩
  exact ((ciInf_le hbddA (breDesign n)).trans (ciInf_le hbddT (optEstimator fStar))).trans_eq
    (binaryMaxRisk_bre_opt n hfStar)

/-! ### Permutation Symmetrization, Jensen Inequality, and Admissibility -/

private lemma bayesModelPMF_binaryToIte_pos {n : ℕ} {P : PotentialOutcomes n}
    (hP : IsBinaryOutcomes P) :
    0 < (bayesModelPMF (binaryToIte P) ⟨P, hP⟩).toReal := by
  have hprod : bayesModelPMF (binaryToIte P) ⟨P, hP⟩ ≠ 0 := by
    rw [bayesModelPMF_apply, Finset.prod_ne_zero_iff]
    intro i _
    rcases (isBinaryOutcomes_iff _).mp hP i with ⟨h1 | h1, h2 | h2⟩ <;>
      simp [h1, h2, Prod.ext_iff]
  exact ENNReal.toReal_pos hprod ((bayesModelPMF (binaryToIte P)).apply_ne_top ⟨P, hP⟩)

private lemma exists_perm_of_countTrue_eq {n : ℕ} {s₁ s₂ : Fin n → Bool}
    (h : countTrue s₁ = countTrue s₂) :
    ∃ τ : Equiv.Perm (Fin n), (fun i ↦ s₁ (τ i)) = s₂ := by
  have hcard :
      Fintype.card {i : Fin n // s₁ i = true} = Fintype.card {i : Fin n // s₂ i = true} := by
    simp only [Fintype.card_subtype]
    rw [← countTrue_val, ← countTrue_val]
    exact congrArg Fin.val h
  have hcard' :
      Fintype.card {i : Fin n // ¬ s₁ i = true} = Fintype.card {i : Fin n // ¬ s₂ i = true} := by
    have h1 := Fintype.card_subtype_compl (fun i : Fin n ↦ s₁ i = true)
    have h2 := Fintype.card_subtype_compl (fun i : Fin n ↦ s₂ i = true)
    omega
  let eT := Fintype.equivOfCardEq hcard.symm
  let eF := Fintype.equivOfCardEq hcard'.symm
  let e₁ := Equiv.sumCompl (fun i : Fin n ↦ s₁ i = true)
  let e₂ := Equiv.sumCompl (fun i : Fin n ↦ s₂ i = true)
  refine ⟨e₂.symm.trans ((Equiv.sumCongr eT eF).trans e₁), funext fun i ↦ ?_⟩
  dsimp only [Equiv.trans_apply]
  by_cases hi : s₂ i = true
  · have hsym : e₂.symm i = Sum.inl ⟨i, hi⟩ := e₂.symm_apply_eq.mpr rfl
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inl]
    simp only [e₁, Equiv.sumCompl_apply_inl]
    rw [(eT ⟨i, hi⟩).2, hi]
  · have hsym : e₂.symm i = Sum.inr ⟨i, hi⟩ := e₂.symm_apply_eq.mpr rfl
    rw [hsym, Equiv.sumCongr_apply, Sum.map_inr]
    simp only [e₁, Equiv.sumCompl_apply_inr]
    rw [Bool.eq_false_of_not_eq_true (eF ⟨i, hi⟩).2, Bool.eq_false_of_not_eq_true hi]

private lemma iteObsPMF_comp_perm {n : ℕ} (Δ : Fin n → Fin 3) (σ : Equiv.Perm (Fin n))
    (s : Fin n → Bool) :
    iteObsPMF Δ (fun i ↦ s (σ⁻¹ i)) = iteObsPMF (fun i ↦ Δ (σ i)) s := by
  simp only [iteObsPMF_apply]
  exact Fintype.prod_equiv σ⁻¹ _ _ fun i ↦ by simp

private lemma iteEstimand_comp_perm {n : ℕ} (Δ : Fin n → Fin 3) (σ : Equiv.Perm (Fin n)) :
    iteEstimand (fun i ↦ Δ (σ i)) = iteEstimand Δ := by
  simp only [iteEstimand_apply]
  congr 1
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private lemma iteToReduced_comp_perm {n : ℕ} (Δ : Fin n → Fin 3) (σ : Equiv.Perm (Fin n)) :
    iteToReduced (fun i ↦ Δ (σ i)) = iteToReduced Δ := by
  refine ReducedPoint.ext ?_ ?_ ?_ <;>
    simp only [iteToReduced_p, iteToReduced_q, iteToReduced_r, ← Fintype.card_subtype]
  · exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
  · exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
  · exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)

/-- Finite-sum Jensen inequality for weighted squares. -/
lemma weighted_sq_jensen {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (x : ι → ℝ) :
    (∑ i : ι, w i * x i) ^ 2 ≤ ∑ i : ι, w i * x i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * x i)
  have h1 : ∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = ∑ i : ι, w i * x i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hw0 i)]
  have h2 : ∑ i : ι, (Real.sqrt (w i)) ^ 2 = 1 := by
    rw [← hw1]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hw0 i)
  have h3 : ∑ i : ι, (Real.sqrt (w i) * x i) ^ 2 = ∑ i : ι, w i * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_pow, Real.sq_sqrt (hw0 i)]
  rw [h1, h2, h3, one_mul] at hcs
  exact hcs

/-- Admissibility of `(breDesign n, optEstimator fStar)` over binary potential outcomes
(`thm:minimax_risk_reduction`). -/
theorem isAdmissible_bre_opt (n : ℕ) {fStar : Fin (n + 1) → ℝ}
    (hf : (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n) :
    IsAdmissibleProcedure (breDesign n) (optEstimator fStar) := by
  rw [isAdmissibleProcedure_iff]
  rintro ⟨A', τ', hdom⟩
  rw [dominates_iff] at hdom
  obtain ⟨hle_risk, P₀, hP₀, hlt_risk⟩ := hdom
  let τTilde : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun a s ↦ τ' a (classVar a (boolToReal s))
  let τBar : (Fin n → Bool) → ℝ := fun s ↦ ∑ a : Fin n → Bool, (A' a).toReal * τTilde a s
  have h_bayes_step : ∀ Δ : Fin n → Fin 3,
      ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) τBar Δ ≤
        ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
          (bayesModelPMF Δ P).toReal * experimentRisk A' τ' P.1 := fun Δ ↦ by
    have hrhs_eq :
        ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
            (bayesModelPMF Δ P).toReal * experimentRisk A' τ' P.1 =
          ∑ s : Fin n → Bool, (iteObsPMF Δ s).toReal *
            ∑ a : Fin n → Bool, (A' a).toReal * (τTilde a s - iteEstimand Δ) ^ 2 := by
      have hpure_sum : ∀ g : (Fin n → Fin 3) → ℝ,
          (∑ Δ' : Fin n → Fin 3, (PMF.pure Δ Δ').toReal * g Δ') = g Δ := fun g ↦ by
        rw [Finset.sum_eq_single Δ (fun Δ' _ hne ↦ by simp [PMF.pure_apply, hne])
          (fun h ↦ absurd (Finset.mem_univ Δ) h)]
        simp
      have hterm := binary_bayes_risk_reduction A' τ' (PMF.pure Δ)
      rw [hpure_sum] at hterm
      simp_rw [ProbabilityTheory.finiteQuadBayesRisk_def, hpure_sum] at hterm
      rw [hterm]
      simp_rw [ProbabilityTheory.finiteQuadRisk_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hrhs_eq, ProbabilityTheory.finiteQuadRisk_apply]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hsub : τBar s - iteEstimand Δ =
        ∑ a : Fin n → Bool, (A' a).toReal * (τTilde a s - iteEstimand Δ) := by
      simp only [τBar, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one, one_mul]
    rw [hsub]
    exact weighted_sq_jensen (fun a ↦ (A' a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one A') (fun a ↦ τTilde a s - iteEstimand Δ)
  have h_bre_const : ∀ Δ : Fin n → Fin 3,
      ∀ P ∈ (bayesModelPMF Δ).support,
        experimentRisk (breDesign n) (optEstimator fStar) P.1 =
          reducedRisk fStar (iteToReduced Δ) := by
    intro Δ P hP
    have hPeq : ∀ i : Fin n, P.1 i = (1, 0) ↔ Δ i = 2 := fun i ↦ by
      rw [PMF.mem_support_iff, bayesModelPMF_apply] at hP
      have hfac : (match Δ i with
          | 0 => if P.1 i = (0, 1) then (1 : ℝ≥0∞) else 0
          | 1 => if P.1 i = (0, 0) ∨ P.1 i = (1, 1) then (2 : ℝ≥0∞)⁻¹ else 0
          | 2 => if P.1 i = (1, 0) then 1 else 0) ≠ 0 :=
        fun h0 ↦ hP (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ <;>
        simp only [hΔ, ite_ne_right_iff] at hfac ⊢
      · simp [hfac.1]
      · rcases hfac.1 with h | h <;> simp [h]
      · simp [hfac.1]
    have hQeq : ∀ i : Fin n, P.1 i = (0, 1) ↔ Δ i = 0 := fun i ↦ by
      rw [PMF.mem_support_iff, bayesModelPMF_apply] at hP
      have hfac : (match Δ i with
          | 0 => if P.1 i = (0, 1) then (1 : ℝ≥0∞) else 0
          | 1 => if P.1 i = (0, 0) ∨ P.1 i = (1, 1) then (2 : ℝ≥0∞)⁻¹ else 0
          | 2 => if P.1 i = (1, 0) then 1 else 0) ≠ 0 :=
        fun h0 ↦ hP (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ <;>
        simp only [hΔ, ite_ne_right_iff] at hfac ⊢
      · simp [hfac.1]
      · rcases hfac.1 with h | h <;> simp [h]
      · simp [hfac.1]
    have hReq : ∀ i : Fin n, P.1 i = (0, 0) ∨ P.1 i = (1, 1) ↔ Δ i = 1 := fun i ↦ by
      rw [PMF.mem_support_iff, bayesModelPMF_apply] at hP
      have hfac : (match Δ i with
          | 0 => if P.1 i = (0, 1) then (1 : ℝ≥0∞) else 0
          | 1 => if P.1 i = (0, 0) ∨ P.1 i = (1, 1) then (2 : ℝ≥0∞)⁻¹ else 0
          | 2 => if P.1 i = (1, 0) then 1 else 0) ≠ 0 :=
        fun h0 ↦ hP (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      rcases finThree_cases (Δ i) with hΔ | hΔ | hΔ <;>
        simp only [hΔ, ite_ne_right_iff] at hfac ⊢
      · simp [hfac.1]
      · simp [hfac.1]
      · simp [hfac.1]
    exact experimentRisk_bre_opt fStar P.2 (iteToReduced Δ)
      (by rw [iteToReduced_p]; congr 1; ext i; simp [hPeq i])
      (by rw [iteToReduced_q]; congr 1; ext i; simp [hQeq i])
      (by rw [iteToReduced_r]; congr 1; ext i; simp [hReq i])
  have hbar_le : ∀ Δ : Fin n → Fin 3,
      ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) τBar Δ ≤
        reducedRisk fStar (iteToReduced Δ) := fun Δ ↦ by
    refine (h_bayes_step Δ).trans ?_
    calc ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
          (bayesModelPMF Δ P).toReal * experimentRisk A' τ' P.1
        ≤ ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
            (bayesModelPMF Δ P).toReal * reducedRisk fStar (iteToReduced Δ) := by
          refine Finset.sum_le_sum fun P _ ↦ ?_
          by_cases h0 : (bayesModelPMF Δ P).toReal = 0
          · simp [h0]
          · have hmem : P ∈ (bayesModelPMF Δ).support := by
              rw [PMF.mem_support_iff]
              intro hpmf
              exact h0 (by simp [hpmf])
            rw [← h_bre_const Δ P hmem]
            exact mul_le_mul_of_nonneg_left (hle_risk P.1 P.2) ENNReal.toReal_nonneg
      _ = reducedRisk fStar (iteToReduced Δ) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  let Δ₀ : Fin n → Fin 3 := binaryToIte P₀
  have hbar_lt :
      ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) τBar Δ₀ <
        reducedRisk fStar (iteToReduced Δ₀) := by
    refine lt_of_le_of_lt (h_bayes_step Δ₀) ?_
    have hP₀_pos : 0 < (bayesModelPMF Δ₀ ⟨P₀, hP₀⟩).toReal := bayesModelPMF_binaryToIte_pos hP₀
    have hP₀_mem : (⟨P₀, hP₀⟩ : {P : PotentialOutcomes n // IsBinaryOutcomes P}) ∈
        (bayesModelPMF Δ₀).support := by
      rw [PMF.mem_support_iff]
      intro h0
      simp [h0] at hP₀_pos
    calc ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
          (bayesModelPMF Δ₀ P).toReal * experimentRisk A' τ' P.1
        < ∑ P : {P : PotentialOutcomes n // IsBinaryOutcomes P},
            (bayesModelPMF Δ₀ P).toReal * reducedRisk fStar (iteToReduced Δ₀) := by
          refine Finset.sum_lt_sum (fun P _ ↦ ?_) ⟨⟨P₀, hP₀⟩, Finset.mem_univ _, ?_⟩
          · by_cases h0 : (bayesModelPMF Δ₀ P).toReal = 0
            · simp [h0]
            · have hmem : P ∈ (bayesModelPMF Δ₀).support := by
                rw [PMF.mem_support_iff]
                intro hpmf
                exact h0 (by simp [hpmf])
              rw [← h_bre_const Δ₀ P hmem]
              exact mul_le_mul_of_nonneg_left (hle_risk P.1 P.2) ENNReal.toReal_nonneg
          · rw [← h_bre_const Δ₀ ⟨P₀, hP₀⟩ hP₀_mem]
            exact mul_lt_mul_of_pos_left hlt_risk hP₀_pos
      _ = reducedRisk fStar (iteToReduced Δ₀) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let τSym : (Fin n → Bool) → ℝ :=
    fun s ↦ (∑ σ : Equiv.Perm (Fin n), τBar (fun i ↦ s (σ i))) / N
  have hinv : ∀ {s₁ s₂ : Fin n → Bool}, countTrue s₁ = countTrue s₂ → τSym s₁ = τSym s₂ := by
    intro s₁ s₂ hcnt
    obtain ⟨τ, hτ⟩ := exists_perm_of_countTrue_eq hcnt
    dsimp only [τSym]
    congr 1
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦
      congrArg τBar (funext fun i ↦ (congrFun hτ (σ i)).symm)
  let sRep : Fin (n + 1) → (Fin n → Bool) := fun k i ↦ decide (i.1 < k.1)
  have hsRep : ∀ k : Fin (n + 1), countTrue (sRep k) = k := fun k ↦ Fin.ext <| by
    rw [countTrue_val]
    refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (by simpa [sRep] using hi))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
        by simpa [sRep] using hj, rfl⟩)).trans (Finset.card_range k.1)
  let f' : Fin (n + 1) → ℝ := fun k ↦ τSym (sRep k)
  have hsym_eq : τSym = fun s ↦ f' (countTrue s) := funext fun s ↦ hinv (hsRep (countTrue s)).symm
  have havg_risk : ∀ Δ : Fin n → Fin 3,
      ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) τSym Δ ≤
        (∑ σ : Equiv.Perm (Fin n),
          ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) τBar
            (fun i ↦ Δ (σ i))) / N := fun Δ ↦ by
    rw [ProbabilityTheory.finiteQuadRisk_apply]
    have hsq : ∀ s : Fin n → Bool, (τSym s - iteEstimand Δ) ^ 2 ≤
        (∑ σ : Equiv.Perm (Fin n), (τBar (fun i ↦ s (σ i)) - iteEstimand Δ) ^ 2) / N :=
      fun s ↦ by
        have hsub : τSym s - iteEstimand Δ =
            (∑ σ : Equiv.Perm (Fin n), (τBar (fun i ↦ s (σ i)) - iteEstimand Δ)) / N := by
          simp only [τSym, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          change _ / N - _ = (_ - N * _) / N
          field_simp [hN_pos.ne']
        rw [hsub, div_pow, div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
        have hcs := sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
          (f := fun σ ↦ τBar (fun i ↦ s (σ i)) - iteEstimand Δ)
        rw [Finset.card_univ] at hcs
        change _ ^ 2 * N ≤ _ * N ^ 2
        nlinarith [hcs, hN_pos]
    have hperm : ∀ σ : Equiv.Perm (Fin n),
        ∑ s : Fin n → Bool, (iteObsPMF Δ s).toReal *
            (τBar (fun i ↦ s (σ i)) - iteEstimand Δ) ^ 2 =
          ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) τBar
            (fun i ↦ Δ (σ i)) := fun σ ↦ by
      let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
        ⟨fun s i ↦ s (σ i), fun s i ↦ s (σ⁻¹ i),
          fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
      rw [ProbabilityTheory.finiteQuadRisk_apply]
      refine Fintype.sum_equiv e _ _ fun s ↦ ?_
      have h1 : iteObsPMF Δ s = iteObsPMF (fun i ↦ Δ (σ i)) (e s) := by
        conv_lhs => rw [show s = fun i ↦ (e s) (σ⁻¹ i) from funext fun _ ↦ by simp [e]]
        exact iteObsPMF_comp_perm Δ σ (e s)
      rw [h1, iteEstimand_comp_perm]
      rfl
    calc ∑ s : Fin n → Bool, (iteObsPMF Δ s).toReal * (τSym s - iteEstimand Δ) ^ 2
        ≤ ∑ s : Fin n → Bool, (iteObsPMF Δ s).toReal *
            ((∑ σ : Equiv.Perm (Fin n), (τBar (fun i ↦ s (σ i)) - iteEstimand Δ) ^ 2) / N) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hsq s) ENNReal.toReal_nonneg
      _ = (∑ σ : Equiv.Perm (Fin n), ∑ s : Fin n → Bool,
            (iteObsPMF Δ s).toReal * (τBar (fun i ↦ s (σ i)) - iteEstimand Δ) ^ 2) / N := by
          simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun σ _ ↦ hperm σ
  have hf'_le : ∀ s : ReducedPoint n, reducedRisk f' s ≤ reducedRisk fStar s := fun s ↦ by
    obtain ⟨Δ, rfl⟩ := iteToReduced_surjective n s
    rw [← finiteQuadRisk_ite_comp_countTrue f' Δ, ← hsym_eq]
    refine (havg_risk Δ).trans ?_
    rw [div_le_iff₀ hN_pos]
    calc ∑ σ : Equiv.Perm (Fin n),
          ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) τBar
            (fun i ↦ Δ (σ i))
        ≤ ∑ σ : Equiv.Perm (Fin n), reducedRisk fStar (iteToReduced (fun i ↦ Δ (σ i))) :=
          Finset.sum_le_sum fun σ _ ↦ hbar_le (fun i ↦ Δ (σ i))
      _ = reducedRisk fStar (iteToReduced Δ) * N := by
          simp_rw [iteToReduced_comp_perm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_comm _ _
  have hf'_lt : reducedRisk f' (iteToReduced Δ₀) < reducedRisk fStar (iteToReduced Δ₀) := by
    rw [← finiteQuadRisk_ite_comp_countTrue f' Δ₀, ← hsym_eq]
    refine lt_of_le_of_lt (havg_risk Δ₀) ?_
    rw [div_lt_iff₀ hN_pos]
    calc ∑ σ : Equiv.Perm (Fin n),
          ProbabilityTheory.finiteQuadRisk (@iteObsPMF n) (@iteEstimand n) τBar
            (fun i ↦ Δ₀ (σ i))
        < ∑ _ : Equiv.Perm (Fin n), reducedRisk fStar (iteToReduced Δ₀) := by
          refine Finset.sum_lt_sum (fun σ _ ↦ ?_) ⟨1, Finset.mem_univ 1, by simpa using hbar_lt⟩
          rw [← iteToReduced_comp_perm Δ₀ σ]
          exact hbar_le (fun i ↦ Δ₀ (σ i))
      _ = reducedRisk fStar (iteToReduced Δ₀) * N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  exact (reduced_minimax_estimator_admissible hf).1 ⟨f', hf'_le, iteToReduced Δ₀, hf'_lt⟩

/-- Bundled minimax risk reduction theorem (`thm:minimax_risk_reduction`): the minimax risk over
binary potential outcomes equals `reducedMinimaxRisk n` and is attained by the admissible
procedure `(breDesign n, optEstimator fStar)` for the unique reduced-model minimax estimator
`fStar`. -/
theorem minimax_risk_reduction (n : ℕ) :
    ∃ fStar : Fin (n + 1) → ℝ,
      (⨆ s : ReducedPoint n, reducedRisk fStar s) = reducedMinimaxRisk n ∧
      binaryMinimaxRisk n = reducedMinimaxRisk n ∧
      binaryMaxRisk (breDesign n) (optEstimator fStar) = reducedMinimaxRisk n ∧
      IsAdmissibleProcedure (breDesign n) (optEstimator fStar) := by
  obtain ⟨fStar, hfStar, _⟩ := existsUnique_reduced_minimax_estimator n
  exact ⟨fStar, hfStar, binaryMinimaxRisk_eq_reducedMinimaxRisk n,
    binaryMaxRisk_bre_opt n hfStar, isAdmissible_bre_opt n hfStar⟩

end Papers.arxiv_2608_13822
