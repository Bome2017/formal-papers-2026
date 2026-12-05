module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_23104.DeterminableTensor
public import Papers.arxiv_2604_23104.NullspacePerturbation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Rank-One Tensor Completion Algorithm and Execution Chains

Formalizes the mode-selection criteria, minimum singular vector / nullvector extraction, order-one
base completion, modewise linear least-squares recovery, recursive execution chains, and
deterministic operators for higher-order rank-one tensor completion under standard Lean axioms.

## Source correspondence

Formalizes Section 4 and the mode/nullspace stability steps of Section 5 of
`arXiv:2604.23104v1`:
* Algorithm 4.1, Equations `\label{sigs}`, `\label{LS_induct}` (lines 1408–1478): `IsStep1Mode`,
  `IsStep1GapMode`, `IsStep2Vec`, `IsOrderOneCompletion`, `canonicalOrderOneCompletion`,
  `IsTensorModeLSMinimizer`, `tensorModeLSVec`.
* Remark 4.2 and Equations `\label{chain}`, `\label{k_j}` (lines 1483–1526): `AlgChain`,
  `RecursiveChain`, `GapRecursiveChain`, `AlgChain.output`, `AlgChain.origMode`,
  `AlgChain.origMode_injective`, `AlgChain.stepDim`, `AlgChain.stepTensor`, `AlgChain.stepObs`,
  `AlgChain.stepLocalMode`, `AlgChain.stepVec`, `AlgChain.AllStepsHold`,
  `AlgChain.AllStepsExtractable`, `AlgChain.AllStepsMinSVGap`, `AlgChain.StepBoundedAt`,
  `algRecursiveChain`, `algRecursive`, `gapAlgRecursiveChain`, `gapAlgRecursive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix PaperLib.Matrix
open scoped InnerProductSpace

/-! ### 1. Mode Selection, Nullvector Estimation, Base Extension, and Mode Least Squares -/

section Steps1To5

theorem toEuclideanLin_extractableSysMatrix_eq_zero_iff {R_idx C_idx : Type*}
    [DecidableEq R_idx] [LinearOrder R_idx] {A : Matrix R_idx C_idx ℝ}
    {Ω : Finset (R_idx × C_idx)} {x : obsRows Ω → ℝ} :
    (extractableSysMatrix A Ω).toEuclideanLin (WithLp.toLp 2 x) = 0 ↔
      x ∈ extractableSolSubspace A Ω := by
  rw [← ker_mulVecLin_extractableSysMatrix, LinearMap.mem_ker]
  exact ⟨fun h ↦ by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVecLin_apply] using
        congrArg WithLp.ofLp h,
    fun h ↦ (WithLp.ofLp_injective 2) (by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVecLin_apply] using h)⟩

section ModeSelection
variable {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
  {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}

/-- Mode-selection predicate: mode `k` minimizes `(flatSysMatrix A Ω i).minSingularValue` over
`i : Fin m`, breaking ties by maximizing `singularValueGap (flatSysMatrix A Ω i)`. -/
def IsStep1Mode (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t)))
    (k : Fin m) : Prop :=
  (∀ i : Fin m, (flatSysMatrix A Ω k).minSingularValue ≤ (flatSysMatrix A Ω i).minSingularValue) ∧
    ∀ i : Fin m, (flatSysMatrix A Ω i).minSingularValue ≤ (flatSysMatrix A Ω k).minSingularValue →
      singularValueGap (flatSysMatrix A Ω i) ≤ singularValueGap (flatSysMatrix A Ω k)
@[simp, grind =] theorem isStep1Mode_iff : IsStep1Mode A Ω k ↔
    (∀ i, (flatSysMatrix A Ω k).minSingularValue ≤ (flatSysMatrix A Ω i).minSingularValue) ∧
      ∀ i, (flatSysMatrix A Ω i).minSingularValue ≤ (flatSysMatrix A Ω k).minSingularValue →
        singularValueGap (flatSysMatrix A Ω i) ≤ singularValueGap (flatSysMatrix A Ω k) := by rfl

theorem exists_isStep1Mode (hm : 0 < m) (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) : ∃ k : Fin m, IsStep1Mode A Ω k := by
  classical
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin m ↦ (flatSysMatrix A Ω i).minSingularValue) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun i : Fin m ↦
    (flatSysMatrix A Ω i).minSingularValue ≤ (flatSysMatrix A Ω k₁).minSingularValue
  obtain ⟨k, hkS, hk_max⟩ := Finset.exists_max_image S
    (fun i ↦ singularValueGap (flatSysMatrix A Ω i))
    ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hk_eq : (flatSysMatrix A Ω k).minSingularValue = (flatSysMatrix A Ω k₁).minSingularValue :=
    le_antisymm (Finset.mem_filter.mp hkS).2 (hk₁ k (Finset.mem_univ _))
  exact ⟨k, fun i ↦ hk_eq ▸ hk₁ i (Finset.mem_univ _), fun i hi ↦
    hk_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_eq ▸ hi⟩)⟩

/-- Gap-maximizing mode-selection predicate maximizing `singularValueGap (flatSysMatrix A Ω i)`. -/
def IsStep1GapMode (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t)))
    (k : Fin m) : Prop :=
  ∀ i : Fin m, singularValueGap (flatSysMatrix A Ω i) ≤ singularValueGap (flatSysMatrix A Ω k)
@[simp, grind =] theorem isStep1GapMode_iff : IsStep1GapMode A Ω k ↔
    ∀ i : Fin m, singularValueGap (flatSysMatrix A Ω i) ≤ singularValueGap (flatSysMatrix A Ω k) :=
  by rfl
theorem exists_isStep1GapMode (hm : 0 < m) (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) : ∃ k : Fin m, IsStep1GapMode A Ω k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin m ↦ singularValueGap (flatSysMatrix A Ω i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact ⟨k, fun i ↦ hk i (Finset.mem_univ _)⟩
theorem isStep1Mode_iff_isStep1GapMode_of_minSingularValue_eq_zero
    (h0 : ∀ i : Fin m, (flatSysMatrix A Ω i).minSingularValue = 0) (k : Fin m) :
    IsStep1Mode A Ω k ↔ IsStep1GapMode A Ω k := by simp [IsStep1Mode, IsStep1GapMode, h0]

private lemma exists_delta_max_perturbed
    {f : (((t : Fin m) → Fin (n t)) → ℝ) → Fin m → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ (A' : ((t : Fin m) → Fin (n t)) → ℝ) (i : Fin m),
      |f A' i - f A i| ≤ c * maxSingularValue (flatSysMatrix A' Ω i - flatSysMatrix A Ω i))
    (hlt : ∀ i : Fin m, i ≠ k → f A i < f A k) :
    ∃ δ > 0, ∀ A' : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm (A' - A) Ω < δ →
      ∀ k' : Fin m, f A' k ≤ f A' k' → k' = k := by
  classical
  by_cases hne : (Finset.univ.erase k).Nonempty
  · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.univ.erase k)
      (fun i ↦ f A k - f A i) hne
    set γ := f A k - f A i₀
    have hγ : 0 < γ := sub_pos.mpr (hlt i₀ (Finset.ne_of_mem_erase hi₀))
    set M := 1 + ∑ i : Fin m, extractableSysPerturbConst (flatObs Ω i)
    have hM : 0 < M := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        (extractableSysPerturbConst_pos (flatObs Ω i)).le
      linarith
    refine ⟨γ / (3 * c * M), div_pos hγ (by positivity), fun A' hA' k' hk' ↦ ?_⟩
    by_contra hne_k
    have hγ_le := hmin k' (Finset.mem_erase.mpr ⟨hne_k, Finset.mem_univ _⟩)
    have hbd (i : Fin m) : |f A' i - f A i| < γ / 2 := by
      have hci : extractableSysPerturbConst (flatObs Ω i) ≤ M := by
        have := Finset.single_le_sum (f := fun j : Fin m ↦ extractableSysPerturbConst (flatObs Ω j))
          (fun j _ ↦ (extractableSysPerturbConst_pos (flatObs Ω j)).le) (Finset.mem_univ i)
        linarith
      have h1 : maxSingularValue (flatSysMatrix A' Ω i - flatSysMatrix A Ω i) < γ / (3 * c) := calc
        _ ≤ extractableSysPerturbConst (flatObs Ω i) * tensorObsNorm (A' - A) Ω :=
            maxSingularValue_flatSysMatrix_sub_le A' A Ω i
        _ ≤ M * tensorObsNorm (A' - A) Ω := mul_le_mul_of_nonneg_right hci (tensorObsNorm_nonneg ..)
        _ < M * (γ / (3 * c * M)) := mul_lt_mul_of_pos_left hA' hM
        _ = γ / (3 * c) := by field_simp [hM.ne']
      calc |f A' i - f A i| ≤ c * maxSingularValue (flatSysMatrix A' Ω i - flatSysMatrix A Ω i) :=
            hf A' i
        _ < c * (γ / (3 * c)) := mul_lt_mul_of_pos_left h1 hc
        _ = γ / 3 := by field_simp [hc.ne']
        _ < γ / 2 := by linarith
    linarith [abs_lt.mp (hbd k), abs_lt.mp (hbd k')]
  · refine ⟨1, zero_lt_one, fun _ _ k' _ ↦ ?_⟩
    by_contra hk'; exact hne ⟨k', Finset.mem_erase.mpr ⟨hk', Finset.mem_univ _⟩⟩

theorem exists_delta_isStep1GapMode_eq (hgap : ∀ i : Fin m, i ≠ k →
      singularValueGap (flatSysMatrix A Ω i) < singularValueGap (flatSysMatrix A Ω k)) :
    ∃ δ > 0, ∀ A' : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm (A' - A) Ω < δ →
      ∀ k' : Fin m, IsStep1GapMode A' Ω k' → k' = k := by
  obtain ⟨δ, hδ, h⟩ := exists_delta_max_perturbed (Ω := Ω) (c := 2) zero_lt_two (fun A' i ↦ by
    have hw := abs_singularValueGap_sub_le (flatSysMatrix A Ω i)
      (flatSysMatrix A' Ω i - flatSysMatrix A Ω i)
    rwa [add_sub_cancel] at hw) hgap
  exact ⟨δ, hδ, fun A' hA' k' hk' ↦ h A' hA' k' (hk' k)⟩

theorem exists_delta_isStep1Mode_eq_of_minSingularValue_eq_zero (hgap : ∀ i : Fin m, i ≠ k →
      singularValueGap (flatSysMatrix A Ω i) < singularValueGap (flatSysMatrix A Ω k)) :
    ∃ δ > 0, ∀ A' : ((t : Fin m) → Fin (n t)) → ℝ,
      (flatSysMatrix A' Ω k).minSingularValue = 0 → tensorObsNorm (A' - A) Ω < δ →
        ∀ k' : Fin m, IsStep1Mode A' Ω k' → k' = k := by
  obtain ⟨δ, hδ, huniq⟩ := exists_delta_isStep1GapMode_eq hgap
  refine ⟨δ, hδ, fun A' hk0 hA' k' hk' ↦ ?_⟩
  obtain ⟨k_gap, hk_gap⟩ :=
    exists_isStep1GapMode (Nat.pos_of_ne_zero fun hm0 ↦ Fin.elim0 (hm0 ▸ k)) A' Ω
  have hkg_eq : k_gap = k := huniq A' hA' k_gap hk_gap; subst hkg_eq
  have hk_le_k' : (flatSysMatrix A' Ω k_gap).minSingularValue ≤
      (flatSysMatrix A' Ω k').minSingularValue := hk0 ▸ Matrix.minSingularValue_nonneg _
  exact huniq A' hA' k' (fun i ↦ (hk_gap i).trans (hk'.2 k_gap hk_le_k'))

theorem exists_delta_isStep1Mode_eq_of_minSingularValue_lt (hlt : ∀ i : Fin m, i ≠ k →
      (flatSysMatrix A Ω k).minSingularValue < (flatSysMatrix A Ω i).minSingularValue) :
    ∃ δ > 0, ∀ A' : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm (A' - A) Ω < δ →
      ∀ k' : Fin m, IsStep1Mode A' Ω k' → k' = k := by
  obtain ⟨δ, hδ, h⟩ := exists_delta_max_perturbed (Ω := Ω) (c := 1) zero_lt_one
    (f := fun B i ↦ -(flatSysMatrix B Ω i).minSingularValue) (fun A' i ↦ by
      rw [neg_sub_neg, abs_sub_comm, one_mul]
      have hw := abs_minSingularValue_sub_le (flatSysMatrix A Ω i)
        (flatSysMatrix A' Ω i - flatSysMatrix A Ω i)
      rwa [add_sub_cancel] at hw) (fun i hi ↦ neg_lt_neg (hlt i hi))
  exact ⟨δ, hδ, fun A' hA' k' hk' ↦ h A' hA' k' (neg_le_neg (hk'.1 k))⟩
theorem exists_delta_isStep1Mode_eq_of_unique_zero_minSingularValue
    (hk0 : (flatSysMatrix A Ω k).minSingularValue = 0)
    (hpos : ∀ i : Fin m, i ≠ k → 0 < (flatSysMatrix A Ω i).minSingularValue) :
    ∃ δ > 0, ∀ A' : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm (A' - A) Ω < δ →
      ∀ k' : Fin m, IsStep1Mode A' Ω k' → k' = k :=
  exists_delta_isStep1Mode_eq_of_minSingularValue_lt fun i hi ↦ hk0.symm ▸ hpos i hi
end ModeSelection

section Step2AndStep4AndStep5
variable {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
  {Ω : Finset ((t : Fin m) → Fin (n t))} {k : Fin m}

/-- Extracted vector predicate: `xStar` is a minimum right singular vector of `flatSysMatrix A Ω k`
when `(obsRows (flatObs Ω k)).card ≤ Fintype.card (ExtractableRowIdx (flatObs Ω k))`, and a
unit-norm nullvector otherwise. -/
def IsStep2Vec (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t)))
    (k : Fin m) (xStar : obsRows (flatObs Ω k) → ℝ) : Prop :=
  if (obsRows (flatObs Ω k)).card ≤ Fintype.card (ExtractableRowIdx (flatObs Ω k)) then
    IsMinRightSingularVector (flatSysMatrix A Ω k) (WithLp.toLp 2 xStar)
  else (flatSysMatrix A Ω k).toEuclideanLin (WithLp.toLp 2 xStar) = 0 ∧ ‖WithLp.toLp 2 xStar‖ = 1
theorem isStep2Vec_def (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t)))
    (k : Fin m) (xStar : obsRows (flatObs Ω k) → ℝ) : IsStep2Vec A Ω k xStar ↔
      if (obsRows (flatObs Ω k)).card ≤ Fintype.card (ExtractableRowIdx (flatObs Ω k)) then
        IsMinRightSingularVector (flatSysMatrix A Ω k) (WithLp.toLp 2 xStar)
      else (flatSysMatrix A Ω k).toEuclideanLin (WithLp.toLp 2 xStar) = 0 ∧
        ‖WithLp.toLp 2 xStar‖ = 1 := by rfl
theorem isStep2Vec_iff_fintypeCard {xStar : obsRows (flatObs Ω k) → ℝ} : IsStep2Vec A Ω k xStar ↔
    if Fintype.card (obsRows (flatObs Ω k)) ≤ Fintype.card (ExtractableRowIdx (flatObs Ω k)) then
      IsMinRightSingularVector (flatSysMatrix A Ω k) (WithLp.toLp 2 xStar)
    else (flatSysMatrix A Ω k).toEuclideanLin (WithLp.toLp 2 xStar) = 0 ∧
      ‖WithLp.toLp 2 xStar‖ = 1 := by rw [isStep2Vec_def, Fintype.card_coe]
theorem IsStep2Vec.norm_toLp_eq_one {xStar : obsRows (flatObs Ω k) → ℝ}
    (hx : IsStep2Vec A Ω k xStar) : ‖WithLp.toLp 2 xStar‖ = 1 := by
  rw [isStep2Vec_def] at hx; split_ifs at hx; exacts [hx.norm_eq_one, hx.2]
theorem IsStep2Vec.ne_zero {xStar : obsRows (flatObs Ω k) → ℝ} (hx : IsStep2Vec A Ω k xStar) :
    xStar ≠ 0 := fun h0 ↦ by have hn := hx.norm_toLp_eq_one; simp [h0] at hn
theorem IsStep2Vec.neg {xStar : obsRows (flatObs Ω k) → ℝ} (hx : IsStep2Vec A Ω k xStar) :
    IsStep2Vec A Ω k (-xStar) := by
  rw [isStep2Vec_def] at hx ⊢; have hneg : WithLp.toLp 2 (-xStar) = -WithLp.toLp 2 xStar := rfl
  split_ifs at hx ⊢
  · rw [hneg]; exact hx.neg
  · rw [hneg, map_neg, neg_eq_zero, norm_neg]; exact hx

theorem exists_isStep2Vec_inner_nonneg (hΩ : Ω.Nonempty) (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (k : Fin m) (v₀ : EuclideanSpace ℝ (obsRows (flatObs Ω k))) :
    ∃ xStar : obsRows (flatObs Ω k) → ℝ,
      IsStep2Vec A Ω k xStar ∧ 0 ≤ ⟪v₀, WithLp.toLp 2 xStar⟫_ℝ := by
  have : Nonempty (obsRows (flatObs Ω k)) :=
    (obsRows_nonempty_iff.mpr (flatObs_nonempty_iff.mpr hΩ)).to_subtype
  by_cases hle : (obsRows (flatObs Ω k)).card ≤ Fintype.card (ExtractableRowIdx (flatObs Ω k))
  · obtain ⟨v, hv, hinner⟩ := exists_isMinRightSingularVector_inner_nonneg (flatSysMatrix A Ω k) v₀
    exact ⟨v.ofLp, by simpa [isStep2Vec_def, hle] using hv, hinner⟩
  · have hlt : Fintype.card (ExtractableRowIdx (flatObs Ω k)) <
        Fintype.card (obsRows (flatObs Ω k)) := by rw [Fintype.card_coe]; omega
    obtain ⟨v, hv0, hvn, hinner⟩ :=
      exists_unit_ker_inner_nonneg_of_card_lt (flatSysMatrix A Ω k) hlt v₀
    exact ⟨v.ofLp, by simpa [isStep2Vec_def, hle] using ⟨hv0, hvn⟩, hinner⟩
theorem exists_isStep2Vec (hΩ : Ω.Nonempty) (A : ((t : Fin m) → Fin (n t)) → ℝ) (k : Fin m) :
    ∃ xStar : obsRows (flatObs Ω k) → ℝ, IsStep2Vec A Ω k xStar := by
  obtain ⟨xStar, hx, _⟩ := exists_isStep2Vec_inner_nonneg hΩ A k 0; exact ⟨xStar, hx⟩

theorem isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero
    (h0 : (flatSysMatrix A Ω k).minSingularValue = 0) (xStar : obsRows (flatObs Ω k) → ℝ) :
    IsStep2Vec A Ω k xStar ↔
      xStar ∈ extractableSolSubspace (flatMatrix A k) (flatObs Ω k) ∧ ‖WithLp.toLp 2 xStar‖ = 1 :=
  by
  rw [isStep2Vec_def]; split_ifs with h
  · rw [isMinRightSingularVector_iff_of_minSingularValue_eq_zero h0, flatSysMatrix_def,
      toEuclideanLin_extractableSysMatrix_eq_zero_iff, and_comm]
  · rw [flatSysMatrix_def, toEuclideanLin_extractableSysMatrix_eq_zero_iff]
theorem minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable
    (hext : IsRankOneExtractable (flatMatrix A k) (flatObs Ω k)) :
    (flatSysMatrix A Ω k).minSingularValue = 0 := by
  have : Nonempty (obsRows (flatObs Ω k)) := hext.obsRows_nonempty.to_subtype
  have hr := (isRankOneExtractable_iff_rank_add_one (flatMatrix A k) (flatObs Ω k)).mp hext
  rw [flatSysMatrix_def, minSingularValue_eq_zero_iff_rank_lt, Fintype.card_coe]; omega

theorem minSingularValue_flatSysMatrix_eq_zero_of_completable
    (hcomp : IsTensorRankOneCompletable A Ω) (hA : ∀ idx ∈ Ω, A idx ≠ 0) (hΩ : Ω.Nonempty)
    (k : Fin m) : (flatSysMatrix A Ω k).minSingularValue = 0 := by
  obtain ⟨u, hu⟩ := isTensorRankOneCompletable_iff.mp hcomp; obtain ⟨idx₀, hidx₀⟩ := hΩ
  have hmem : (ofLex (toLex (modeSplitEquiv n k idx₀).1), (modeSplitEquiv n k idx₀).2) =
      modeSplitEquiv n k idx₀ := by rw [ofLex_toLex]
  have hr₀ : toLex (modeSplitEquiv n k idx₀).1 ∈ obsRows (flatObs Ω k) :=
    mem_obsRows.mpr ⟨(modeSplitEquiv n k idx₀).2,
      mem_flatObs.mpr (by rw [hmem, (modeSplitEquiv n k).symm_apply_apply]; exact hidx₀)⟩
  have : Nonempty (obsRows (flatObs Ω k)) := ⟨⟨_, hr₀⟩⟩
  let u_rem := fun s : Fin (m - 1) ↦ u (succAbovePred k s)
  have hu_mat : IsMatrixRankOneCompletion (flatMatrix A k) (flatObs Ω k)
      (fun r ↦ outerProd u_rem (ofLex r)) (u k) :=
    isMatrixRankOneCompletion_flatMatrix_iff.mpr ((insertModeTuple_drop_self k u).symm ▸ hu)
  obtain ⟨hU_mem, hU_nz⟩ := obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hu_mat
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
  set U : obsRows (flatObs Ω k) → ℝ := fun r ↦ outerProd u_rem (ofLex r.1)
  have hUne : WithLp.toLp 2 U ≠ 0 := fun h0 ↦
    isEntirelyNonzero_iff.mp hU_nz ⟨_, hr₀⟩ (congrFun (congrArg WithLp.ofLp h0) ⟨_, hr₀⟩)
  rw [minSingularValue_eq_zero_iff_exists_ker_ne_zero]
  exact ⟨WithLp.toLp 2 U, hUne, by
    rw [flatSysMatrix_def, toEuclideanLin_extractableSysMatrix_eq_zero_iff]; exact hU_mem⟩

theorem step2Vec_perturbation (hext : IsRankOneExtractable (flatMatrix A k) (flatObs Ω k))
    {x₀ : obsRows (flatObs Ω k) → ℝ}
    (hx₀_mem : x₀ ∈ extractableSolSubspace (flatMatrix A k) (flatObs Ω k))
    (hx₀_norm : ‖WithLp.toLp 2 x₀‖ = 1) :
    ∃ δ > 0, ∃ C > 0, ∀ A' : ((t : Fin m) → Fin (n t)) → ℝ, tensorObsNorm (A' - A) Ω < δ →
      ∀ x' : obsRows (flatObs Ω k) → ℝ, IsStep2Vec A' Ω k x' →
        0 ≤ ⟪WithLp.toLp 2 x₀, WithLp.toLp 2 x'⟫_ℝ →
          ‖WithLp.toLp 2 (x' - x₀)‖ ≤ C * tensorObsNorm (A' - A) Ω := by
  have hrank : (flatSysMatrix A Ω k).rank + 1 = Fintype.card (obsRows (flatObs Ω k)) := by
    rw [flatSysMatrix_def, Fintype.card_coe]
    exact (isRankOneExtractable_iff_rank_add_one (flatMatrix A k) (flatObs Ω k)).mp hext
  have hv_ker : (flatSysMatrix A Ω k).toEuclideanLin (WithLp.toLp 2 x₀) = 0 := by
    rw [flatSysMatrix_def, toEuclideanLin_extractableSysMatrix_eq_zero_iff]; exact hx₀_mem
  obtain ⟨ε, hε, C₀, hC₀, hpert⟩ := nullspace_perturbation hrank hv_ker hx₀_norm
  set K := extractableSysPerturbConst (flatObs Ω k)
  have hK : 0 < K := extractableSysPerturbConst_pos (flatObs Ω k)
  refine ⟨ε / K, div_pos hε hK, C₀ * K, mul_pos hC₀ hK, fun A' hA' x' hx' hinner ↦ ?_⟩
  let δB := flatSysMatrix A' Ω k - flatSysMatrix A Ω k
  have hB_eq : flatSysMatrix A' Ω k = flatSysMatrix A Ω k + δB := (add_sub_cancel _ _).symm
  have hδB_le : maxSingularValue δB ≤ K * tensorObsNorm (A' - A) Ω :=
    maxSingularValue_flatSysMatrix_sub_le A' A Ω k
  have hδB_lt : maxSingularValue δB < ε := calc
    maxSingularValue δB ≤ K * tensorObsNorm (A' - A) Ω := hδB_le
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hA' hK
    _ = ε := mul_div_cancel₀ ε hK.ne'
  have hcond := isStep2Vec_iff_fintypeCard.mp hx'; rw [hB_eq] at hcond
  calc ‖WithLp.toLp 2 (x' - x₀)‖ = ‖WithLp.toLp 2 x' - WithLp.toLp 2 x₀‖ := rfl
    _ ≤ C₀ * maxSingularValue δB := hpert δB hδB_lt (WithLp.toLp 2 x') hcond hinner
    _ ≤ C₀ * (K * tensorObsNorm (A' - A) Ω) := mul_le_mul_of_nonneg_left hδB_le hC₀.le
    _ = (C₀ * K) * tensorObsNorm (A' - A) Ω := (mul_assoc _ _ _).symm

/-- Order-one base extension predicate: `u_rem` extends an order-one partially observed tensor
`(A₁, Ω₁)` to a full mode-`0` vector. -/
def IsOrderOneCompletion {d : Fin 1 → ℕ} (A₁ : ((t : Fin 1) → Fin (d t)) → ℝ)
    (Ω₁ : Finset ((t : Fin 1) → Fin (d t))) (u_rem : (t : Fin 1) → Fin (d t) → ℝ) : Prop :=
  ∀ idx ∈ Ω₁, u_rem 0 (idx 0) = A₁ idx
@[simp, grind =] theorem isOrderOneCompletion_iff {d : Fin 1 → ℕ}
    {A₁ : ((t : Fin 1) → Fin (d t)) → ℝ} {Ω₁ : Finset ((t : Fin 1) → Fin (d t))}
    {u_rem : (t : Fin 1) → Fin (d t) → ℝ} :
    IsOrderOneCompletion A₁ Ω₁ u_rem ↔ ∀ idx ∈ Ω₁, u_rem 0 (idx 0) = A₁ idx := by rfl
theorem isOrderOneCompletion_iff_isTensorRankOneCompletion {d : Fin 1 → ℕ}
    {A₁ : ((t : Fin 1) → Fin (d t)) → ℝ} {Ω₁ : Finset ((t : Fin 1) → Fin (d t))}
    {u_rem : (t : Fin 1) → Fin (d t) → ℝ} :
    IsOrderOneCompletion A₁ Ω₁ u_rem ↔ IsTensorRankOneCompletion A₁ Ω₁ u_rem := by
  simp only [isOrderOneCompletion_iff, isTensorRankOneCompletion_iff, outerProd_apply,
    Fin.prod_univ_one]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- Canonical full order-one vector extending `(A₁, Ω₁)`. -/
def canonicalOrderOneCompletion {d : Fin 1 → ℕ} (A₁ : ((t : Fin 1) → Fin (d t)) → ℝ) :
    (t : Fin 1) → Fin (d t) → ℝ := fun t i ↦ A₁ (fun s ↦ Subsingleton.elim t s ▸ i)
@[simp] theorem canonicalOrderOneCompletion_apply {d : Fin 1 → ℕ}
    (A₁ : ((t : Fin 1) → Fin (d t)) → ℝ) (t : Fin 1) (i : Fin (d t)) :
    canonicalOrderOneCompletion A₁ t i = A₁ (fun s ↦ Subsingleton.elim t s ▸ i) := by rfl
theorem isOrderOneCompletion_canonicalOrderOneCompletion {d : Fin 1 → ℕ}
    (A₁ : ((t : Fin 1) → Fin (d t)) → ℝ) (Ω₁ : Finset ((t : Fin 1) → Fin (d t))) :
    IsOrderOneCompletion A₁ Ω₁ (canonicalOrderOneCompletion A₁) := fun idx _ ↦ by
  rw [canonicalOrderOneCompletion_apply]; congr 1; funext s
  cases Subsingleton.elim (0 : Fin 1) s; rfl
theorem eq_canonicalOrderOneCompletion_of_isModeFull {d : Fin 1 → ℕ}
    {A₁ : ((t : Fin 1) → Fin (d t)) → ℝ} {Ω₁ : Finset ((t : Fin 1) → Fin (d t))}
    {u_rem : (t : Fin 1) → Fin (d t) → ℝ} (hfull : IsModeFull Ω₁ 0)
    (hu : IsOrderOneCompletion A₁ Ω₁ u_rem) : u_rem = canonicalOrderOneCompletion A₁ := by
  ext t i; cases Subsingleton.elim (0 : Fin 1) t
  obtain ⟨idx, hidx, rfl⟩ := isModeFull_iff.mp hfull i
  rw [hu idx hidx, isOrderOneCompletion_canonicalOrderOneCompletion A₁ Ω₁ idx hidx]

/-- Mode-`k` linear least-squares optimality predicate minimizing
`v ↦ tensorObsNorm (A - outerProd (insertModeTuple k u_rem v)) Ω`. -/
def IsTensorModeLSMinimizer (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ) (u_k : Fin (n k) → ℝ) : Prop :=
  IsLeast (Set.range fun v : Fin (n k) → ℝ ↦
      tensorObsNorm (A - outerProd (insertModeTuple k u_rem v)) Ω)
    (tensorObsNorm (A - outerProd (insertModeTuple k u_rem u_k)) Ω)
theorem isTensorModeLSMinimizer_def (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ) (u_k : Fin (n k) → ℝ) :
    IsTensorModeLSMinimizer A Ω k u_rem u_k ↔ IsLeast (Set.range fun v : Fin (n k) → ℝ ↦
        tensorObsNorm (A - outerProd (insertModeTuple k u_rem v)) Ω)
      (tensorObsNorm (A - outerProd (insertModeTuple k u_rem u_k)) Ω) := by rfl
@[simp, grind =] theorem isTensorModeLSMinimizer_iff_isColLeastSquaresMinimizer
    {u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ} {u_k : Fin (n k) → ℝ} :
    IsTensorModeLSMinimizer A Ω k u_rem u_k ↔
      IsColLeastSquaresMinimizer (flatMatrix A k) (flatObs Ω k)
        (fun r ↦ outerProd u_rem (ofLex r)) u_k := by
  have hres (v : Fin (n k) → ℝ) : tensorObsNorm (A - outerProd (insertModeTuple k u_rem v)) Ω =
      matObsNorm (flatMatrix A k - Matrix.vecMulVec (fun r ↦ outerProd u_rem (ofLex r)) v)
        (flatObs Ω k) := by
    rw [← matObsNorm_flatMatrix _ Ω k, flatMatrix_sub, flatMatrix_outerProd_insertModeTuple]
  rw [isTensorModeLSMinimizer_def, isColLeastSquaresMinimizer_def]; simp_rw [hres]

/-- Closed-form mode-`k` least-squares estimator `colLeastSquaresVec` on `flatMatrix A k`. -/
noncomputable def tensorModeLSVec (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ) : Fin (n k) → ℝ :=
  colLeastSquaresVec (flatMatrix A k) (flatObs Ω k) (fun r ↦ outerProd u_rem (ofLex r))
theorem tensorModeLSVec_def (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ) : tensorModeLSVec A Ω k u_rem =
      colLeastSquaresVec (flatMatrix A k) (flatObs Ω k) (fun r ↦ outerProd u_rem (ofLex r)) := by
  rfl
theorem isTensorModeLSMinimizer_tensorModeLSVec (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (k : Fin m)
    (u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ) :
    IsTensorModeLSMinimizer A Ω k u_rem (tensorModeLSVec A Ω k u_rem) :=
  isTensorModeLSMinimizer_iff_isColLeastSquaresMinimizer.mpr
    (isColLeastSquaresMinimizer_colLeastSquaresVec _ _ _)
theorem eq_of_isTensorModeLSMinimizer_of_completion
    {u_rem : (t : Fin (m - 1)) → Fin (dropModeDim n k t) → ℝ} {u_star u_k : Fin (n k) → ℝ}
    (hcomp : IsTensorRankOneCompletion A Ω (insertModeTuple k u_rem u_star))
    (hfull : IsModeFull Ω k) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    (hu : IsTensorModeLSMinimizer A Ω k u_rem u_k) : u_k = u_star :=
  eq_of_isColLeastSquaresMinimizer_of_completion
    (isMatrixRankOneCompletion_flatMatrix_iff.mpr hcomp) (isColFull_flatObs_iff.mpr hfull)
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
    (isTensorModeLSMinimizer_iff_isColLeastSquaresMinimizer.mp hu)
end Step2AndStep4AndStep5
end Steps1To5

/-! ### 2. Recursive Execution Chains and Deterministic Algorithm Operators -/

section Chains

/-- Polymorphic mode-predicate signature over partially observed tensors of arbitrary order. -/
abbrev ModePred : Type := (m : ℕ) → (n : Fin m → ℕ) → (((t : Fin m) → Fin (n t)) → ℝ) →
  Finset ((t : Fin m) → Fin (n t)) → Fin m → Prop

/-- Output-indexed inductive execution trace parameterized by a mode-selection predicate `P`. -/
inductive AlgChainAt (P : ModePred) : {m : ℕ} → {n : Fin m → ℕ} →
    (((t : Fin m) → Fin (n t)) → ℝ) → Finset ((t : Fin m) → Fin (n t)) →
      ((t : Fin m) → Fin (n t) → ℝ) → Type
  | base {n : Fin 2 → ℕ} {A : ((t : Fin 2) → Fin (n t)) → ℝ}
      {Ω : Finset ((t : Fin 2) → Fin (n t))} (k₀ : Fin 2) (hk₀ : P 2 n A Ω k₀)
      (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
      (u_rem : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
      (hu_rem : IsOrderOneCompletion (reshapeObsTensor xStar) (reshapeObsSet Ω k₀) u_rem)
      (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ u_rem u_k) :
      AlgChainAt P A Ω (insertModeTuple k₀ u_rem u_k)
  | step {d : ℕ} {n : Fin (d + 3) → ℕ} {A : ((t : Fin (d + 3)) → Fin (n t)) → ℝ}
      {Ω : Finset ((t : Fin (d + 3)) → Fin (n t))} (k₀ : Fin (d + 3)) (hk₀ : P (d + 3) n A Ω k₀)
      (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
      {u_rem : (t : Fin (d + 2)) → Fin (dropModeDim n k₀ t) → ℝ}
      (tail : AlgChainAt P (reshapeObsTensor xStar) (reshapeObsSet Ω k₀) u_rem)
      (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ u_rem u_k) :
      AlgChainAt P A Ω (insertModeTuple k₀ u_rem u_k)

/-- Recursive execution chain on `(A, Ω)` parameterized by a mode-selection predicate `P`. -/
structure AlgChain (P : ModePred) {m : ℕ} {n : Fin m → ℕ} (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) where
  /-- Decomposing factor tuple `(u₁, …, u_m)` produced by the execution chain. -/
  output : (t : Fin m) → Fin (n t) → ℝ
  /-- Underlying output-indexed execution trace. -/
  trace : AlgChainAt P A Ω output

namespace AlgChain
section Accessors
variable {P Q : ModePred}

/-- Base order-`2` execution chain constructor. -/
@[expose] def base {n : Fin 2 → ℕ} {A : ((t : Fin 2) → Fin (n t)) → ℝ}
    {Ω : Finset ((t : Fin 2) → Fin (n t))} (k₀ : Fin 2) (hk₀ : P 2 n A Ω k₀)
    (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
    (u_rem : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
    (hu_rem : IsOrderOneCompletion (reshapeObsTensor xStar) (reshapeObsSet Ω k₀) u_rem)
    (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ u_rem u_k) : AlgChain P A Ω :=
  ⟨insertModeTuple k₀ u_rem u_k, AlgChainAt.base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k⟩
/-- Recursive order-`(d + 3)` execution chain constructor. -/
@[expose] def step {d : ℕ} {n : Fin (d + 3) → ℕ} {A : ((t : Fin (d + 3)) → Fin (n t)) → ℝ}
    {Ω : Finset ((t : Fin (d + 3)) → Fin (n t))} (k₀ : Fin (d + 3)) (hk₀ : P (d + 3) n A Ω k₀)
    (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
    (tail : AlgChain P (reshapeObsTensor xStar) (reshapeObsSet Ω k₀))
    (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ tail.output u_k) :
    AlgChain P A Ω :=
  ⟨insertModeTuple k₀ tail.output u_k, AlgChainAt.step k₀ hk₀ xStar hxStar tail.trace u_k hu_k⟩

theorem exists_eq_base {n : Fin 2 → ℕ} {A : ((t : Fin 2) → Fin (n t)) → ℝ}
    {Ω : Finset ((t : Fin 2) → Fin (n t))} (c : AlgChain P A Ω) :
    ∃ (k₀ : Fin 2) (hk₀ : P 2 n A Ω k₀) (xStar : obsRows (flatObs Ω k₀) → ℝ)
      (hxStar : IsStep2Vec A Ω k₀ xStar) (u_rem : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
      (hu_rem : IsOrderOneCompletion (reshapeObsTensor xStar) (reshapeObsSet Ω k₀) u_rem)
      (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ u_rem u_k),
      c = AlgChain.base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k := by
  rcases c with ⟨_, t⟩; cases t; exact ⟨_, _, _, _, _, _, _, _, rfl⟩
theorem exists_eq_step {d : ℕ} {n : Fin (d + 3) → ℕ} {A : ((t : Fin (d + 3)) → Fin (n t)) → ℝ}
    {Ω : Finset ((t : Fin (d + 3)) → Fin (n t))} (c : AlgChain P A Ω) :
    ∃ (k₀ : Fin (d + 3)) (hk₀ : P (d + 3) n A Ω k₀) (xStar : obsRows (flatObs Ω k₀) → ℝ)
      (hxStar : IsStep2Vec A Ω k₀ xStar)
      (tail : AlgChain P (reshapeObsTensor xStar) (reshapeObsSet Ω k₀))
      (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ tail.output u_k),
      c = AlgChain.step k₀ hk₀ xStar hxStar tail u_k hu_k := by
  rcases c with ⟨_, t⟩; cases t; exact ⟨_, _, _, _, ⟨_, _⟩, _, _, rfl⟩

/-- Structural induction principle on `AlgChain` in terms of `AlgChain.base` and `AlgChain.step`. -/
@[elab_as_elim] theorem induct
    {motive : ∀ {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
      {Ω : Finset ((t : Fin m) → Fin (n t))}, AlgChain P A Ω → Prop}
    {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} (c : AlgChain P A Ω)
    (base : ∀ {n : Fin 2 → ℕ} {A : ((t : Fin 2) → Fin (n t)) → ℝ}
      {Ω : Finset ((t : Fin 2) → Fin (n t))} (k₀ : Fin 2) (hk₀ : P 2 n A Ω k₀)
      (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
      (u_rem : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
      (hu_rem : IsOrderOneCompletion (reshapeObsTensor xStar) (reshapeObsSet Ω k₀) u_rem)
      (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ u_rem u_k),
      motive (AlgChain.base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k))
    (step : ∀ {d : ℕ} {n : Fin (d + 3) → ℕ} {A : ((t : Fin (d + 3)) → Fin (n t)) → ℝ}
      {Ω : Finset ((t : Fin (d + 3)) → Fin (n t))} (k₀ : Fin (d + 3)) (hk₀ : P (d + 3) n A Ω k₀)
      (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
      (tail : AlgChain P (reshapeObsTensor xStar) (reshapeObsSet Ω k₀))
      (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ tail.output u_k),
      motive tail → motive (AlgChain.step k₀ hk₀ xStar hxStar tail u_k hu_k)) : motive c := by
  rcases c with ⟨u, t⟩; induction t with
  | base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k =>
    exact base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k
  | @step _ _ _ _ k₀ hk₀ xStar hxStar u_rem tailAt u_k hu_k ih =>
    exact step k₀ hk₀ xStar hxStar ⟨u_rem, tailAt⟩ u_k hu_k ih

private def origModeAt : ∀ {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {u : (t : Fin m) → Fin (n t) → ℝ},
    AlgChainAt P A Ω u → Fin (m - 1) → Fin m
  | 2, _, _, _, _, .base k₀ _ _ _ _ _ _ _, _ => k₀
  | _ + 3, _, _, _, _, .step k₀ _ _ _ _ _ _, ⟨0, _⟩ => k₀
  | _ + 3, _, _, _, _, .step k₀ _ _ _ tailAt _ _, ⟨s + 1, _⟩ =>
      succAbovePred k₀ (origModeAt tailAt ⟨s, by omega⟩)
/-- Dependent triple `(d, A_j, Ω_j)` of order `r` along a recursive execution chain. -/
abbrev StepTriple (r : ℕ) : Type :=
  (d : Fin r → ℕ) × (((t : Fin r) → Fin (d t)) → ℝ) × Finset ((t : Fin r) → Fin (d t))
/-- Intermediate `(d_j, A_j, Ω_j)` triple at step `j : Fin m` of an `AlgChainAt` trace. -/
@[expose] def stepTripleAt : ∀ {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {u : (t : Fin m) → Fin (n t) → ℝ},
    AlgChainAt P A Ω u → (j : Fin m) → StepTriple (m - j.1)
  | 2, n, A, Ω, _, .base .., ⟨0, _⟩ => ⟨n, A, Ω⟩
  | 2, n, _, Ω, _, .base k₀ _ xStar _ _ _ _ _, ⟨1, _⟩ =>
      ⟨dropModeDim n k₀, reshapeObsTensor xStar, reshapeObsSet Ω k₀⟩
  | 2, _, _, _, _, .base .., ⟨_ + 2, hj⟩ => absurd hj (by omega)
  | _ + 3, n, A, Ω, _, .step .., ⟨0, _⟩ => ⟨n, A, Ω⟩
  | d + 3, _, _, _, _, .step _ _ _ _ tailAt _ _, ⟨s + 1, _⟩ =>
      (by omega : (d + 2) - s = (d + 3) - (s + 1)) ▸ stepTripleAt tailAt ⟨s, by omega⟩
/-- Transport a local mode/vector pair along an order equality `a = b`. -/
@[expose] def transportStepPair {a b : ℕ} (h : a = b) (T : StepTriple a)
    (p : (k : Fin a) × (obsRows (flatObs T.2.2 k) → ℝ)) :
    (k : Fin b) × (obsRows (flatObs (h ▸ T).2.2 k) → ℝ) := by subst h; exact p
/-- Dependent pair `(k_j^{loc}, x^{(j)})` at active step `j : Fin (m - 1)` of an execution trace. -/
@[expose] def stepPairAt : ∀ {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
    {Ω : Finset ((t : Fin m) → Fin (n t))} {u : (t : Fin m) → Fin (n t) → ℝ}
    (t : AlgChainAt P A Ω u) (j : Fin (m - 1)),
    (k : Fin (m - j.1)) × (obsRows (flatObs (stepTripleAt t ⟨j.1, by omega⟩).2.2 k) → ℝ)
  | 2, _, _, _, _, .base k₀ _ xStar _ _ _ _ _, ⟨0, _⟩ => ⟨k₀, xStar⟩
  | 2, _, _, _, _, .base .., ⟨_ + 1, hj⟩ => absurd hj (by omega)
  | _ + 3, _, _, _, _, .step k₀ _ xStar _ _ _ _, ⟨0, _⟩ => ⟨k₀, xStar⟩
  | d + 3, _, _, _, _, .step _ _ _ _ tailAt _ _, ⟨s + 1, _⟩ =>
      transportStepPair (by omega : (d + 2) - s = (d + 3) - (s + 1))
        (stepTripleAt tailAt ⟨s, by omega⟩) (stepPairAt tailAt ⟨s, by omega⟩)
private def allStepsHoldAt (R : ModePred) : ∀ {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    {u : (t : Fin m) → Fin (n t) → ℝ}, AlgChainAt P A Ω u → Prop
  | 2, n, A, Ω, _, .base k₀ _ _ _ _ _ _ _ => R 2 n A Ω k₀
  | d + 3, n, A, Ω, _, .step k₀ _ _ _ tailAt _ _ => R (d + 3) n A Ω k₀ ∧ allStepsHoldAt R tailAt

section ChainDefs
variable {m : ℕ} {n : Fin m → ℕ} {A A' : ((t : Fin m) → Fin (n t)) → ℝ}
  {Ω Ω' : Finset ((t : Fin m) → Fin (n t))}
theorem two_le (c : AlgChain P A Ω) : 2 ≤ m := by induction c using AlgChain.induct <;> omega
/-- Original mode sequence `k_0, …, k_{m-2} : Fin m` selected along `c`. -/
def origMode (c : AlgChain P A Ω) : Fin (m - 1) → Fin m := origModeAt c.trace
/-- Dimension tuple of the order-`(m - j)` intermediate tensor `A_j` at step `j : Fin m`. -/
@[expose] def stepDim (c : AlgChain P A Ω) (j : Fin m) : Fin (m - j.1) → ℕ :=
  (stepTripleAt c.trace j).1
/-- Intermediate order-`(m - j)` tensor `A_j` produced at step `j : Fin m` of `c`. -/
def stepTensor (c : AlgChain P A Ω) (j : Fin m) :
    ((t : Fin (m - j.1)) → Fin (c.stepDim j t)) → ℝ := (stepTripleAt c.trace j).2.1
/-- Intermediate order-`(m - j)` observation set `Ω_j` at step `j : Fin m` of `c`. -/
def stepObs (c : AlgChain P A Ω) (j : Fin m) :
    Finset ((t : Fin (m - j.1)) → Fin (c.stepDim j t)) := (stepTripleAt c.trace j).2.2
/-- Local mode index `k_j^{loc} : Fin (m - j)` chosen in `A_j` at active step `j : Fin (m - 1)`. -/
@[expose] def stepLocalMode (c : AlgChain P A Ω) (j : Fin (m - 1)) : Fin (m - j.1) :=
  (stepPairAt c.trace j).1
/-- Nullvector / singular vector `x^{(j)}` extracted at active step `j : Fin (m - 1)` of `c`. -/
def stepVec (c : AlgChain P A Ω) (j : Fin (m - 1)) :
    obsRows (flatObs (c.stepObs ⟨j.1, by omega⟩) (c.stepLocalMode j)) → ℝ :=
  (stepPairAt c.trace j).2
/-- Predicate asserting that `R` holds for `(A_j, Ω_j, k_j^{loc})` at every active step of `c`. -/
def AllStepsHold (R : ModePred) (c : AlgChain P A Ω) : Prop := allStepsHoldAt R c.trace
/-- Predicate asserting rank-one extractability at every active step `0 ≤ j ≤ m - 2` of `c`. -/
abbrev AllStepsExtractable (c : AlgChain P A Ω) : Prop :=
  c.AllStepsHold fun _ _ B S k ↦ IsRankOneExtractable (flatMatrix B k) (flatObs S k)
/-- Predicate asserting a positive minimum singular value margin `μ_j > 0` at every active step. -/
abbrev AllStepsMinSVGap (c : AlgChain P A Ω) : Prop :=
  c.AllStepsHold fun _ _ B S k ↦ ∃ μ > 0, ∀ i, i ≠ k →
    (flatSysMatrix B S k).minSingularValue + μ ≤ (flatSysMatrix B S i).minSingularValue
/-- Coincidence of observation sets and `B`-boundedness of `tensorObsNorm` at step `r : Fin m`. -/
def StepBoundedAt (c' : AlgChain Q A' Ω') (c : AlgChain P A Ω) (r : Fin m) (B : ℝ) : Prop :=
  ∃ hdim : c'.stepDim r = c.stepDim r, hdim ▸ c'.stepObs r = c.stepObs r ∧
    tensorObsNorm ((hdim ▸ c'.stepTensor r) - c.stepTensor r) (c.stepObs r) ≤ B
end ChainDefs
section BaseSimp
variable {n : Fin 2 → ℕ} {A A' : ((t : Fin 2) → Fin (n t)) → ℝ}
  {Ω : Finset ((t : Fin 2) → Fin (n t))} (k₀ : Fin 2) (hk₀ : P 2 n A Ω k₀)
  (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
  (u_rem : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
  (hu_rem : IsOrderOneCompletion (reshapeObsTensor xStar) (reshapeObsSet Ω k₀) u_rem)
  (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ u_rem u_k)
@[simp, grind =] theorem output_base :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).output = insertModeTuple k₀ u_rem u_k := by
  rfl
@[simp] theorem origMode_base (j : Fin 1) :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).origMode j = k₀ := by rfl
theorem stepTensor_base_zero :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).stepTensor ⟨0, by omega⟩ = A := by rfl
theorem stepObs_base_zero :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).stepObs ⟨0, by omega⟩ = Ω := by rfl
theorem stepTensor_base_one :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).stepTensor ⟨1, by omega⟩ =
      reshapeObsTensor xStar := by rfl
theorem stepObs_base_one :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).stepObs ⟨1, by omega⟩ =
      reshapeObsSet Ω k₀ := by rfl
theorem stepLocalMode_base_zero :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).stepLocalMode ⟨0, by omega⟩ = k₀ := by rfl
@[simp, grind =] theorem allStepsHold_base (R : ModePred) :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).AllStepsHold R ↔ R 2 n A Ω k₀ := by rfl
theorem allStepsExtractable_base :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).AllStepsExtractable ↔
      IsRankOneExtractable (flatMatrix A k₀) (flatObs Ω k₀) := by rfl
theorem allStepsMinSVGap_base :
    (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k).AllStepsMinSVGap ↔
      ∃ μ > 0, ∀ i : Fin 2, i ≠ k₀ →
        (flatSysMatrix A Ω k₀).minSingularValue + μ ≤ (flatSysMatrix A Ω i).minSingularValue := by
  rfl
theorem stepBoundedAt_base_one (hk₀' : Q 2 n A' Ω k₀) (x' : obsRows (flatObs Ω k₀) → ℝ)
    (hx' : IsStep2Vec A' Ω k₀ x') (ur' : (t : Fin 1) → Fin (dropModeDim n k₀ t) → ℝ)
    (hur' : IsOrderOneCompletion (reshapeObsTensor x') (reshapeObsSet Ω k₀) ur')
    (uk' : Fin (n k₀) → ℝ) (huk' : IsTensorModeLSMinimizer A' Ω k₀ ur' uk') (B : ℝ) :
    StepBoundedAt (base k₀ hk₀' x' hx' ur' hur' uk' huk')
        (base k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k) ⟨1, by omega⟩ B ↔
      ‖WithLp.toLp 2 (x' - xStar)‖ ≤ B := by
  refine ⟨fun ⟨hdim, _, hb⟩ ↦ ?_, fun hb ↦
    ⟨rfl, rfl, (tensorObsNorm_reshapeObsTensor_sub x' xStar).trans_le hb⟩⟩
  have : hdim = rfl := Subsingleton.elim _ _; subst this
  exact (tensorObsNorm_reshapeObsTensor_sub x' xStar).symm.trans_le hb
end BaseSimp
section StepSimp
variable {d : ℕ} {n : Fin (d + 3) → ℕ} {A A' : ((t : Fin (d + 3)) → Fin (n t)) → ℝ}
  {Ω : Finset ((t : Fin (d + 3)) → Fin (n t))} (k₀ : Fin (d + 3)) (hk₀ : P (d + 3) n A Ω k₀)
  (xStar : obsRows (flatObs Ω k₀) → ℝ) (hxStar : IsStep2Vec A Ω k₀ xStar)
  (tail : AlgChain P (reshapeObsTensor xStar) (reshapeObsSet Ω k₀))
  (u_k : Fin (n k₀) → ℝ) (hu_k : IsTensorModeLSMinimizer A Ω k₀ tail.output u_k)
@[simp, grind =] theorem output_step :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).output = insertModeTuple k₀ tail.output u_k := by rfl
theorem origMode_step_zero :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).origMode ⟨0, by omega⟩ = k₀ := by rfl
@[simp] theorem origMode_step_succ (j : Fin (d + 1)) :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).origMode ⟨j.1 + 1, by omega⟩ =
      succAbovePred k₀ (tail.origMode j) := by rfl
theorem stepTensor_step_zero :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).stepTensor ⟨0, by omega⟩ = A := by rfl
theorem stepObs_step_zero :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).stepObs ⟨0, by omega⟩ = Ω := by rfl
theorem stepLocalMode_step_zero :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).stepLocalMode ⟨0, by omega⟩ = k₀ := by rfl
@[simp, grind =] theorem allStepsHold_step (R : ModePred) :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).AllStepsHold R ↔
      R (d + 3) n A Ω k₀ ∧ tail.AllStepsHold R := by rfl
theorem allStepsExtractable_step :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).AllStepsExtractable ↔
      IsRankOneExtractable (flatMatrix A k₀) (flatObs Ω k₀) ∧ tail.AllStepsExtractable := by rfl
theorem allStepsMinSVGap_step :
    (step k₀ hk₀ xStar hxStar tail u_k hu_k).AllStepsMinSVGap ↔
      (∃ μ > 0, ∀ i : Fin (d + 3), i ≠ k₀ →
        (flatSysMatrix A Ω k₀).minSingularValue + μ ≤ (flatSysMatrix A Ω i).minSingularValue) ∧
        tail.AllStepsMinSVGap := by rfl
private lemma stepBoundedAt_transport {a b : ℕ} (h : a = b) (T' T : StepTriple a) (B : ℝ) :
    (∃ hd : (h ▸ T').1 = (h ▸ T).1, hd ▸ (h ▸ T').2.2 = (h ▸ T).2.2 ∧
      tensorObsNorm ((hd ▸ (h ▸ T').2.1) - (h ▸ T).2.1) (h ▸ T).2.2 ≤ B) ↔
    ∃ hd : T'.1 = T.1, hd ▸ T'.2.2 = T.2.2 ∧
      tensorObsNorm ((hd ▸ T'.2.1) - T.2.1) T.2.2 ≤ B := by subst h; rfl
theorem stepBoundedAt_step_succ (hk₀' : Q (d + 3) n A' Ω k₀) (x' : obsRows (flatObs Ω k₀) → ℝ)
    (hx' : IsStep2Vec A' Ω k₀ x')
    (tail' : AlgChain Q (reshapeObsTensor x') (reshapeObsSet Ω k₀))
    (uk' : Fin (n k₀) → ℝ) (huk' : IsTensorModeLSMinimizer A' Ω k₀ tail'.output uk')
    (s : Fin (d + 2)) (B : ℝ) :
    StepBoundedAt (step k₀ hk₀' x' hx' tail' uk' huk')
        (step k₀ hk₀ xStar hxStar tail u_k hu_k) ⟨s.1 + 1, by omega⟩ B ↔
      StepBoundedAt tail' tail s B :=
  stepBoundedAt_transport _ (stepTripleAt tail'.trace s) (stepTripleAt tail.trace s) B
end StepSimp

section ChainTheorems
variable {m : ℕ} {n : Fin m → ℕ} {A : ((t : Fin m) → Fin (n t)) → ℝ}
  {Ω : Finset ((t : Fin m) → Fin (n t))}
theorem origMode_injective (c : AlgChain P A Ω) : Function.Injective c.origMode := by
  induction c using AlgChain.induct with
  | base => rintro ⟨i, hi⟩ ⟨j, hj⟩ _; ext; omega
  | step k₀ _ _ _ _ _ _ ih =>
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq; cases a <;> cases b
    · rfl
    · exact absurd heq (succAbovePred_ne k₀ _).symm
    · exact absurd heq (succAbovePred_ne k₀ _)
    · exact congrArg Fin.succ (ih (succAbovePred_injective k₀ heq))
theorem origMode_ne_of_lt (c : AlgChain P A Ω) {i j : Fin (m - 1)} (hlt : i < j) :
    c.origMode j ≠ c.origMode i := fun h ↦ hlt.ne' (c.origMode_injective h)
private lemma stepHold_transport (R : ModePred) {a b : ℕ} (h : a = b) (T : StepTriple a)
    (p : (k : Fin a) × (obsRows (flatObs T.2.2 k) → ℝ)) :
    R b (h ▸ T).1 (h ▸ T).2.1 (h ▸ T).2.2 (transportStepPair h T p).1 ↔
      R a T.1 T.2.1 T.2.2 p.1 := by subst h; rfl
theorem allStepsHold_iff_forall (R : ModePred) (c : AlgChain P A Ω) :
    c.AllStepsHold R ↔ ∀ j : Fin (m - 1),
      R (m - j.1) (c.stepDim ⟨j.1, by omega⟩) (c.stepTensor ⟨j.1, by omega⟩)
        (c.stepObs ⟨j.1, by omega⟩) (c.stepLocalMode j) := by
  induction c using AlgChain.induct with
  | base =>
    rw [allStepsHold_base]
    exact ⟨fun h ⟨s, hs⟩ ↦ match s, hs with | 0, _ => h, fun h ↦ h ⟨0, Nat.zero_lt_one⟩⟩
  | step _ _ _ _ _ _ _ ih =>
    rw [allStepsHold_step, ih]
    refine ⟨fun ⟨h0, ht⟩ ⟨s, hs⟩ ↦ ?_, fun hall ↦ ⟨hall ⟨0, by omega⟩, fun ⟨s, hs⟩ ↦ ?_⟩⟩
    · cases s with
      | zero => exact h0
      | succ s => exact (stepHold_transport R _ _ _).mpr (ht ⟨s, by omega⟩)
    · exact (stepHold_transport R _ _ _).mp (hall ⟨s + 1, by omega⟩)
theorem allStepsExtractable_iff_forall (c : AlgChain P A Ω) :
    c.AllStepsExtractable ↔ ∀ j : Fin (m - 1),
      IsRankOneExtractable (flatMatrix (c.stepTensor ⟨j.1, by omega⟩) (c.stepLocalMode j))
        (flatObs (c.stepObs ⟨j.1, by omega⟩) (c.stepLocalMode j)) := c.allStepsHold_iff_forall _
theorem allStepsMinSVGap_iff_forall (c : AlgChain P A Ω) :
    c.AllStepsMinSVGap ↔ ∀ j : Fin (m - 1), ∃ μ > 0, ∀ i : Fin (m - j.1), i ≠ c.stepLocalMode j →
      (flatSysMatrix (c.stepTensor ⟨j.1, by omega⟩) (c.stepObs ⟨j.1, by omega⟩)
          (c.stepLocalMode j)).minSingularValue + μ ≤
        (flatSysMatrix (c.stepTensor ⟨j.1, by omega⟩) (c.stepObs ⟨j.1, by omega⟩)
          i).minSingularValue := c.allStepsHold_iff_forall _
end ChainTheorems
end Accessors
end AlgChain

/-- Recursive execution chain using `IsStep1Mode`. -/
abbrev RecursiveChain {m : ℕ} {n : Fin m → ℕ} (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) : Type := AlgChain (fun _ _ ↦ IsStep1Mode) A Ω
/-- Recursive execution chain using `IsStep1GapMode`. -/
abbrev GapRecursiveChain {m : ℕ} {n : Fin m → ℕ} (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) : Type := AlgChain (fun _ _ ↦ IsStep1GapMode) A Ω

private noncomputable def buildAlgChainAux (P : ModePred)
    (hP : ∀ {m : ℕ} {n : Fin m → ℕ}, 0 < m → ∀ (A : ((t : Fin m) → Fin (n t)) → ℝ)
      (Ω : Finset ((t : Fin m) → Fin (n t))), ∃ k : Fin m, P m n A Ω k) :
    ∀ (d : ℕ) {n : Fin (d + 2) → ℕ} (A : ((t : Fin (d + 2)) → Fin (n t)) → ℝ)
      (Ω : Finset ((t : Fin (d + 2)) → Fin (n t))), Ω.Nonempty → AlgChain P A Ω
  | 0, _, A, Ω, hΩ =>
    let hk₀ := hP (by omega) A Ω; let k₀ := Classical.choose hk₀
    let hx := exists_isStep2Vec hΩ A k₀; let xStar := Classical.choose hx
    let u_rem := canonicalOrderOneCompletion (reshapeObsTensor xStar)
    AlgChain.base k₀ (Classical.choose_spec hk₀) xStar (Classical.choose_spec hx) u_rem
      (isOrderOneCompletion_canonicalOrderOneCompletion _ _) (tensorModeLSVec A Ω k₀ u_rem)
      (isTensorModeLSMinimizer_tensorModeLSVec A Ω k₀ u_rem)
  | d + 1, _, A, Ω, hΩ =>
    let hk₀ := hP (by omega) A Ω; let k₀ := Classical.choose hk₀
    let hx := exists_isStep2Vec hΩ A k₀; let xStar := Classical.choose hx
    let tail := buildAlgChainAux P hP d (reshapeObsTensor xStar) (reshapeObsSet Ω k₀)
      (reshapeObsSet_nonempty_iff.mpr hΩ)
    AlgChain.step k₀ (Classical.choose_spec hk₀) xStar (Classical.choose_spec hx) tail
      (tensorModeLSVec A Ω k₀ tail.output)
      (isTensorModeLSMinimizer_tensorModeLSVec A Ω k₀ tail.output)

private noncomputable def buildAlgChain (P : ModePred)
    (hP : ∀ {m : ℕ} {n : Fin m → ℕ}, 0 < m → ∀ (A : ((t : Fin m) → Fin (n t)) → ℝ)
      (Ω : Finset ((t : Fin m) → Fin (n t))), ∃ k : Fin m, P m n A Ω k)
    {m : ℕ} (hm : 2 ≤ m) {n : Fin m → ℕ} (A : ((t : Fin m) → Fin (n t)) → ℝ)
    (Ω : Finset ((t : Fin m) → Fin (n t))) (hΩ : Ω.Nonempty) : AlgChain P A Ω := by
  have heq : (m - 2) + 2 = m := by omega
  revert n A Ω hΩ; rw [← heq]; intro n A Ω hΩ; exact buildAlgChainAux P hP (m - 2) A Ω hΩ

/-- Deterministic recursive execution chain constructed for `2 ≤ m` and `Ω.Nonempty`. -/
noncomputable def algRecursiveChain {m : ℕ} (hm : 2 ≤ m) {n : Fin m → ℕ}
    (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t))) (hΩ : Ω.Nonempty) :
    RecursiveChain A Ω :=
  buildAlgChain (fun _ _ ↦ IsStep1Mode) (fun h B S ↦ exists_isStep1Mode h B S) hm A Ω hΩ
/-- Deterministic decomposing factor tuple `(u₁, …, u_m)` produced for `2 ≤ m` and `Ω.Nonempty`. -/
noncomputable def algRecursive {m : ℕ} (hm : 2 ≤ m) {n : Fin m → ℕ}
    (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t))) (hΩ : Ω.Nonempty) :
    (t : Fin m) → Fin (n t) → ℝ := (algRecursiveChain hm A Ω hΩ).output
theorem algRecursive_def {m : ℕ} (hm : 2 ≤ m) {n : Fin m → ℕ}
    (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t))) (hΩ : Ω.Nonempty) :
    algRecursive hm A Ω hΩ = (algRecursiveChain hm A Ω hΩ).output := by rfl
/-- Deterministic recursive execution chain constructed using `IsStep1GapMode`. -/
noncomputable def gapAlgRecursiveChain {m : ℕ} (hm : 2 ≤ m) {n : Fin m → ℕ}
    (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t))) (hΩ : Ω.Nonempty) :
    GapRecursiveChain A Ω :=
  buildAlgChain (fun _ _ ↦ IsStep1GapMode) (fun h B S ↦ exists_isStep1GapMode h B S) hm A Ω hΩ
/-- Deterministic decomposing factor tuple `(u₁, …, u_m)` produced using `IsStep1GapMode`. -/
noncomputable def gapAlgRecursive {m : ℕ} (hm : 2 ≤ m) {n : Fin m → ℕ}
    (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t))) (hΩ : Ω.Nonempty) :
    (t : Fin m) → Fin (n t) → ℝ := (gapAlgRecursiveChain hm A Ω hΩ).output
theorem gapAlgRecursive_def {m : ℕ} (hm : 2 ≤ m) {n : Fin m → ℕ}
    (A : ((t : Fin m) → Fin (n t)) → ℝ) (Ω : Finset ((t : Fin m) → Fin (n t))) (hΩ : Ω.Nonempty) :
    gapAlgRecursive hm A Ω hΩ = (gapAlgRecursiveChain hm A Ω hΩ).output := by rfl
end Chains
end Papers.arxiv_2604_23104
