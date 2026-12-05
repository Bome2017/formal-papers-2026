module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.CuspBifurcationLemmas

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Main Bifurcation Transfer Theorem

Formalization of Section 5 (*Main results*, Theorem `\label{foldcuspmain}`) of Murad Banaji,
*"On the computation of fold and cusp bifurcations in mass action networks via dual equations"*
(`arXiv:2609.07265`), under standard Lean axioms inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `lemB2_altEqMap`, `lemB3_altEqMap`, `lemB4_altEqMap`, `lemB5_altEqMap`: square Euclidean
  `altEqMap` versions of Lemmas `\label{lemB2}`–`\label{lemB5}`.
- `foldcuspmain_altEqBlockMap`, `foldcuspmain_altEqMap`, `foldcuspmain`: main bifurcation transfer
  theorem for both block and Euclidean square alternative systems.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 5 (lines 760–1128).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

section MainLemmas

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

/-! ### Transport between `altEqBlockMap` and `altEqMap` -/

section AltEqMapTransport
variable (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)
  (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
  (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ) (hdim : dW + dZ = dα + dQ)
  (z₀ : Fin (dα + dQ) → ℝ) (k₀ : Fin m → ℝ)

private lemma stateJac_altEqMap_apply (w : Fin (dα + dQ) → ℝ) :
    stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) w = altEqOutEquivL hdim
      (stateJac (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)
        ((prodFinEquivL dα dQ).symm w)) := by rw [stateJac_altEqMap]; rfl

private lemma mem_ker_stateJac_altEqMap_iff (w : Fin (dα + dQ) → ℝ) :
    w ∈ LinearMap.ker (stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀)).toLinearMap ↔
      (prodFinEquivL dα dQ).symm w ∈ LinearMap.ker
        (stateJac (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)).toLinearMap :=
  by
  change stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) w = 0 ↔
    stateJac (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)
      ((prodFinEquivL dα dQ).symm w) = 0
  rw [stateJac_altEqMap_apply, ContinuousLinearEquiv.map_eq_zero_iff]

private lemma range_stateJac_altEqMap_iff (u : (Fin dW → ℝ) × (Fin dZ → ℝ)) :
    altEqOutEquivL hdim u ∈
        LinearMap.range (stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀)).toLinearMap ↔
      u ∈ LinearMap.range
        (stateJac (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)).toLinearMap :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨(prodFinEquivL dα dQ).symm w, (altEqOutEquivL hdim).injective <| by
      change (altEqOutEquivL hdim) (stateJac (altEqBlockMap CS W G Q Z K)
        ((prodFinEquivL dα dQ).symm z₀, k₀) ((prodFinEquivL dα dQ).symm w)) = _
      rw [← stateJac_altEqMap_apply CS W G Q Z K hdim z₀ k₀ w]; exact hw⟩,
   fun ⟨y, hy⟩ ↦ ⟨prodFinEquivL dα dQ y, by
      change stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) (prodFinEquivL dα dQ y) = _
      rw [stateJac_altEqMap_apply, ContinuousLinearEquiv.symm_apply_apply]; exact congrArg _ hy⟩⟩

private lemma satisfiesB2_altEqMap_iff :
    SatisfiesB2 (altEqMap CS W G Q Z K hdim) (z₀, k₀) ↔
      SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀) := by
  rw [satisfiesB2_iff, satisfiesB2_iff]
  refine ⟨fun h q hq hq0 ↦ ?_, fun h w hw hw0 ↦ ?_⟩
  · have hm := h _ ((mem_ker_stateJac_altEqMap_iff ..).mpr
        (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hq))
      ((prodFinEquivL dα dQ).map_eq_zero_iff.not.mpr hq0)
    rwa [quadForm_altEqMap, ContinuousLinearEquiv.symm_apply_apply,
      range_stateJac_altEqMap_iff] at hm
  · rw [quadForm_altEqMap, range_stateJac_altEqMap_iff]
    exact h _ ((mem_ker_stateJac_altEqMap_iff ..).mp hw)
      ((prodFinEquivL dα dQ).symm.map_eq_zero_iff.not.mpr hw0)

private lemma satisfiesB3By_altEqMap_iff (i : Fin m) :
    SatisfiesB3By (altEqMap CS W G Q Z K hdim) (z₀, k₀) i ↔
      SatisfiesB3By (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀) i := by
  rw [satisfiesB3By_iff, satisfiesB3By_iff, paramPartial_altEqMap, range_stateJac_altEqMap_iff]

private lemma satisfiesB4_altEqMap_iff :
    SatisfiesB4 (altEqMap CS W G Q Z K hdim) (z₀, k₀) ↔
      SatisfiesB4 (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀) := by
  rw [satisfiesB4_iff, satisfiesB4_iff]
  refine ⟨fun h q hq hq0 hPre hhPre ↦ ?_, fun h w hw hw0 hPre hhPre ↦ ?_⟩
  · have hq' : prodFinEquivL dα dQ q ∈
        LinearMap.ker (stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀)).toLinearMap := by
      rw [mem_ker_stateJac_altEqMap_iff, ContinuousLinearEquiv.symm_apply_apply]; exact hq
    have hpre' : stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) (prodFinEquivL dα dQ hPre) =
        quadForm (altEqMap CS W G Q Z K hdim) (z₀, k₀)
          (prodFinEquivL dα dQ q) (prodFinEquivL dα dQ q) := by
      rw [stateJac_altEqMap_apply, quadForm_altEqMap, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply, hhPre]
    have hm := h _ hq' ((prodFinEquivL dα dQ).map_eq_zero_iff.not.mpr hq0) _ hpre'
    rw [cubicForm_altEqMap, quadForm_altEqMap] at hm
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hm
    rwa [← map_nsmul, ← map_sub, range_stateJac_altEqMap_iff] at hm
  · have hpre' : stateJac (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)
        ((prodFinEquivL dα dQ).symm hPre) =
        quadForm (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)
          ((prodFinEquivL dα dQ).symm w) ((prodFinEquivL dα dQ).symm w) :=
      (altEqOutEquivL hdim).injective <| by
        rw [← stateJac_altEqMap_apply, ← quadForm_altEqMap]; exact hhPre
    have hm := h _ ((mem_ker_stateJac_altEqMap_iff ..).mp hw)
      ((prodFinEquivL dα dQ).symm.map_eq_zero_iff.not.mpr hw0) _ hpre'
    rw [cubicForm_altEqMap, quadForm_altEqMap]
    change altEqOutEquivL hdim (cubicForm (altEqBlockMap CS W G Q Z K)
        ((prodFinEquivL dα dQ).symm z₀, k₀) ((prodFinEquivL dα dQ).symm w)
        ((prodFinEquivL dα dQ).symm w) ((prodFinEquivL dα dQ).symm w)) -
      3 • altEqOutEquivL hdim (quadForm (altEqBlockMap CS W G Q Z K)
        ((prodFinEquivL dα dQ).symm z₀, k₀) ((prodFinEquivL dα dQ).symm w)
        ((prodFinEquivL dα dQ).symm hPre)) ∉ _
    rwa [← map_nsmul, ← map_sub, range_stateJac_altEqMap_iff]

private lemma satisfiesB5By_altEqMap_iff (i j : Fin m) :
    SatisfiesB5By (altEqMap CS W G Q Z K hdim) (z₀, k₀) i j ↔
      SatisfiesB5By (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀) i j := by
  rw [satisfiesB5By_iff, satisfiesB5By_iff]; constructor
  · intro h K₁ K₂ hK; rcases h K₁ K₂ hK with hnot | ⟨hdir, hfor⟩
    · exact Or.inl <| by rwa [dirParamDeriv_altEqMap, range_stateJac_altEqMap_iff] at hnot
    · refine Or.inr ⟨by rwa [dirParamDeriv_altEqMap, range_stateJac_altEqMap_iff] at hdir,
        fun q hq hq0 hPre hhPre ↦ ?_⟩
      have hq' : prodFinEquivL dα dQ q ∈
          LinearMap.ker (stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀)).toLinearMap := by
        rw [mem_ker_stateJac_altEqMap_iff, ContinuousLinearEquiv.symm_apply_apply]; exact hq
      have hpre' : stateJac (altEqMap CS W G Q Z K hdim) (z₀, k₀) (prodFinEquivL dα dQ hPre) =
          dirParamDeriv (altEqMap CS W G Q Z K hdim) (z₀, k₀) i j K₁ K₂ := by
        rw [stateJac_altEqMap_apply, dirParamDeriv_altEqMap,
          ContinuousLinearEquiv.symm_apply_apply, hhPre]
      have hm := hfor _ hq' ((prodFinEquivL dα dQ).map_eq_zero_iff.not.mpr hq0) _ hpre'
      rwa [dirParamStateJac_altEqMap, quadForm_altEqMap, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply, ← map_sub, range_stateJac_altEqMap_iff] at hm
  · intro h K₁ K₂ hK; rcases h K₁ K₂ hK with hnot | ⟨hdir, hfor⟩
    · exact Or.inl <| by rw [dirParamDeriv_altEqMap, range_stateJac_altEqMap_iff]; exact hnot
    · refine Or.inr ⟨by rw [dirParamDeriv_altEqMap, range_stateJac_altEqMap_iff]; exact hdir,
        fun w hw hw0 hPre hhPre ↦ ?_⟩
      have hpre' : stateJac (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)
          ((prodFinEquivL dα dQ).symm hPre) =
          dirParamDeriv (altEqBlockMap CS W G Q Z K) ((prodFinEquivL dα dQ).symm z₀, k₀)
            i j K₁ K₂ := (altEqOutEquivL hdim).injective <| by
        rw [← stateJac_altEqMap_apply, ← dirParamDeriv_altEqMap]; exact hhPre
      have hm := hfor _ ((mem_ker_stateJac_altEqMap_iff ..).mp hw)
        ((prodFinEquivL dα dQ).symm.map_eq_zero_iff.not.mpr hw0) _ hpre'
      rwa [dirParamStateJac_altEqMap, quadForm_altEqMap, ← map_sub, range_stateJac_altEqMap_iff]

end AltEqMapTransport

/-- Lemma `\label{lemB2}` for Euclidean square `altEqMap`. -/
theorem lemB2_altEqMap (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (hdim : dW + dZ = dα + dQ) {z₀ : Fin (dα + dQ) → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : ((prodFinEquivL dα dQ).symm z₀).1 ∈ CS.domain)
    (hμ₀ : ((prodFinEquivL dα dQ).symm z₀).2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqMap CS W G Q Z K hdim (z₀, k₀) = 0)
    (hB0 : SatisfiesB0 (altEqMap CS W G Q Z K hdim) (z₀, k₀)) :
    SatisfiesB2 (stoichRestrictedMap M
        (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) ↔
      SatisfiesB2 (altEqMap CS W G Q Z K hdim) (z₀, k₀) := by
  rw [satisfiesB2_altEqMap_iff]
  exact lemB2 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀
    ((altEqMap_eq_zero_iff CS W G Q Z K hdim (z₀, k₀)).mp hzero)
    ((satisfiesB0_altEqMap_iff_altEqBlockMap CS W G Q Z K hdim z₀ k₀).mp hB0)


/-- Lemma `\label{lemB3}` for Euclidean square `altEqMap`. -/
theorem lemB3_altEqMap (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (hdim : dW + dZ = dα + dQ) {z₀ : Fin (dα + dQ) → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : ((prodFinEquivL dα dQ).symm z₀).1 ∈ CS.domain)
    (hμ₀ : ((prodFinEquivL dα dQ).symm z₀).2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqMap CS W G Q Z K hdim (z₀, k₀) = 0) :
    (∀ i : Fin m,
      SatisfiesB3By (stoichRestrictedMap M
          (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) i ↔
        SatisfiesB3By (altEqMap CS W G Q Z K hdim) (z₀, k₀) i) ∧
    (SatisfiesB3 (stoichRestrictedMap M
        (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) ↔
      SatisfiesB3 (altEqMap CS W G Q Z K hdim) (z₀, k₀)) := by
  have h := lemB3 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀
    ((altEqMap_eq_zero_iff CS W G Q Z K hdim (z₀, k₀)).mp hzero)
  have hby : ∀ i : Fin m,
      SatisfiesB3By (stoichRestrictedMap M
          (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) i ↔
        SatisfiesB3By (altEqMap CS W G Q Z K hdim) (z₀, k₀) i := fun i ↦
    (h.1 i).trans (satisfiesB3By_altEqMap_iff ..).symm
  rw [satisfiesB3_iff, satisfiesB3_iff]; exact ⟨hby, exists_congr hby⟩

/-- Lemma `\label{lemB4}` for Euclidean square `altEqMap`. -/
theorem lemB4_altEqMap (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (hdim : dW + dZ = dα + dQ) {z₀ : Fin (dα + dQ) → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : ((prodFinEquivL dα dQ).symm z₀).1 ∈ CS.domain)
    (hμ₀ : ((prodFinEquivL dα dQ).symm z₀).2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqMap CS W G Q Z K hdim (z₀, k₀) = 0)
    (hB0 : SatisfiesB0 (altEqMap CS W G Q Z K hdim) (z₀, k₀))
    (hB2 : SatisfiesB2 (altEqMap CS W G Q Z K hdim) (z₀, k₀)) :
    SatisfiesB4 (stoichRestrictedMap M
        (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) ↔
      SatisfiesB4 (altEqMap CS W G Q Z K hdim) (z₀, k₀) := by
  rw [satisfiesB4_altEqMap_iff]
  exact lemB4 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀
    ((altEqMap_eq_zero_iff CS W G Q Z K hdim (z₀, k₀)).mp hzero)
    ((satisfiesB0_altEqMap_iff_altEqBlockMap CS W G Q Z K hdim z₀ k₀).mp hB0)
    ((satisfiesB2_altEqMap_iff CS W G Q Z K hdim z₀ k₀).mp hB2)

/-- Lemma `\label{lemB5}` for Euclidean square `altEqMap`. -/
theorem lemB5_altEqMap (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (hdim : dW + dZ = dα + dQ) {z₀ : Fin (dα + dQ) → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : ((prodFinEquivL dα dQ).symm z₀).1 ∈ CS.domain)
    (hμ₀ : ((prodFinEquivL dα dQ).symm z₀).2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqMap CS W G Q Z K hdim (z₀, k₀) = 0)
    (hB0 : SatisfiesB0 (altEqMap CS W G Q Z K hdim) (z₀, k₀))
    (hB2 : SatisfiesB2 (altEqMap CS W G Q Z K hdim) (z₀, k₀)) :
    (∀ i j : Fin m,
      SatisfiesB5By (stoichRestrictedMap M
          (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) i j ↔
        SatisfiesB5By (altEqMap CS W G Q Z K hdim) (z₀, k₀) i j) ∧
    (SatisfiesB5 (stoichRestrictedMap M
        (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) ↔
      SatisfiesB5 (altEqMap CS W G Q Z K hdim) (z₀, k₀)) := by
  have h := lemB5 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀
    ((altEqMap_eq_zero_iff CS W G Q Z K hdim (z₀, k₀)).mp hzero)
    ((satisfiesB0_altEqMap_iff_altEqBlockMap CS W G Q Z K hdim z₀ k₀).mp hB0)
    ((satisfiesB2_altEqMap_iff CS W G Q Z K hdim z₀ k₀).mp hB2)
  have hby : ∀ i j : Fin m,
      SatisfiesB5By (stoichRestrictedMap M
          (equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀)) (0, k₀) i j ↔
        SatisfiesB5By (altEqMap CS W G Q Z K hdim) (z₀, k₀) i j := fun i j ↦
    (h.1 i j).trans (satisfiesB5By_altEqMap_iff ..).symm
  rw [satisfiesB5_iff, satisfiesB5_iff]
  exact ⟨hby, exists_congr fun i ↦ exists_congr fun j ↦ hby i j⟩

end MainLemmas

/-! ## Main Theorem `\label{foldcuspmain}` -/

section FoldCuspMain

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

private lemma stoichRestrictedMap_zero_of_altEqBlockMap_zero (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) :
    stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀) (0, k₀) = 0 := by
  ext i
  have hm := (equilibriumParam_mapsTo_equilibria hfac CS K hW hQ hG hk₀ ⟨⟨hα₀, hμ₀⟩, hzero⟩).2
  simpa [coe_stoichRestrictedMap] using congrFun hm i

private lemma foldcusp_part1 {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (g : E₁ × (Fin m → ℝ) → E₁) (p₀ : E₁ × (Fin m → ℝ))
    (f : E₂ × (Fin m → ℝ) → E₃) (q₀ : E₂ × (Fin m → ℝ))
    (hg0 : g p₀ = 0) (hgB1 : SatisfiesB1 g p₀)
    (hB2 : SatisfiesB2 g p₀ ↔ SatisfiesB2 f q₀)
    (hB3by : ∀ i : Fin m, SatisfiesB3By g p₀ i ↔ SatisfiesB3By f q₀ i)
    (hB3 : SatisfiesB3 g p₀ ↔ SatisfiesB3 f q₀)
    (hB4 : SatisfiesB2 f q₀ → (SatisfiesB4 g p₀ ↔ SatisfiesB4 f q₀))
    (hB5by : SatisfiesB2 f q₀ → ∀ i j : Fin m, SatisfiesB5By g p₀ i j ↔ SatisfiesB5By f q₀ i j)
    (hB5 : SatisfiesB2 f q₀ → (SatisfiesB5 g p₀ ↔ SatisfiesB5 f q₀)) :
    (HasNondegenerateFoldAt g p₀ ↔ ¬ SatisfiesB2 f q₀) ∧
    (∀ i : Fin m, HasUnfoldedFoldByAt g p₀ i ↔ ¬ SatisfiesB2 f q₀ ∧ SatisfiesB3By f q₀ i) ∧
    (HasUnfoldedFoldAt g p₀ ↔ ¬ SatisfiesB2 f q₀ ∧ SatisfiesB3 f q₀) ∧
    (IsPotentialCuspPointAt g p₀ ↔ SatisfiesB2 f q₀) ∧
    (HasNondegenerateCuspAt g p₀ ↔ SatisfiesB2 f q₀ ∧ SatisfiesB4 f q₀) ∧
    (∀ i j : Fin m, HasUnfoldedCuspByAt g p₀ i j ↔
      SatisfiesB2 f q₀ ∧ SatisfiesB4 f q₀ ∧ SatisfiesB5By f q₀ i j) ∧
    (HasUnfoldedCuspAt g p₀ ↔ SatisfiesB2 f q₀ ∧ SatisfiesB4 f q₀ ∧ SatisfiesB5 f q₀) := by
  have hfold : HasNondegenerateFoldAt g p₀ ↔ ¬ SatisfiesB2 f q₀ := by
    rw [hasNondegenerateFoldAt_iff]
    exact ⟨fun ⟨_, _, h2⟩ ↦ hB2.not.mp h2, fun h2 ↦ ⟨hg0, hgB1, hB2.not.mpr h2⟩⟩
  have hpot : IsPotentialCuspPointAt g p₀ ↔ SatisfiesB2 f q₀ := by
    rw [isPotentialCuspPointAt_iff]
    exact ⟨fun ⟨_, _, h2⟩ ↦ hB2.mp h2, fun h2 ↦ ⟨hg0, hgB1, hB2.mpr h2⟩⟩
  have hcusp : HasNondegenerateCuspAt g p₀ ↔ SatisfiesB2 f q₀ ∧ SatisfiesB4 f q₀ := by
    rw [hasNondegenerateCuspAt_iff, hpot]
    exact ⟨fun ⟨h2, h4⟩ ↦ ⟨h2, (hB4 h2).mp h4⟩, fun ⟨h2, h4⟩ ↦ ⟨h2, (hB4 h2).mpr h4⟩⟩
  refine ⟨hfold, fun i ↦ ?_, ?_, hpot, hcusp, fun i j ↦ ?_, ?_⟩
  · rw [hasUnfoldedFoldByAt_iff, hfold, hB3by i]
  · rw [hasUnfoldedFoldAt_iff, hfold, hB3]
  · rw [hasUnfoldedCuspByAt_iff, hcusp]
    exact ⟨fun ⟨⟨h2, h4⟩, h5⟩ ↦ ⟨h2, h4, (hB5by h2 i j).mp h5⟩,
      fun ⟨h2, h4, h5⟩ ↦ ⟨⟨h2, h4⟩, (hB5by h2 i j).mpr h5⟩⟩
  · rw [hasUnfoldedCuspAt_iff, hcusp]
    exact ⟨fun ⟨⟨h2, h4⟩, h5⟩ ↦ ⟨h2, h4, (hB5 h2).mp h5⟩,
      fun ⟨h2, h4, h5⟩ ↦ ⟨⟨h2, h4⟩, (hB5 h2).mpr h5⟩⟩

private lemma foldcusp_part2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (g : E₁ × (Fin m → ℝ) → E₁) (p₀ : E₁ × (Fin m → ℝ))
    (f : E₂ × (Fin m → ℝ) → E₂) (q₀ : E₂ × (Fin m → ℝ))
    (hg0 : g p₀ = 0) (hf0 : f q₀ = 0) (hgB1 : SatisfiesB1 g p₀) (hfB1 : SatisfiesB1 f q₀)
    (hB2 : SatisfiesB2 g p₀ ↔ SatisfiesB2 f q₀)
    (hB3by : ∀ i : Fin m, SatisfiesB3By g p₀ i ↔ SatisfiesB3By f q₀ i)
    (hB3 : SatisfiesB3 g p₀ ↔ SatisfiesB3 f q₀)
    (hB4 : SatisfiesB2 f q₀ → (SatisfiesB4 g p₀ ↔ SatisfiesB4 f q₀))
    (hB5by : SatisfiesB2 f q₀ → ∀ i j : Fin m, SatisfiesB5By g p₀ i j ↔ SatisfiesB5By f q₀ i j)
    (hB5 : SatisfiesB2 f q₀ → (SatisfiesB5 g p₀ ↔ SatisfiesB5 f q₀)) :
    (HasNondegenerateFoldAt g p₀ ↔ HasNondegenerateFoldAt f q₀) ∧
    (∀ i : Fin m, HasUnfoldedFoldByAt g p₀ i ↔ HasUnfoldedFoldByAt f q₀ i) ∧
    (HasUnfoldedFoldAt g p₀ ↔ HasUnfoldedFoldAt f q₀) ∧
    (IsPotentialCuspPointAt g p₀ ↔ IsPotentialCuspPointAt f q₀) ∧
    (HasNondegenerateCuspAt g p₀ ↔ HasNondegenerateCuspAt f q₀) ∧
    (∀ i j : Fin m, HasUnfoldedCuspByAt g p₀ i j ↔ HasUnfoldedCuspByAt f q₀ i j) ∧
    (HasUnfoldedCuspAt g p₀ ↔ HasUnfoldedCuspAt f q₀) := by
  have hp1 := foldcusp_part1 g p₀ f q₀ hg0 hgB1 hB2 hB3by hB3 hB4 hB5by hB5
  have hfold : HasNondegenerateFoldAt g p₀ ↔ HasNondegenerateFoldAt f q₀ :=
    hp1.1.trans ⟨fun h2 ↦ hasNondegenerateFoldAt_iff.mpr ⟨hf0, hfB1, h2⟩,
      fun hf ↦ (hasNondegenerateFoldAt_iff.mp hf).2.2⟩
  have hpot : IsPotentialCuspPointAt g p₀ ↔ IsPotentialCuspPointAt f q₀ :=
    hp1.2.2.2.1.trans ⟨fun h2 ↦ isPotentialCuspPointAt_iff.mpr ⟨hf0, hfB1, h2⟩,
      fun hf ↦ (isPotentialCuspPointAt_iff.mp hf).2.2⟩
  have hcusp : HasNondegenerateCuspAt g p₀ ↔ HasNondegenerateCuspAt f q₀ :=
    hp1.2.2.2.2.1.trans ⟨fun ⟨h2, h4⟩ ↦ hasNondegenerateCuspAt_iff.mpr
        ⟨isPotentialCuspPointAt_iff.mpr ⟨hf0, hfB1, h2⟩, h4⟩,
      fun hf ↦ let h := hasNondegenerateCuspAt_iff.mp hf
        ⟨(isPotentialCuspPointAt_iff.mp h.1).2.2, h.2⟩⟩
  refine ⟨hfold, fun i ↦ ?_, ?_, hpot, hcusp, fun i j ↦ ?_, ?_⟩
  · rw [hasUnfoldedFoldByAt_iff, hasUnfoldedFoldByAt_iff, hfold, hB3by i]
  · rw [hasUnfoldedFoldAt_iff, hasUnfoldedFoldAt_iff, hfold, hB3]
  · rw [hasUnfoldedCuspByAt_iff, hasUnfoldedCuspByAt_iff, hcusp]
    exact ⟨fun ⟨hc, h5⟩ ↦ let h2 := (isPotentialCuspPointAt_iff.mp
        (hasNondegenerateCuspAt_iff.mp hc).1).2.2; ⟨hc, (hB5by h2 i j).mp h5⟩,
      fun ⟨hc, h5⟩ ↦ let h2 := (isPotentialCuspPointAt_iff.mp
        (hasNondegenerateCuspAt_iff.mp hc).1).2.2; ⟨hc, (hB5by h2 i j).mpr h5⟩⟩
  · rw [hasUnfoldedCuspAt_iff, hasUnfoldedCuspAt_iff, hcusp]
    exact ⟨fun ⟨hc, h5⟩ ↦ let h2 := (isPotentialCuspPointAt_iff.mp
        (hasNondegenerateCuspAt_iff.mp hc).1).2.2; ⟨hc, (hB5 h2).mp h5⟩,
      fun ⟨hc, h5⟩ ↦ let h2 := (isPotentialCuspPointAt_iff.mp
        (hasNondegenerateCuspAt_iff.mp hc).1).2.2; ⟨hc, (hB5 h2).mpr h5⟩⟩

/-- Main Theorem `\label{foldcuspmain}` for block `altEqBlockMap`: exact transfer of B2–B5
and part (1) fold/cusp characterization under `SatisfiesB1` for `stoichRestrictedMap`. -/
theorem foldcuspmain_altEqBlockMap (hfac : NetworkFactorsOver M P)
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) :
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let gTilde := stoichRestrictedMap M x₀
    let fK := altEqBlockMap CS W G Q Z K
    (SatisfiesB2 gTilde (0, k₀) ↔ SatisfiesB2 fK ((α₀, μ₀), k₀)) ∧
    (∀ i : Fin m, SatisfiesB3By gTilde (0, k₀) i ↔ SatisfiesB3By fK ((α₀, μ₀), k₀) i) ∧
    (SatisfiesB3 gTilde (0, k₀) ↔ SatisfiesB3 fK ((α₀, μ₀), k₀)) ∧
    (SatisfiesB2 fK ((α₀, μ₀), k₀) →
      (SatisfiesB4 gTilde (0, k₀) ↔ SatisfiesB4 fK ((α₀, μ₀), k₀))) ∧
    (SatisfiesB2 fK ((α₀, μ₀), k₀) →
      ∀ i j : Fin m, SatisfiesB5By gTilde (0, k₀) i j ↔ SatisfiesB5By fK ((α₀, μ₀), k₀) i j) ∧
    (SatisfiesB2 fK ((α₀, μ₀), k₀) →
      (SatisfiesB5 gTilde (0, k₀) ↔ SatisfiesB5 fK ((α₀, μ₀), k₀))) ∧
    (SatisfiesB1 gTilde (0, k₀) →
      (HasNondegenerateFoldAt gTilde (0, k₀) ↔ ¬ SatisfiesB2 fK ((α₀, μ₀), k₀)) ∧
      (∀ i : Fin m, HasUnfoldedFoldByAt gTilde (0, k₀) i ↔
        ¬ SatisfiesB2 fK ((α₀, μ₀), k₀) ∧ SatisfiesB3By fK ((α₀, μ₀), k₀) i) ∧
      (HasUnfoldedFoldAt gTilde (0, k₀) ↔
        ¬ SatisfiesB2 fK ((α₀, μ₀), k₀) ∧ SatisfiesB3 fK ((α₀, μ₀), k₀)) ∧
      (IsPotentialCuspPointAt gTilde (0, k₀) ↔ SatisfiesB2 fK ((α₀, μ₀), k₀)) ∧
      (HasNondegenerateCuspAt gTilde (0, k₀) ↔
        SatisfiesB2 fK ((α₀, μ₀), k₀) ∧ SatisfiesB4 fK ((α₀, μ₀), k₀)) ∧
      (∀ i j : Fin m, HasUnfoldedCuspByAt gTilde (0, k₀) i j ↔
        SatisfiesB2 fK ((α₀, μ₀), k₀) ∧ SatisfiesB4 fK ((α₀, μ₀), k₀) ∧
          SatisfiesB5By fK ((α₀, μ₀), k₀) i j) ∧
      (HasUnfoldedCuspAt gTilde (0, k₀) ↔
        SatisfiesB2 fK ((α₀, μ₀), k₀) ∧ SatisfiesB4 fK ((α₀, μ₀), k₀) ∧
          SatisfiesB5 fK ((α₀, μ₀), k₀))) := by
  intro x₀ gTilde fK
  have hB2 := lemB2 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0
  have hB3 := lemB3 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero
  have hB4 : SatisfiesB2 fK ((α₀, μ₀), k₀) →
      (SatisfiesB4 gTilde (0, k₀) ↔ SatisfiesB4 fK ((α₀, μ₀), k₀)) := fun h2 ↦
    lemB4 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 h2
  have hB5by : SatisfiesB2 fK ((α₀, μ₀), k₀) →
      ∀ i j : Fin m, SatisfiesB5By gTilde (0, k₀) i j ↔ SatisfiesB5By fK ((α₀, μ₀), k₀) i j :=
    fun h2 ↦ (lemB5 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 h2).1
  have hB5 : SatisfiesB2 fK ((α₀, μ₀), k₀) →
      (SatisfiesB5 gTilde (0, k₀) ↔ SatisfiesB5 fK ((α₀, μ₀), k₀)) := fun h2 ↦
    (lemB5 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0 h2).2
  have h0g := stoichRestrictedMap_zero_of_altEqBlockMap_zero hfac CS K hW hQ hG hα₀ hμ₀ hk₀ hzero
  exact ⟨hB2, hB3.1, hB3.2, hB4, hB5by, hB5, fun hB1 ↦
    foldcusp_part1 gTilde (0, k₀) fK ((α₀, μ₀), k₀) h0g hB1 hB2 hB3.1 hB3.2 hB4 hB5by hB5⟩

/-- Main Theorem `\label{foldcuspmain}` for square Euclidean `altEqMap`: transfers Conditions
B2–B5, part (1) fold/cusp characterization on `altEqMap`, and part (2) full fold/cusp
bifurcation equivalence between `stoichRestrictedMap` and `altEqMap` under simple degeneracy
(`SatisfiesB1`) of both maps. -/
theorem foldcuspmain_altEqMap (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (hdim : dW + dZ = dα + dQ) {z₀ : Fin (dα + dQ) → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : ((prodFinEquivL dα dQ).symm z₀).1 ∈ CS.domain)
    (hμ₀ : ((prodFinEquivL dα dQ).symm z₀).2 ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqMap CS W G Q Z K hdim (z₀, k₀) = 0)
    (hB0 : SatisfiesB0 (altEqMap CS W G Q Z K hdim) (z₀, k₀)) :
    let x₀ := equilibriumParam CS G Q ((prodFinEquivL dα dQ).symm z₀) k₀
    let gTilde := stoichRestrictedMap M x₀
    let fSq := altEqMap CS W G Q Z K hdim
    (SatisfiesB2 gTilde (0, k₀) ↔ SatisfiesB2 fSq (z₀, k₀)) ∧
    (∀ i : Fin m, SatisfiesB3By gTilde (0, k₀) i ↔ SatisfiesB3By fSq (z₀, k₀) i) ∧
    (SatisfiesB3 gTilde (0, k₀) ↔ SatisfiesB3 fSq (z₀, k₀)) ∧
    (SatisfiesB2 fSq (z₀, k₀) → (SatisfiesB4 gTilde (0, k₀) ↔ SatisfiesB4 fSq (z₀, k₀))) ∧
    (SatisfiesB2 fSq (z₀, k₀) →
      ∀ i j : Fin m, SatisfiesB5By gTilde (0, k₀) i j ↔ SatisfiesB5By fSq (z₀, k₀) i j) ∧
    (SatisfiesB2 fSq (z₀, k₀) → (SatisfiesB5 gTilde (0, k₀) ↔ SatisfiesB5 fSq (z₀, k₀))) ∧
    (SatisfiesB1 gTilde (0, k₀) →
      (HasNondegenerateFoldAt gTilde (0, k₀) ↔ ¬ SatisfiesB2 fSq (z₀, k₀)) ∧
      (∀ i : Fin m, HasUnfoldedFoldByAt gTilde (0, k₀) i ↔
        ¬ SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB3By fSq (z₀, k₀) i) ∧
      (HasUnfoldedFoldAt gTilde (0, k₀) ↔
        ¬ SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB3 fSq (z₀, k₀)) ∧
      (IsPotentialCuspPointAt gTilde (0, k₀) ↔ SatisfiesB2 fSq (z₀, k₀)) ∧
      (HasNondegenerateCuspAt gTilde (0, k₀) ↔
        SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB4 fSq (z₀, k₀)) ∧
      (∀ i j : Fin m, HasUnfoldedCuspByAt gTilde (0, k₀) i j ↔
        SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB4 fSq (z₀, k₀) ∧ SatisfiesB5By fSq (z₀, k₀) i j) ∧
      (HasUnfoldedCuspAt gTilde (0, k₀) ↔
        SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB4 fSq (z₀, k₀) ∧ SatisfiesB5 fSq (z₀, k₀))) ∧
    (SatisfiesB1 gTilde (0, k₀) → SatisfiesB1 fSq (z₀, k₀) →
      (HasNondegenerateFoldAt gTilde (0, k₀) ↔ HasNondegenerateFoldAt fSq (z₀, k₀)) ∧
      (∀ i : Fin m, HasUnfoldedFoldByAt gTilde (0, k₀) i ↔ HasUnfoldedFoldByAt fSq (z₀, k₀) i) ∧
      (HasUnfoldedFoldAt gTilde (0, k₀) ↔ HasUnfoldedFoldAt fSq (z₀, k₀)) ∧
      (IsPotentialCuspPointAt gTilde (0, k₀) ↔ IsPotentialCuspPointAt fSq (z₀, k₀)) ∧
      (HasNondegenerateCuspAt gTilde (0, k₀) ↔ HasNondegenerateCuspAt fSq (z₀, k₀)) ∧
      (∀ i j : Fin m,
        HasUnfoldedCuspByAt gTilde (0, k₀) i j ↔ HasUnfoldedCuspByAt fSq (z₀, k₀) i j) ∧
      (HasUnfoldedCuspAt gTilde (0, k₀) ↔ HasUnfoldedCuspAt fSq (z₀, k₀))) := by
  intro x₀ gTilde fSq
  have hB2 := lemB2_altEqMap hfac CS K hW hQ hG hZ hdim hα₀ hμ₀ hk₀ hzero hB0
  have hB3 := lemB3_altEqMap hfac CS K hW hQ hG hZ hdim hα₀ hμ₀ hk₀ hzero
  have hB4 : SatisfiesB2 fSq (z₀, k₀) →
      (SatisfiesB4 gTilde (0, k₀) ↔ SatisfiesB4 fSq (z₀, k₀)) := fun h2 ↦
    lemB4_altEqMap hfac CS K hW hQ hG hZ hdim hα₀ hμ₀ hk₀ hzero hB0 h2
  have hB5by : SatisfiesB2 fSq (z₀, k₀) →
      ∀ i j : Fin m, SatisfiesB5By gTilde (0, k₀) i j ↔ SatisfiesB5By fSq (z₀, k₀) i j :=
    fun h2 ↦ (lemB5_altEqMap hfac CS K hW hQ hG hZ hdim hα₀ hμ₀ hk₀ hzero hB0 h2).1
  have hB5 : SatisfiesB2 fSq (z₀, k₀) →
      (SatisfiesB5 gTilde (0, k₀) ↔ SatisfiesB5 fSq (z₀, k₀)) := fun h2 ↦
    (lemB5_altEqMap hfac CS K hW hQ hG hZ hdim hα₀ hμ₀ hk₀ hzero hB0 h2).2
  have h0g := stoichRestrictedMap_zero_of_altEqBlockMap_zero hfac CS K hW hQ hG hα₀ hμ₀ hk₀
    ((altEqMap_eq_zero_iff CS W G Q Z K hdim (z₀, k₀)).mp hzero)
  exact ⟨hB2, hB3.1, hB3.2, hB4, hB5by, hB5,
    fun hB1g ↦ foldcusp_part1 gTilde (0, k₀) fSq (z₀, k₀) h0g hB1g hB2 hB3.1 hB3.2 hB4 hB5by hB5,
    fun hB1g hB1f ↦ foldcusp_part2 gTilde (0, k₀) fSq (z₀, k₀)
      h0g hzero hB1g hB1f hB2 hB3.1 hB3.2 hB4 hB5by hB5⟩

/-- Paper-faithful Theorem `\label{foldcuspmain}` starting directly from `altEq_dim_eq` and
the canonical equilibrium `(α₀, μ₀, k₀)` with `z₀ = prodFinEquivL dα dQ (α₀, μ₀)`. -/
theorem foldcuspmain (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0 : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)) :
    let hdim := altEq_dim_eq CS hfac hW hQ hZ
    let x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
    let z₀ := prodFinEquivL dα dQ (α₀, μ₀)
    let gTilde := stoichRestrictedMap M x₀
    let fSq := altEqMap CS W G Q Z K hdim
    (SatisfiesB2 gTilde (0, k₀) ↔ SatisfiesB2 fSq (z₀, k₀)) ∧
    (∀ i : Fin m, SatisfiesB3By gTilde (0, k₀) i ↔ SatisfiesB3By fSq (z₀, k₀) i) ∧
    (SatisfiesB3 gTilde (0, k₀) ↔ SatisfiesB3 fSq (z₀, k₀)) ∧
    (SatisfiesB2 fSq (z₀, k₀) → (SatisfiesB4 gTilde (0, k₀) ↔ SatisfiesB4 fSq (z₀, k₀))) ∧
    (SatisfiesB2 fSq (z₀, k₀) →
      ∀ i j : Fin m, SatisfiesB5By gTilde (0, k₀) i j ↔ SatisfiesB5By fSq (z₀, k₀) i j) ∧
    (SatisfiesB2 fSq (z₀, k₀) → (SatisfiesB5 gTilde (0, k₀) ↔ SatisfiesB5 fSq (z₀, k₀))) ∧
    (SatisfiesB1 gTilde (0, k₀) →
      (HasNondegenerateFoldAt gTilde (0, k₀) ↔ ¬ SatisfiesB2 fSq (z₀, k₀)) ∧
      (∀ i : Fin m, HasUnfoldedFoldByAt gTilde (0, k₀) i ↔
        ¬ SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB3By fSq (z₀, k₀) i) ∧
      (HasUnfoldedFoldAt gTilde (0, k₀) ↔
        ¬ SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB3 fSq (z₀, k₀)) ∧
      (IsPotentialCuspPointAt gTilde (0, k₀) ↔ SatisfiesB2 fSq (z₀, k₀)) ∧
      (HasNondegenerateCuspAt gTilde (0, k₀) ↔
        SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB4 fSq (z₀, k₀)) ∧
      (∀ i j : Fin m, HasUnfoldedCuspByAt gTilde (0, k₀) i j ↔
        SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB4 fSq (z₀, k₀) ∧ SatisfiesB5By fSq (z₀, k₀) i j) ∧
      (HasUnfoldedCuspAt gTilde (0, k₀) ↔
        SatisfiesB2 fSq (z₀, k₀) ∧ SatisfiesB4 fSq (z₀, k₀) ∧ SatisfiesB5 fSq (z₀, k₀))) ∧
    (SatisfiesB1 gTilde (0, k₀) → SatisfiesB1 fSq (z₀, k₀) →
      (HasNondegenerateFoldAt gTilde (0, k₀) ↔ HasNondegenerateFoldAt fSq (z₀, k₀)) ∧
      (∀ i : Fin m, HasUnfoldedFoldByAt gTilde (0, k₀) i ↔ HasUnfoldedFoldByAt fSq (z₀, k₀) i) ∧
      (HasUnfoldedFoldAt gTilde (0, k₀) ↔ HasUnfoldedFoldAt fSq (z₀, k₀)) ∧
      (IsPotentialCuspPointAt gTilde (0, k₀) ↔ IsPotentialCuspPointAt fSq (z₀, k₀)) ∧
      (HasNondegenerateCuspAt gTilde (0, k₀) ↔ HasNondegenerateCuspAt fSq (z₀, k₀)) ∧
      (∀ i j : Fin m,
        HasUnfoldedCuspByAt gTilde (0, k₀) i j ↔ HasUnfoldedCuspByAt fSq (z₀, k₀) i j) ∧
      (HasUnfoldedCuspAt gTilde (0, k₀) ↔ HasUnfoldedCuspAt fSq (z₀, k₀))) := by
  intro hdim x₀ z₀ gTilde fSq
  have hα' : ((prodFinEquivL dα dQ).symm z₀).1 ∈ CS.domain := by
    simpa [z₀, ContinuousLinearEquiv.symm_apply_apply] using hα₀
  have hμ' : ((prodFinEquivL dα dQ).symm z₀).2 ∈ PosOrthant dQ := by
    simpa [z₀, ContinuousLinearEquiv.symm_apply_apply] using hμ₀
  have hzero' : altEqMap CS W G Q Z K hdim (z₀, k₀) = 0 :=
    (altEqMap_eq_zero_iff CS W G Q Z K hdim (z₀, k₀)).mpr
      (by simpa [z₀, ContinuousLinearEquiv.symm_apply_apply] using hzero)
  have hB0' : SatisfiesB0 fSq (z₀, k₀) :=
    (satisfiesB0_altEqMap_iff_altEqBlockMap CS W G Q Z K hdim z₀ k₀).mpr
      (by simpa [z₀, ContinuousLinearEquiv.symm_apply_apply] using hB0)
  simpa [x₀, z₀, gTilde, fSq, ContinuousLinearEquiv.symm_apply_apply] using
    foldcuspmain_altEqMap hfac CS K hW hQ hG hZ hdim hα' hμ' hk₀ hzero' hB0'

end FoldCuspMain

end Papers.arxiv_2609_07265
