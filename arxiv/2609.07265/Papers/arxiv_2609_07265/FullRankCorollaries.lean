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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_07265.MainTheorem
public import Papers.arxiv_2609_07265.NaturalCoordinates

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Full-Rank Network Bifurcation Corollaries

Formalization of Section 6.1 (*Full-rank networks*, Proposition `\label{propfull1}`) of Murad
Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual
equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `fullRankEquiv`, `fullRank_stoichRestrictedMap_satisfiesB2`,
  `fullRank_stoichRestrictedMap_fold_cusp`: full-rank bridge identifying `stoichRestrictedMap` at
  `(0, k₀)` with `massActionMap` at `(x₀, k₀)`.
- `propfull1_i`: full-rank $(n, m, n)$ networks factoring over a $p$-partition with $m \le n + p$
  forbid both nondegenerate and unfolded fold bifurcations.
- `satisfiesB2_of_affine`, `satisfiesB2_solvabilityMap_of_pair_rows`,
  `card_image_exponentMatrix_eq_ncard_range`, `propfull1_ii`, `propfull1_ii_ncard`: affine
  denominator-clearing lemma and Proposition `\label{propfull1}`(ii) for full-rank networks with
  $m > n + p$, at most $n + p$ distinct sources, and equal sources lying in the same block of
  $\mathcal{P}$.
- `propfull1_iii`, `propfull1`: unfolded cusp obstruction for $m \le n + p + 1$ and combined
  Proposition `\label{propfull1}`.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 6.1 (lines
  1135–1155), Proposition `\label{propfull1}`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

/-! ## Full-Rank Bridge Between `stoichRestrictedMap` and `massActionMap` -/

section FullRankBridge

section ShiftInvariance

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}

private lemma stateJac_shift (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k : Fin m → ℝ) :
    stateJac (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k) = stateJac f (x₀, k) := by
  rw [stateJac_def, stateJac_def]
  dsimp only
  rw [fderiv_comp_add_left (f := fun z ↦ f (z, k)) x₀, add_zero]

private lemma quadForm_shift (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ)
    (u v : E₁) :
    quadForm (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) u v =
      quadForm f (x₀, k₀) u v := by
  rw [quadForm_def, quadForm_def]
  dsimp only
  rw [iteratedFDeriv_comp_add_left (f := fun z ↦ f (z, k₀)) 2 x₀ 0, add_zero]

private lemma cubicForm_shift (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ)
    (u₁ u₂ u₃ : E₁) :
    cubicForm (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) u₁ u₂ u₃ =
      cubicForm f (x₀, k₀) u₁ u₂ u₃ := by
  rw [cubicForm_def, cubicForm_def]
  dsimp only
  rw [iteratedFDeriv_comp_add_left (f := fun z ↦ f (z, k₀)) 3 x₀ 0, add_zero]

omit [NormedSpace ℝ E₁] in
private lemma paramPartial_shift (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ)
    (i : Fin m) :
    paramPartial (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) i =
      paramPartial f (x₀, k₀) i := by
  simp [paramPartial_def, paramDeriv_def]

omit [NormedSpace ℝ E₁] in
private lemma dirParamDeriv_shift (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ)
    (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) i j K₁ K₂ =
      dirParamDeriv f (x₀, k₀) i j K₁ K₂ := by
  simp [dirParamDeriv_def, paramPartial_def, paramDeriv_def]

private lemma dirParamStateJac_shift (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ)
    (i j : Fin m) (K₁ K₂ : ℝ) (q : E₁) :
    dirParamStateJac (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) i j K₁ K₂ q =
      dirParamStateJac f (x₀, k₀) i j K₁ K₂ q := by
  have hfun : (fun k ↦ stateJac (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k) q) =
      fun k ↦ stateJac f (x₀, k) q := funext fun k ↦ by rw [stateJac_shift]
  simp [dirParamStateJac_def, hfun]

private lemma shift_satisfiesB0 (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ) :
    SatisfiesB0 (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      SatisfiesB0 f (x₀, k₀) := by
  rw [satisfiesB0_iff, satisfiesB0_iff, stateJac_shift]

private lemma shift_satisfiesB2 (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ) :
    SatisfiesB2 (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      SatisfiesB2 f (x₀, k₀) := by
  rw [satisfiesB2_iff, satisfiesB2_iff, stateJac_shift]
  simp only [quadForm_shift]

private lemma shift_satisfiesB3 (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ) :
    SatisfiesB3 (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      SatisfiesB3 f (x₀, k₀) := by
  simp [satisfiesB3_iff, satisfiesB3By_iff, stateJac_shift, paramPartial_shift]

private lemma shift_satisfiesB4 (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ) :
    SatisfiesB4 (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      SatisfiesB4 f (x₀, k₀) := by
  rw [satisfiesB4_iff, satisfiesB4_iff, stateJac_shift]
  simp only [quadForm_shift, cubicForm_shift]

private lemma shift_satisfiesB5 (f : E₁ × (Fin m → ℝ) → E₂) (x₀ : E₁) (k₀ : Fin m → ℝ) :
    SatisfiesB5 (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      SatisfiesB5 f (x₀, k₀) := by
  rw [satisfiesB5_iff, satisfiesB5_iff]
  simp only [satisfiesB5By_iff, stateJac_shift, quadForm_shift, dirParamDeriv_shift,
    dirParamStateJac_shift]

private lemma shift_fold_cusp [FiniteDimensional ℝ E₁]
    (f : E₁ × (Fin m → ℝ) → E₁) (x₀ : E₁) (k₀ : Fin m → ℝ) :
    (SatisfiesB1 (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
        SatisfiesB1 f (x₀, k₀)) ∧
      (HasNondegenerateFoldAt (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
        HasNondegenerateFoldAt f (x₀, k₀)) ∧
      (HasUnfoldedFoldAt (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
        HasUnfoldedFoldAt f (x₀, k₀)) ∧
      (HasNondegenerateCuspAt (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
        HasNondegenerateCuspAt f (x₀, k₀)) ∧
      (HasUnfoldedCuspAt (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
        HasUnfoldedCuspAt f (x₀, k₀)) := by
  have h0 : f (x₀ + 0, k₀) = f (x₀, k₀) := by rw [add_zero]
  have hB1 : SatisfiesB1 (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      SatisfiesB1 f (x₀, k₀) := by rw [satisfiesB1_iff, satisfiesB1_iff, stateJac_shift]
  have hB2 := shift_satisfiesB2 f x₀ k₀
  have hB3 := shift_satisfiesB3 f x₀ k₀
  have hB4 := shift_satisfiesB4 f x₀ k₀
  have hB5 := shift_satisfiesB5 f x₀ k₀
  have hFold : HasNondegenerateFoldAt (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      HasNondegenerateFoldAt f (x₀, k₀) := by
    rw [hasNondegenerateFoldAt_iff, hasNondegenerateFoldAt_iff, h0, hB1, hB2]
  have hUFold : HasUnfoldedFoldAt (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      HasUnfoldedFoldAt f (x₀, k₀) := by
    rw [hasUnfoldedFoldAt_iff, hasUnfoldedFoldAt_iff, hFold, hB3]
  have hCusp : HasNondegenerateCuspAt (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      HasNondegenerateCuspAt f (x₀, k₀) := by
    rw [hasNondegenerateCuspAt_iff, hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff,
      isPotentialCuspPointAt_iff, h0, hB1, hB2, hB4]
  have hUCusp : HasUnfoldedCuspAt (fun p : E₁ × (Fin m → ℝ) ↦ f (x₀ + p.1, p.2)) (0, k₀) ↔
      HasUnfoldedCuspAt f (x₀, k₀) := by
    rw [hasUnfoldedCuspAt_iff, hasUnfoldedCuspAt_iff, hCusp, hB5]
  exact ⟨hB1, hFold, hUFold, hCusp, hUCusp⟩

end ShiftInvariance

variable {n m : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}

/-- Canonical continuous linear equivalence `M.stoichiometricSubspace ℝ ≃L[ℝ] (Fin n → ℝ)` for
a full-rank mass-action network. -/
def fullRankEquiv (hfull : IsFullRankNetwork M) :
    M.stoichiometricSubspace ℝ ≃L[ℝ] (Fin n → ℝ) :=
  ((LinearEquiv.ofEq (M.stoichiometricSubspace ℝ) ⊤
    ((isFullRankNetwork_iff_stoichiometricSubspace_eq_top M).mp hfull)).trans
      Submodule.topEquiv).toContinuousLinearEquiv

/-- Forward evaluation of `fullRankEquiv`: coercion to `Fin n → ℝ`. -/
@[simp] theorem fullRankEquiv_apply (hfull : IsFullRankNetwork M)
    (u : M.stoichiometricSubspace ℝ) : fullRankEquiv hfull u = (u : Fin n → ℝ) := by rfl

/-- Coercion of `(fullRankEquiv hfull).symm x` to `Fin n → ℝ` equals `x`. -/
@[simp] theorem coe_fullRankEquiv_symm (hfull : IsFullRankNetwork M) (x : Fin n → ℝ) :
    ((fullRankEquiv hfull).symm x : Fin n → ℝ) = x := by rfl

private lemma stoichRestrictedMap_eq_fullRankEquiv_conj (hfull : IsFullRankNetwork M)
    (x₀ : Fin n → ℝ) (p : M.stoichiometricSubspace ℝ × (Fin m → ℝ)) :
    stoichRestrictedMap M x₀ p =
      (fullRankEquiv hfull).symm
        (massActionMap M (x₀ + fullRankEquiv hfull p.1, p.2)) := by
  ext i
  rw [coe_stoichRestrictedMap, coe_fullRankEquiv_symm, fullRankEquiv_apply]

/-- Condition B2 equivalence between `stoichRestrictedMap M x₀` at `(0, k₀)` and
`massActionMap M` at `(x₀, k₀)` for a full-rank network. -/
theorem fullRank_stoichRestrictedMap_satisfiesB2 (hfull : IsFullRankNetwork M)
    (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) :
    SatisfiesB2 (stoichRestrictedMap M x₀) (0, k₀) ↔
      SatisfiesB2 (massActionMap M) (x₀, k₀) := by
  let e := fullRankEquiv hfull
  let fShift : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ := fun p ↦ massActionMap M (x₀ + p.1, p.2)
  have heq : ∀ᶠ p in 𝓝 ((0 : M.stoichiometricSubspace ℝ), k₀),
      stoichRestrictedMap M x₀ p = e.symm (fShift (e p.1, p.2)) :=
    Eventually.of_forall (stoichRestrictedMap_eq_fullRankEquiv_conj hfull x₀)
  have he0 : e (0 : M.stoichiometricSubspace ℝ) = 0 := map_zero e
  exact ((clmEquiv_satisfiesB2 (e₁ := e) (e₂ := e.symm) heq).trans
    (by rw [he0])).trans (shift_satisfiesB2 (massActionMap M) x₀ k₀)

/-- Full equivalence of Conditions B0 and B1 and nondegenerate/unfolded fold and cusp bifurcation
predicates between `stoichRestrictedMap M x₀` at `(0, k₀)` and `massActionMap M` at `(x₀, k₀)`
for a full-rank network. -/
theorem fullRank_stoichRestrictedMap_fold_cusp (hfull : IsFullRankNetwork M)
    (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) :
    (SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀) ↔
        SatisfiesB0 (massActionMap M) (x₀, k₀)) ∧
      (SatisfiesB1 (stoichRestrictedMap M x₀) (0, k₀) ↔
        SatisfiesB1 (massActionMap M) (x₀, k₀)) ∧
      (HasNondegenerateFoldAt (stoichRestrictedMap M x₀) (0, k₀) ↔
        HasNondegenerateFoldAt (massActionMap M) (x₀, k₀)) ∧
      (HasUnfoldedFoldAt (stoichRestrictedMap M x₀) (0, k₀) ↔
        HasUnfoldedFoldAt (massActionMap M) (x₀, k₀)) ∧
      (HasNondegenerateCuspAt (stoichRestrictedMap M x₀) (0, k₀) ↔
        HasNondegenerateCuspAt (massActionMap M) (x₀, k₀)) ∧
      (HasUnfoldedCuspAt (stoichRestrictedMap M x₀) (0, k₀) ↔
        HasUnfoldedCuspAt (massActionMap M) (x₀, k₀)) := by
  let e := fullRankEquiv hfull
  let fShift : (Fin n → ℝ) × (Fin m → ℝ) → Fin n → ℝ := fun p ↦ massActionMap M (x₀ + p.1, p.2)
  have heq : ∀ᶠ p in 𝓝 ((0 : M.stoichiometricSubspace ℝ), k₀),
      stoichRestrictedMap M x₀ p = e.symm (fShift (e p.1, p.2)) :=
    Eventually.of_forall (stoichRestrictedMap_eq_fullRankEquiv_conj hfull x₀)
  have he0 : e (0 : M.stoichiometricSubspace ℝ) = 0 := map_zero e
  have hB0 : SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀) ↔
      SatisfiesB0 (massActionMap M) (x₀, k₀) :=
    ((clmEquiv_satisfiesB0 (e₁ := e) (e₂ := e.symm) heq).trans
      (by rw [he0])).trans (shift_satisfiesB0 (massActionMap M) x₀ k₀)
  have hB1 : SatisfiesB1 (stoichRestrictedMap M x₀) (0, k₀) ↔
      SatisfiesB1 (massActionMap M) (x₀, k₀) :=
    ((clmConj_satisfiesB1 (e := e) heq).trans
      (by rw [he0])).trans (shift_fold_cusp (massActionMap M) x₀ k₀).1
  have hfc := clmConj_fold_cusp (e := e) heq
  have hsh := shift_fold_cusp (massActionMap M) x₀ k₀
  refine ⟨hB0, hB1, ?_, ?_, ?_, ?_⟩
  · exact (hfc.1.trans (by rw [he0])).trans hsh.2.1
  · exact (hfc.2.2.1.trans (by rw [he0])).trans hsh.2.2.1
  · exact (hfc.2.2.2.2.1.trans (by rw [he0])).trans hsh.2.2.2.1
  · exact (hfc.2.2.2.2.2.2.trans (by rw [he0])).trans hsh.2.2.2.2

end FullRankBridge

/-! ## Proposition `\label{propfull1}`(i): Fold Obstruction for $m \le n + p$ -/

section PropFull1PartI

/-- **Proposition `\label{propfull1}`(i)**: any full-rank $(n, m, n)$ mass-action network
factoring over a $p$-partition $\mathcal{P}$ with $m \le n + p$ forbids both nondegenerate and
unfolded fold bifurcations at every positive state and rate vector. -/
theorem propfull1_i {n m p : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P) (hm : m ≤ n + p)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasNondegenerateFoldAt (massActionMap M) (x₀, k₀) ∧
      ¬ HasUnfoldedFoldAt (massActionMap M) (x₀, k₀) := by
  have hnot : ¬ HasNondegenerateFoldAt (massActionMap M) (x₀, k₀) := by
    by_cases hover : IsPOverdetermined M P
    · exact (not_hasNondegenerateFold_and_cusp_of_isPOverdetermined hfac hover hx₀ k₀).1
    · intro hfold
      obtain ⟨heq, hB1, -⟩ := hasNondegenerateFoldAt_iff.mp hfold
      have hr : M.stoichiometricRank ℝ = n := (isFullRankNetwork_iff M).mp hfull
      have hsr_ge : n ≤ sourceRank M P := by
        have h := (isPOverdetermined_iff M P).not.mp hover
        omega
      have hsr : sourceRank M P = n := le_antisymm (sourceRank_le_species M P) hsr_ge
      have hle : n + p ≤ m := hsr ▸ sourceRank_add_le_reactions M P
      have hind : IsPIndependentSources M P := isPIndependentSources_iff.mpr (by omega)
      have hcone : (posFluxCone M).Nonempty := ⟨_, equilibriumFlux_mem_posFluxCone hx₀ hk₀ heq⟩
      obtain ⟨CS, -⟩ := exists_fluxCrossSection hfac hcone
      obtain ⟨W, hW⟩ := exists_isSolvabilityMatrix M P
      obtain ⟨Q, hQ⟩ := exists_isSourceKernelMatrix M P
      obtain ⟨G, hG⟩ := exists_isAugGenInverse M P
      obtain ⟨Z, hZ⟩ := exists_isConservationMatrix M
      let K : Fin (n - M.stoichiometricRank ℝ) → ℝ := Z *ᵥ x₀
      obtain ⟨⟨hα₀, hμ₀⟩, hzero, hFx⟩ := equilibriumParamInv_rightInv hfac CS K hW hQ hG hk₀
        ((mem_posStoichClass_iff Z K x₀).mpr ⟨hx₀, rfl⟩) heq
      have hB0_res : SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀) :=
        (fullRank_stoichRestrictedMap_fold_cusp hfull x₀ k₀).1.mpr hB1.satisfiesB0
      rw [← hFx] at hB0_res
      have hB0_alt :=
        (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀
          hzero).mp hB0_res
      exact (not_satisfiesB0_altEqBlockMap_of_isPIndependentSources_of_isFullRankNetwork
        hfac CS G K hW hQ hZ hind hfull _).2.2.2.2 hB0_alt
  exact ⟨hnot, fun h ↦ hnot (hasUnfoldedFoldAt_iff.mp h).1⟩

end PropFull1PartI

/-! ## Proposition `\label{propfull1}`(ii): Affine Solvability and Fold Obstruction -/

section PropFull1PartII

/-- Any map whose state slice at `β₀` is affine satisfies Condition B2 automatically (its
second state Taylor form `quadForm` vanishes identically). -/
theorem satisfiesB2_of_affine {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m : ℕ}
    {f : E₁ × (Fin m → ℝ) → E₂} {y₀ : E₁} {β₀ : Fin m → ℝ}
    (haff : ∃ (c : E₂) (L : E₁ →L[ℝ] E₂), ∀ y : E₁, f (y, β₀) = c + L y) :
    SatisfiesB2 f (y₀, β₀) := by
  obtain ⟨c, L, hL⟩ := haff
  have hfun : (fun y ↦ f (y, β₀)) = fun y ↦ c + L y := funext hL
  have hfd : fderiv ℝ (fun y ↦ f (y, β₀)) = fun _ ↦ L := by
    ext1 y
    rw [hfun]
    exact (L.hasFDerivAt.const_add c).fderiv
  rw [satisfiesB2_iff]
  intro q _ _
  rw [quadForm_eq_fderiv_fderiv, hfd, fderiv_const_apply, zero_apply, zero_apply]
  exact Submodule.zero_mem _

private lemma vecMatPow_row_single_sub_single {d m : ℕ} {W : Matrix (Fin d) (Fin m) ℝ}
    {rep nonrep : Fin d → Fin m}
    (hW : ∀ r, W r = Pi.single (nonrep r) (1 : ℝ) - Pi.single (rep r) 1)
    {x : Fin m → ℝ} (hx : x ∈ PosOrthant m) (r : Fin d) :
    vecMatPow x W r = x (nonrep r) / x (rep r) := by
  rw [vecMatPow_apply, powerLawMonomial_eq_exp_sum_log (W r) (mem_posOrthant_iff.mp hx)]
  have hsum : ∑ j : Fin m, W r j * Real.log (x j) =
      Real.log (x (nonrep r)) - Real.log (x (rep r)) := by
    simp_rw [hW r, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [ite_true]
  rw [hsum, Real.exp_sub, Real.exp_log (mem_posOrthant_iff.mp hx (nonrep r)),
    Real.exp_log (mem_posOrthant_iff.mp hx (rep r))]

/-- Affine denominator-clearing helper for `solvabilityMap`: when every row of `W` is a
difference of two reaction basis vectors $e_{\mathrm{nonrep}(r)} - e_{\mathrm{rep}(r)}$, clearing
denominators by $D_{h(\alpha)_{\mathrm{rep}} \circ \kappa_{\mathrm{rep}}}$ turns
`solvabilityMap CS W` into an affine-in-$\alpha$ map, forcing Condition B2 at any zero
`(α₀, k₀) ∈ CS.domain × PosOrthant m`. -/
theorem satisfiesB2_solvabilityMap_of_pair_rows {n m p dα dW : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (CS : FluxCrossSection M P dα) {W : Matrix (Fin dW) (Fin m) ℝ}
    (rep nonrep : Fin dW → Fin m)
    (hW : ∀ r, W r = Pi.single (nonrep r) (1 : ℝ) - Pi.single (rep r) 1)
    {α₀ : Fin dα → ℝ} {k₀ : Fin m → ℝ} (hα₀ : α₀ ∈ CS.domain) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv0 : solvabilityMap CS W (α₀, k₀) = 0) :
    SatisfiesB2 (solvabilityMap CS W) (α₀, k₀) := by
  let f_lin : (Fin dα → ℝ) × (Fin m → ℝ) → Fin dW → ℝ := fun p r ↦
    p.2 (rep r) * CS.toFun p.1 (nonrep r) - CS.toFun p.1 (rep r) * p.2 (nonrep r)
  let E_diag : Fin dW → (Fin dW → ℝ) →L[ℝ] (Fin dW → ℝ) := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin dW ↦ ℝ) r).smulRight (Pi.single r 1)
  let diagCLM : (Fin dW → ℝ) →L[ℝ] ((Fin dW → ℝ) →L[ℝ] (Fin dW → ℝ)) :=
    ∑ r : Fin dW,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin dW ↦ ℝ) r).smulRight (E_diag r)
  let M_pre : (Fin dα → ℝ) × (Fin m → ℝ) → (Fin dW → ℝ) →L[ℝ] (Fin dW → ℝ) := fun p ↦
    diagCLM (fun r ↦ CS.toFun p.1 (rep r) * p.2 (rep r))
  have hM_apply (p : (Fin dα → ℝ) × (Fin m → ℝ)) (u : Fin dW → ℝ) (s : Fin dW) :
      M_pre p u s = (CS.toFun p.1 (rep s) * p.2 (rep s)) * u s := by
    simp only [M_pre, diagCLM, E_diag, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single s]
    · simp
    · intro r _ hrs; simp [Pi.single_eq_of_ne (Ne.symm hrs)]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have heq : ∀ᶠ p in 𝓝 (α₀, k₀), f_lin p = M_pre p (solvabilityMap CS W p) := by
    filter_upwards [(CS.isOpen_domain.prod (isOpen_posOrthant m)).mem_nhds ⟨hα₀, hk₀⟩] with p hp
    have hc_pos : CS.toFun p.1 ∈ PosOrthant m := CS.toFun_mem_posOrthant hp.1
    ext r
    rw [hM_apply, solvabilityMap_apply, vecMatPow_row_single_sub_single hW hc_pos r,
      vecMatPow_row_single_sub_single hW hp.2 r]
    have hcr := posOrthant_ne_zero hc_pos (rep r)
    have hkr := posOrthant_ne_zero hp.2 (rep r)
    change p.2 (rep r) * CS.toFun p.1 (nonrep r) - CS.toFun p.1 (rep r) * p.2 (nonrep r) = _
    field_simp
  let d : Fin dW → ℝ := fun r ↦ CS.toFun α₀ (rep r) * k₀ (rep r)
  have hd : ∀ r, d r ≠ 0 := fun r ↦
    mul_ne_zero (posOrthant_ne_zero (CS.toFun_mem_posOrthant hα₀) (rep r))
      (posOrthant_ne_zero hk₀ (rep r))
  let eM : (Fin dW → ℝ) ≃L[ℝ] (Fin dW → ℝ) :=
    { toFun := fun u r ↦ d r * u r
      invFun := fun v r ↦ (d r)⁻¹ * v r
      map_add' := fun u v ↦ by ext r; simp [mul_add]
      map_smul' := fun c u ↦ by ext r; simp [mul_left_comm]
      left_inv := fun u ↦ by ext r; simp [inv_mul_cancel_left₀ (hd r)]
      right_inv := fun v ↦ by ext r; simp [mul_inv_cancel_left₀ (hd r)]
      continuous_toFun := continuous_pi fun r ↦ continuous_const.mul (continuous_apply r)
      continuous_invFun := continuous_pi fun r ↦ continuous_const.mul (continuous_apply r) }
  have heM : eM.toContinuousLinearMap = M_pre (α₀, k₀) := by
    ext u r
    change d r * u r = M_pre (α₀, k₀) u r
    rw [hM_apply]
  have hf_cd : ContDiffAt ℝ 2 (solvabilityMap CS W) (α₀, k₀) :=
    (contDiffAt_solvabilityMap CS W hα₀ hk₀).of_le (by norm_num)
  have hM_cd_all : ContDiff ℝ (⊤ : ℕ∞) M_pre := by
    refine (diagCLM.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_pi.mpr fun r ↦ ?_)
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin dα → ℝ) × (Fin m → ℝ) ↦ CS.toFun p.1 (rep r)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) (rep r)).contDiff
        (n := (⊤ : ℕ∞))).comp (CS.contDiff_toFun.comp (contDiff_fst (n := (⊤ : ℕ∞))))
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin dα → ℝ) × (Fin m → ℝ) ↦ p.2 (rep r)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) (rep r)).contDiff
        (n := (⊤ : ℕ∞))).comp (contDiff_snd (n := (⊤ : ℕ∞)))
    exact h1.mul h2
  have hM_cd : ContDiffAt ℝ 2 M_pre (α₀, k₀) := hM_cd_all.contDiffAt.of_le (by norm_num)
  have hB2_lin : SatisfiesB2 f_lin (α₀, k₀) := by
    let c : Fin dW → ℝ := fun r ↦
      k₀ (rep r) * CS.basePoint (nonrep r) - CS.basePoint (rep r) * k₀ (nonrep r)
    let L : (Fin dα → ℝ) →L[ℝ] (Fin dW → ℝ) := ContinuousLinearMap.pi fun r ↦
      k₀ (rep r) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) (nonrep r)).comp
          CS.linPart) -
      k₀ (nonrep r) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) (rep r)).comp CS.linPart)
    refine satisfiesB2_of_affine ⟨c, L, fun α ↦ ?_⟩
    ext r
    simp only [f_lin, CS.toFun_def, Pi.add_apply, c, L, ContinuousLinearMap.pi_apply,
      sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    ring
  exact (prefactorSlice_satisfiesB2 heq hsolv0 heM hf_cd hM_cd).mpr hB2_lin

/-- Equivalence between `Finset`-based distinct source count on `exponentMatrix M` and
`Set.ncard (Set.range (exponentMatrixReal M))`. -/
theorem card_image_exponentMatrix_eq_ncard_range {n m : ℕ} {κ R : Type*}
    (M : MassActionNetwork (Fin n) κ (Fin m) R) :
    (Finset.univ.image (fun j : Fin m ↦ exponentMatrix M j)).card =
      Set.ncard (Set.range (exponentMatrixReal M)) := by
  let S : Finset (Fin n → ℕ) := Finset.univ.image (fun j : Fin m ↦ exponentMatrix M j)
  let S' : Finset (Fin n → ℝ) := Finset.univ.image (fun j : Fin m ↦ exponentMatrixReal M j)
  have hS'_range : (S' : Set (Fin n → ℝ)) = Set.range (exponentMatrixReal M) := by
    simp [S', Set.image_univ]
  have hcast_inj : Function.Injective (fun (v : Fin n → ℕ) (i : Fin n) ↦ (v i : ℝ)) :=
    fun u v huv ↦ funext fun i ↦ Nat.cast_injective (congrFun huv i)
  have hrow (j : Fin m) : exponentMatrixReal M j = fun i ↦ (exponentMatrix M j i : ℝ) := by
    ext i; simp
  have hS'_eq : S' = S.image (fun (v : Fin n → ℕ) (i : Fin n) ↦ (v i : ℝ)) := by
    ext row; simp [S, S', hrow]
  rw [← hS'_range, Set.ncard_coe_finset, hS'_eq, Finset.card_image_of_injective S hcast_inj]

private lemma exists_pair_solvabilityMatrix {n m p : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfull : IsFullRankNetwork M) (hover : ¬ IsPOverdetermined M P) (hm0 : 0 < m)
    (hsrc : (Finset.univ.image (fun j : Fin m ↦ exponentMatrix M j)).card ≤ n + p)
    (hsame : ∀ i j : Fin m, exponentMatrix M i = exponentMatrix M j → P.blockOf i = P.blockOf j) :
    ∃ (rep nonrep : Fin (m - (n + p)) → Fin m)
      (W₀ : Matrix (Fin (m - (n + p))) (Fin m) ℝ),
      (∀ r, rep r ≠ nonrep r) ∧
      (∀ r, W₀ r = Pi.single (nonrep r) (1 : ℝ) - Pi.single (rep r) 1) ∧
      IsSolvabilityMatrix M P W₀ := by
  classical
  have hr : M.stoichiometricRank ℝ = n := (isFullRankNetwork_iff M).mp hfull
  have hsr_ge : n ≤ sourceRank M P := by
    have h := (isPOverdetermined_iff M P).not.mp hover
    omega
  have hsr : sourceRank M P = n := le_antisymm (sourceRank_le_species M P) hsr_ge
  have hrank : (augSourceMatrix M P).rank = n + p := by
    rw [← sourceRank_add_eq M P, hsr]
  have hrow_eq_iff : ∀ i j : Fin m,
      augSourceMatrix M P i = augSourceMatrix M P j ↔ exponentMatrix M i = exponentMatrix M j :=
    fun i j ↦ ⟨fun hij ↦ funext fun k ↦ Nat.cast_injective <| by
        have hk := congrFun hij (Sum.inl k)
        rw [augSourceMatrix_def, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inl,
          exponentMatrixReal_def, Matrix.map_apply, Matrix.map_apply] at hk
        exact hk,
      fun hij ↦ by
        have hblk : P.blockOf i = P.blockOf j := hsame i j hij
        ext (k | b)
        · rw [augSourceMatrix_def, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inl,
            exponentMatrixReal_def, Matrix.map_apply, Matrix.map_apply, hij]
        · simp [augSourceMatrix_def, P.mem_blocks_iff_blockOf_eq, hblk]⟩
  let S_exp : Finset (Fin n → ℕ) := Finset.univ.image (fun j : Fin m ↦ exponentMatrix M j)
  let R_aug : Finset (Fin n ⊕ Fin p → ℝ) :=
    Finset.univ.image (fun j : Fin m ↦ augSourceMatrix M P j)
  have hR_le : R_aug.card ≤ n + p := by
    have himg : R_aug.card ≤ S_exp.card := by
      have hex : ∀ row ∈ R_aug, ∃ exp ∈ S_exp,
          ∀ j : Fin m, augSourceMatrix M P j = row ↔ exponentMatrix M j = exp := by
        intro row hrow
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hrow
        refine ⟨exponentMatrix M j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, fun k ↦ ?_⟩
        rw [← hj]; exact hrow_eq_iff k j
      choose toExp htoExp using hex
      refine Finset.card_le_card_of_injOn (fun row ↦ if h : row ∈ R_aug then toExp row h else 0)
        (fun row hrow ↦ by
          dsimp only
          split_ifs with hmem
          · exact Finset.mem_coe.mpr (htoExp row hmem).1
          · exact absurd (Finset.mem_coe.mp hrow) hmem)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
      dsimp only at heq
      split_ifs at heq with hm₁ hm₂
      · obtain ⟨j₁, -, hj₁⟩ := Finset.mem_image.mp hm₁
        have h1 : exponentMatrix M j₁ = toExp r₁ hm₁ := ((htoExp r₁ hm₁).2 j₁).mp hj₁
        have h2 : augSourceMatrix M P j₁ = r₂ := ((htoExp r₂ hm₂).2 j₁).mpr (h1.trans heq)
        exact hj₁.symm.trans h2
      · exact absurd (Finset.mem_coe.mp hr₂) hm₂
      · exact absurd (Finset.mem_coe.mp hr₁) hm₁
      · exact absurd (Finset.mem_coe.mp hr₁) hm₁
    exact himg.trans hsrc
  have hR_ge : n + p ≤ R_aug.card := by
    have hr_span : (augSourceMatrix M P).rank =
        Module.finrank ℝ (Submodule.span ℝ (R_aug : Set (Fin n ⊕ Fin p → ℝ))) := by
      rw [Matrix.rank_eq_finrank_span_row]
      have hrange : Set.range (augSourceMatrix M P).row = (R_aug : Set (Fin n ⊕ Fin p → ℝ)) := by
        ext row; rw [Set.mem_range]; simp [R_aug, Matrix.row]
      rw [hrange]
    have hle := finrank_span_le_card (R := ℝ) (R_aug : Set (Fin n ⊕ Fin p → ℝ))
    simp only [Finset.toFinset_coe] at hle
    omega
  have hR_card : R_aug.card = n + p := le_antisymm hR_le hR_ge
  let j0 : Fin m := ⟨0, hm0⟩
  let repRow : (Fin n ⊕ Fin p → ℝ) → Fin m := fun row ↦
    if h : ∃ j : Fin m, augSourceMatrix M P j = row then h.choose else j0
  let reps : Finset (Fin m) := R_aug.image repRow
  have hrepRow_inj : Set.InjOn repRow (R_aug : Set (Fin n ⊕ Fin p → ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨j₁, hj₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr₁)
    obtain ⟨j₂, hj₂⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr₂)
    dsimp only [repRow] at heq
    split_ifs at heq with hex₁ hex₂
    · calc r₁ = augSourceMatrix M P hex₁.choose := hex₁.choose_spec.symm
        _ = augSourceMatrix M P hex₂.choose := by rw [heq]
        _ = r₂ := hex₂.choose_spec
    · exact absurd ⟨j₂, hj₂.2⟩ hex₂
    · exact absurd ⟨j₁, hj₁.2⟩ hex₁
    · exact absurd ⟨j₁, hj₁.2⟩ hex₁
  have hreps_card : reps.card = n + p := by
    rw [Finset.card_image_of_injOn hrepRow_inj, hR_card]
  have hsdiff_card : (Finset.univ \ reps).card = m - (n + p) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hreps_card]
  let eNonrep : Fin (m - (n + p)) ≃ ↥(Finset.univ \ reps) :=
    (Finset.equivFinOfCardEq hsdiff_card).symm
  let nonrep : Fin (m - (n + p)) → Fin m := fun r ↦ (eNonrep r).1
  let rep : Fin (m - (n + p)) → Fin m := fun r ↦ repRow (augSourceMatrix M P (nonrep r))
  have hnonrep_inj : Function.Injective nonrep := Subtype.val_injective.comp eNonrep.injective
  have hnonrep_notMem : ∀ r, nonrep r ∉ reps := fun r ↦
    (Finset.mem_sdiff.mp (eNonrep r).2).2
  have hrep_mem : ∀ r, rep r ∈ reps := fun r ↦
    Finset.mem_image.mpr ⟨augSourceMatrix M P (nonrep r),
      Finset.mem_image.mpr ⟨nonrep r, Finset.mem_univ _, rfl⟩, rfl⟩
  have hrep_ne : ∀ r, rep r ≠ nonrep r := fun r h ↦ hnonrep_notMem r (h ▸ hrep_mem r)
  have hrep_row_eq : ∀ r, augSourceMatrix M P (rep r) = augSourceMatrix M P (nonrep r) := by
    intro r
    dsimp only [rep, repRow]
    split_ifs with hex
    · exact hex.choose_spec
    · exact absurd ⟨nonrep r, rfl⟩ hex
  let W₀ : Matrix (Fin (m - (n + p))) (Fin m) ℝ :=
    Matrix.of fun r ↦ Pi.single (nonrep r) (1 : ℝ) - Pi.single (rep r) 1
  have hW₀_row : ∀ r, W₀ r = Pi.single (nonrep r) (1 : ℝ) - Pi.single (rep r) 1 := fun _ ↦ rfl
  have hW₀_eval_self (r : Fin (m - (n + p))) : W₀ r (nonrep r) = 1 := by
    simp [hW₀_row, (hrep_ne r).symm]
  have hW₀_eval_ne {r s : Fin (m - (n + p))} (hrs : r ≠ s) : W₀ r (nonrep s) = 0 := by
    have h1 : nonrep s ≠ nonrep r := fun h ↦ hrs (hnonrep_inj h).symm
    have h2 : nonrep s ≠ rep r := fun h ↦ hnonrep_notMem s (h ▸ hrep_mem r)
    simp [hW₀_row, h1, h2]
  have hli : LinearIndependent ℝ W₀ := by
    change LinearIndependent ℝ (fun r ↦ W₀ r)
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hs := congrFun hc (nonrep s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single s] at hs
    · simpa [hW₀_eval_self s] using hs
    · intro r _ hrs; simp [hW₀_eval_ne hrs]
    · intro hs'; exact absurd (Finset.mem_univ s) hs'
  have hker_le : Submodule.span ℝ (Set.range W₀) ≤
      LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext col
    change ((augSourceMatrix M P)ᵀ *ᵥ W₀ r) col = 0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hW₀_row, Pi.sub_apply,
      mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hrep_row_eq r, sub_self]
  have hker_dim : Module.finrank ℝ (LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin) =
      m - (n + p) := by
    have hrn := (augSourceMatrix M P)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Matrix.rank_transpose, hrank, Module.finrank_fin_fun] at hrn
    omega
  have hspan_eq : Submodule.span ℝ (Set.range W₀) =
      LinearMap.ker (augSourceMatrix M P)ᵀ.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hker_le
      (by rw [finrank_span_eq_card hli, Fintype.card_fin, hker_dim])
  exact ⟨rep, nonrep, W₀, hrep_ne, hW₀_row, (isSolvabilityMatrix_iff M P).mpr ⟨hli, hspan_eq⟩⟩

private lemma satisfiesB2_altEqBlockMap_of_solvabilityMap {n m p dα dW dQ dZ : ℕ}
    {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)
    (hdQ : dQ = 0) (hdZ : dZ = 0) (α₀ : Fin dα → ℝ) (μ₀ : Fin dQ → ℝ) (k₀ : Fin m → ℝ) :
    SatisfiesB2 (solvabilityMap CS W) (α₀, k₀) ↔
      SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) := by
  subst hdQ; subst hdZ
  let e₁ : ((Fin dα → ℝ) × (Fin 0 → ℝ)) ≃L[ℝ] (Fin dα → ℝ) :=
    { toFun := Prod.fst
      invFun := fun α ↦ (α, 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨_, μ⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 μ)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const }
  let e₂ : (Fin dW → ℝ) ≃L[ℝ] ((Fin dW → ℝ) × (Fin 0 → ℝ)) :=
    { toFun := fun w ↦ (w, 0)
      invFun := Prod.fst
      map_add' := fun _ _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      map_smul' := fun _ _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, z⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 z)
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  have heq : ∀ᶠ p in 𝓝 ((α₀, μ₀), k₀),
      altEqBlockMap CS W G Q Z K p = e₂ (solvabilityMap CS W (e₁ p.1, p.2)) :=
    Eventually.of_forall fun p ↦ Prod.ext (altEqBlockMap_fst CS W G Q Z K p) (Subsingleton.elim _ _)
  exact (clmEquiv_satisfiesB2 (e₁ := e₁) (e₂ := e₂) heq).symm

/-- **Proposition `\label{propfull1}`(ii)**: a full-rank $(n, m, n)$ network factoring over a
$p$-partition $\mathcal{P}$ with $m > n + p$, at most $n + p$ distinct source vectors, and all
reactions sharing a source lying in the same block of $\mathcal{P}$, forbids both nondegenerate and
unfolded fold bifurcations. -/
theorem propfull1_ii {n m p : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P) (hm : n + p < m)
    (hsrc : (Finset.univ.image (fun j : Fin m ↦ exponentMatrix M j)).card ≤ n + p)
    (hsame : ∀ i j : Fin m, exponentMatrix M i = exponentMatrix M j → P.blockOf i = P.blockOf j)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasNondegenerateFoldAt (massActionMap M) (x₀, k₀) ∧
      ¬ HasUnfoldedFoldAt (massActionMap M) (x₀, k₀) := by
  have hnot : ¬ HasNondegenerateFoldAt (massActionMap M) (x₀, k₀) := by
    by_cases hover : IsPOverdetermined M P
    · exact (not_hasNondegenerateFold_and_cusp_of_isPOverdetermined hfac hover hx₀ k₀).1
    · intro hfold
      obtain ⟨heq, -, -⟩ := hasNondegenerateFoldAt_iff.mp hfold
      have hr : M.stoichiometricRank ℝ = n := (isFullRankNetwork_iff M).mp hfull
      have hsr_ge : n ≤ sourceRank M P := by
        have h := (isPOverdetermined_iff M P).not.mp hover
        omega
      have hsr : sourceRank M P = n := le_antisymm (sourceRank_le_species M P) hsr_ge
      obtain ⟨rep, nonrep, W₀, -, hW₀_row, hW₀⟩ :=
        exists_pair_solvabilityMatrix hfull hover (by omega) hsrc hsame
      have hcone : (posFluxCone M).Nonempty := ⟨_, equilibriumFlux_mem_posFluxCone hx₀ hk₀ heq⟩
      obtain ⟨CS, -⟩ := exists_fluxCrossSection hfac hcone
      obtain ⟨Q, hQ⟩ := exists_isSourceKernelMatrix M P
      obtain ⟨G, hG⟩ := exists_isAugGenInverse M P
      obtain ⟨Z, hZ⟩ := exists_isConservationMatrix M
      let K : Fin (n - M.stoichiometricRank ℝ) → ℝ := Z *ᵥ x₀
      obtain ⟨⟨hα₀, hμ₀⟩, hzero, hFx⟩ := equilibriumParamInv_rightInv hfac CS K hW₀ hQ hG hk₀
        ((mem_posStoichClass_iff Z K x₀).mpr ⟨hx₀, rfl⟩) heq
      set α₀ := (equilibriumParamInv CS G Q k₀ x₀).1
      set μ₀ := (equilibriumParamInv CS G Q k₀ x₀).2
      have hsolv0 : solvabilityMap CS W₀ (α₀, k₀) = 0 := by
        have h := congrArg Prod.fst hzero
        simpa [altEqBlockMap_fst] using h
      have hB2_solv : SatisfiesB2 (solvabilityMap CS W₀) (α₀, k₀) :=
        satisfiesB2_solvabilityMap_of_pair_rows CS rep nonrep hW₀_row hα₀ hk₀ hsolv0
      have hdQ : n - sourceRank M P = 0 := by omega
      have hdZ : n - M.stoichiometricRank ℝ = 0 := by omega
      have hB2_alt : SatisfiesB2 (altEqBlockMap CS W₀ G Q Z K) ((α₀, μ₀), k₀) :=
        (satisfiesB2_altEqBlockMap_of_solvabilityMap CS W₀ G Q Z K hdQ hdZ α₀ μ₀ k₀).mp hB2_solv
      have hfold_res : HasNondegenerateFoldAt (stoichRestrictedMap M x₀) (0, k₀) :=
        (fullRank_stoichRestrictedMap_fold_cusp hfull x₀ k₀).2.2.1.mpr hfold
      have hB1_res : SatisfiesB1 (stoichRestrictedMap M x₀) (0, k₀) :=
        (hasNondegenerateFoldAt_iff.mp hfold_res).2.1
      have hB0_res : SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀) := hB1_res.satisfiesB0
      rw [← hFx] at hB0_res hfold_res hB1_res
      have hB0_alt :=
        (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW₀ hQ hG hZ hα₀ hμ₀ hk₀
          hzero).mp hB0_res
      have hmain := foldcuspmain_altEqBlockMap hfac CS K hW₀ hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0_alt
      exact ((hmain.2.2.2.2.2.2 hB1_res).1.mp hfold_res) hB2_alt
  exact ⟨hnot, fun h ↦ hnot (hasUnfoldedFoldAt_iff.mp h).1⟩

/-- `Set.ncard` formulation of Proposition `\label{propfull1}`(ii), replacing the `Finset` image
cardinality hypothesis with `Set.ncard (Set.range (exponentMatrixReal M)) ≤ n + p`. -/
theorem propfull1_ii_ncard {n m p : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P) (hm : n + p < m)
    (hsrc : Set.ncard (Set.range (exponentMatrixReal M)) ≤ n + p)
    (hsame : ∀ i j : Fin m, exponentMatrix M i = exponentMatrix M j → P.blockOf i = P.blockOf j)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasNondegenerateFoldAt (massActionMap M) (x₀, k₀) ∧
      ¬ HasUnfoldedFoldAt (massActionMap M) (x₀, k₀) :=
  propfull1_ii hfull hfac hm ((card_image_exponentMatrix_eq_ncard_range M).symm ▸ hsrc)
    hsame hx₀ hk₀

end PropFull1PartII

/-! ## Proposition `\label{propfull1}`(iii) and Combined Proposition -/

section PropFull1Combined

/-- **Proposition `\label{propfull1}`(iii)**: any full-rank $(n, m, n)$ network factoring over a
$p$-partition $\mathcal{P}$ with $m \le n + p + 1$ forbids unfolded cusp bifurcations. -/
theorem propfull1_iii {n m p : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P) (hm : m ≤ n + p + 1)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasUnfoldedCuspAt (massActionMap M) (x₀, k₀) :=
  prop_natural_d_cusp hfull hfac hm hx₀ hk₀

/-- **Proposition `\label{propfull1}`**: combined obstruction theorem for full-rank $(n, m, n)$
mass-action networks factoring over a $p$-partition $\mathcal{P}$, packaging parts (i), (ii),
and (iii). -/
theorem propfull1 {n m p : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfull : IsFullRankNetwork M) (hfac : NetworkFactorsOver M P)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    (m ≤ n + p →
      ¬ HasNondegenerateFoldAt (massActionMap M) (x₀, k₀) ∧
        ¬ HasUnfoldedFoldAt (massActionMap M) (x₀, k₀)) ∧
    (n + p < m →
      (Finset.univ.image (fun j : Fin m ↦ exponentMatrix M j)).card ≤ n + p →
      (∀ i j : Fin m, exponentMatrix M i = exponentMatrix M j → P.blockOf i = P.blockOf j) →
      ¬ HasNondegenerateFoldAt (massActionMap M) (x₀, k₀) ∧
        ¬ HasUnfoldedFoldAt (massActionMap M) (x₀, k₀)) ∧
    (m ≤ n + p + 1 → ¬ HasUnfoldedCuspAt (massActionMap M) (x₀, k₀)) :=
  ⟨fun hm ↦ propfull1_i hfull hfac hm hx₀ hk₀,
   fun hm hsrc hsame ↦ propfull1_ii hfull hfac hm hsrc hsame hx₀ hk₀,
   fun hm ↦ propfull1_iii hfull hfac hm hx₀ hk₀⟩

end PropFull1Combined

end Papers.arxiv_2609_07265
