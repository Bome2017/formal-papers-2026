module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_23104.RecursiveAlgorithm

import Mathlib.Tactic.FieldSimp

/-!
# Exact Recovery and Uniqueness for Recursive Rank-One Completion

Proves that the recursive rank-one tensor completion algorithm recovers the unique rank-one
completion whenever all intermediate mode flattenings are rank-one extractable under standard Lean
axioms.

## Source correspondence

Formalizes Theorem 4.4 (`\label{thm:alg_unique}`, lines 1588–1688) of `arXiv:2604.23104v1`:
`isRankOneDeterminable_of_allStepsExtractable`, `isTensorRankOneCompletion_of_algChain`,
`thm_alg_unique`, `thm_alg_unique_algRecursive`, `thm_alg_unique_gap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix

/-! ### 1. Exact Recovery and Uniqueness of Recursive Execution Chains -/

section ExactRecovery

/-- Any execution chain `c : AlgChain P A Ω` whose active steps are all rank-one extractable
certifies that `(A, Ω)` is rank-one determinable. -/
theorem isRankOneDeterminable_of_allStepsExtractable {P : ModePred} {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (c : AlgChain P A Ω) (hext : c.AllStepsExtractable) : IsRankOneDeterminable A Ω := by
  induction c using AlgChain.induct with
  | base k₀ _ _ _ _ _ _ _ =>
    exact isRankOneDeterminable_two_iff_exists_flat.mpr
      ⟨k₀, (AlgChain.allStepsExtractable_base ..).mp hext⟩
  | step k₀ _ xStar hxStar _ _ _ ih =>
    obtain ⟨hext₀, hext_tail⟩ := (AlgChain.allStepsExtractable_step ..).mp hext
    have hmin0 := minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext₀
    exact (isRankOneDeterminable_iff_exists_of_three_le (by omega)).mpr ⟨k₀, hext₀, xStar,
      ((isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero hmin0 xStar).mp
        hxStar).1, hxStar.ne_zero, ih hext_tail⟩

/-- Under mode-fullness on every mode, nonzero observed entries, rank-one completability, and
rank-one extractability along all active steps of `c : AlgChain P A Ω`, the decomposing tuple
`c.output` produced by `c` is an exact rank-one completion of `(A, Ω)`. -/
theorem isTensorRankOneCompletion_of_algChain {P : ModePred} {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (hfull : ∀ t : Fin m, IsModeFull Ω t) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    (hcomp : IsTensorRankOneCompletable A Ω) (c : AlgChain P A Ω)
    (hext : c.AllStepsExtractable) : IsTensorRankOneCompletion A Ω c.output := by
  revert hfull hA hcomp hext
  induction c using AlgChain.induct with
  | @base n' A' Ω' k₀ hk₀ xStar hxStar u_rem hu_rem u_k hu_k =>
    intro hfull hA hcomp hext; rw [AlgChain.output_base]
    have hext₀ := (AlgChain.allStepsExtractable_base ..).mp hext
    obtain ⟨r₀, hr₀⟩ := hext₀.obsRows_nonempty; obtain ⟨j₀, _⟩ := mem_obsRows.mp hr₀
    have : Nonempty (FlatRowIdx n' k₀) := ⟨r₀⟩; have : Nonempty (Fin (n' k₀)) := ⟨j₀⟩
    have hA_flat : ∀ p ∈ flatObs Ω' k₀, flatMatrix A' k₀ p.1 p.2 ≠ 0 :=
      fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp)
    have hfull_rem := (isModeFull_reshapeObsSet_iff Ω' k₀ 0).mpr (hfull (succAbovePred k₀ 0))
    have hrow : IsRowFull (flatObs Ω' k₀) := isRowFull_iff.mpr fun r ↦ by
      obtain ⟨slice, hs, h0⟩ := isModeFull_iff.mp hfull_rem (ofLex r 0)
      have heq : slice = ofLex r := funext fun t ↦ Subsingleton.elim (0 : Fin 1) t ▸ h0
      rwa [heq, mem_reshapeObsSet, toLex_ofLex, mem_obsRows] at hs
    have hcomp_flat : IsMatrixRankOneCompletable (flatMatrix A' k₀) (flatObs Ω' k₀) := by
      obtain ⟨v, hv⟩ := isTensorRankOneCompletable_iff.mp hcomp
      exact isMatrixRankOneCompletable_iff.mpr
        ⟨fun r ↦ outerProd (fun s ↦ v (succAbovePred k₀ s)) (ofLex r), v k₀,
          isMatrixRankOneCompletion_flatMatrix_iff.mpr
            ((insertModeTuple_drop_self k₀ v).symm ▸ hv)⟩
    have hconn := (isRankOneExtractable_iff_connected hA_flat hrow
      (isColFull_flatObs_iff.mpr (hfull k₀)) hcomp_flat).mp hext₀
    have hx_mem := ((isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero
      (minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext₀) xStar).mp hxStar).1
    obtain ⟨a, v₂, ha_ext, -, -, hav₂⟩ := exists_rankOneCompletion_of_entirelyNonzero_sol hA_flat
      hx_mem (isEntirelyNonzero_of_mem_extractableSolSubspace_of_connected hA_flat hconn hx_mem
        hxStar.ne_zero)
    have hv₂_comp : IsTensorRankOneCompletion A' Ω' (insertModeTuple k₀ u_rem v₂) :=
      isMatrixRankOneCompletion_flatMatrix_iff.mp <| isMatrixRankOneCompletion_iff.mpr
        fun ⟨r, j⟩ hrj ↦ by
          have hr : r ∈ obsRows (flatObs Ω' k₀) := mem_obsRows.mpr ⟨j, hrj⟩
          have hs : ofLex r ∈ reshapeObsSet Ω' k₀ := by
            rw [mem_reshapeObsSet, toLex_ofLex]; exact hr
          have hu_eq : outerProd u_rem (ofLex r) = a r := by
            rw [outerProd_apply, Fin.prod_univ_one, isOrderOneCompletion_iff.mp hu_rem (ofLex r) hs,
              reshapeObsTensor_of_mem xStar hs, ha_ext ⟨r, hr⟩]
            exact congrArg xStar (Subtype.ext (toLex_ofLex r))
          rw [hu_eq]; exact isMatrixRankOneCompletion_iff.mp hav₂ (r, j) hrj
    rwa [eq_of_isTensorModeLSMinimizer_of_completion hv₂_comp (hfull k₀) hA hu_k]
  | @step d n' A' Ω' k₀ hk₀ xStar hxStar tail u_k hu_k ih =>
    intro hfull hA hcomp hext
    classical
    rw [AlgChain.output_step]
    obtain ⟨hext₀, hext_tail⟩ := (AlgChain.allStepsExtractable_step ..).mp hext
    obtain ⟨v, hv⟩ := isTensorRankOneCompletable_iff.mp hcomp
    let v_rem : (t : Fin (d + 2)) → Fin (dropModeDim n' k₀ t) → ℝ := fun t ↦ v (succAbovePred k₀ t)
    have hv_mat : IsMatrixRankOneCompletion (flatMatrix A' k₀) (flatObs Ω' k₀)
        (fun r ↦ outerProd v_rem (ofLex r)) (v k₀) :=
      isMatrixRankOneCompletion_flatMatrix_iff.mpr ((insertModeTuple_drop_self k₀ v).symm ▸ hv)
    obtain ⟨hxHat_mem, hxHat_nz⟩ := obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero
      hv_mat (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
    set xHat : obsRows (flatObs Ω' k₀) → ℝ := fun r ↦ outerProd v_rem (ofLex r.1)
    obtain ⟨r₀, hr₀⟩ := hext₀.obsRows_nonempty
    have hxHat_ne : xHat ≠ 0 := fun h0 ↦
      isEntirelyNonzero_iff.mp hxHat_nz ⟨r₀, hr₀⟩ (congrFun h0 _)
    have hxStar_mem := ((isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero
      (minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext₀) xStar).mp hxStar).1
    obtain ⟨α₀, hα₀_eq⟩ := hext₀.exists_smul_eq hxHat_mem hxHat_ne hxStar_mem
    have hα₀ : α₀ ≠ 0 := fun h0 ↦ hxStar.ne_zero (by simp [hα₀_eq, h0])
    have hfull_rem :=
      fun t ↦ (isModeFull_reshapeObsSet_iff Ω' k₀ t).mpr (hfull (succAbovePred k₀ t))
    have hA_rem : ∀ slice ∈ reshapeObsSet Ω' k₀, reshapeObsTensor xStar slice ≠ 0 := fun slice hs ↦
      by rw [reshapeObsTensor_of_mem xStar hs, hα₀_eq, Pi.smul_apply, smul_eq_mul]
         exact mul_ne_zero hα₀ (isEntirelyNonzero_iff.mp hxHat_nz _)
    let v_scaled := Function.update v_rem 0 (α₀ • v_rem 0)
    have hv_scaled : IsTensorRankOneCompletion (reshapeObsTensor xStar) (reshapeObsSet Ω' k₀)
        v_scaled := isTensorRankOneCompletion_iff.mpr fun slice hs ↦ by
      have hout := congrFun (Matrix.outerProd_update_smul v_rem 0 α₀ (v_rem 0)) slice
      rw [Function.update_eq_self] at hout; rw [reshapeObsTensor_of_mem xStar hs, hout]
      exact congrFun hα₀_eq ⟨toLex slice, mem_reshapeObsSet.mp hs⟩
    have hcomp_rem := isTensorRankOneCompletable_iff.mpr ⟨v_scaled, hv_scaled⟩
    have htail_comp := ih hfull_rem hA_rem hcomp_rem hext_tail
    have huniq_rem := hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable hfull_rem hA_rem
      (isRankOneDeterminable_of_allStepsExtractable tail hext_tail) hcomp_rem
    have hex_scale : ∀ t : Fin (d + 2), ∃ α : ℝ, α ≠ 0 ∧ tail.output t = α • v_rem t := fun t ↦ by
      obtain ⟨γ, hγ, hγ_eq⟩ := (hasUniqueTensorRankOneCompletion_iff.mp huniq_rem).2
        tail.output v_scaled htail_comp hv_scaled t
      by_cases ht0 : t = 0
      · subst ht0; exact ⟨γ * α₀, mul_ne_zero hγ hα₀, by simpa [v_scaled, smul_smul] using hγ_eq⟩
      · exact ⟨γ, hγ, by simpa [v_scaled, Function.update_of_ne ht0] using hγ_eq⟩
    let α : Fin (d + 2) → ℝ := fun t ↦ Classical.choose (hex_scale t)
    have hα_ne : ∀ t, α t ≠ 0 := fun t ↦ (Classical.choose_spec (hex_scale t)).1
    have hα_eq : ∀ t : Fin (d + 2), tail.output t = α t • v_rem t :=
      fun t ↦ (Classical.choose_spec (hex_scale t)).2
    have hprod_ne : (∏ t, α t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ hα_ne t
    let uStar := (∏ t, α t)⁻¹ • v k₀
    have huStar_comp : IsTensorRankOneCompletion A' Ω' (insertModeTuple k₀ tail.output uStar) :=
      isTensorRankOneCompletion_iff.mpr fun idx hidx ↦ by
        have hout_tail : outerProd tail.output (fun s : Fin (d + 2) ↦ idx (succAbovePred k₀ s)) =
            (∏ t, α t) * outerProd v_rem (fun s : Fin (d + 2) ↦ idx (succAbovePred k₀ s)) := by
          simp only [outerProd_apply, hα_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
          rfl
        calc A' idx = outerProd v idx := isTensorRankOneCompletion_iff.mp hv idx hidx
          _ = outerProd (insertModeTuple k₀ v_rem (v k₀)) idx :=
              congrArg (outerProd · idx) (insertModeTuple_drop_self k₀ v).symm
          _ = outerProd v_rem (fun s ↦ idx (succAbovePred k₀ s)) * v k₀ (idx k₀) :=
              outerProd_insertModeTuple_apply k₀ v_rem (v k₀) idx
          _ = ((∏ t, α t) * outerProd v_rem (fun s : Fin (d + 2) ↦ idx (succAbovePred k₀ s))) *
                ((∏ t, α t)⁻¹ * v k₀ (idx k₀)) := by field_simp [hprod_ne]
          _ = outerProd (insertModeTuple k₀ tail.output uStar) idx := by
              rw [outerProd_insertModeTuple_apply]
              exact congrArg (· * uStar (idx k₀)) hout_tail.symm
    rwa [eq_of_isTensorModeLSMinimizer_of_completion huStar_comp (hfull k₀) hA hu_k]

/-- If `Ω` is mode-`t` full for every `t : Fin m`, `A` is nonzero on `Ω`, `(A, Ω)` is rank-one
completable and rank-one determinable, and every active flattening along a recursive execution
chain `c : RecursiveChain A Ω` is rank-one extractable, then `c.output` gives the unique rank-one
completion of `(A, Ω)`. -/
theorem thm_alg_unique {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (hfull : ∀ t : Fin m, IsModeFull Ω t) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    (hcomp : IsTensorRankOneCompletable A Ω) (hdet : IsRankOneDeterminable A Ω)
    (c : RecursiveChain A Ω) (hext : c.AllStepsExtractable) :
    IsTensorRankOneCompletion A Ω c.output ∧ HasUniqueTensorRankOneCompletion A Ω :=
  ⟨isTensorRankOneCompletion_of_algChain hfull hA hcomp c hext,
    hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable hfull hA hdet hcomp⟩

/-- Deterministic `algRecursive` specialization of `thm_alg_unique`. -/
theorem thm_alg_unique_algRecursive {m : ℕ} (hm : 2 ≤ m) {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (hΩ : Ω.Nonempty) (hfull : ∀ t : Fin m, IsModeFull Ω t) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    (hcomp : IsTensorRankOneCompletable A Ω)
    (hext : (algRecursiveChain hm A Ω hΩ).AllStepsExtractable) :
    IsTensorRankOneCompletion A Ω (algRecursive hm A Ω hΩ) ∧
      HasUniqueTensorRankOneCompletion A Ω := by
  rw [algRecursive_def]
  exact thm_alg_unique hfull hA hcomp
    (isRankOneDeterminable_of_allStepsExtractable (algRecursiveChain hm A Ω hΩ) hext)
    (algRecursiveChain hm A Ω hΩ) hext

/-- Gap-maximizing `GapRecursiveChain` specialization of `thm_alg_unique`. -/
theorem thm_alg_unique_gap {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (hfull : ∀ t : Fin m, IsModeFull Ω t) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    (hcomp : IsTensorRankOneCompletable A Ω) (hdet : IsRankOneDeterminable A Ω)
    (c : GapRecursiveChain A Ω) (hext : c.AllStepsExtractable) :
    IsTensorRankOneCompletion A Ω c.output ∧ HasUniqueTensorRankOneCompletion A Ω :=
  ⟨isTensorRankOneCompletion_of_algChain hfull hA hcomp c hext,
    hasUniqueTensorRankOneCompletion_of_isRankOneDeterminable hfull hA hdet hcomp⟩

end ExactRecovery

end Papers.arxiv_2604_23104
