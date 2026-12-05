module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran J. Tessler, Elad Tzalik, "The Structure
   of Cycles in Projective Geometry over $\mathbb{F}_q$", arXiv:2608.07683,
   https://arxiv.org/abs/2608.07683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07683.Cones
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic

import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Optimal External Fillings in the Middle Degree and Middle-Dimensional Systole

This module formalizes optimal external fillings in codimension one above an
even-dimensional subspace and the middle-dimensional systole $\mathrm{sys}_d$ together with the
middle-dimensional systole conjecture from *The Structure of Cycles in Projective Geometry over
$\mathbb{F}_q$* (arXiv:2608.07683).

## Main declarations

- **Optimal external filling**: `optimal_external_filling_le`, `optimal_external_filling_attained`,
  `optimal_external_filling`.
- **Middle-dimensional systole and conjecture**: `middleDimensionalSystole`,
  `middleDimensionalSystole_def`, `middleDimensionalSystole_le`, `le_middleDimensionalSystole`,
  `exists_cycle_notMem_boundaries_support_card_eq_middleDimensionalSystole`,
  `middleDimensionalSystole_pos`, `middleDimensionalSystole_congr`,
  `middleDimensionalSystole_one`, `MiddleDimensionalSystoleConjecture`,
  `middleDimensionalSystoleConjecture_def`, `middleDimensionalSystoleConjecture_iff`,
  `middleDimensionalSystoleConjecture_iff_finrank`.
- **Intended-domain witness**: `witnessSubspace`, `witnessSubspace_def`, `witnessLineZero`,
  `witnessLineOne`, `witnessCycle`, `finrank_witnessSubspace`, `finrank_witnessAmbient`,
  `zmod3_add_one_zmod2`, `witnessCycle_mem_cycles`, `witnessCycle_notMem_boundaries`,
  `witnessCycle_min_support`, `witnessCycle_support_card`, `optimal_external_filling_witness`.

## Source correspondence

- `results_on_systole.tex`:
  `optimal_external_filling_le`, `optimal_external_filling_attained`, `optimal_external_filling`.
- `intro.tex`:
  `middleDimensionalSystole`, `middleDimensionalSystole_one`, `MiddleDimensionalSystoleConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07683

/-! ### 1. Projection and Subspace Intersection Helpers -/

section ProjectionHelpers

variable {Fq V : Type*} [Field Fq] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V]

omit [FiniteDimensional Fq V] in
private lemma inf_one_eq_bot_of_not_le {W : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hℓW : ¬ ℓ.submodule ≤ W) : W ⊓ ℓ.submodule = ⊥ := by
  by_contra hne
  have hne_dim : Module.finrank Fq ↥(W ⊓ ℓ.submodule) ≠ 0 :=
    mt Submodule.finrank_eq_zero.mp hne
  have hle : Module.finrank Fq ↥(W ⊓ ℓ.submodule) ≤ 1 := by
    simpa [ℓ.finrank_submodule] using Submodule.finrank_mono (inf_le_right : W ⊓ ℓ.submodule ≤ _)
  have heq1 : Module.finrank Fq ↥(W ⊓ ℓ.submodule) = 1 := by omega
  have hinf : W ⊓ ℓ.submodule = ℓ.submodule :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq1, ℓ.finrank_submodule])
  exact hℓW (hinf ▸ inf_le_left)

private lemma isCompl_of_not_le_one {k : ℕ} {U : Submodule Fq V}
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    {ℓ : Grassmannian Fq 1 V} (hℓU : ¬ ℓ.submodule ≤ U) : IsCompl U ℓ.submodule := by
  have hinf : U ⊓ ℓ.submodule = ⊥ := inf_one_eq_bot_of_not_le hℓU
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U ℓ.submodule
  rw [hU, ℓ.finrank_submodule, hinf, finrank_bot, add_zero] at hadd
  have hsup : U ⊔ ℓ.submodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hadd, hV])
  exact ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩

private lemma finrank_inf_eq_of_not_le {k : ℕ} {U : Submodule Fq V}
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    {W : Grassmannian Fq (k + 1) V} (hWU : ¬ W.submodule ≤ U) :
    Module.finrank Fq ↥(W.submodule ⊓ U) = k := by
  have hlt : U < U ⊔ W.submodule := lt_of_le_of_ne le_sup_left fun heq ↦
    hWU (heq ▸ le_sup_right)
  have hlt_dim : Module.finrank Fq U < Module.finrank Fq ↥(U ⊔ W.submodule) :=
    Submodule.finrank_strictMono hlt
  have hle_dim : Module.finrank Fq ↥(U ⊔ W.submodule) ≤ Module.finrank Fq V :=
    Submodule.finrank_le _
  have hsup_dim : Module.finrank Fq ↥(U ⊔ W.submodule) = 2 * k + 1 := by omega
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U W.submodule
  rw [hsup_dim, hU, W.finrank_submodule] at hadd
  rw [inf_comm]
  omega

private noncomputable def infGrassmannian {k : ℕ} {U : Submodule Fq V}
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    {S : Grassmannian Fq (k + 1) V} (hSU : ¬ S.submodule ≤ U) : Grassmannian Fq k V :=
  ⟨S.submodule ⊓ U, inferInstance, finrank_inf_eq_of_not_le hU hV hSU⟩

private noncomputable def lineProj {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) : V →ₗ[Fq] U :=
  U.projectionOnto ℓ.submodule hcompl

omit [FiniteDimensional Fq V] in
private lemma finrank_ker_domRestrict_lineProj_eq_zero {U : Submodule Fq V}
    {ℓ : Grassmannian Fq 1 V} (hcompl : IsCompl U ℓ.submodule) {W : Submodule Fq V}
    (hℓW : ¬ ℓ.submodule ≤ W) :
    Module.finrank Fq ↥(LinearMap.ker ((lineProj hcompl).comp W.subtype)) = 0 := by
  have hker : LinearMap.ker ((lineProj hcompl).comp W.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hxW⟩ hxker
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hxker
    change (U.projectionOnto ℓ.submodule hcompl) x = 0 at hxker
    rw [Submodule.projectionOnto_apply_eq_zero_iff] at hxker
    have hxbot : x ∈ W ⊓ ℓ.submodule := ⟨hxW, hxker⟩
    rw [inf_one_eq_bot_of_not_le hℓW, Submodule.mem_bot] at hxbot
    exact Subtype.ext hxbot
  rw [hker, finrank_bot]

omit [FiniteDimensional Fq V] in
private lemma finrank_ker_domRestrict_lineProj_eq_one {U : Submodule Fq V}
    {ℓ : Grassmannian Fq 1 V} (hcompl : IsCompl U ℓ.submodule) {W : Submodule Fq V}
    (hℓW : ℓ.submodule ≤ W) :
    Module.finrank Fq ↥(LinearMap.ker ((lineProj hcompl).comp W.subtype)) = 1 := by
  let e : ↥(LinearMap.ker ((lineProj hcompl).comp W.subtype)) ≃ₗ[Fq] ℓ.submodule :=
    { toFun := fun x ↦ ⟨x.1.1, by
        have hx := x.2
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hx
        change (U.projectionOnto ℓ.submodule hcompl) x.1.1 = 0 at hx
        rwa [Submodule.projectionOnto_apply_eq_zero_iff] at hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.1, hℓW y.2⟩, by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        change (U.projectionOnto ℓ.submodule hcompl) y.1 = 0
        rw [Submodule.projectionOnto_apply_eq_zero_iff]
        exact y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, ℓ.finrank_submodule]

omit [FiniteDimensional Fq V] in
private lemma range_comp_subtype_eq_map {U : Submodule Fq V} (f : V →ₗ[Fq] U)
    (W : Submodule Fq V) : LinearMap.range (f.comp W.subtype) = W.map f := by
  ext u
  simp [LinearMap.mem_range, Submodule.mem_map]

private lemma finrank_map_lineProj_of_not_le {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {W : Submodule Fq V} (hℓW : ¬ ℓ.submodule ≤ W) :
    Module.finrank Fq ↥(W.map (lineProj hcompl)) = Module.finrank Fq W := by
  have h := LinearMap.finrank_range_add_finrank_ker ((lineProj hcompl).comp W.subtype)
  rw [range_comp_subtype_eq_map, finrank_ker_domRestrict_lineProj_eq_zero hcompl hℓW, add_zero] at h
  exact h

private lemma finrank_map_lineProj_of_le {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {W : Submodule Fq V} (hℓW : ℓ.submodule ≤ W) :
    Module.finrank Fq ↥(W.map (lineProj hcompl)) + 1 = Module.finrank Fq W := by
  have h := LinearMap.finrank_range_add_finrank_ker ((lineProj hcompl).comp W.subtype)
  rw [range_comp_subtype_eq_map, finrank_ker_domRestrict_lineProj_eq_one hcompl hℓW] at h
  exact h

private noncomputable def projGrNotContain {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {j : ℕ} (T : Grassmannian Fq j V)
    (hℓT : ¬ ℓ.submodule ≤ T.submodule) : Grassmannian Fq j U :=
  ⟨T.submodule.map (lineProj hcompl), inferInstance, by
    rw [finrank_map_lineProj_of_not_le hcompl hℓT, T.finrank_submodule]⟩

private noncomputable def projGrContain {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {k : ℕ} (S : Grassmannian Fq (k + 1) V)
    (hℓS : ℓ.submodule ≤ S.submodule) : Grassmannian Fq k U :=
  ⟨S.submodule.map (lineProj hcompl), inferInstance, by
    have h := finrank_map_lineProj_of_le hcompl hℓS
    rw [S.finrank_submodule] at h
    omega⟩

end ProjectionHelpers

/-! ### 2. Lower Bound for External Fillings (`prop:optimal-external-filling`) -/

section ExternalFillingLowerBound

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

private noncomputable def bdSucc {X : Type*} [AddCommGroup X] [Module Fq X]
    [FiniteDimensional Fq X] (k : ℕ) : Chain Fq K X (k + 1) →ₗ[K] Chain Fq K X k :=
  boundaryMap (k + 1)

private noncomputable def projChain {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) (j : ℕ) : Chain Fq K V j →ₗ[K] Chain Fq K U j := by
  classical
  exact Finsupp.linearCombination K fun T : Grassmannian Fq j V ↦
    if h : ℓ.submodule ≤ T.submodule then 0
    else basisChain (projGrNotContain hcompl T h)

omit [Finite Fq] in
private lemma projChain_basisChain {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {j : ℕ} (T : Grassmannian Fq j V)
    [Decidable (ℓ.submodule ≤ T.submodule)] :
    (projChain (K := K) hcompl j (basisChain T) : Chain Fq K U j) =
      if h : ℓ.submodule ≤ T.submodule then 0
      else basisChain (projGrNotContain hcompl T h) := by
  classical
  change Finsupp.linearCombination K
    (fun T' : Grassmannian Fq j V ↦
      if h : ℓ.submodule ≤ T'.submodule then (0 : Chain Fq K U j)
      else basisChain (projGrNotContain hcompl T' h))
    (Finsupp.single T 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  split_ifs <;> rfl

private noncomputable def projContainMap {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) (k : ℕ) : Chain Fq K V (k + 1) →ₗ[K] Chain Fq K U k := by
  classical
  exact Finsupp.linearCombination K fun S : Grassmannian Fq (k + 1) V ↦
    if h : ℓ.submodule ≤ S.submodule then basisChain (projGrContain hcompl S h)
    else 0

omit [Finite Fq] in
private lemma projContainMap_basisChain {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {k : ℕ} (S : Grassmannian Fq (k + 1) V)
    [Decidable (ℓ.submodule ≤ S.submodule)] :
    (projContainMap (K := K) hcompl k (basisChain S) : Chain Fq K U k) =
      if h : ℓ.submodule ≤ S.submodule then basisChain (projGrContain hcompl S h)
      else 0 := by
  classical
  change Finsupp.linearCombination K
    (fun S' : Grassmannian Fq (k + 1) V ↦
      if h : ℓ.submodule ≤ S'.submodule then
        (basisChain (projGrContain hcompl S' h) : Chain Fq K U k)
      else 0)
    (Finsupp.single S 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  split_ifs <;> rfl

private noncomputable def projDisjointMap {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) (k : ℕ) :
    Chain Fq K V (k + 1) →ₗ[K] Chain Fq K U (k + 1) := by
  classical
  exact Finsupp.linearCombination K fun S : Grassmannian Fq (k + 1) V ↦
    if h : ℓ.submodule ≤ S.submodule then 0
    else basisChain (projGrNotContain hcompl S h)

omit [Finite Fq] in
private lemma projDisjointMap_basisChain {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {k : ℕ} (S : Grassmannian Fq (k + 1) V)
    [Decidable (ℓ.submodule ≤ S.submodule)] :
    (projDisjointMap (K := K) hcompl k (basisChain S) : Chain Fq K U (k + 1)) =
      if h : ℓ.submodule ≤ S.submodule then 0
      else basisChain (projGrNotContain hcompl S h) := by
  classical
  change Finsupp.linearCombination K
    (fun S' : Grassmannian Fq (k + 1) V ↦
      if h : ℓ.submodule ≤ S'.submodule then (0 : Chain Fq K U (k + 1))
      else basisChain (projGrNotContain hcompl S' h))
    (Finsupp.single S 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  split_ifs <;> rfl

omit [Finite Fq] in
private lemma projChain_subspaceChainIncl {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) (hℓU : ¬ ℓ.submodule ≤ U) (k : ℕ)
    (α : Chain Fq K U k) :
    projChain hcompl k (subspaceChainIncl U k α) = α := by
  classical
  rw [chain_eq_sum_basisChain α, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_smul, map_smul, subspaceChainIncl_basisChain, projChain_basisChain]
  have hℓT : ¬ ℓ.submodule ≤ (T.map U.subtype U.injective_subtype).submodule := by
    rw [Grassmannian.map_submodule]
    exact fun hle ↦ hℓU (hle.trans (Submodule.map_subtype_le U T.submodule))
  rw [dite_eq_right hℓT]
  congr 2
  apply Grassmannian.ext
  change ((T.submodule.map U.subtype).map (lineProj hcompl)) = T.submodule
  rw [← Submodule.map_comp, lineProj, Submodule.projectionOnto_comp_subtype, Submodule.map_id]

private lemma card_subFinset_not_ge_one {k : ℕ} {ℓ : Grassmannian Fq 1 V}
    {S : Grassmannian Fq (k + 1) V} (hℓS : ℓ.submodule ≤ S.submodule)
    [DecidablePred fun T : Grassmannian Fq k V ↦ ¬ ℓ.submodule ≤ T.submodule] :
    ((subFinset S.submodule k).filter (fun T ↦ ¬ ℓ.submodule ≤ T.submodule)).card =
      Nat.card Fq ^ k := by
  classical
  rw [Finset.filter_congr_decidable]
  have hpart := Finset.card_filter_add_card_filter_not (s := subFinset S.submodule k)
    (p := fun T ↦ ℓ.submodule ≤ T.submodule)
  have htot : (subFinset S.submodule k).card = qInt (Nat.card Fq) (k + 1) := by
    have hsymm : qBinom (Nat.card Fq) (k + 1) k = qInt (Nat.card Fq) (k + 1) := by
      have h := qBinom_symm (Nat.card Fq) (by omega : 1 ≤ k + 1)
      rw [show k + 1 - 1 = k by omega] at h
      rw [h, qInt_eq_qBinom]
    rw [card_subFinset, S.finrank_submodule, hsymm]
  have hint_eq : (subFinset S.submodule k).filter (fun T ↦ ℓ.submodule ≤ T.submodule) =
      intervalFinset k ℓ.submodule S.submodule := by
    ext T
    simp only [Finset.mem_filter, mem_subFinset, mem_intervalFinset, and_comm]
  have hint : (intervalFinset k ℓ.submodule S.submodule).card = qInt (Nat.card Fq) k := by
    cases k with
    | zero =>
      have hempty : intervalFinset 0 ℓ.submodule S.submodule = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT
        have hle := Submodule.finrank_mono (mem_intervalFinset.mp hT).1
        rw [ℓ.finrank_submodule, T.finrank_submodule] at hle
        omega
      rw [hempty, Finset.card_empty, qInt_zero]
    | succ j =>
      have hsymm : qBinom (Nat.card Fq) (j + 1) j = qInt (Nat.card Fq) (j + 1) := by
        have h := qBinom_symm (Nat.card Fq) (by omega : 1 ≤ j + 1)
        rw [show j + 1 - 1 = j by omega] at h
        rw [h, qInt_eq_qBinom]
      rw [card_intervalFinset hℓS (by rw [ℓ.finrank_submodule]; omega),
        S.finrank_submodule, ℓ.finrank_submodule, show j + 2 - 1 = j + 1 by omega,
        show j + 1 - 1 = j by omega, hsymm]
  rw [hint_eq, hint, htot, qInt_succ] at hpart
  have heq : qInt (Nat.card Fq) k +
      ((subFinset S.submodule k).filter (fun T ↦ ¬ ℓ.submodule ≤ T.submodule)).card =
      qInt (Nat.card Fq) k + Nat.card Fq ^ k := hpart
  exact Nat.add_left_cancel heq

private lemma projChain_boundaryMap_of_le {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {k : ℕ} {S : Grassmannian Fq (k + 1) V}
    (hℓS : ℓ.submodule ≤ S.submodule) :
    projChain (K := K) hcompl k (bdSucc k (basisChain S)) =
      ((Nat.card Fq : K) ^ k) • projContainMap hcompl k (basisChain S) := by
  classical
  change projChain (K := K) hcompl k (boundaryMap (k + 1) (basisChain S)) = _
  rw [boundaryMap_basisChain, map_sum, projContainMap_basisChain, dite_eq_left hℓS]
  have hterm : ∀ T ∈ subFinset S.submodule k,
      projChain (K := K) hcompl k (basisChain T) =
        if ℓ.submodule ≤ T.submodule then 0
        else basisChain (projGrContain hcompl S hℓS) := fun T hT ↦ by
    rw [projChain_basisChain]
    split_ifs with hℓT
    · rfl
    · refine congrArg (basisChain : Grassmannian Fq k U → Chain Fq K U k) (Grassmannian.ext ?_)
      change T.submodule.map (lineProj hcompl) = S.submodule.map (lineProj hcompl)
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (mem_subFinset.mp hT)) ?_
      have h1 := finrank_map_lineProj_of_not_le hcompl hℓT
      have h2 := finrank_map_lineProj_of_le hcompl hℓS
      rw [T.finrank_submodule] at h1
      rw [S.finrank_submodule] at h2
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, card_subFinset_not_ge_one hℓS, ← Nat.cast_smul_eq_nsmul K, Nat.cast_pow]

private lemma projChain_boundaryMap_of_not_le {U : Submodule Fq V} {ℓ : Grassmannian Fq 1 V}
    (hcompl : IsCompl U ℓ.submodule) {k : ℕ} {S : Grassmannian Fq (k + 1) V}
    (hℓS : ¬ ℓ.submodule ≤ S.submodule) :
    projChain (K := K) hcompl k (bdSucc k (basisChain S)) =
      bdSucc k (projDisjointMap hcompl k (basisChain S)) := by
  classical
  change projChain (K := K) hcompl k (boundaryMap (k + 1) (basisChain S)) =
    boundaryMap (k + 1) (projDisjointMap hcompl k (basisChain S))
  rw [boundaryMap_basisChain, map_sum, projDisjointMap_basisChain, dite_eq_right hℓS,
    boundaryMap_basisChain]
  have hno : ∀ T ∈ subFinset S.submodule k, ¬ ℓ.submodule ≤ T.submodule := fun T hT hℓT ↦
    hℓS (hℓT.trans (mem_subFinset.mp hT))
  refine Finset.sum_bij (fun T hT ↦ projGrNotContain hcompl T (hno T hT))
    (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_) (fun T' hT' ↦ ?_) (fun T hT ↦ ?_)
  · rw [mem_subFinset]
    exact Submodule.map_mono (mem_subFinset.mp hT)
  · have hmap : T₁.submodule.map (lineProj hcompl) = T₂.submodule.map (lineProj hcompl) :=
      congrArg Grassmannian.submodule heq
    ext1
    refine Submodule.ext fun x ↦ ?_
    have hsub : ∀ A B : Submodule Fq V, A ≤ S.submodule → B ≤ S.submodule →
        A.map (lineProj hcompl) = B.map (lineProj hcompl) → A ≤ B := by
      intro A B hAS hBS heqAB y hyA
      have hyB : lineProj hcompl y ∈ B.map (lineProj hcompl) :=
        heqAB ▸ Submodule.mem_map_of_mem hyA
      obtain ⟨z, hzB, hyz⟩ := Submodule.mem_map.mp hyB
      have hker : z - y ∈ LinearMap.ker (lineProj hcompl) := by
        rw [LinearMap.mem_ker, map_sub, hyz, sub_self]
      dsimp only [lineProj] at hker
      rw [Submodule.ker_projectionOnto] at hker
      have hS_inf : z - y ∈ S.submodule ⊓ ℓ.submodule := ⟨sub_mem (hBS hzB) (hAS hyA), hker⟩
      rw [inf_one_eq_bot_of_not_le hℓS, Submodule.mem_bot, sub_eq_zero] at hS_inf
      exact hS_inf ▸ hzB
    exact ⟨fun hx ↦ hsub T₁.submodule T₂.submodule (mem_subFinset.mp hT₁)
        (mem_subFinset.mp hT₂) hmap hx,
      fun hx ↦ hsub T₂.submodule T₁.submodule (mem_subFinset.mp hT₂)
        (mem_subFinset.mp hT₁) hmap.symm hx⟩
  · let Tsub := T'.submodule.comap (lineProj hcompl) ⊓ S.submodule
    have hTsub_S : Tsub ≤ S.submodule := inf_le_right
    have hℓTsub : ¬ ℓ.submodule ≤ Tsub := fun h ↦ hℓS (h.trans hTsub_S)
    have hmap : Tsub.map (lineProj hcompl) = T'.submodule := by
      refine le_antisymm ?_ ?_
      · rintro y ⟨x, hx, rfl⟩
        exact hx.1
      · intro y hyT'
        have hyS : y ∈ S.submodule.map (lineProj hcompl) := (mem_subFinset.mp hT') hyT'
        obtain ⟨x, hxS, rfl⟩ := Submodule.mem_map.mp hyS
        exact Submodule.mem_map_of_mem ⟨hyT', hxS⟩
    have hdim : Module.finrank Fq Tsub = k := by
      rw [← finrank_map_lineProj_of_not_le hcompl hℓTsub, hmap, T'.finrank_submodule]
    refine ⟨⟨Tsub, inferInstance, hdim⟩, mem_subFinset.mpr hTsub_S, ?_⟩
    ext1
    exact hmap
  · rw [projChain_basisChain, dite_eq_right (hno T hT)]

private lemma external_filling_line_identity {k : ℕ} {U : Submodule Fq V}
    {ℓ : Grassmannian Fq 1 V} (hcompl : IsCompl U ℓ.submodule) (hℓU : ¬ ℓ.submodule ≤ U)
    {α : Chain Fq K U k} {β : Chain Fq K V (k + 1)}
    (hβ : bdSucc k β = subspaceChainIncl U k α)
    [DecidablePred fun S : Grassmannian Fq (k + 1) V ↦ ℓ.submodule ≤ S.submodule]
    [DecidablePred fun S : Grassmannian Fq (k + 1) V ↦ ¬ ℓ.submodule ≤ S.submodule] :
    let β_in : Chain Fq K V (k + 1) :=
      ∑ S ∈ β.support.filter (fun S ↦ ℓ.submodule ≤ S.submodule), β S • basisChain S
    let β_out : Chain Fq K V (k + 1) :=
      ∑ S ∈ β.support.filter (fun S ↦ ¬ ℓ.submodule ≤ S.submodule), β S • basisChain S
    α = ((Nat.card Fq : K) ^ k) • projContainMap hcompl k β_in +
      bdSucc k (projDisjointMap hcompl k β_out) := by
  classical
  intro β_in β_out
  have hsplit : β = β_in + β_out := by
    conv_lhs => rw [chain_eq_sum_basisChain β]
    have hpart := (Finset.sum_filter_add_sum_filter_not β.support
      (fun S ↦ ℓ.submodule ≤ S.submodule)
      (fun S ↦ β S • (basisChain S : Chain Fq K V (k + 1)))).symm
    convert hpart using 2
  have hid := congrArg (projChain hcompl k) hβ
  rw [projChain_subspaceChainIncl hcompl hℓU k α, hsplit, map_add, map_add] at hid
  have hin : projChain (K := K) hcompl k (bdSucc k β_in) =
      ((Nat.card Fq : K) ^ k) • projContainMap hcompl k β_in := by
    simp only [β_in, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [projChain_boundaryMap_of_le hcompl (Finset.mem_filter.mp hS).2, smul_comm]
  have hout : projChain (K := K) hcompl k (bdSucc k β_out) =
      bdSucc k (projDisjointMap hcompl k β_out) := by
    simp only [β_out, map_sum, map_smul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [projChain_boundaryMap_of_not_le hcompl (Finset.mem_filter.mp hS).2]
  rw [hin, hout] at hid
  exact hid.symm

private lemma support_card_le_of_external_line {k : ℕ} {U : Submodule Fq V}
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K U k}
    (hαmin : ∀ γ ∈ boundaries Fq K U k, α.support.card ≤ (α + γ).support.card)
    {β : Chain Fq K V (k + 1)} (hβ : boundaryMap (k + 1) β = subspaceChainIncl U k α)
    {ℓ : Grassmannian Fq 1 V} (hℓU : ¬ ℓ.submodule ≤ U)
    [DecidablePred fun S : Grassmannian Fq (k + 1) V ↦ ℓ.submodule ≤ S.submodule] :
    α.support.card ≤ (β.support.filter (fun S ↦ ℓ.submodule ≤ S.submodule)).card := by
  classical
  have hcompl := isCompl_of_not_le_one hU hV hℓU
  let s := β.support.filter (fun S ↦ ℓ.submodule ≤ S.submodule)
  let β_in : Chain Fq K V (k + 1) := ∑ S ∈ s, β S • basisChain S
  let β_out : Chain Fq K V (k + 1) :=
    ∑ S ∈ β.support.filter (fun S ↦ ¬ ℓ.submodule ≤ S.submodule), β S • basisChain S
  have hβ' : bdSucc k β = subspaceChainIncl U k α := hβ
  have hid := external_filling_line_identity hcompl hℓU hβ'
  change α = ((Nat.card Fq : K) ^ k) • projContainMap hcompl k β_in +
    bdSucc k (projDisjointMap hcompl k β_out) at hid
  have hbd : -bdSucc k (projDisjointMap (K := K) hcompl k β_out) ∈ boundaries Fq K U k :=
    (boundaries Fq K U k).neg_mem (mem_boundaries_iff.mpr ⟨_, rfl⟩)
  have hmin := hαmin _ hbd
  have heq_chain :
      α + -bdSucc k (projDisjointMap (K := K) hcompl k β_out) =
        ((Nat.card Fq : K) ^ k) • projContainMap hcompl k β_in := by
    rw [hid]
    abel
  have hq_ne : (Nat.card Fq : K) ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hq
    exact one_ne_zero hq
  have hpow_ne : (Nat.card Fq : K) ^ k ≠ 0 := pow_ne_zero k hq_ne
  rw [heq_chain, Finsupp.support_smul_eq hpow_ne] at hmin
  have hSℓ_all : ∀ S ∈ s, ℓ.submodule ≤ S.submodule := fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hproj_card : (projContainMap (K := K) hcompl k β_in).support.card ≤ s.card := by
    have hsub : (projContainMap (K := K) hcompl k β_in).support ⊆
        s.attach.image (fun S ↦ projGrContain hcompl S.1 (hSℓ_all S.1 S.2)) := by
      intro T hT
      by_contra hnot
      have hzero : projContainMap (K := K) hcompl k β_in T = 0 := by
        simp only [β_in, map_sum, Finset.sum_apply', map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [← Finset.sum_attach (s := s)]
        refine Finset.sum_eq_zero fun S _ ↦ ?_
        have hSℓ : ℓ.submodule ≤ S.1.submodule := hSℓ_all S.1 S.2
        rw [projContainMap_basisChain, dite_eq_left hSℓ]
        have hne : projGrContain hcompl S.1 hSℓ ≠ T := fun heq ↦
          hnot (Finset.mem_image.mpr ⟨S, Finset.mem_attach _ _, heq⟩)
        rw [basisChain_apply_of_ne hne, mul_zero]
      exact Finsupp.mem_support_iff.mp hT hzero
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_attach]))
  exact hmin.trans hproj_card

private lemma card_one_spaces_not_le_ambient {k : ℕ} {U : Submodule Fq V}
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    [DecidablePred fun ℓ : Grassmannian Fq 1 V ↦ ¬ ℓ.submodule ≤ U] :
    ((univGrFinset Fq V 1).filter (fun ℓ ↦ ¬ ℓ.submodule ≤ U)).card = Nat.card Fq ^ (2 * k) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hpart := Finset.card_filter_add_card_filter_not (s := univGrFinset Fq V 1)
    (p := fun ℓ ↦ ℓ.submodule ≤ U)
  have hsub_eq : (univGrFinset Fq V 1).filter (fun ℓ ↦ ℓ.submodule ≤ U) = subFinset U 1 := by
    ext ℓ
    simp
  have huniv_eq : univGrFinset Fq V 1 = subFinset (⊤ : Submodule Fq V) 1 := by
    ext ℓ
    simp
  rw [hsub_eq, huniv_eq, card_subFinset, card_subFinset, finrank_top, hU, hV,
    ← qInt_eq_qBinom, ← qInt_eq_qBinom, qInt_succ] at hpart
  have heq : qInt (Nat.card Fq) (2 * k) +
      ((subFinset (⊤ : Submodule Fq V) 1).filter (fun ℓ ↦ ¬ ℓ.submodule ≤ U)).card =
      qInt (Nat.card Fq) (2 * k) + Nat.card Fq ^ (2 * k) := hpart
  have hans := Nat.add_left_cancel heq
  simpa [huniv_eq] using hans

private lemma card_one_spaces_not_le_in_subspace {k : ℕ} {U : Submodule Fq V}
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    (W : Grassmannian Fq (k + 1) V)
    [DecidablePred fun ℓ : Grassmannian Fq 1 V ↦ ¬ ℓ.submodule ≤ U ∧ ℓ.submodule ≤ W.submodule] :
    ((univGrFinset Fq V 1).filter (fun ℓ ↦ ¬ ℓ.submodule ≤ U ∧ ℓ.submodule ≤ W.submodule)).card ≤
      Nat.card Fq ^ k := by
  classical
  rw [Finset.filter_congr_decidable]
  by_cases hWU : W.submodule ≤ U
  · have hempty : (univGrFinset Fq V 1).filter
        (fun ℓ ↦ ¬ ℓ.submodule ≤ U ∧ ℓ.submodule ≤ W.submodule) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have hℓ' := (Finset.mem_filter.mp hℓ).2
      exact hℓ'.1 (hℓ'.2.trans hWU)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have heq : (univGrFinset Fq V 1).filter
        (fun ℓ ↦ ¬ ℓ.submodule ≤ U ∧ ℓ.submodule ≤ W.submodule) =
        (subFinset W.submodule 1).filter (fun ℓ ↦ ¬ ℓ.submodule ≤ U) := by
      ext ℓ
      simp only [Finset.mem_filter, mem_univGrFinset, true_and, mem_subFinset, and_comm]
    have hpart := Finset.card_filter_add_card_filter_not (s := subFinset W.submodule 1)
      (p := fun ℓ ↦ ℓ.submodule ≤ U)
    have hinf_eq : (subFinset W.submodule 1).filter (fun ℓ ↦ ℓ.submodule ≤ U) =
        subFinset (W.submodule ⊓ U) 1 := by
      ext ℓ
      simp only [Finset.mem_filter, mem_subFinset, le_inf_iff]
    have hinf_dim : Module.finrank Fq ↥(W.submodule ⊓ U) = k :=
      finrank_inf_eq_of_not_le hU hV hWU
    rw [hinf_eq, card_subFinset, card_subFinset, hinf_dim, W.finrank_submodule,
      ← qInt_eq_qBinom, ← qInt_eq_qBinom, qInt_succ] at hpart
    rw [heq]
    have heq' : qInt (Nat.card Fq) k +
        ((subFinset W.submodule 1).filter (fun ℓ ↦ ¬ ℓ.submodule ≤ U)).card =
        qInt (Nat.card Fq) k + Nat.card Fq ^ k := hpart
    exact (Nat.add_left_cancel heq').le

/-- Lower bound for optimal external fillings: if $U \le V$ have dimensions $2k$ and $2k + 1$,
$(q + 1) 1_K = 0$, and $\alpha \in C_k(U; K)$ has minimum support in $\alpha + B_k(U; K)$, then
every $\beta \in C_{k+1}(V; K)$ with $\partial_{k+1} \beta = \alpha$ satisfies
$|\beta| \ge q^k |\alpha|$. -/
theorem optimal_external_filling_le {k : ℕ} (U : Submodule Fq V)
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K U k}
    (hαmin : ∀ γ ∈ boundaries Fq K U k, α.support.card ≤ (α + γ).support.card)
    {β : Chain Fq K V (k + 1)} (hβ : boundaryMap (k + 1) β = subspaceChainIncl U k α) :
    Nat.card Fq ^ k * α.support.card ≤ β.support.card := by
  classical
  let L_out := (univGrFinset Fq V 1).filter (fun ℓ ↦ ¬ ℓ.submodule ≤ U)
  have hlower : L_out.card * α.support.card ≤
      ∑ ℓ ∈ L_out, (β.support.filter (fun W ↦ ℓ.submodule ≤ W.submodule)).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    exact support_card_le_of_external_line hU hV hq hαmin hβ (Finset.mem_filter.mp hℓ).2
  have hswap :
      ∑ ℓ ∈ L_out, (β.support.filter (fun W ↦ ℓ.submodule ≤ W.submodule)).card =
        ∑ W ∈ β.support, (L_out.filter (fun ℓ ↦ ℓ.submodule ≤ W.submodule)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hupper :
      ∑ W ∈ β.support, (L_out.filter (fun ℓ ↦ ℓ.submodule ≤ W.submodule)).card ≤
        β.support.card * Nat.card Fq ^ k := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun W _ ↦ ?_
    have hfilt : L_out.filter (fun ℓ ↦ ℓ.submodule ≤ W.submodule) =
        (univGrFinset Fq V 1).filter (fun ℓ ↦ ¬ ℓ.submodule ≤ U ∧ ℓ.submodule ≤ W.submodule) := by
      ext ℓ
      simp only [L_out, Finset.mem_filter, and_assoc]
    rw [hfilt]
    exact card_one_spaces_not_le_in_subspace hU hV W
  have hcomb : L_out.card * α.support.card ≤ β.support.card * Nat.card Fq ^ k :=
    hlower.trans (hswap.symm ▸ hupper)
  have hLcard : L_out.card = Nat.card Fq ^ (2 * k) := card_one_spaces_not_le_ambient hU hV
  rw [hLcard, two_mul, pow_add, mul_assoc, mul_comm β.support.card] at hcomb
  have hq_pos : 0 < Nat.card Fq := by
    cases nonempty_fintype Fq
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact Nat.le_of_mul_le_mul_left hcomb (pow_pos hq_pos k)

end ExternalFillingLowerBound

/-! ### 3. Attainment and Optimal External Filling (`prop:optimal-external-filling`) -/

section ExternalFillingAttainment

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [Field K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

private lemma boundaryMap_coboundaryChain_even_finrank {k : ℕ} {U : Type*} [AddCommGroup U]
    [Module Fq U] [FiniteDimensional Fq U] (hU : Module.finrank Fq U = 2 * k)
    {α : Chain Fq K U k} (hα : α ∈ cycles Fq K U k) :
    (boundaryMap (k + 1) (coboundaryChain k α) : Chain Fq K U k) = 0 := by
  have hcomm := incidence_commutator α
  cases k with
  | zero =>
    rw [sub_zero, hU, mul_zero, Nat.sub_zero, qInt_zero, Nat.cast_zero, sub_self,
      zero_smul] at hcomm
    exact hcomm
  | succ j =>
    change HSub.hSub (α := Chain Fq K U (j + 1)) (β := Chain Fq K U (j + 1))
        (boundaryMap (j + 2) (coboundaryChain (j + 1) α))
        (coboundaryChain j (boundaryMap (j + 1) α)) = _ at hcomm
    rw [mem_cycles_iff.mp hα, map_zero, sub_zero, hU, show 2 * (j + 1) - (j + 1) = j + 1 by omega,
      sub_self, zero_smul] at hcomm
    exact hcomm

private lemma coboundary_sub_restricted_apply_of_le {k : ℕ} (U : Submodule Fq V)
    (α : Chain Fq K U k) {S : Grassmannian Fq (k + 1) V} (hSU : S.submodule ≤ U) :
    (coboundaryChain k (subspaceChainIncl U k α) -
      restrictedCoboundary U k (subspaceChainIncl U k α)) S = 0 := by
  classical
  let z : Chain Fq K V k := subspaceChainIncl U k α
  rw [Finsupp.sub_apply, coboundaryChain_apply_coeff, sub_eq_zero]
  have hc : ∑ T ∈ subFinset S.submodule k, z T =
      ∑ T ∈ z.support, if T.submodule ≤ S.submodule then z T else 0 := by
    have hz_supp : ∀ T ∈ subFinset S.submodule k, T ∉ z.support → z T = 0 := fun T _ hT ↦
      Finsupp.notMem_support_iff.mp hT
    rw [← Finset.sum_filter,
      show (z.support.filter (fun T ↦ T.submodule ≤ S.submodule)) =
        (subFinset S.submodule k).filter (fun T ↦ T ∈ z.support) by
          ext T; simp only [Finset.mem_filter, mem_subFinset, and_comm]]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun T hT ↦ by
      by_cases hTz : T ∈ z.support
      · simp [hTz]
      · simp [hTz, hz_supp T hT hTz]
  have hr : restrictedCoboundary U k z S =
      ∑ T ∈ z.support, if T.submodule ≤ S.submodule then z T else 0 := by
    conv_lhs => rw [chain_eq_sum_basisChain z, map_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, restrictedCoboundary_basisChain,
      Finset.sum_apply']
    simp only [basisChain_apply, Finset.sum_ite_eq', mem_intervalFinset]
    by_cases hTS : T.submodule ≤ S.submodule
    · simp [hTS, hSU]
    · simp [hTS]
  rw [hc, hr]

private lemma coboundary_sub_restricted_apply_of_not_le {k : ℕ} {U : Submodule Fq V}
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    (α : Chain Fq K U k) {S : Grassmannian Fq (k + 1) V} (hSU : ¬ S.submodule ≤ U) :
    (coboundaryChain k (subspaceChainIncl U k α) -
      restrictedCoboundary U k (subspaceChainIncl U k α)) S =
      subspaceChainIncl U k α (infGrassmannian hU hV hSU) := by
  classical
  let z : Chain Fq K V k := subspaceChainIncl U k α
  have hr0 : restrictedCoboundary U k z S = 0 :=
    Finsupp.notMem_support_iff.mp fun hmem ↦ hSU (restrictedCoboundary_support_le z hmem)
  rw [Finsupp.sub_apply, hr0, sub_zero, coboundaryChain_apply_coeff]
  let T₀ : Grassmannian Fq k V := infGrassmannian hU hV hSU
  have hT₀ : T₀ ∈ subFinset S.submodule k := mem_subFinset.mpr inf_le_left
  rw [← Finset.add_sum_erase (subFinset S.submodule k) (fun T ↦ z T) hT₀]
  have hzero : ∑ T ∈ (subFinset S.submodule k).erase T₀, z T = 0 := by
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hTne : T ≠ T₀ := Finset.ne_of_mem_erase hT
    have hTS : T.submodule ≤ S.submodule := mem_subFinset.mp (Finset.mem_of_mem_erase hT)
    have hnotU : ¬ T.submodule ≤ U := fun hTU ↦ by
      have hle : T.submodule ≤ T₀.submodule := le_inf hTS hTU
      exact hTne (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
        (by rw [T.finrank_submodule, T₀.finrank_submodule])))
    exact Finsupp.notMem_support_iff.mp fun hmem ↦
      hnotU ((mem_range_subspaceChainIncl_iff.mp (LinearMap.mem_range_self _ α)) T hmem)
  rw [hzero, add_zero]

private lemma card_cofaces_outside {k : ℕ} {U : Submodule Fq V}
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    {T : Grassmannian Fq k V} (hTU : T.submodule ≤ U)
    [DecidableEq (Grassmannian Fq (k + 1) V)] :
    (supFinset T.submodule (k + 1) \ intervalFinset (k + 1) T.submodule U).card =
      Nat.card Fq ^ k := by
  have hsub : intervalFinset (k + 1) T.submodule U ⊆ supFinset T.submodule (k + 1) :=
    fun S hS ↦ mem_supFinset.mpr (mem_intervalFinset.mp hS).1
  rw [Finset.card_sdiff_of_subset hsub, card_supFinset (by rw [T.finrank_submodule]; omega),
    card_intervalFinset hTU (by rw [T.finrank_submodule]; omega), T.finrank_submodule,
    hU, hV, show 2 * k + 1 - k = k + 1 by omega, show 2 * k - k = k by omega,
    show k + 1 - k = 1 by omega, ← qInt_eq_qBinom, ← qInt_eq_qBinom, qInt_succ]
  omega

/-- Attainment of optimal external filling: if $U \le V$ have dimensions $2k$ and $2k + 1$,
$(q + 1) 1_K = 0$, and $\alpha \in Z_k(U; K)$, then $\beta_0 = q^{-k}(d_k^V - d_k^U)\alpha$
satisfies $\partial_{k+1} \beta_0 = \alpha$ and $|\beta_0| = q^k |\alpha|$. -/
theorem optimal_external_filling_attained {k : ℕ} (U : Submodule Fq V)
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K U k} (hαcyc : α ∈ cycles Fq K U k) :
    let β₀ : Chain Fq K V (k + 1) :=
      ((Nat.card Fq : K) ^ k)⁻¹ •
        (coboundaryChain k (subspaceChainIncl U k α) -
          restrictedCoboundary U k (subspaceChainIncl U k α))
    boundaryMap (k + 1) β₀ = subspaceChainIncl U k α ∧
      β₀.support.card = Nat.card Fq ^ k * α.support.card := by
  classical
  intro β₀
  have hq_ne : (Nat.card Fq : K) ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hq
    exact one_ne_zero hq
  have hpow_ne : (Nat.card Fq : K) ^ k ≠ 0 := pow_ne_zero k hq_ne
  have hinv_ne : ((Nat.card Fq : K) ^ k)⁻¹ ≠ 0 := inv_ne_zero hpow_ne
  constructor
  · have hcycV : subspaceChainIncl U k α ∈ cycles Fq K V k :=
      (subspaceChainIncl_mem_cycles_iff α).mpr hαcyc
    have hVfill := odd_middle_cycle_filled hV hq hcycV
    have hUzero : (boundaryMap (k + 1)
        (restrictedCoboundary U k (subspaceChainIncl U k α)) : Chain Fq K V k) = 0 := by
      rw [restrictedCoboundary_subspaceChainIncl, boundaryMap_subspaceChainIncl,
        boundaryMap_coboundaryChain_even_finrank hU hαcyc, map_zero]
    rw [show β₀ = ((Nat.card Fq : K) ^ k)⁻¹ • coboundaryChain k (subspaceChainIncl U k α) -
        ((Nat.card Fq : K) ^ k)⁻¹ • restrictedCoboundary U k (subspaceChainIncl U k α) by
      simp only [β₀, smul_sub]]
    simp only [map_sub, map_smul, hUzero, smul_zero, sub_zero]
    rw [← map_smul]
    exact hVfill
  · let δ := coboundaryChain k (subspaceChainIncl U k α) -
      restrictedCoboundary U k (subspaceChainIncl U k α)
    have hsupp_eq : β₀.support = δ.support := Finsupp.support_smul_eq hinv_ne
    rw [hsupp_eq]
    let z := subspaceChainIncl U k α
    let F : Grassmannian Fq k V → Finset (Grassmannian Fq (k + 1) V) := fun T ↦
      supFinset T.submodule (k + 1) \ intervalFinset (k + 1) T.submodule U
    have hpart : δ.support = z.support.biUnion F := by
      ext S
      rw [Finsupp.mem_support_iff, Finset.mem_biUnion]
      constructor
      · intro hS
        have hSU : ¬ S.submodule ≤ U := fun hle ↦
          hS (coboundary_sub_restricted_apply_of_le U α hle)
        rw [coboundary_sub_restricted_apply_of_not_le hU hV α hSU] at hS
        let T₀ : Grassmannian Fq k V := infGrassmannian hU hV hSU
        refine ⟨T₀, Finsupp.mem_support_iff.mpr hS, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
        · exact mem_supFinset.mpr inf_le_left
        · intro hmem
          exact hSU (mem_intervalFinset.mp hmem).2
      · rintro ⟨T, hT, hS⟩
        have hS' := Finset.mem_sdiff.mp hS
        have hTS : T.submodule ≤ S.submodule := mem_supFinset.mp hS'.1
        have hSU : ¬ S.submodule ≤ U := fun hle ↦
          hS'.2 (mem_intervalFinset.mpr ⟨hTS, hle⟩)
        have hTU : T.submodule ≤ U :=
          (mem_range_subspaceChainIncl_iff.mp (LinearMap.mem_range_self _ α)) T hT
        let T₀ : Grassmannian Fq k V := infGrassmannian hU hV hSU
        have hTT₀ : T = T₀ := Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq
          (le_inf hTS hTU) (by rw [T.finrank_submodule, T₀.finrank_submodule]))
        rw [coboundary_sub_restricted_apply_of_not_le hU hV α hSU]
        change z T₀ ≠ 0
        rw [← hTT₀]
        exact Finsupp.mem_support_iff.mp hT
    have hdisj : (↑z.support : Set (Grassmannian Fq k V)).PairwiseDisjoint F := by
      intro T₁ hT₁ T₂ hT₂ hne
      refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ hne ?_
      have hT₁S : T₁.submodule ≤ S.submodule := mem_supFinset.mp (Finset.mem_sdiff.mp hS₁).1
      have hT₂S : T₂.submodule ≤ S.submodule := mem_supFinset.mp (Finset.mem_sdiff.mp hS₂).1
      have hSU : ¬ S.submodule ≤ U := fun hle ↦
        (Finset.mem_sdiff.mp hS₁).2 (mem_intervalFinset.mpr ⟨hT₁S, hle⟩)
      have hT₁U : T₁.submodule ≤ U :=
        (mem_range_subspaceChainIncl_iff.mp (LinearMap.mem_range_self _ α)) T₁ hT₁
      have hT₂U : T₂.submodule ≤ U :=
        (mem_range_subspaceChainIncl_iff.mp (LinearMap.mem_range_self _ α)) T₂ hT₂
      have hinf_dim := finrank_inf_eq_of_not_le hU hV hSU
      have h1 : T₁.submodule = S.submodule ⊓ U := Submodule.eq_of_le_of_finrank_eq
        (le_inf hT₁S hT₁U) (by rw [T₁.finrank_submodule, hinf_dim])
      have h2 : T₂.submodule = S.submodule ⊓ U := Submodule.eq_of_le_of_finrank_eq
        (le_inf hT₂S hT₂U) (by rw [T₂.finrank_submodule, hinf_dim])
      exact Grassmannian.ext (h1.trans h2.symm)
    rw [hpart, Finset.card_biUnion hdisj]
    have hconst : ∑ T ∈ z.support, (F T).card = ∑ _ ∈ z.support, Nat.card Fq ^ k := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTU : T.submodule ≤ U :=
        (mem_range_subspaceChainIncl_iff.mp (LinearMap.mem_range_self _ α)) T hT
      exact card_cofaces_outside hU hV hTU
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, subspaceChainIncl_support_card]

/-- **Optimal external filling**: let $U \le V$ have dimensions $2k$ and $2k + 1$, let
$(q + 1) 1_K = 0$, and let $\alpha \in Z_k(U; K)$ have minimum support among the chains
representing its homology class in $H_k(U; K)$. Then every filling $\beta \in C_{k+1}(V; K)$ with
$\partial_{k+1}\beta = \alpha$ satisfies $|\beta| \ge q^k |\alpha|$, and equality is attained by
$\beta_0 = q^{-k}(d_k^V - d_k^U)\alpha$. -/
theorem optimal_external_filling {k : ℕ} (U : Submodule Fq V)
    (hU : Module.finrank Fq U = 2 * k) (hV : Module.finrank Fq V = 2 * k + 1)
    (hq : (Nat.card Fq : K) + 1 = 0) {α : Chain Fq K U k}
    (hαcyc : α ∈ cycles Fq K U k)
    (hαmin : ∀ γ ∈ boundaries Fq K U k, α.support.card ≤ (α + γ).support.card) :
    (∀ β : Chain Fq K V (k + 1), boundaryMap (k + 1) β = subspaceChainIncl U k α →
      Nat.card Fq ^ k * α.support.card ≤ β.support.card) ∧
      let β₀ : Chain Fq K V (k + 1) :=
        ((Nat.card Fq : K) ^ k)⁻¹ •
          (coboundaryChain k (subspaceChainIncl U k α) -
            restrictedCoboundary U k (subspaceChainIncl U k α))
      boundaryMap (k + 1) β₀ = subspaceChainIncl U k α ∧
        β₀.support.card = Nat.card Fq ^ k * α.support.card :=
  ⟨fun _ hβ ↦ optimal_external_filling_le U hU hV hq hαmin hβ,
    optimal_external_filling_attained U hU hV hq hαcyc⟩

end ExternalFillingAttainment

/-! ### 4. Middle-Dimensional Systole and Conjecture -/

section MiddleDimensionalSystole

variable {Fq K V : Type*} [Field Fq] [Finite Fq] [CommRing K] [AddCommGroup V] [Module Fq V]
  [FiniteDimensional Fq V]

variable (Fq K V) in
/-- The middle-dimensional systole
$\mathrm{sys}_d(V; K) = \min \{|\mathrm{supp}(\alpha)| : \alpha \in Z_d(V; K) \setminus
B_d(V; K)\}$ (taking the natural-number infimum, which is $0$ when $H_d(V; K) = 0$). -/
noncomputable def middleDimensionalSystole (d : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ α : Chain Fq K V d,
    α ∈ cycles Fq K V d ∧ α ∉ boundaries Fq K V d ∧ α.support.card = m}

/-- Definitional unfolding of `middleDimensionalSystole`. -/
theorem middleDimensionalSystole_def (d : ℕ) :
    middleDimensionalSystole Fq K V d =
      sInf {m : ℕ | ∃ α : Chain Fq K V d,
        α ∈ cycles Fq K V d ∧ α ∉ boundaries Fq K V d ∧ α.support.card = m} := rfl

/-- Upper bound for `middleDimensionalSystole`: every non-boundary $d$-cycle $\alpha$ satisfies
$\mathrm{sys}_d(V; K) \le |\mathrm{supp}(\alpha)|$. -/
theorem middleDimensionalSystole_le {d : ℕ} {α : Chain Fq K V d}
    (hcyc : α ∈ cycles Fq K V d) (hnbd : α ∉ boundaries Fq K V d) :
    middleDimensionalSystole Fq K V d ≤ α.support.card :=
  Nat.sInf_le ⟨α, hcyc, hnbd, rfl⟩

/-- Lower bound criterion for `middleDimensionalSystole`: if a non-boundary $d$-cycle exists and
every non-boundary $d$-cycle has support size at least $m$, then $m \le \mathrm{sys}_d(V; K)$. -/
theorem le_middleDimensionalSystole {d m : ℕ}
    (hne : ∃ α : Chain Fq K V d, α ∈ cycles Fq K V d ∧ α ∉ boundaries Fq K V d)
    (hm : ∀ α : Chain Fq K V d, α ∈ cycles Fq K V d → α ∉ boundaries Fq K V d →
      m ≤ α.support.card) :
    m ≤ middleDimensionalSystole Fq K V d := by
  obtain ⟨α₀, hcyc, hnbd⟩ := hne
  have hne' : {n : ℕ | ∃ α : Chain Fq K V d,
      α ∈ cycles Fq K V d ∧ α ∉ boundaries Fq K V d ∧ α.support.card = n}.Nonempty :=
    ⟨α₀.support.card, α₀, hcyc, hnbd, rfl⟩
  refine le_csInf hne' ?_
  rintro b ⟨α, hαcyc, hαnbd, rfl⟩
  exact hm α hαcyc hαnbd

/-- Attainment of `middleDimensionalSystole`: whenever a non-boundary $d$-cycle exists, there
exists a non-boundary $d$-cycle realizing support size $\mathrm{sys}_d(V; K)$. -/
theorem exists_cycle_notMem_boundaries_support_card_eq_middleDimensionalSystole {d : ℕ}
    (hne : ∃ α : Chain Fq K V d, α ∈ cycles Fq K V d ∧ α ∉ boundaries Fq K V d) :
    ∃ α : Chain Fq K V d, α ∈ cycles Fq K V d ∧ α ∉ boundaries Fq K V d ∧
      α.support.card = middleDimensionalSystole Fq K V d := by
  obtain ⟨α₀, hcyc, hnbd⟩ := hne
  have hne' : {n : ℕ | ∃ α : Chain Fq K V d,
      α ∈ cycles Fq K V d ∧ α ∉ boundaries Fq K V d ∧ α.support.card = n}.Nonempty :=
    ⟨α₀.support.card, α₀, hcyc, hnbd, rfl⟩
  exact Nat.sInf_mem hne'

/-- Whenever a non-boundary $d$-cycle exists, $\mathrm{sys}_d(V; K) > 0$. -/
theorem middleDimensionalSystole_pos {d : ℕ}
    (hne : ∃ α : Chain Fq K V d, α ∈ cycles Fq K V d ∧ α ∉ boundaries Fq K V d) :
    0 < middleDimensionalSystole Fq K V d := by
  obtain ⟨α, _, hnbd, hcard⟩ :=
    exists_cycle_notMem_boundaries_support_card_eq_middleDimensionalSystole hne
  have h0 : α ≠ 0 := fun h ↦ hnbd (h ▸ (boundaries Fq K V d).zero_mem)
  rw [← hcard, Finset.card_pos]
  exact Finsupp.support_nonempty_iff.mpr h0

private lemma chainMapEquiv_mem_boundaries_iff {W : Type*} [AddCommGroup W] [Module Fq W]
    [FiniteDimensional Fq W] (e : V ≃ₗ[Fq] W) {d : ℕ} (x : Chain Fq K V d) :
    chainMapEquiv e d x ∈ boundaries Fq K W d ↔ x ∈ boundaries Fq K V d := by
  rw [mem_boundaries_iff, mem_boundaries_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(chainMapEquiv e (d + 1)).symm y, ?_⟩
    apply (chainMapEquiv e d).injective
    have hbd : boundaryMap (d + 1)
          (chainMapEquiv e (d + 1) ((chainMapEquiv e (d + 1)).symm y)) =
        chainMapEquiv e d (boundaryMap (d + 1) ((chainMapEquiv e (d + 1)).symm y)) :=
      chainMapEquiv_boundaryMap e (d + 1) ((chainMapEquiv e (d + 1)).symm y)
    rw [← hbd, LinearEquiv.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    refine ⟨chainMapEquiv e (d + 1) y, ?_⟩
    have hbd : boundaryMap (d + 1) (chainMapEquiv e (d + 1) y) =
        chainMapEquiv e d (boundaryMap (d + 1) y) :=
      chainMapEquiv_boundaryMap e (d + 1) y
    exact hbd

/-- Invariance of `middleDimensionalSystole` under $\mathbb{F}_q$-linear equivalences
$e : V \simeq W$. -/
theorem middleDimensionalSystole_congr {W : Type*} [AddCommGroup W] [Module Fq W]
    [FiniteDimensional Fq W] (e : V ≃ₗ[Fq] W) (d : ℕ) :
    middleDimensionalSystole Fq K V d = middleDimensionalSystole Fq K W d := by
  rw [middleDimensionalSystole_def, middleDimensionalSystole_def]
  congr 1
  ext m
  constructor
  · rintro ⟨α, hcyc, hnbd, rfl⟩
    refine ⟨chainMapEquiv e d α, (chainMapEquiv_mem_cycles_iff e α).mpr hcyc, ?_,
      chainMapEquiv_support_card e α⟩
    exact fun hmem ↦ hnbd ((chainMapEquiv_mem_boundaries_iff e α).mp hmem)
  · rintro ⟨β, hcyc, hnbd, rfl⟩
    refine ⟨(chainMapEquiv e d).symm β, ?_, ?_, ?_⟩
    · rw [← chainMapEquiv_mem_cycles_iff e, LinearEquiv.apply_symm_apply]; exact hcyc
    · intro hmem
      apply hnbd
      rw [← (chainMapEquiv e d).apply_symm_apply β]
      exact (chainMapEquiv_mem_boundaries_iff e ((chainMapEquiv e d).symm β)).mpr hmem
    · conv_rhs => rw [← (chainMapEquiv e d).apply_symm_apply β]
      exact (chainMapEquiv_support_card e ((chainMapEquiv e d).symm β)).symm

private lemma subFinset_zero_eq_singleton (L : Grassmannian Fq 1 V) :
    subFinset L.submodule 0 = {Grassmannian.defaultZero Fq V} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  exact ⟨mem_subFinset.mpr (by rw [Grassmannian.defaultZero_submodule]; exact bot_le),
    fun P _ ↦ Grassmannian.subsingleton_zero.elim P _⟩

private lemma boundaryMap_two_apply_of_finrank_two (hV : Module.finrank Fq V = 2)
    (β : Chain Fq K V 2) (L : Grassmannian Fq 1 V) :
    boundaryMap 2 β L = β (Grassmannian.ofFinrankEq hV) := by
  let T := Grassmannian.ofFinrankEq hV
  have hsub2 : Subsingleton (Grassmannian Fq 2 V) :=
    Grassmannian.subsingleton_of_finrank_le (by omega)
  have hβeq : β = β T • basisChain T := by
    classical
    by_cases hT : T ∈ β.support
    · have hβs : β.support = {T} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        exact ⟨hT, fun T' _ ↦ hsub2.elim T' T⟩
      conv_lhs => rw [chain_eq_sum_basisChain β]
      rw [hβs, Finset.sum_singleton]
    · have he : β.support = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T' hT'
        rw [hsub2.elim T' T] at hT'
        exact hT hT'
      conv_lhs => rw [chain_eq_sum_basisChain β]
      rw [he, Finset.sum_empty, Finsupp.notMem_support_iff.mp hT, zero_smul]
  rw [hβeq, map_smul, Finsupp.smul_apply, smul_eq_mul, boundaryMap_basisChain, Finset.sum_apply']
  have hsubT : subFinset T.submodule 1 = univGrFinset Fq V 1 := by
    ext L'
    simp [T, Grassmannian.ofFinrankEq_submodule]
  rw [hsubT]
  classical
  dsimp only [T]
  simp [basisChain_apply]

private lemma two_le_support_card_of_mem_cycles_one' {α : Chain Fq K V 1}
    (h0 : α ≠ 0) (hα : α ∈ cycles Fq K V 1) : 2 ≤ α.support.card := by
  have hpos : 0 < α.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr h0)
  by_contra hlt
  have hcard1 : α.support.card = 1 := by omega
  obtain ⟨L, hsupp⟩ := Finset.card_eq_one.mp hcard1
  have hL : L ∈ α.support := by rw [hsupp]; exact Finset.mem_singleton_self L
  have hαeq : α = α L • basisChain L := by
    conv_lhs => rw [chain_eq_sum_basisChain α]
    rw [hsupp, Finset.sum_singleton]
  have hbd : boundaryMap 1 α (Grassmannian.defaultZero Fq V) = 0 := by
    rw [mem_cycles_iff.mp hα, Finsupp.coe_zero, Pi.zero_apply]
  rw [hαeq, map_smul, Finsupp.smul_apply, smul_eq_mul, boundaryMap_basisChain,
    Finset.sum_apply', subFinset_zero_eq_singleton, Finset.sum_singleton,
    basisChain_apply_self, mul_one] at hbd
  exact Finsupp.mem_support_iff.mp hL hbd

/-- In dimension $2$, the middle-dimensional systole in degree $1$ equals $2$ (over any nontrivial
commutative coefficient ring $K$). -/
theorem middleDimensionalSystole_one [Nontrivial K] (hV : Module.finrank Fq V = 2) :
    middleDimensionalSystole Fq K V 1 = 2 := by
  classical
  let b := Module.finBasisOfFinrankEq Fq V hV
  have hv0 : b 0 ≠ 0 := b.ne_zero 0
  have hv1 : b 1 ≠ 0 := b.ne_zero 1
  have hv2 : b 0 + b 1 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v ↦ b.repr v 0) h
    simp only [map_add, Module.Basis.repr_self, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply, Fin.ext_iff, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    norm_num at h0
  let L₀ : Grassmannian Fq 1 V := ⟨Fq ∙ b 0, inferInstance, finrank_span_singleton hv0⟩
  let L₁ : Grassmannian Fq 1 V := ⟨Fq ∙ b 1, inferInstance, finrank_span_singleton hv1⟩
  let L₂ : Grassmannian Fq 1 V := ⟨Fq ∙ (b 0 + b 1), inferInstance, finrank_span_singleton hv2⟩
  have hne01 : L₀ ≠ L₁ := by
    intro h
    have hmem : b 0 ∈ L₁.submodule := by rw [← h]; exact Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc0 := congrArg (fun v ↦ b.repr v 0) hc
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, Fin.ext_iff] at hc0
    norm_num at hc0
  have hne02 : L₀ ≠ L₂ := by
    intro h
    have hmem : b 0 + b 1 ∈ L₀.submodule := by rw [h]; exact Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc1 := congrArg (fun v ↦ b.repr v 1) hc
    simp only [map_smul, map_add, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff] at hc1
    norm_num at hc1
  have hne12 : L₁ ≠ L₂ := by
    intro h
    have hmem : b 0 + b 1 ∈ L₁.submodule := by rw [h]; exact Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc0 := congrArg (fun v ↦ b.repr v 0) hc
    simp only [map_smul, map_add, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff] at hc0
    norm_num at hc0
  let α : Chain Fq K V 1 := basisChain L₀ - basisChain L₁
  have hsupp : α.support = {L₀, L₁} := by
    ext L
    rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    simp only [α, Finsupp.sub_apply, basisChain_apply]
    by_cases h0 : L₀ = L <;> by_cases h1 : L₁ = L
    · exact False.elim (hne01 (h0.trans h1.symm))
    · simp [h0, h1, one_ne_zero]
    · simp [h0, h1, neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)]
    · simp only [h0, h1, ↓reduceIte, sub_self, ne_eq, not_true_eq_false, false_iff, not_or]
      exact ⟨Ne.symm h0, Ne.symm h1⟩
  have hcard : α.support.card = 2 := by rw [hsupp, Finset.card_pair hne01]
  have hcyc : α ∈ cycles Fq K V 1 := by
    rw [mem_cycles_iff]
    change boundaryMap 1 (basisChain L₀ - basisChain L₁) = 0
    rw [map_sub, boundaryMap_basisChain, boundaryMap_basisChain,
      subFinset_zero_eq_singleton, subFinset_zero_eq_singleton, sub_self]
  have hnbd : α ∉ boundaries Fq K V 1 := by
    intro hmem
    obtain ⟨β, hβ⟩ := mem_boundaries_iff.mp hmem
    have e0 := boundaryMap_two_apply_of_finrank_two hV β L₀
    have e2 := boundaryMap_two_apply_of_finrank_two hV β L₂
    rw [hβ] at e0 e2
    have hα0 : α L₀ = 1 := by
      simp [α, Finsupp.sub_apply, basisChain_apply_self, basisChain_apply_of_ne hne01.symm]
    have hα2 : α L₂ = 0 := by
      simp [α, Finsupp.sub_apply, basisChain_apply_of_ne hne02, basisChain_apply_of_ne hne12]
    rw [hα0] at e0
    rw [hα2] at e2
    exact zero_ne_one (e2.trans e0.symm)
  refine le_antisymm ?_ ?_
  · rw [← hcard]
    exact middleDimensionalSystole_le hcyc hnbd
  · refine le_middleDimensionalSystole ⟨α, hcyc, hnbd⟩ fun γ hγcyc hγnbd ↦ ?_
    have hγ0 : γ ≠ 0 := fun h ↦ hγnbd (h ▸ (boundaries Fq K V 1).zero_mem)
    exact two_le_support_card_of_mem_cycles_one' hγ0 hγcyc

end MiddleDimensionalSystole

section MiddleDimensionalSystoleConjectureSection

/-- **Middle-dimensional systole conjecture** (Tessler–Tzalik, *The Structure of Cycles in
Projective Geometry over $\mathbb{F}_q$*, arXiv:2608.07683): for every $d \ge 1$, every finite
field $\mathbb{F}_q$, and every field $K$ satisfying $(q + 1) 1_K = 0$,
$$\mathrm{sys}_d(\mathbb{F}_q^{2d}; K) = \prod_{i=0}^{d-1} (1 + q^i).$$ -/
def MiddleDimensionalSystoleConjecture : Prop :=
  ∀ (Fq K : Type) [Field Fq] [Finite Fq] [Field K] (d : ℕ),
    1 ≤ d → (Nat.card Fq : K) + 1 = 0 →
    middleDimensionalSystole Fq K (Fin (2 * d) → Fq) d =
      ∏ i ∈ Finset.range d, (1 + Nat.card Fq ^ i)

/-- Definitional equation for `MiddleDimensionalSystoleConjecture`. -/
theorem middleDimensionalSystoleConjecture_def :
    MiddleDimensionalSystoleConjecture =
      (∀ (Fq K : Type) [Field Fq] [Finite Fq] [Field K] (d : ℕ),
        1 ≤ d → (Nat.card Fq : K) + 1 = 0 →
        middleDimensionalSystole Fq K (Fin (2 * d) → Fq) d =
          ∏ i ∈ Finset.range d, (1 + Nat.card Fq ^ i)) := rfl

/-- Unfolding characterization of `MiddleDimensionalSystoleConjecture`. -/
@[simp, grind =]
theorem middleDimensionalSystoleConjecture_iff :
    MiddleDimensionalSystoleConjecture ↔
      ∀ (Fq K : Type) [Field Fq] [Finite Fq] [Field K] (d : ℕ),
        1 ≤ d → (Nat.card Fq : K) + 1 = 0 →
        middleDimensionalSystole Fq K (Fin (2 * d) → Fq) d =
          ∏ i ∈ Finset.range d, (1 + Nat.card Fq ^ i) := Iff.rfl

/-- Coordinate-free equivalence: `MiddleDimensionalSystoleConjecture` holds if and only if
$\mathrm{sys}_d(V; K) = \prod_{i=0}^{d-1} (1 + q^i)$ for every $2d$-dimensional
$\mathbb{F}_q$-vector space $V$ (in any universe `u`). -/
theorem middleDimensionalSystoleConjecture_iff_finrank.{u} :
    MiddleDimensionalSystoleConjecture ↔
      ∀ (Fq K : Type) (V : Type u) [Field Fq] [Finite Fq] [Field K] [AddCommGroup V] [Module Fq V]
        [FiniteDimensional Fq V] (d : ℕ),
        1 ≤ d → Module.finrank Fq V = 2 * d → (Nat.card Fq : K) + 1 = 0 →
        middleDimensionalSystole Fq K V d = ∏ i ∈ Finset.range d, (1 + Nat.card Fq ^ i) := by
  constructor
  · intro h Fq K V _ _ _ _ _ _ d hd hdim hq
    let b := Module.finBasisOfFinrankEq Fq V hdim
    rw [middleDimensionalSystole_congr (K := K) b.equivFun d]
    exact h Fq K d hd hq
  · intro h Fq K _ _ _ d hd hq
    let e : ULift.{u} (Fin (2 * d) → Fq) ≃ₗ[Fq] (Fin (2 * d) → Fq) := ULift.moduleEquiv
    have hdim : Module.finrank Fq (ULift.{u} (Fin (2 * d) → Fq)) = 2 * d := by
      rw [e.finrank_eq, Module.finrank_fin_fun]
    rw [middleDimensionalSystole_congr (K := K) e.symm d]
    exact h Fq K (ULift.{u} (Fin (2 * d) → Fq)) d hd hdim hq

end MiddleDimensionalSystoleConjectureSection

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Coordinate plane $\mathrm{span}\{e_0, e_1\} \le \mathbb{F}_3^3$. -/
noncomputable def witnessSubspace : Submodule (ZMod 3) (Fin 3 → ZMod 3) :=
  Submodule.span (ZMod 3) {Pi.single 0 1, Pi.single 1 1}

/-- Definitional unfolding of `witnessSubspace`. -/
theorem witnessSubspace_def :
    witnessSubspace = Submodule.span (ZMod 3) {Pi.single 0 1, Pi.single 1 1} := rfl

private lemma witness_e0_mem : (Pi.single 0 1 : Fin 3 → ZMod 3) ∈ witnessSubspace :=
  Submodule.subset_span (Set.mem_insert _ _)

private lemma witness_e1_mem : (Pi.single 1 1 : Fin 3 → ZMod 3) ∈ witnessSubspace :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private noncomputable def witnessSubspaceEquiv :
    (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] ↥witnessSubspace where
  toFun w :=
    ⟨w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1,
      Submodule.add_mem _ (Submodule.smul_mem _ _ witness_e0_mem)
        (Submodule.smul_mem _ _ witness_e1_mem)⟩
  map_add' w₁ w₂ := by
    ext i
    simp only [Pi.add_apply, add_smul, AddMemClass.coe_add]
    ring
  map_smul' c w := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, SetLike.val_smul, RingHom.id_apply]
    fin_cases i <;> simp
  invFun v := ![v.1 0, v.1 1]
  left_inv w := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    have hv2 : v.1 2 = 0 := by
      have hv : v.1 ∈ Submodule.span (ZMod 3) {Pi.single 0 1, Pi.single 1 1} := v.2
      rw [Submodule.mem_span_pair] at hv
      obtain ⟨a, b, hab⟩ := hv
      have h2 := congrFun hab 2
      simpa using h2.symm
    fin_cases i <;> simp [hv2]

/-- Dimension of `witnessSubspace`: $\dim_{\mathbb{F}_3} U = 2 \cdot 1$. -/
theorem finrank_witnessSubspace : Module.finrank (ZMod 3) ↥witnessSubspace = 2 * 1 := by
  rw [← witnessSubspaceEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Dimension of the ambient space $\mathbb{F}_3^3$: $\dim_{\mathbb{F}_3} V = 2 \cdot 1 + 1$. -/
theorem finrank_witnessAmbient :
    Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 2 * 1 + 1 := by
  rw [Module.finrank_fin_fun]

/-- Characteristic compatibility for $q = |\mathbb{F}_3| = 3$ and $K = \mathbb{F}_2$:
$(3 : \mathbb{F}_2) + 1 = 0$. -/
theorem zmod3_add_one_zmod2 : (Nat.card (ZMod 3) : ZMod 2) + 1 = 0 := by
  rw [Nat.card_zmod]
  decide

/-- First coordinate line in `witnessSubspace`. -/
noncomputable def witnessLineZero : Grassmannian (ZMod 3) 1 ↥witnessSubspace :=
  ⟨(ZMod 3) ∙ (⟨Pi.single 0 1, Submodule.subset_span (Set.mem_insert _ _)⟩ : ↥witnessSubspace),
    inferInstance, by
      refine finrank_span_singleton fun h ↦ ?_
      have h0 := congrFun (congrArg Subtype.val h) 0
      simp at h0⟩

/-- Second coordinate line in `witnessSubspace`. -/
noncomputable def witnessLineOne : Grassmannian (ZMod 3) 1 ↥witnessSubspace :=
  ⟨(ZMod 3) ∙ (⟨Pi.single 1 1,
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ : ↥witnessSubspace),
    inferInstance, by
      refine finrank_span_singleton fun h ↦ ?_
      have h1 := congrFun (congrArg Subtype.val h) 1
      simp at h1⟩

private lemma witnessLineZero_ne_one : witnessLineZero ≠ witnessLineOne := by
  intro h
  have hmem : (⟨Pi.single 0 1, witness_e0_mem⟩ : ↥witnessSubspace) ∈
      witnessLineOne.submodule := by
    rw [← h]
    exact Submodule.subset_span rfl
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hc0 := congrFun (congrArg Subtype.val hc) 0
  simp at hc0

/-- Concrete non-boundary $1$-cycle $[L_0] - [L_1] \in Z_1(U; \mathbb{F}_2) \setminus
B_1(U; \mathbb{F}_2)$ inside `witnessSubspace`. -/
noncomputable def witnessCycle : Chain (ZMod 3) (ZMod 2) ↥witnessSubspace 1 :=
  basisChain witnessLineZero - basisChain witnessLineOne

/-- `witnessCycle` has support size $2$. -/
theorem witnessCycle_support_card : witnessCycle.support.card = 2 := by
  classical
  have hsupp : witnessCycle.support = {witnessLineZero, witnessLineOne} := by
    ext L
    rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    simp only [witnessCycle, Finsupp.sub_apply, basisChain_apply]
    by_cases h0 : witnessLineZero = L <;> by_cases h1 : witnessLineOne = L
    · exact False.elim (witnessLineZero_ne_one (h0.trans h1.symm))
    · simp [h0, h1]
    · simp [h0, h1]
    · simp only [h0, h1, ↓reduceIte, sub_self, ne_eq, not_true_eq_false, false_iff, not_or]
      exact ⟨Ne.symm h0, Ne.symm h1⟩
  rw [hsupp, Finset.card_pair witnessLineZero_ne_one]

/-- `witnessCycle` is a $1$-cycle in `witnessSubspace`. -/
theorem witnessCycle_mem_cycles :
    witnessCycle ∈ cycles (ZMod 3) (ZMod 2) ↥witnessSubspace 1 := by
  rw [mem_cycles_iff]
  change boundaryMap 1 (basisChain witnessLineZero - basisChain witnessLineOne) = 0
  rw [map_sub, boundaryMap_basisChain, boundaryMap_basisChain,
    subFinset_zero_eq_singleton, subFinset_zero_eq_singleton, sub_self]

private lemma witness_e2_ne_zero :
    (⟨Pi.single 0 1 + Pi.single 1 1,
      Submodule.add_mem _ witness_e0_mem witness_e1_mem⟩ : ↥witnessSubspace) ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg Subtype.val h) 0
  simp at h0

/-- `witnessCycle` does not lie in $B_1(U; \mathbb{F}_2)$. -/
theorem witnessCycle_notMem_boundaries :
    witnessCycle ∉ boundaries (ZMod 3) (ZMod 2) ↥witnessSubspace 1 := by
  intro hmem
  obtain ⟨β, hβ⟩ := mem_boundaries_iff.mp hmem
  let L₂ : Grassmannian (ZMod 3) 1 ↥witnessSubspace :=
    ⟨(ZMod 3) ∙ (⟨Pi.single 0 1 + Pi.single 1 1,
      Submodule.add_mem _ witness_e0_mem witness_e1_mem⟩ : ↥witnessSubspace),
      inferInstance, finrank_span_singleton witness_e2_ne_zero⟩
  have hne02 : witnessLineZero ≠ L₂ := by
    intro h
    have hm : (⟨Pi.single 0 1 + Pi.single 1 1,
        Submodule.add_mem _ witness_e0_mem witness_e1_mem⟩ : ↥witnessSubspace) ∈
        witnessLineZero.submodule := by
      rw [h]
      exact Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
    have hc1 := congrFun (congrArg Subtype.val hc) 1
    simp at hc1
  have hne12 : witnessLineOne ≠ L₂ := by
    intro h
    have hm : (⟨Pi.single 0 1 + Pi.single 1 1,
        Submodule.add_mem _ witness_e0_mem witness_e1_mem⟩ : ↥witnessSubspace) ∈
        witnessLineOne.submodule := by
      rw [h]
      exact Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
    have hc0 := congrFun (congrArg Subtype.val hc) 0
    simp at hc0
  have e0 := boundaryMap_two_apply_of_finrank_two finrank_witnessSubspace β witnessLineZero
  have e2 := boundaryMap_two_apply_of_finrank_two finrank_witnessSubspace β L₂
  rw [hβ] at e0 e2
  have hw0 : witnessCycle witnessLineZero = 1 := by
    simp [witnessCycle, Finsupp.sub_apply, basisChain_apply_self,
      basisChain_apply_of_ne witnessLineZero_ne_one.symm]
  have hw2 : witnessCycle L₂ = 0 := by
    simp [witnessCycle, Finsupp.sub_apply, basisChain_apply_of_ne hne02,
      basisChain_apply_of_ne hne12]
  rw [hw0] at e0
  rw [hw2] at e2
  exact zero_ne_one (e2.trans e0.symm)

/-- `witnessCycle` has minimum support among all representatives of its homology class in
$H_1(U; \mathbb{F}_2)$. -/
theorem witnessCycle_min_support :
    ∀ γ ∈ boundaries (ZMod 3) (ZMod 2) ↥witnessSubspace 1,
      witnessCycle.support.card ≤ (witnessCycle + γ).support.card := by
  intro γ hγ
  rw [witnessCycle_support_card]
  have hγcyc : γ ∈ cycles (ZMod 3) (ZMod 2) ↥witnessSubspace 1 :=
    boundaries_le_cycles zmod3_add_one_zmod2 1 hγ
  have hsum_cyc : witnessCycle + γ ∈ cycles (ZMod 3) (ZMod 2) ↥witnessSubspace 1 :=
    (cycles (ZMod 3) (ZMod 2) ↥witnessSubspace 1).add_mem witnessCycle_mem_cycles hγcyc
  have hsum_ne : witnessCycle + γ ≠ 0 := by
    intro h0
    apply witnessCycle_notMem_boundaries
    have heq : witnessCycle = -γ := eq_neg_of_add_eq_zero_left h0
    rw [heq]
    exact (boundaries (ZMod 3) (ZMod 2) ↥witnessSubspace 1).neg_mem hγ
  exact two_le_support_card_of_mem_cycles_one' hsum_ne hsum_cyc

/-- Intended-domain witness for `optimal_external_filling` at $k = 1$, $\mathbb{F}_3^2 \subset
\mathbb{F}_3^3$, $K = \mathbb{F}_2$: every external filling of `witnessCycle` in $\mathbb{F}_3^3$
has support at least $6$, and the coboundary filling attains support size $6$. -/
theorem optimal_external_filling_witness :
    (∀ β : Chain (ZMod 3) (ZMod 2) (Fin 3 → ZMod 3) 2,
      boundaryMap 2 β = subspaceChainIncl witnessSubspace 1 witnessCycle →
      6 ≤ β.support.card) ∧
      let β₀ : Chain (ZMod 3) (ZMod 2) (Fin 3 → ZMod 3) 2 :=
        ((Nat.card (ZMod 3) : ZMod 2) ^ 1)⁻¹ •
          (coboundaryChain 1 (subspaceChainIncl witnessSubspace 1 witnessCycle) -
            restrictedCoboundary witnessSubspace 1
              (subspaceChainIncl witnessSubspace 1 witnessCycle))
      boundaryMap 2 β₀ = subspaceChainIncl witnessSubspace 1 witnessCycle ∧
        β₀.support.card = 6 := by
  have hmain := optimal_external_filling witnessSubspace finrank_witnessSubspace
    finrank_witnessAmbient zmod3_add_one_zmod2 witnessCycle_mem_cycles
    witnessCycle_min_support
  rw [witnessCycle_support_card, Nat.card_zmod, pow_one] at hmain
  refine ⟨hmain.1, ?_⟩
  dsimp only
  rw [Nat.card_zmod]
  exact hmain.2

end NonVacuityWitness

end Papers.arxiv_2608_07683

end
