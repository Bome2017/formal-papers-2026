module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Finkel, Jérôme Leroux, "Extending the
   Ginsburg-Spanier Theorem to Functions and Mixed Arithmetic", arXiv:2607.05701,
   https://arxiv.org/abs/2607.05701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2607_05701.Defs
public import Papers.arxiv_2607_05701.Polyhedra
public import Papers.arxiv_2607_05701.IntegerTheory
public import Papers.arxiv_2607_05701.MixedLang

import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Linear Sets and Semi-Polinear Sets (Sections 5.1–5.4)

This module formalizes Sections 5.1–5.4 of Finkel and Leroux,
*Extending the Ginsburg--Spanier Theorem to Functions and Mixed Arithmetic* (`arXiv:2607.05701`).

## Main results

- `prop_closure` (Proposition `prop:closure`, `main.tex:522-576`): the class of semi-polinear
  subsets of `ℝ^n` is closed under finite union, finite intersection, complement, and component
  removal (`removeCoord`).
- `thm_mixed_sets` (Theorem `thm:mixed-sets`, `main.tex:585-622`): the class of semi-polinear
  sets and the class of mixed-linear (`FO(ℝ, ℤ, +, ≤)`-definable) sets are equal.
- `rem_wei99_nat_mixedDefinable` and `rem_wei99_nat_not_finite_union_interval_add_int_mul`
  (Remark `rem:wei99`, `main.tex:624-652`): `ℕ ⊆ ℝ` is mixed-linear (semi-polinear), yet not a
  finite union of sets `J + pℤ` with `J ⊆ ℝ` an interval and `p ∈ ℤ`.
- `rem_wei99_debt` (Remark `rem:wei99-debt`, `main.tex:654-665`): every mixed-definable subset
  of `ℝ^n` is a finite union of sets `D + Z` with `D ⊆ [0, 1)^n` definable in `FO(ℝ, +, ≤)` and
  `Z ⊆ ℤ^n` definable in `FO(ℤ, +, ≤)`.
-/

public section

namespace Papers.arxiv_2607_05701

open FirstOrder FirstOrder.Language Set
open scoped Pointwise

/-! ### Basic Properties and Closure of Semi-Polinear Sets (Section 5.3) -/

/-- Minkowski sum of a subset `C ⊆ ℝ^n` and an integer subset `Z ⊆ ℤ^n` embedded in `ℝ^n`. -/
private def sumPolinear {n : ℕ} (C : Set (Fin n → ℝ)) (Z : Set (Fin n → ℤ)) :
    Set (Fin n → ℝ) :=
  { s | ∃ c ∈ C, ∃ z ∈ Z, s = c + intVecToReal z }

private theorem mem_sumPolinear_iff_of_subset_unitCube {n : ℕ}
    {C : Set (Fin n → ℝ)} {Z : Set (Fin n → ℤ)} (hC : C ⊆ unitCube n) {s : Fin n → ℝ} :
    s ∈ sumPolinear C Z ↔ vecFract s ∈ C ∧ vecFloor s ∈ Z := by
  constructor
  · rintro ⟨c, hc, z, hz, rfl⟩
    have hEq := unique_fract_floor_decomp (hC hc) (z := z)
    rw [hEq.1, hEq.2]
    exact ⟨hc, hz⟩
  · rintro ⟨hc, hz⟩
    exact ⟨vecFract s, hc, vecFloor s, hz, (vecFract_add_vecFloor s).symm⟩

private theorem sumPolinear_inter_of_subset_unitCube {n : ℕ}
    {C₁ C₂ : Set (Fin n → ℝ)} {Z₁ Z₂ : Set (Fin n → ℤ)}
    (hC₁ : C₁ ⊆ unitCube n) (hC₂ : C₂ ⊆ unitCube n) :
    sumPolinear C₁ Z₁ ∩ sumPolinear C₂ Z₂ = sumPolinear (C₁ ∩ C₂) (Z₁ ∩ Z₂) := by
  ext s
  rw [Set.mem_inter_iff, mem_sumPolinear_iff_of_subset_unitCube hC₁,
    mem_sumPolinear_iff_of_subset_unitCube hC₂,
    mem_sumPolinear_iff_of_subset_unitCube (Set.inter_subset_left.trans hC₁)]
  simp only [Set.mem_inter_iff]
  tauto

private theorem sumPolinear_compl_of_subset_unitCube {n : ℕ}
    {C : Set (Fin n → ℝ)} {Z : Set (Fin n → ℤ)} (hC : C ⊆ unitCube n) :
    (sumPolinear C Z)ᶜ =
      sumPolinear (unitCube n \ C) Set.univ ∪ sumPolinear C Zᶜ := by
  ext s
  rw [Set.mem_compl_iff, Set.mem_union, mem_sumPolinear_iff_of_subset_unitCube hC,
    mem_sumPolinear_iff_of_subset_unitCube Set.sdiff_subset,
    mem_sumPolinear_iff_of_subset_unitCube hC]
  have hfr : vecFract s ∈ unitCube n := vecFract_mem_unitCube s
  simp only [Set.mem_sdiff, Set.mem_univ, and_true, Set.mem_compl_iff, hfr, true_and]
  tauto

/-- Every polinear set is semi-polinear. -/
theorem IsPolinear.isSemiPolinear {n : ℕ} {L : Set (Fin n → ℝ)} (hL : IsPolinear L) :
    IsSemiPolinear L := by
  rw [isSemiPolinear_iff]
  exact ⟨{L}, Set.finite_singleton L, by simpa using hL, by simp⟩

/-- The empty set is semi-polinear. -/
theorem IsSemiPolinear.empty (n : ℕ) : IsSemiPolinear (∅ : Set (Fin n → ℝ)) := by
  rw [isSemiPolinear_iff]
  exact ⟨∅, Set.finite_empty, by simp, by simp⟩

/-- The whole space `ℝ^n` is polinear (`[0, 1)^n + 0 + ℤ^n`). -/
theorem IsPolinear.univ (n : ℕ) : IsPolinear (Set.univ : Set (Fin n → ℝ)) := by
  rw [isPolinear_iff]
  have hfg : (⊤ : AddSubmonoid (Fin n → ℤ)).FG := by
    have : AddMonoid.FG (Fin n → ℤ) := addMonoid_fg_fun_int
    exact AddSubmonoid.isAddFG_top_iff.mpr this
  have h0 : (0 : Fin n → ℝ) ∈ unitCube n := by
    rw [mem_unitCube_iff]
    intro i; simp
  refine ⟨unitCube n, 0, ⊤, IsPolyhedralConvex.unitCube n, Subset.rfl, ⟨0, h0⟩, hfg, ?_⟩
  ext s
  simp only [Set.mem_univ, Set.mem_ofPred_eq, zero_add, AddSubmonoid.mem_top, true_and, true_iff]
  exact ⟨vecFract s, vecFract_mem_unitCube s, vecFloor s, (vecFract_add_vecFloor s).symm⟩

/-- The whole space `ℝ^n` is semi-polinear. -/
theorem IsSemiPolinear.univ (n : ℕ) : IsSemiPolinear (Set.univ : Set (Fin n → ℝ)) :=
  (IsPolinear.univ n).isSemiPolinear

/-- Finite union of two semi-polinear sets is semi-polinear. -/
theorem IsSemiPolinear.union {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsSemiPolinear S₁) (h₂ : IsSemiPolinear S₂) : IsSemiPolinear (S₁ ∪ S₂) := by
  rw [isSemiPolinear_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨L₁, hf₁, hp₁, rfl⟩
  rcases h₂ with ⟨L₂, hf₂, hp₂, rfl⟩
  refine ⟨L₁ ∪ L₂, hf₁.union hf₂, fun L hL ↦ hL.elim (hp₁ L) (hp₂ L), ?_⟩
  rw [Set.sUnion_union]

/-- Any finite union of semi-polinear sets is semi-polinear. -/
theorem IsSemiPolinear.sUnion {n : ℕ} {F : Set (Set (Fin n → ℝ))} (hF : F.Finite)
    (hmem : ∀ S ∈ F, IsSemiPolinear S) : IsSemiPolinear (⋃₀ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using IsSemiPolinear.empty n
  | insert S F' ih =>
    simp_rw [Set.mem_insert_iff, forall_eq_or_imp] at hmem
    rw [Set.sUnion_insert]
    exact hmem.1.union (ih hmem.2)

/-- Any finite indexed union of semi-polinear sets is semi-polinear. -/
theorem IsSemiPolinear.biUnion {n : ℕ} {ι : Type*} {I : Set ι} (hI : I.Finite)
    {S : ι → Set (Fin n → ℝ)} (hS : ∀ i ∈ I, IsSemiPolinear (S i)) :
    IsSemiPolinear (⋃ i ∈ I, S i) := by
  have heq : (⋃ i ∈ I, S i) = ⋃₀ (S '' I) := by
    ext x; simp
  rw [heq]
  exact IsSemiPolinear.sUnion (hI.image S) (by rintro _ ⟨i, hi, rfl⟩; exact hS i hi)

/-- For a polyhedral convex `C ⊆ [0, 1)^n` and a semilinear set `Z ⊆ ℤ^n`, `C + Z` is
semi-polinear. -/
private theorem isSemiPolinear_sumPolinear_polyhedral {n : ℕ}
    {C : Set (Fin n → ℝ)} {Z : Set (Fin n → ℤ)}
    (hC : IsPolyhedralConvex C) (hC_sub : C ⊆ unitCube n) (hZ : IsSemilinearSet Z) :
    IsSemiPolinear (sumPolinear C Z) := by
  by_cases hCne : C.Nonempty
  · rw [isSemilinearSet_iff] at hZ
    rcases hZ with ⟨Lfin, hL, rfl⟩
    have heq : sumPolinear C (⋃₀ (Lfin : Set (Set (Fin n → ℤ)))) =
        ⋃ K ∈ (Lfin : Set (Set (Fin n → ℤ))), sumPolinear C K := by
      ext s
      simp only [sumPolinear, Set.mem_ofPred_eq, Set.mem_sUnion, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨c, hc, z, ⟨K, hK, hz⟩, rfl⟩
        exact ⟨K, hK, c, hc, z, hz, rfl⟩
      · rintro ⟨K, hK, c, hc, z, hz, rfl⟩
        exact ⟨c, hc, z, ⟨K, hK, hz⟩, rfl⟩
    rw [heq]
    refine IsSemiPolinear.biUnion Lfin.finite_toSet fun K hK ↦ ?_
    have hKlin : IsLinearSet K := hL K hK
    rw [isLinearSet_iff_exists_fg_eq_vadd] at hKlin
    rcases hKlin with ⟨b, M, hM, rfl⟩
    refine IsPolinear.isSemiPolinear ?_
    rw [isPolinear_iff]
    refine ⟨C, b, M, hC, hC_sub, hCne, hM, ?_⟩
    ext s
    simp only [sumPolinear, Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    constructor
    · rintro ⟨c, hc, z, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨c, hc, m, hm, rfl⟩
    · rintro ⟨c, hc, m, hm, rfl⟩
      exact ⟨c, hc, b + m, ⟨m, hm, rfl⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hCne
    have heq : sumPolinear C Z = ∅ := by
      ext s; simp [sumPolinear, hCne]
    rw [heq]
    exact IsSemiPolinear.empty n

/-- For a finite union of polyhedra `D ⊆ [0, 1)^n` and a semilinear set `Z ⊆ ℤ^n`, `D + Z` is
semi-polinear. -/
private theorem isSemiPolinear_sumPolinear_finitePolyhedral {n : ℕ}
    {D : Set (Fin n → ℝ)} {Z : Set (Fin n → ℤ)}
    (hD : IsFinitePolyhedralUnion D) (hD_sub : D ⊆ unitCube n) (hZ : IsSemilinearSet Z) :
    IsSemiPolinear (sumPolinear D Z) := by
  rw [isFinitePolyhedralUnion_iff] at hD
  rcases hD with ⟨Cs, hfin, hP, rfl⟩
  have heq : sumPolinear (⋃₀ Cs) Z = ⋃ C ∈ Cs, sumPolinear C Z := by
    ext s
    simp only [sumPolinear, Set.mem_ofPred_eq, Set.mem_sUnion, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨c, ⟨C, hC, hc⟩, z, hz, rfl⟩
      exact ⟨C, hC, c, hc, z, hz, rfl⟩
    · rintro ⟨C, hC, c, hc, z, hz, rfl⟩
      exact ⟨c, ⟨C, hC, hc⟩, z, hz, rfl⟩
  rw [heq]
  refine IsSemiPolinear.biUnion hfin fun C hC ↦
    isSemiPolinear_sumPolinear_polyhedral (hP C hC)
      ((Set.subset_sUnion_of_mem hC).trans hD_sub) hZ

private theorem isPolinear_inter {n : ℕ} {L₁ L₂ : Set (Fin n → ℝ)}
    (h₁ : IsPolinear L₁) (h₂ : IsPolinear L₂) : IsSemiPolinear (L₁ ∩ L₂) := by
  rw [isPolinear_iff] at h₁ h₂
  rcases h₁ with ⟨C₁, b₁, M₁, hC₁, hsub₁, _, hM₁, rfl⟩
  rcases h₂ with ⟨C₂, b₂, M₂, hC₂, hsub₂, _, hM₂, rfl⟩
  have : AddMonoid.FG (Fin n → ℤ) := addMonoid_fg_fun_int
  have hZ₁ : IsSemilinearSet (b₁ +ᵥ (M₁ : Set (Fin n → ℤ))) :=
    (isLinearSet_iff_exists_fg_eq_vadd.mpr ⟨b₁, M₁, hM₁, rfl⟩).isSemilinearSet
  have hZ₂ : IsSemilinearSet (b₂ +ᵥ (M₂ : Set (Fin n → ℤ))) :=
    (isLinearSet_iff_exists_fg_eq_vadd.mpr ⟨b₂, M₂, hM₂, rfl⟩).isSemilinearSet
  have hEq₁ : { s | ∃ c ∈ C₁, ∃ m ∈ M₁, s = c + intVecToReal (b₁ + m) } =
      sumPolinear C₁ (b₁ +ᵥ (M₁ : Set (Fin n → ℤ))) := by
    ext s
    simp only [sumPolinear, Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact ⟨fun ⟨c, hc, m, hm, h⟩ ↦ ⟨c, hc, b₁ + m, ⟨m, hm, rfl⟩, h⟩,
      fun ⟨c, hc, _, ⟨m, hm, rfl⟩, h⟩ ↦ ⟨c, hc, m, hm, h⟩⟩
  have hEq₂ : { s | ∃ c ∈ C₂, ∃ m ∈ M₂, s = c + intVecToReal (b₂ + m) } =
      sumPolinear C₂ (b₂ +ᵥ (M₂ : Set (Fin n → ℤ))) := by
    ext s
    simp only [sumPolinear, Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact ⟨fun ⟨c, hc, m, hm, h⟩ ↦ ⟨c, hc, b₂ + m, ⟨m, hm, rfl⟩, h⟩,
      fun ⟨c, hc, _, ⟨m, hm, rfl⟩, h⟩ ↦ ⟨c, hc, m, hm, h⟩⟩
  rw [hEq₁, hEq₂, sumPolinear_inter_of_subset_unitCube hsub₁ hsub₂]
  exact isSemiPolinear_sumPolinear_polyhedral (hC₁.inter hC₂)
    (Set.inter_subset_left.trans hsub₁) (hZ₁.inter hZ₂)

/-- Intersection of two semi-polinear sets is semi-polinear. -/
theorem IsSemiPolinear.inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsSemiPolinear S₁) (h₂ : IsSemiPolinear S₂) : IsSemiPolinear (S₁ ∩ S₂) := by
  rw [isSemiPolinear_iff] at h₁ h₂
  rcases h₁ with ⟨L₁, hf₁, hp₁, rfl⟩
  rcases h₂ with ⟨L₂, hf₂, hp₂, rfl⟩
  have heq : (⋃₀ L₁) ∩ (⋃₀ L₂) = ⋃ p ∈ L₁ ×ˢ L₂, (p.1 ∩ p.2) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_iUnion, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨⟨a, ha, hsa⟩, ⟨b, hb, hsb⟩⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hsa, hsb⟩,
      fun ⟨a, b, ⟨ha, hb⟩, hsa, hsb⟩ ↦ ⟨⟨a, ha, hsa⟩, ⟨b, hb, hsb⟩⟩⟩
  rw [heq]
  exact IsSemiPolinear.biUnion (hf₁.prod hf₂) fun p hp ↦
    isPolinear_inter (hp₁ p.1 hp.1) (hp₂ p.2 hp.2)

/-- Any finite intersection of semi-polinear sets is semi-polinear. -/
theorem IsSemiPolinear.sInter {n : ℕ} {F : Set (Set (Fin n → ℝ))} (hF : F.Finite)
    (hmem : ∀ S ∈ F, IsSemiPolinear S) : IsSemiPolinear (⋂₀ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using IsSemiPolinear.univ n
  | insert S F' ih =>
    simp_rw [Set.mem_insert_iff, forall_eq_or_imp] at hmem
    rw [Set.sInter_insert]
    exact hmem.1.inter (ih hmem.2)

private theorem isPolinear_compl {n : ℕ} {L : Set (Fin n → ℝ)} (hL : IsPolinear L) :
    IsSemiPolinear Lᶜ := by
  rw [isPolinear_iff] at hL
  rcases hL with ⟨C, b, M, hC, hsub, _, hM, rfl⟩
  have : AddMonoid.FG (Fin n → ℤ) := addMonoid_fg_fun_int
  have hZ : IsSemilinearSet (b +ᵥ (M : Set (Fin n → ℤ))) :=
    (isLinearSet_iff_exists_fg_eq_vadd.mpr ⟨b, M, hM, rfl⟩).isSemilinearSet
  have hEq : { s | ∃ c ∈ C, ∃ m ∈ M, s = c + intVecToReal (b + m) } =
      sumPolinear C (b +ᵥ (M : Set (Fin n → ℤ))) := by
    ext s
    simp only [sumPolinear, Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
    exact ⟨fun ⟨c, hc, m, hm, h⟩ ↦ ⟨c, hc, b + m, ⟨m, hm, rfl⟩, h⟩,
      fun ⟨c, hc, _, ⟨m, hm, rfl⟩, h⟩ ↦ ⟨c, hc, m, hm, h⟩⟩
  rw [hEq, sumPolinear_compl_of_subset_unitCube hsub]
  have hdiff : IsFinitePolyhedralUnion (unitCube n \ C) := by
    rw [Set.sdiff_eq]
    exact (IsPolyhedralConvex.unitCube n).isFinitePolyhedralUnion.inter
      hC.compl_isFinitePolyhedralUnion
  exact (isSemiPolinear_sumPolinear_finitePolyhedral hdiff Set.sdiff_subset
    IsSemilinearSet.univ).union (isSemiPolinear_sumPolinear_polyhedral hC hsub hZ.compl)

/-- Complement of a semi-polinear set is semi-polinear. -/
theorem IsSemiPolinear.compl {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemiPolinear S) :
    IsSemiPolinear Sᶜ := by
  rw [isSemiPolinear_iff] at hS
  rcases hS with ⟨Lset, hfin, hP, rfl⟩
  induction Lset, hfin using Set.Finite.induction_on with
  | empty => simpa using IsSemiPolinear.univ n
  | insert L Lset' ih =>
    simp_rw [Set.mem_insert_iff, forall_eq_or_imp] at hP
    rw [Set.sUnion_insert, Set.compl_union]
    exact (isPolinear_compl hP.1).inter (ih hP.2)

/-- Set difference of two semi-polinear sets is semi-polinear. -/
theorem IsSemiPolinear.sdiff {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsSemiPolinear S₁) (h₂ : IsSemiPolinear S₂) : IsSemiPolinear (S₁ \ S₂) :=
  h₁.inter h₂.compl

/-- Component removal of a single polinear set is polinear. -/
theorem IsPolinear.removeCoord {n : ℕ} (i : Fin (n + 1)) {L : Set (Fin (n + 1) → ℝ)}
    (hL : IsPolinear L) : IsPolinear (arxiv_2607_05701.removeCoord i L) := by
  rw [isPolinear_iff] at hL ⊢
  rcases hL with ⟨C, b, M, hC, hsub, ⟨c₀, hc₀⟩, hM, rfl⟩
  let delHom : (Fin (n + 1) → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun z j ↦ z (i.succAbove j)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨arxiv_2607_05701.removeCoord i C, delHom b, M.map delHom, hC.removeCoord i, ?_, ?_,
    hM.map delHom, ?_⟩
  · intro c' hc'
    rcases mem_removeCoord_iff.mp hc' with ⟨r, hr⟩
    have hcube := mem_unitCube_iff.mp (hsub hr)
    rw [mem_unitCube_iff]
    intro j
    simpa [Fin.insertNth_apply_succAbove] using hcube (i.succAbove j)
  · refine ⟨fun j ↦ c₀ (i.succAbove j), mem_removeCoord_iff.mpr ⟨c₀ i, ?_⟩⟩
    convert hc₀ using 1
    exact Fin.insertNth_self_removeNth i c₀
  · ext s'
    simp only [mem_removeCoord_iff, Set.mem_ofPred_eq, AddSubmonoid.mem_map]
    constructor
    · rintro ⟨r, c, hc, m, hm, heq⟩
      refine ⟨fun j ↦ c (i.succAbove j),
        ⟨c i, by convert hc using 1; exact Fin.insertNth_self_removeNth i c⟩,
        delHom m, ⟨m, hm, rfl⟩, ?_⟩
      ext j
      have hj := congr_fun heq (i.succAbove j)
      simpa [Fin.insertNth_apply_succAbove, intVecToReal_apply, delHom] using hj
    · rintro ⟨c', ⟨rc, hrc⟩, m', ⟨m, hm, rfl⟩, rfl⟩
      refine ⟨rc + (((b + m) i : ℤ) : ℝ), Fin.insertNth i rc c', hrc, m, hm, ?_⟩
      ext k
      refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
      · simp [Fin.insertNth_apply_same, intVecToReal_apply]
      · simp [Fin.insertNth_apply_succAbove, intVecToReal_apply, delHom]

/-- Component removal of a semi-polinear set is semi-polinear. -/
theorem IsSemiPolinear.removeCoord {n : ℕ} (i : Fin (n + 1)) {S : Set (Fin (n + 1) → ℝ)}
    (hS : IsSemiPolinear S) : IsSemiPolinear (arxiv_2607_05701.removeCoord i S) := by
  rw [isSemiPolinear_iff] at hS ⊢
  rcases hS with ⟨Lset, hfin, hP, rfl⟩
  refine ⟨arxiv_2607_05701.removeCoord i '' Lset, hfin.image _, ?_, ?_⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact (hP L hL).removeCoord i
  · ext x
    simp only [mem_removeCoord_iff, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨r, L, hL, hr⟩ ↦ ⟨L, hL, r, hr⟩, fun ⟨L, hL, r, hr⟩ ↦ ⟨r, L, hL, hr⟩⟩

/-- **Proposition `prop:closure` (Section 5.3, `main.tex:522-576`).**
The class of semi-polinear sets is closed under finite union, finite intersection, complement,
and component removal. -/
theorem prop_closure {n : ℕ} :
    (∀ F : Set (Set (Fin n → ℝ)), F.Finite → (∀ S ∈ F, IsSemiPolinear S) →
      IsSemiPolinear (⋃₀ F)) ∧
    (∀ F : Set (Set (Fin n → ℝ)), F.Finite → (∀ S ∈ F, IsSemiPolinear S) →
      IsSemiPolinear (⋂₀ F)) ∧
    (∀ S : Set (Fin n → ℝ), IsSemiPolinear S → IsSemiPolinear Sᶜ) ∧
    (∀ (i : Fin (n + 1)) (S : Set (Fin (n + 1) → ℝ)),
      IsSemiPolinear S → IsSemiPolinear (removeCoord i S)) :=
  ⟨fun _ hF h ↦ IsSemiPolinear.sUnion hF h,
   fun _ hF h ↦ IsSemiPolinear.sInter hF h,
   fun _ hS ↦ hS.compl,
   fun i _ hS ↦ hS.removeCoord i⟩

/-! ### Theorem `thm:mixed-sets`: Mixed-Linear Sets Are Semi-Polinear (Section 5.4) -/

/-- If `D ⊆ ℝ^n` is `FO(ℝ, +, ≤)`-definable and `Z ⊆ ℤ^n` is `FO(ℤ, +, ≤)`-definable, then
`D + Z = { c + z | c ∈ D, z ∈ Z }` is `FO(ℝ, ℤ, +, ≤)`-definable. -/
private theorem isMixedDefinable_sumPolinear {n : ℕ} {D : Set (Fin n → ℝ)} {Z : Set (Fin n → ℤ)}
    (hD : IsRealAddDefinable D) (hZ : IsIntAddDefinable Z) :
    IsMixedDefinable (sumPolinear D Z) := by
  have hDm : (∅ : Set ℝ).Definable mixedLang D := isMixedDefinable_iff.mp hD.isMixedDefinable
  have hZm : (∅ : Set ℝ).Definable mixedLang (intVecToReal '' Z) :=
    isMixedDefinable_iff.mp hZ.image_intVecToReal_isMixedDefinable
  let fD : Fin n → Fin n ⊕ (Fin n ⊕ Fin n) := fun i ↦ Sum.inr (Sum.inl i)
  let fZ : Fin n → Fin n ⊕ (Fin n ⊕ Fin n) := fun i ↦ Sum.inr (Sum.inr i)
  have h1 := hDm.preimage_comp fD
  have h2 := hZm.preimage_comp fZ
  have h3 : (∅ : Set ℝ).Definable mixedLang
      { u : Fin n ⊕ (Fin n ⊕ Fin n) → ℝ |
        ∀ i : Fin n, u (Sum.inl i) = u (Sum.inr (Sum.inl i)) + u (Sum.inr (Sum.inr i)) } := by
    have hcoord : ∀ i : Fin n,
        (∅ : Set ℝ).Definable mixedLang
          { u : Fin n ⊕ (Fin n ⊕ Fin n) → ℝ |
            u (Sum.inl i) = u (Sum.inr (Sum.inl i)) + u (Sum.inr (Sum.inr i)) } := by
      intro i
      rw [Set.empty_definable_iff]
      refine ⟨(Term.var (Sum.inl (Sum.inl i))).bdEqual
        (mixedAdd (Term.var (Sum.inl (Sum.inr (Sum.inl i))))
          (Term.var (Sum.inl (Sum.inr (Sum.inr i))))), ?_⟩
      ext u; rfl
    convert Set.definable_iInter_of_finite hcoord using 1
    ext u; simp
  have hex := (h1.inter (h2.inter h3)).exists_of_finite
  rw [isMixedDefinable_iff]
  convert hex using 1
  ext s
  simp only [sumPolinear, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨c, hc, z, hz, rfl⟩
    refine ⟨Sum.elim c (intVecToReal z), ?_, ?_, fun i ↦ by simp⟩
    · convert hc using 1
      ext i; rfl
    · exact ⟨z, hz, by ext i; rfl⟩
  · rintro ⟨u, huD, ⟨z, hz, huz⟩, hsum⟩
    refine ⟨u ∘ Sum.inl, huD, z, hz, ?_⟩
    ext i
    have hi := hsum i
    have hzi := congr_fun huz i
    simp only [Sum.elim_inl, Sum.elim_inr] at hi
    simp only [Function.comp_apply, fZ, Sum.elim_inr] at hzi
    simp only [Pi.add_apply, Function.comp_apply, intVecToReal_apply]
    rw [hi, ← hzi, intVecToReal_apply]

private def mixedRelTermIdx {n m : ℕ} : mixedRelLang.Term (Fin n ⊕ Fin m) → Fin (n + m)
  | .var (Sum.inl i) => Fin.castAdd m i
  | .var (Sum.inr j) => Fin.natAdd n j
  | .func f _ => f.elim

private theorem realize_mixedRelTermIdx {n m : ℕ} (w : Fin (n + m) → ℝ)
    (t : mixedRelLang.Term (Fin n ⊕ Fin m)) :
    t.realize (Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j))) =
      w (mixedRelTermIdx t) := by
  cases t with
  | var s => rcases s with i | j <;> rfl
  | func f _ => exact f.elim

private theorem boundedFormula_mixedRel_isSemiPolinear {n m : ℕ}
    (φ : mixedRelLang.BoundedFormula (Fin n) m) :
    IsSemiPolinear
      { w : Fin (n + m) → ℝ |
        φ.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
  induction φ with
  | @falsum m =>
    convert IsSemiPolinear.empty (n + m) using 1
    ext w; simp [BoundedFormula.Realize]
  | @equal m t₁ t₂ =>
    classical
    let i := mixedRelTermIdx t₁
    let j := mixedRelTermIdx t₂
    have : AddMonoid.FG (Fin (n + m) → ℤ) := addMonoid_fg_fun_int
    let C : Set (Fin (n + m) → ℝ) := unitCube (n + m) ∩ { c | c i = c j }
    have hCpoly : IsPolyhedralConvex C := by
      refine (IsPolyhedralConvex.unitCube (n + m)).inter ?_
      rw [isPolyhedralConvex_iff]
      refine ⟨[⟨Pi.single i (1 : ℚ) - Pi.single j (1 : ℚ), .eq, 0⟩], ?_⟩
      ext c
      simp only [Set.mem_ofPred_eq, mem_polyhedralSolutionSet_iff, List.mem_singleton, forall_eq,
        LinConstraint.holds_iff, CmpOp.eval_eq, Pi.sub_apply, Rat.cast_sub, sub_mul,
        Finset.sum_sub_distrib, Rat.cast_zero]
      have hsi :
          ∑ p : Fin (n + m), ((Pi.single i (1 : ℚ) : Fin (n + m) → ℚ) p : ℝ) * c p = c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hsj :
          ∑ p : Fin (n + m), ((Pi.single j (1 : ℚ) : Fin (n + m) → ℚ) p : ℝ) * c p = c j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsi, hsj]
      exact sub_eq_zero.symm
    let Z : Set (Fin (n + m) → ℤ) := { z | z i = z j }
    have hZsl : IsSemilinearSet Z := by
      let f₁ : (Fin (n + m) → ℤ) →+ ℤ :=
        { toFun := fun z ↦ z i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      let f₂ : (Fin (n + m) → ℤ) →+ ℤ :=
        { toFun := fun z ↦ z j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      convert isSemilinearSet_setOfPred_eq (0 : ℤ) (0 : ℤ) f₁ f₂ using 1
      ext z; simp [Z, f₁, f₂]
    have hsp := isSemiPolinear_sumPolinear_polyhedral hCpoly Set.inter_subset_left hZsl
    convert hsp using 1
    ext w
    rw [mem_sumPolinear_iff_of_subset_unitCube Set.inter_subset_left]
    change t₁.realize (Sum.elim (fun p ↦ w (Fin.castAdd m p)) (fun q ↦ w (Fin.natAdd n q))) =
        t₂.realize (Sum.elim (fun p ↦ w (Fin.castAdd m p)) (fun q ↦ w (Fin.natAdd n q))) ↔
      (vecFract w ∈ unitCube (n + m) ∧ vecFract w i = vecFract w j) ∧ vecFloor w i = vecFloor w j
    rw [realize_mixedRelTermIdx, realize_mixedRelTermIdx]
    have hfr := vecFract_mem_unitCube w
    have hfr_pt := mem_unitCube_iff.mp hfr
    have hwi : w i = vecFract w i + (vecFloor w i : ℝ) := by
      have := (congr_fun (vecFract_add_vecFloor w) i).symm
      simpa only [Pi.add_apply, intVecToReal_apply] using this
    have hwj : w j = vecFract w j + (vecFloor w j : ℝ) := by
      have := (congr_fun (vecFract_add_vecFloor w) j).symm
      simpa only [Pi.add_apply, intVecToReal_apply] using this
    constructor
    · intro heq
      have hdiff : ((vecFloor w i - vecFloor w j : ℤ) : ℝ) = vecFract w j - vecFract w i := by
        push_cast; linarith
      have hci := hfr_pt i
      have hcj := hfr_pt j
      have hlt1 : (-1 : ℝ) < ((vecFloor w i - vecFloor w j : ℤ) : ℝ) := by linarith
      have hlt2 : ((vecFloor w i - vecFloor w j : ℤ) : ℝ) < 1 := by linarith
      have hz1 : (-1 : ℤ) < vecFloor w i - vecFloor w j := by exact_mod_cast hlt1
      have hz2 : vecFloor w i - vecFloor w j < 1 := by exact_mod_cast hlt2
      have hzeq : vecFloor w i = vecFloor w j := by omega
      exact ⟨⟨hfr, by rw [hzeq, sub_self, Int.cast_zero] at hdiff; linarith⟩, hzeq⟩
    · rintro ⟨⟨_, hce⟩, hze⟩
      rw [hwi, hwj, hce, hze]
  | @rel m l R ts =>
    classical
    have : AddMonoid.FG (Fin (n + m) → ℤ) := addMonoid_fg_fun_int
    cases R with
    | isInt =>
      let i := mixedRelTermIdx (ts 0)
      let C : Set (Fin (n + m) → ℝ) := unitCube (n + m) ∩ { c | c i = 0 }
      have hCpoly : IsPolyhedralConvex C := by
        refine (IsPolyhedralConvex.unitCube (n + m)).inter ?_
        rw [isPolyhedralConvex_iff]
        refine ⟨[⟨Pi.single i (1 : ℚ), .eq, 0⟩], ?_⟩
        ext c
        simp only [Set.mem_ofPred_eq, mem_polyhedralSolutionSet_iff, List.mem_singleton, forall_eq,
          LinConstraint.holds_iff, CmpOp.eval_eq, Rat.cast_zero]
        have hsi : ∑ p : Fin (n + m),
            ((Pi.single i (1 : ℚ) : Fin (n + m) → ℚ) p : ℝ) * c p = c i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsi]
      have hsp := isSemiPolinear_sumPolinear_polyhedral hCpoly Set.inter_subset_left
        IsSemilinearSet.univ
      convert hsp using 1
      ext w
      rw [mem_sumPolinear_iff_of_subset_unitCube Set.inter_subset_left]
      change (∃ k : ℤ, (k : ℝ) = (ts 0).realize
          (Sum.elim (fun p ↦ w (Fin.castAdd m p)) (fun q ↦ w (Fin.natAdd n q)))) ↔
        (vecFract w ∈ unitCube (n + m) ∧ vecFract w i = 0) ∧
          vecFloor w ∈ (Set.univ : Set (Fin (n + m) → ℤ))
      rw [realize_mixedRelTermIdx]
      have hfr := vecFract_mem_unitCube w
      simp only [hfr, true_and, Set.mem_univ, and_true, vecFract_apply]
      constructor
      · rintro ⟨k, hk⟩
        rw [← hk]
        simp [Int.fract_intCast]
      · intro h0
        refine ⟨⌊w i⌋, ?_⟩
        have := Int.fract_add_floor (w i)
        linarith
    | isNonneg =>
      let i := mixedRelTermIdx (ts 0)
      let Z : Set (Fin (n + m) → ℤ) := { z | 0 ≤ z i }
      have hZsl : IsSemilinearSet Z := by
        have hnonneg_Z : IsSemilinearSet { d : ℤ | 0 ≤ d } := by
          convert IsSemilinearSet.closure_of_finite (Set.finite_singleton (1 : ℤ)) using 1
          ext d
          simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AddSubmonoid.mem_closure_singleton,
            nsmul_eq_mul, mul_one]
          exact ⟨fun hd ↦ ⟨d.toNat, Int.toNat_of_nonneg hd⟩,
            fun ⟨k, hk⟩ ↦ hk ▸ Nat.cast_nonneg k⟩
        let evalI : (Fin (n + m) → ℤ) →+ ℤ :=
          { toFun := fun z ↦ z i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        exact hnonneg_Z.preimage evalI
      have hsp := isSemiPolinear_sumPolinear_polyhedral (IsPolyhedralConvex.unitCube (n + m))
        Subset.rfl hZsl
      convert hsp using 1
      ext w
      rw [mem_sumPolinear_iff_of_subset_unitCube Subset.rfl]
      change (0 : ℝ) ≤ (ts 0).realize
          (Sum.elim (fun p ↦ w (Fin.castAdd m p)) (fun q ↦ w (Fin.natAdd n q))) ↔
        vecFract w ∈ unitCube (n + m) ∧ 0 ≤ vecFloor w i
      rw [realize_mixedRelTermIdx]
      have hfr := vecFract_mem_unitCube w
      simp only [hfr, true_and, vecFloor_apply]
      exact ⟨fun h ↦ Int.floor_nonneg.mpr h, fun h ↦ Int.floor_nonneg.mp h⟩
    | addGraph =>
      let i := mixedRelTermIdx (ts 0)
      let j := mixedRelTermIdx (ts 1)
      let k := mixedRelTermIdx (ts 2)
      let coeff : Fin (n + m) → ℚ := Pi.single i 1 + Pi.single j 1 - Pi.single k 1
      have hsum_coeff : ∀ c : Fin (n + m) → ℝ,
          ∑ p : Fin (n + m), (coeff p : ℝ) * c p = c i + c j - c k := by
        intro c
        simp only [coeff, Pi.sub_apply, Pi.add_apply, Rat.cast_sub, Rat.cast_add, sub_mul, add_mul,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hs : ∀ q : Fin (n + m),
            ∑ p : Fin (n + m), ((Pi.single q (1 : ℚ) : Fin (n + m) → ℚ) p : ℝ) * c p = c q := by
          intro q
          rw [Finset.sum_eq_single q]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro hq; exact absurd (Finset.mem_univ q) hq
        rw [hs i, hs j, hs k]
      let Cδ (δ : ℚ) : Set (Fin (n + m) → ℝ) :=
        unitCube (n + m) ∩ { c | c i + c j - c k = (δ : ℝ) }
      have hCδ_poly : ∀ δ : ℚ, IsPolyhedralConvex (Cδ δ) := by
        intro δ
        refine (IsPolyhedralConvex.unitCube (n + m)).inter ?_
        rw [isPolyhedralConvex_iff]
        refine ⟨[⟨coeff, .eq, δ⟩], ?_⟩
        ext c
        simp only [Set.mem_ofPred_eq, mem_polyhedralSolutionSet_iff, List.mem_singleton, forall_eq,
          LinConstraint.holds_iff, CmpOp.eval_eq, hsum_coeff]
      let Zδ (δ : ℤ) : Set (Fin (n + m) → ℤ) := { z | z i + z j + δ = z k }
      have hZδ_sl : ∀ δ : ℤ, IsSemilinearSet (Zδ δ) := by
        intro δ
        let f₁ : (Fin (n + m) → ℤ) →+ ℤ :=
          { toFun := fun z ↦ z i + z j
            map_zero' := by simp
            map_add' := fun a b ↦ by simp only [Pi.add_apply]; ring }
        let f₂ : (Fin (n + m) → ℤ) →+ ℤ :=
          { toFun := fun z ↦ z k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        convert isSemilinearSet_setOfPred_eq δ (0 : ℤ) f₁ f₂ using 1
        ext z
        simp only [Zδ, Set.mem_ofPred_eq, f₁, f₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_add]
        constructor <;> intro h <;> linarith
      have hsp0 := isSemiPolinear_sumPolinear_polyhedral (hCδ_poly 0) Set.inter_subset_left
        (hZδ_sl 0)
      have hsp1 := isSemiPolinear_sumPolinear_polyhedral (hCδ_poly 1) Set.inter_subset_left
        (hZδ_sl 1)
      convert hsp0.union hsp1 using 1
      ext w
      rw [Set.mem_union, mem_sumPolinear_iff_of_subset_unitCube Set.inter_subset_left,
        mem_sumPolinear_iff_of_subset_unitCube Set.inter_subset_left]
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Zδ, Rat.cast_zero, Rat.cast_one]
      change (ts 0).realize (Sum.elim (fun p ↦ w (Fin.castAdd m p)) (fun q ↦ w (Fin.natAdd n q))) +
          (ts 1).realize (Sum.elim (fun p ↦ w (Fin.castAdd m p)) (fun q ↦ w (Fin.natAdd n q))) =
          (ts 2).realize (Sum.elim (fun p ↦ w (Fin.castAdd m p)) (fun q ↦ w (Fin.natAdd n q))) ↔
        ((vecFract w ∈ unitCube (n + m) ∧ vecFract w i + vecFract w j - vecFract w k = 0) ∧
          vecFloor w i + vecFloor w j + 0 = vecFloor w k) ∨
        ((vecFract w ∈ unitCube (n + m) ∧ vecFract w i + vecFract w j - vecFract w k = 1) ∧
          vecFloor w i + vecFloor w j + 1 = vecFloor w k)
      rw [realize_mixedRelTermIdx, realize_mixedRelTermIdx, realize_mixedRelTermIdx]
      have hfr := vecFract_mem_unitCube w
      have hfr_pt := mem_unitCube_iff.mp hfr
      have hwi : w i = vecFract w i + (vecFloor w i : ℝ) := by
        have := (congr_fun (vecFract_add_vecFloor w) i).symm
        simpa only [Pi.add_apply, intVecToReal_apply] using this
      have hwj : w j = vecFract w j + (vecFloor w j : ℝ) := by
        have := (congr_fun (vecFract_add_vecFloor w) j).symm
        simpa only [Pi.add_apply, intVecToReal_apply] using this
      have hwk : w k = vecFract w k + (vecFloor w k : ℝ) := by
        have := (congr_fun (vecFract_add_vecFloor w) k).symm
        simpa only [Pi.add_apply, intVecToReal_apply] using this
      constructor
      · intro heq
        have hdiff : ((vecFloor w k - vecFloor w i - vecFloor w j : ℤ) : ℝ) =
            vecFract w i + vecFract w j - vecFract w k := by
          push_cast; linarith
        have hci := hfr_pt i
        have hcj := hfr_pt j
        have hck := hfr_pt k
        have hlt1 : (-1 : ℝ) < ((vecFloor w k - vecFloor w i - vecFloor w j : ℤ) : ℝ) := by
          linarith
        have hlt2 : ((vecFloor w k - vecFloor w i - vecFloor w j : ℤ) : ℝ) < 2 := by
          linarith
        have hz1 : (-1 : ℤ) < vecFloor w k - vecFloor w i - vecFloor w j := by exact_mod_cast hlt1
        have hz2 : vecFloor w k - vecFloor w i - vecFloor w j < 2 := by exact_mod_cast hlt2
        have hcases : vecFloor w k - vecFloor w i - vecFloor w j = 0 ∨
            vecFloor w k - vecFloor w i - vecFloor w j = 1 := by omega
        rcases hcases with h0 | h1
        · left
          refine ⟨⟨hfr, ?_⟩, by omega⟩
          rw [h0, Int.cast_zero] at hdiff; linarith
        · right
          refine ⟨⟨hfr, ?_⟩, by omega⟩
          rw [h1, Int.cast_one] at hdiff; linarith
      · rintro (⟨⟨_, hc0⟩, hz0⟩ | ⟨⟨_, hc1⟩, hz1⟩)
        · have hz0R : (vecFloor w i : ℝ) + (vecFloor w j : ℝ) = (vecFloor w k : ℝ) := by
            exact_mod_cast (by omega : vecFloor w i + vecFloor w j = vecFloor w k)
          linarith
        · have hz1R : (vecFloor w i : ℝ) + (vecFloor w j : ℝ) + 1 = (vecFloor w k : ℝ) := by
            exact_mod_cast hz1
          linarith
  | @imp m φ₁ φ₂ ih₁ ih₂ =>
    have heq :
        { w : Fin (n + m) → ℝ |
          (φ₁.imp φ₂).Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } =
        { w : Fin (n + m) → ℝ |
          φ₁.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) }ᶜ ∪
        { w : Fin (n + m) → ℝ |
          φ₂.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      ext w; simp [imp_iff_not_or]
    rw [heq]
    exact ih₁.compl.union ih₂
  | @all m φ ih =>
    have heq :
        { w : Fin (n + m) → ℝ |
          φ.all.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } =
        (removeCoord (Fin.last (n + m))
          { w : Fin (n + m + 1) → ℝ |
            φ.Realize (fun i ↦ w (Fin.castAdd (m + 1) i)) (fun j ↦ w (Fin.natAdd n j)) }ᶜ)ᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, BoundedFormula.realize_all, Set.mem_compl_iff,
        mem_removeCoord_iff, not_exists, not_not]
      refine forall_congr' fun r ↦ ?_
      have hleft :
          (fun i : Fin n ↦
            (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (n + m)) r w) (Fin.castAdd (m + 1) i)) =
          (fun i : Fin n ↦ w (Fin.castAdd m i)) := by
        ext i
        have hlt : (Fin.castAdd (m + 1) i : Fin (n + m + 1)) =
            (Fin.last (n + m)).succAbove (Fin.castAdd m i) := by
          ext; simp [Fin.succAbove_last]
        rw [hlt, Fin.insertNth_apply_succAbove]
      have hright :
          (fun j : Fin (m + 1) ↦
            (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (n + m)) r w) (Fin.natAdd n j)) =
          Fin.snoc (fun j : Fin m ↦ w (Fin.natAdd n j)) r := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have heql : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := by ext; simp
          rw [heql, Fin.insertNth_apply_same, Fin.snoc_last]
        · have heqc : Fin.natAdd n j'.castSucc =
              (Fin.last (n + m)).succAbove (Fin.natAdd n j') := by
            ext; simp [Fin.succAbove_last]
          rw [heqc, Fin.insertNth_apply_succAbove, Fin.snoc_castSucc]
      rw [hleft, hright]
    rw [heq]
    exact (ih.compl.removeCoord (Fin.last (n + m))).compl

/-- **Theorem `thm:mixed-sets` (Section 5.4, `main.tex:585-622`).**
The class of semi-polinear subsets of `ℝ^n` and the class of mixed-linear (`FO(ℝ, ℤ, +, ≤)`-
definable) subsets of `ℝ^n` are equal. -/
theorem thm_mixed_sets {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsMixedDefinable S ↔ IsSemiPolinear S := by
  constructor
  · intro hS
    rw [mixedDefinable_iff_mixedRel, Set.empty_definable_iff] at hS
    rcases hS with ⟨φ, rfl⟩
    have h := boundedFormula_mixedRel_isSemiPolinear φ
    have heq : Set.ofPred φ.Realize =
        { w : Fin n → ℝ | BoundedFormula.Realize φ
            (fun i ↦ w (Fin.castAdd 0 i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      ext x
      simp only [Set.mem_ofPred_eq, Formula.Realize]
      have h1 : (fun i : Fin n ↦ x (Fin.castAdd 0 i)) = x := by ext i; rfl
      rw [h1]
      exact Iff.of_eq (congr_arg (BoundedFormula.Realize φ x) (Subsingleton.elim _ _))
    exact heq.symm ▸ h
  · intro hS
    rw [isSemiPolinear_iff] at hS
    rcases hS with ⟨Lset, hfin, hP, rfl⟩
    induction Lset, hfin using Set.Finite.induction_on with
    | empty =>
      rw [Set.sUnion_empty]
      exact IsMixedDefinable.empty n
    | insert L Lset' ih =>
      simp_rw [Set.mem_insert_iff, forall_eq_or_imp] at hP
      rw [Set.sUnion_insert]
      refine IsMixedDefinable.union ?_ (ih hP.2)
      have hL := hP.1
      rw [isPolinear_iff] at hL
      rcases hL with ⟨C, b, M, hC, _, _, hM, rfl⟩
      have hZ : IsIntAddDefinable (b +ᵥ (M : Set (Fin n → ℤ))) :=
        thm_GS.mpr (isLinearSet_iff_exists_fg_eq_vadd.mpr ⟨b, M, hM, rfl⟩).isSemilinearSet
      have hEq : { s | ∃ c ∈ C, ∃ m ∈ M, s = c + intVecToReal (b + m) } =
          sumPolinear C (b +ᵥ (M : Set (Fin n → ℤ))) := by
        ext s
        simp only [sumPolinear, Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
        exact ⟨fun ⟨c, hc, m, hm, h⟩ ↦ ⟨c, hc, b + m, ⟨m, hm, rfl⟩, h⟩,
          fun ⟨c, hc, _, ⟨m, hm, rfl⟩, h⟩ ↦ ⟨c, hc, m, hm, h⟩⟩
      rw [hEq]
      exact isMixedDefinable_sumPolinear hC.realAddDefinable hZ

/-! ### Remarks `rem:wei99` and `rem:wei99-debt` (Section 5.4) -/

/-- **Remark `rem:wei99` (part 1, `main.tex:624-632`).**
The set `ℕ ⊆ ℝ` is definable in `FO(ℝ, ℤ, +, ≤)` (hence semi-polinear). -/
theorem rem_wei99_nat_mixedDefinable :
    IsMixedDefinable { x : Fin 1 → ℝ | ∃ k : ℕ, (k : ℝ) = x 0 } := by
  rw [isMixedDefinable_iff, Set.empty_definable_iff]
  refine ⟨mixedIsInt (Term.var (Sum.inl 0)) ⊓ mixedLe mixedZero (Term.var (Sum.inl 0)), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_inf, realize_mixedIsInt,
    realize_mixedLe, realize_mixedZero, Term.realize_var, Sum.elim_inl]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨(k : ℤ), by simpa using hk⟩, hk ▸ Nat.cast_nonneg k⟩
  · rintro ⟨⟨z, hz⟩, hnn⟩
    have hz0 : 0 ≤ z := by
      rw [← hz] at hnn
      exact_mod_cast hnn
    refine ⟨z.toNat, ?_⟩
    rw [← hz]
    exact_mod_cast Int.toNat_of_nonneg hz0

/-- **Remark `rem:wei99` (part 2, `main.tex:624-632`).**
The set `ℕ ⊆ ℝ` is NOT a finite union of sets of the form `J + pℤ` where `J ⊆ ℝ` is any interval
(`Set.OrdConnected`) and `p ∈ ℤ`. This refutes the subgroup-period description of mixed-linear
subsets of `ℝ` in Weispfenning (1999). -/
theorem rem_wei99_nat_not_finite_union_interval_add_int_mul :
    ¬ ∃ F : Set (Set ℝ × ℤ), F.Finite ∧ (∀ P ∈ F, P.1.OrdConnected) ∧
      { x : ℝ | ∃ k : ℕ, (k : ℝ) = x } =
        ⋃ P ∈ F, { x : ℝ | ∃ y ∈ P.1, ∃ k : ℤ, x = y + (P.2 : ℝ) * (k : ℝ) } := by
  rintro ⟨F, hFfin, hFord, hEq⟩
  have hsub_fin : ∀ P ∈ F,
      ({ x : ℝ | ∃ y ∈ P.1, ∃ k : ℤ, x = y + (P.2 : ℝ) * (k : ℝ) }).Finite := by
    intro P hP
    by_cases hne : P.1.Nonempty
    · rcases hne with ⟨y₀, hy₀⟩
      have hp0 : P.2 = 0 := by
        by_contra hpne
        have hex_neg : ∃ k : ℤ, y₀ + (P.2 : ℝ) * (k : ℝ) < 0 := by
          rcases lt_or_gt_of_ne hpne with hlt | hgt
          · have hpR : (P.2 : ℝ) ≤ -1 := by exact_mod_cast (by omega : P.2 ≤ -1)
            let k : ℤ := max (⌈y₀⌉ + 1) 1
            refine ⟨k, ?_⟩
            have hceil : y₀ ≤ (⌈y₀⌉ : ℝ) := Int.le_ceil y₀
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right (⌈y₀⌉ + 1) 1
            have hk2 : (⌈y₀⌉ : ℝ) + 1 ≤ (k : ℝ) := by
              exact_mod_cast le_max_left (⌈y₀⌉ + 1) 1
            nlinarith
          · have hpR : (1 : ℝ) ≤ (P.2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.2)
            let k : ℤ := min (⌊-y₀⌋ - 1) (-1)
            refine ⟨k, ?_⟩
            have hfl : (⌊-y₀⌋ : ℝ) ≤ -y₀ := Int.floor_le (-y₀)
            have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast min_le_right (⌊-y₀⌋ - 1) (-1)
            have hk2 : (k : ℝ) ≤ (⌊-y₀⌋ : ℝ) - 1 := by
              exact_mod_cast min_le_left (⌊-y₀⌋ - 1) (-1)
            nlinarith
        rcases hex_neg with ⟨k, hk⟩
        have hmem : y₀ + (P.2 : ℝ) * (k : ℝ) ∈ { x : ℝ | ∃ m : ℕ, (m : ℝ) = x } := by
          rw [hEq]
          exact Set.mem_biUnion hP ⟨y₀, hy₀, k, rfl⟩
        rcases hmem with ⟨m, hm⟩
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hset_eq : { x : ℝ | ∃ y ∈ P.1, ∃ k : ℤ, x = y + (P.2 : ℝ) * (k : ℝ) } = P.1 := by
        ext x
        simp only [Set.mem_ofPred_eq, hp0, Int.cast_zero, zero_mul, add_zero, exists_const]
        exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rw [hset_eq]
      have hss : P.1.Subsingleton := by
        intro a ha b hb
        by_contra hab
        have hmem_nat : ∀ x ∈ P.1, ∃ m : ℕ, (m : ℝ) = x := by
          intro x hx
          have : x ∈ { x : ℝ | ∃ m : ℕ, (m : ℝ) = x } := by
            rw [hEq]
            exact Set.mem_biUnion hP ⟨x, hx, 0, by simp⟩
          exact this
        rcases hmem_nat a ha with ⟨ma, rfl⟩
        rcases hmem_nat b hb with ⟨mb, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hltN : ma < mb := by exact_mod_cast hlt
          have hmid_le1 : (ma : ℝ) ≤ (ma : ℝ) + 1 / 2 := by linarith
          have hmid_le2 : (ma : ℝ) + 1 / 2 ≤ (mb : ℝ) := by
            have : (ma + 1 : ℕ) ≤ mb := hltN
            have : (ma : ℝ) + 1 ≤ (mb : ℝ) := by exact_mod_cast this
            linarith
          have hmid_mem : (ma : ℝ) + 1 / 2 ∈ P.1 := (hFord P hP).out ha hb ⟨hmid_le1, hmid_le2⟩
          rcases hmem_nat _ hmid_mem with ⟨mc, hmc⟩
          have h1 : (ma : ℝ) < (mc : ℝ) := by linarith
          have h2 : (mc : ℝ) < (ma : ℝ) + 1 := by linarith
          have h1N : ma < mc := by exact_mod_cast h1
          have h2N : mc < ma + 1 := by exact_mod_cast h2
          omega
        · have hltN : mb < ma := by exact_mod_cast hgt
          have hmid_le1 : (mb : ℝ) ≤ (mb : ℝ) + 1 / 2 := by linarith
          have hmid_le2 : (mb : ℝ) + 1 / 2 ≤ (ma : ℝ) := by
            have : (mb + 1 : ℕ) ≤ ma := hltN
            have : (mb : ℝ) + 1 ≤ (ma : ℝ) := by exact_mod_cast this
            linarith
          have hmid_mem : (mb : ℝ) + 1 / 2 ∈ P.1 := (hFord P hP).out hb ha ⟨hmid_le1, hmid_le2⟩
          rcases hmem_nat _ hmid_mem with ⟨mc, hmc⟩
          have h1 : (mb : ℝ) < (mc : ℝ) := by linarith
          have h2 : (mc : ℝ) < (mb : ℝ) + 1 := by linarith
          have h1N : mb < mc := by exact_mod_cast h1
          have h2N : mc < mb + 1 := by exact_mod_cast h2
          omega
      exact hss.finite
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have : { x : ℝ | ∃ y ∈ P.1, ∃ k : ℤ, x = y + (P.2 : ℝ) * (k : ℝ) } = ∅ := by
        ext x; simp [hne]
      rw [this]
      exact Set.finite_empty
  have hnat_fin : ({ x : ℝ | ∃ k : ℕ, (k : ℝ) = x }).Finite := by
    rw [hEq]
    exact hFfin.biUnion hsub_fin
  have hnat_inf : ({ x : ℝ | ∃ k : ℕ, (k : ℝ) = x }).Infinite := by
    convert Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ)) using 1
    ext x; rfl
  exact hnat_inf hnat_fin

/-- **Remark `rem:wei99-debt` (Section 5.4, `main.tex:654-665`).**
A subset of `ℝ^n` is definable in `FO(ℝ, ℤ, +, ≤)` if and only if it is a finite union of sets
`D + Z` with `D ⊆ [0, 1)^n` definable in `FO(ℝ, +, ≤)` and `Z ⊆ ℤ^n` definable in `FO(ℤ, +, ≤)`. -/
theorem rem_wei99_debt {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsMixedDefinable S ↔
      ∃ F : Set (Set (Fin n → ℝ) × Set (Fin n → ℤ)), F.Finite ∧
        (∀ P ∈ F, P.1 ⊆ unitCube n ∧ IsRealAddDefinable P.1 ∧ IsIntAddDefinable P.2) ∧
        S = ⋃ P ∈ F, { s | ∃ c ∈ P.1, ∃ z ∈ P.2, s = c + intVecToReal z } := by
  constructor
  · intro hS
    rw [thm_mixed_sets, isSemiPolinear_iff] at hS
    rcases hS with ⟨Lset, hfin, hP, rfl⟩
    classical
    have hchoose : ∀ L ∈ Lset, ∃ (C : Set (Fin n → ℝ)) (Z : Set (Fin n → ℤ)),
        C ⊆ unitCube n ∧ IsRealAddDefinable C ∧ IsIntAddDefinable Z ∧
        L = { s | ∃ c ∈ C, ∃ z ∈ Z, s = c + intVecToReal z } := by
      intro L hL
      have hpol := hP L hL
      rw [isPolinear_iff] at hpol
      rcases hpol with ⟨C, b, M, hC, hsub, _, hM, rfl⟩
      refine ⟨C, b +ᵥ (M : Set (Fin n → ℤ)), hsub, hC.realAddDefinable,
        thm_GS.mpr (isLinearSet_iff_exists_fg_eq_vadd.mpr ⟨b, M, hM, rfl⟩).isSemilinearSet, ?_⟩
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add]
      exact ⟨fun ⟨c, hc, m, hm, h⟩ ↦ ⟨c, hc, b + m, ⟨m, hm, rfl⟩, h⟩,
        fun ⟨c, hc, _, ⟨m, hm, rfl⟩, h⟩ ↦ ⟨c, hc, m, hm, h⟩⟩
    let pairOf : Lset → Set (Fin n → ℝ) × Set (Fin n → ℤ) := fun L ↦
      ((hchoose L.1 L.2).choose, (hchoose L.1 L.2).choose_spec.choose)
    have hLfin : Finite Lset := hfin.to_subtype
    refine ⟨Set.range pairOf, Set.finite_range pairOf, ?_, ?_⟩
    · rintro _ ⟨L, rfl⟩
      have hspec := (hchoose L.1 L.2).choose_spec.choose_spec
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    · ext s
      simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_range, exists_prop]
      constructor
      · rintro ⟨L, hL, hs⟩
        have hspec := (hchoose L hL).choose_spec.choose_spec
        refine ⟨pairOf ⟨L, hL⟩, ⟨⟨L, hL⟩, rfl⟩, ?_⟩
        rw [← hspec.2.2.2]
        exact hs
      · rintro ⟨_, ⟨⟨L, hL⟩, rfl⟩, hs⟩
        have hspec := (hchoose L hL).choose_spec.choose_spec
        exact ⟨L, hL, hspec.2.2.2.symm ▸ hs⟩
  · rintro ⟨F, hfin, hP, rfl⟩
    rw [thm_mixed_sets]
    refine IsSemiPolinear.biUnion hfin fun P hPF ↦ ?_
    rcases hP P hPF with ⟨hsub, hR, hZ⟩
    exact isSemiPolinear_sumPolinear_finitePolyhedral
      (realAddDefinable_iff_finite_union_polyhedral.mp hR) hsub (thm_GS.mp hZ)

end Papers.arxiv_2607_05701
