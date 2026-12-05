module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianTruncation
public import Papers.arxiv_2608_17130.RetractionDefs

import Mathlib.Data.Fin.VecNotation

/-!
# Fiber Structure Theorem and Embedded-Minor Realizations of Retractions

This module formalizes Section 3.2 and the embedded-minor theorem of Section 3.3 of Ari
Pomeranz, *Caged Retractions of Polymatroids* (`arXiv:2608.17130`): the size description and
M-convexity of `kmax`, M-convexity and translation invariance of fibers, the Structure Theorem for
polymatroid retractions, section saturation, iterated retraction composition, and embedded-minor
realizations via elementary retractions.

## Main declarations

- `Jmax_size_description`, `isMConvexSet_kmax`, `isMConvexSet_kproj_fiber`, `kmax_fiber_eq_fiber`.
- `fiber_exchange_like_retraction`, `fibers_are_translations`.
- `mem_kmax_add_of_isSectionVector`, `vecSize_isSectionVector`, `structure_theorem_for_mconvex`,
  `sectionVectors_saturate_coordinates`.
- `retract_retract_of_le`, `kproj_eq_kproj_inf_maxVec`, `retract_eq_retract_inf_maxVec`.
- `elemRetract_eq_delete_or_translate`, `maxVec_elemRetract`, `retract_isEmbeddedMinor`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- `\label{corollary:Jmax_size_description}`: `Jmax_size_description`.
- `\label{lemma:Jmax_is_Mconvex}`: `isMConvexSet_kmax`.
- `\label{lemma:fibers_Mconvex}`: `isMConvexSet_kproj_fiber`, `kmax_fiber_eq_fiber`.
- `\label{lemma:fiber_exchange_like_retraction}`: `fiber_exchange_like_retraction`.
- `\label{corollary:fibers_are_translations}`: `fibers_are_translations`.
- `\label{theorem:structure_theorem_for_mconvex}`: `mem_kmax_add_of_isSectionVector`,
  `vecSize_isSectionVector`, `structure_theorem_for_mconvex`.
- `\label{lemma:section_vectors_saturate_coordinates}`: `sectionVectors_saturate_coordinates`.
- `\label{lemma:retraction_of_retraction}`: `retract_retract_of_le`.
- `\label{remark:kappa_smaller_than_delplus}`: `kproj_eq_kproj_inf_maxVec`,
  `retract_eq_retract_inf_maxVec`.
- `\label{theorem:retraction_is_embedded_minor}`: `elemRetract_eq_delete_or_translate`,
  `retract_isEmbeddedMinor`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function

section FiberStructure

private lemma kproj_le_kproj_elemExch_of_gt {n : ℕ} {κ α : Fin n → ℕ} {i j : Fin n}
    (hij : i ≠ j) (hj : κ j < α j) :
    kproj κ α ≤ kproj κ (elemExch α i j) := fun k ↦ by
  rw [kproj_apply, kproj_apply, elemExch_apply]
  by_cases hki : k = i
  · subst hki; simp only [hij, ↓reduceIte]; omega
  · by_cases hkj : k = j
    · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
    · simp only [hki, hkj, ↓reduceIte]; omega

private lemma kproj_elemExch_of_le {n : ℕ} {κ α : Fin n → ℕ} {i j : Fin n}
    (hij : i ≠ j) (hi : α i < κ i) (hj : α j ≤ κ j) :
    kproj κ (elemExch α i j) = elemExch (kproj κ α) i j := by
  ext k
  rw [kproj_apply, elemExch_apply, elemExch_apply, kproj_apply]
  by_cases hki : k = i
  · subst hki; simp only [hij, ↓reduceIte]; omega
  · by_cases hkj : k = j
    · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
    · simp only [hki, hkj, ↓reduceIte]; omega

private lemma kproj_elemExch_eq_self {n : ℕ} {κ α : Fin n → ℕ} {i j : Fin n}
    (hij : i ≠ j) (hi : κ i ≤ α i) (hj : κ j < α j) :
    kproj κ (elemExch α i j) = kproj κ α := by
  ext k
  rw [kproj_apply, kproj_apply, elemExch_apply]
  by_cases hki : k = i
  · subst hki; simp only [hij, ↓reduceIte]; omega
  · by_cases hkj : k = j
    · subst hkj; simp only [hij.symm, ↓reduceIte]; omega
    · simp only [hki, hkj, ↓reduceIte]; omega

/-- **Corollary 3.7**: $\alpha \in J^{\max_\kappa}$ iff $\alpha \in J$ and
$|\mathrm{proj}_\kappa(\alpha)|$ is maximal among elements of $J$. -/
theorem Jmax_size_description {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) (α : Fin n → ℕ) :
    α ∈ kmax κ J ↔ α ∈ J ∧ ∀ β ∈ J, vecSize (kproj κ β) ≤ vecSize (kproj κ α) := by
  have hRet := isMConvexSet_retract hJ κ
  rw [mem_kmax_iff]
  constructor
  · rintro ⟨hαJ, hmax⟩
    refine ⟨hαJ, fun β hβ ↦ ?_⟩
    obtain ⟨y, hyRet, hle⟩ := exists_retract_ge_kproj hJ κ hβ
    have hxRet : kproj κ α ∈ retract κ J := mem_retract_iff.mpr hmax
    exact (vecSize_mono hle).trans (hRet.vecSize_eq hyRet hxRet).le
  · rintro ⟨hαJ, hmax⟩
    refine ⟨hαJ, mem_kprojSet_iff.mpr ⟨α, hαJ, rfl⟩, ?_⟩
    intro z hz hle
    obtain ⟨β, hβJ, rfl⟩ := mem_kprojSet_iff.mp hz
    by_contra hnot
    have hlt : kproj κ α < kproj κ β := lt_of_le_not_ge hle hnot
    have hsz := vecSize_lt_of_lt hlt
    have hsz_le := hmax β hβJ
    omega

/-- **Lemma 3.8**: for an M-convex set `J`, `kmax κ J` is an M-convex set. -/
theorem isMConvexSet_kmax {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J) (κ : Fin n → ℕ) :
    IsMConvexSet (kmax κ J) := by
  rw [isMConvexSet_iff_weakExchange]
  have hne : (kmax κ J).Nonempty := by
    obtain ⟨α, hα⟩ := hJ.nonempty
    obtain ⟨β, hβ, _⟩ := exists_kmax_ge_kproj hJ κ hα
    exact ⟨β, hβ⟩
  refine ⟨hne, (weakExchangeAxiom_def _).mpr ?_⟩
  intro α hα β hβ i hi
  have hαmax := (Jmax_size_description hJ κ α).mp hα
  have hβmax := (Jmax_size_description hJ κ β).mp hβ
  obtain ⟨j, hjlt, hα'J, hβ'J⟩ := hJ.exchange hαmax.1 hβmax.1 hi
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hα'max : vecSize (kproj κ (elemExch α i j)) = vecSize (kproj κ α) := by
    by_cases hαj : κ j < α j
    · exact le_antisymm (hαmax.2 _ hα'J) (vecSize_mono (kproj_le_kproj_elemExch_of_gt hij hαj))
    · have hαj_le : α j ≤ κ j := not_lt.mp hαj
      have hβj_le : β j ≤ κ j := (le_of_lt hjlt).trans hαj_le
      have hβi_le : β i ≤ κ i := by
        by_contra! hβi_gt
        have hlt_β' : kproj κ β < kproj κ (elemExch β j i) := by
          refine lt_of_le_not_ge (kproj_le_kproj_elemExch_of_gt hij.symm hβi_gt) fun hge ↦ ?_
          have hge_j : kproj κ (elemExch β j i) j ≤ kproj κ β j := hge j
          rw [kproj_apply, kproj_apply, elemExch_apply_left _ hij.symm] at hge_j
          omega
        have hsz_lt := vecSize_lt_of_lt hlt_β'
        have hsz_le := hβmax.2 _ hβ'J
        omega
      have hαi_lt : α i < κ i := lt_of_lt_of_le hi hβi_le
      rw [kproj_elemExch_of_le hij hαi_lt hαj_le]
      exact vecSize_elemExch (by rw [kproj_apply]; omega)
  refine ⟨j, hjlt, (Jmax_size_description hJ κ _).mpr ⟨hα'J, fun γ hγ ↦ ?_⟩⟩
  rw [hα'max]
  exact hαmax.2 γ hγ

/-- For `x ∈ retract κ J`, the fiber `{α ∈ kmax κ J | kproj κ α = x}` coincides with
`{α ∈ J | kproj κ α = x}`. -/
lemma kmax_fiber_eq_fiber {n : ℕ} {J : Set (Fin n → ℕ)} {κ x : Fin n → ℕ}
    (hx : x ∈ retract κ J) :
    {α ∈ kmax κ J | kproj κ α = x} = {α ∈ J | kproj κ α = x} := by
  ext α
  simp only [mem_ofPred_eq, mem_kmax_iff]
  exact ⟨fun ⟨⟨hαJ, _⟩, hproj⟩ ↦ ⟨hαJ, hproj⟩,
    fun ⟨hαJ, hproj⟩ ↦ ⟨⟨hαJ, hproj.symm ▸ mem_retract_iff.mp hx⟩, hproj⟩⟩

/-- **Lemma 3.9**: for every `x ∈ retract κ J`, the fiber `{α ∈ J | kproj κ α = x}` is an
M-convex set. -/
theorem isMConvexSet_kproj_fiber {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ x : Fin n → ℕ} (hx : x ∈ retract κ J) :
    IsMConvexSet {α ∈ J | kproj κ α = x} := by
  rw [isMConvexSet_iff_weakExchange]
  obtain ⟨α₀, hα₀J, hα₀x⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx).prop
  refine ⟨⟨α₀, hα₀J, hα₀x⟩, (weakExchangeAxiom_def _).mpr ?_⟩
  rintro α ⟨hαJ, hαx⟩ β ⟨hβJ, hβx⟩ i hi
  obtain ⟨j, hjlt, hα'J, _⟩ := hJ.exchange hαJ hβJ hi
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hxi : kproj κ α i = kproj κ β i := by rw [hαx, hβx]
  have hxj : kproj κ α j = kproj κ β j := by rw [hαx, hβx]
  rw [kproj_apply, kproj_apply] at hxi hxj
  have hκi : κ i ≤ α i := by omega
  have hκj : κ j < α j := by omega
  refine ⟨j, hjlt, hα'J, ?_⟩
  rw [← hαx]
  exact kproj_elemExch_eq_self hij hκi hκj

/-- **Lemma 3.10**: for `x, y ∈ retract κ J` with `x i < y i` and any `α, β ∈ J` in the fibers
over `x` and `y`, we have `α i = x i`, `β i = y i`, and any valid exchange `elemExch α i j ∈ J`
with `β j < α j` also satisfies `α j = x j` and `β j = y j`. -/
theorem fiber_exchange_like_retraction {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ x y : Fin n → ℕ} (hx : x ∈ retract κ J) (hy : y ∈ retract κ J) {i : Fin n}
    (hxy : x i < y i) {α β : Fin n → ℕ} (hα : α ∈ J) (hαx : kproj κ α = x)
    (hβ : β ∈ J) (hβy : kproj κ β = y) :
    α i = x i ∧ β i = y i ∧
      ∀ j : Fin n, β j < α j → elemExch α i j ∈ J → α j = x j ∧ β j = y j := by
  have hyi_κ : y i ≤ κ i := hβy ▸ kproj_le_right κ β i
  have hαi_lt_κ : α i < κ i := by
    have h := congrFun hαx i
    rw [kproj_apply] at h
    omega
  have hαi_eq : α i = x i := by
    have h := congrFun hαx i
    rw [kproj_apply, min_eq_left hαi_lt_κ.le] at h
    exact h
  have hαi_lt_βi : α i < β i := by
    have h : y i ≤ β i := hβy ▸ kproj_le_left κ β i
    omega
  have hxMax : Maximal (· ∈ kprojSet κ J) x := mem_retract_iff.mp hx
  have hyMax : Maximal (· ∈ kprojSet κ J) y := mem_retract_iff.mp hy
  have hmore : ∀ j : Fin n, β j < α j → elemExch α i j ∈ J → α j = x j ∧ β j = y j := by
    intro j hjlt hα'J
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have hαj_le : α j ≤ κ j := by
      by_contra! hgt
      have hle : x ≤ kproj κ (elemExch α i j) :=
        hαx ▸ kproj_le_kproj_elemExch_of_gt hij hgt
      have hge := hxMax.2 (mem_kprojSet_iff.mpr ⟨elemExch α i j, hα'J, rfl⟩) hle
      have hge_i : kproj κ (elemExch α i j) i ≤ x i := hge i
      rw [← hαx, kproj_apply, kproj_apply, elemExch_apply_left _ hij] at hge_i
      omega
    have hβj_le : β j ≤ κ j := hjlt.le.trans hαj_le
    have h1 := congrFun hαx j
    have h2 := congrFun hβy j
    rw [kproj_apply, min_eq_left hαj_le] at h1
    rw [kproj_apply, min_eq_left hβj_le] at h2
    exact ⟨h1, h2⟩
  have hβi_eq : β i = y i := by
    obtain ⟨j, hjlt, hα'J, hβ'J⟩ := hJ.exchange hα hβ hαi_lt_βi
    have hij : i ≠ j := fun h ↦ by subst h; omega
    obtain ⟨hαj, _⟩ := hmore j hjlt hα'J
    have hαj_le : α j ≤ κ j := hαj.symm ▸ (hαx ▸ kproj_le_right κ α j)
    have hβj_lt_κ : β j < κ j := lt_of_lt_of_le hjlt hαj_le
    have hβi_le : β i ≤ κ i := by
      by_contra! hgt
      have hle : y ≤ kproj κ (elemExch β j i) :=
        hβy ▸ kproj_le_kproj_elemExch_of_gt hij.symm hgt
      have hge := hyMax.2 (mem_kprojSet_iff.mpr ⟨elemExch β j i, hβ'J, rfl⟩) hle
      have hge_j : kproj κ (elemExch β j i) j ≤ y j := hge j
      rw [← hβy, kproj_apply, kproj_apply, elemExch_apply_left _ hij.symm] at hge_j
      omega
    have h := congrFun hβy i
    rw [kproj_apply, min_eq_left hβi_le] at h
    exact h
  exact ⟨hαi_eq, hβi_eq, hmore⟩

private lemma fiber_step_translation {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ x y : Fin n → ℕ} (hx : x ∈ retract κ J) (hy : y ∈ retract κ J) {i j : Fin n}
    (hij : i ≠ j) (hj : 1 ≤ x j) (hxy : y = elemExch x i j) :
    {α ∈ J | kproj κ α = y} =
      translateMConvex {α ∈ J | kproj κ α = x} (fun k ↦ (y k : ℤ) - (x k : ℤ)) := by
  have hinc : ∀ {u v : Fin n → ℕ} {p q : Fin n},
      u ∈ retract κ J → v ∈ retract κ J → p ≠ q → 1 ≤ u q → v = elemExch u p q →
      ∀ α ∈ J, kproj κ α = u → elemExch α p q ∈ J ∧ kproj κ (elemExch α p q) = v := by
    intro u v p q hu hv hpq hq huv α hαJ hαu
    have hup_lt : u p < v p := by rw [huv, elemExch_apply_left _ hpq]; omega
    obtain ⟨β, hβJ, hβv⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hv).prop
    obtain ⟨hαp, _, hmore⟩ := fiber_exchange_like_retraction hJ hu hv hup_lt hαJ hαu hβJ hβv
    have hαp_lt_βp : α p < β p := by
      have h1 : v p ≤ β p := hβv ▸ kproj_le_left κ β p
      omega
    obtain ⟨k, hklt, hα'J, _⟩ := hJ.exchange hαJ hβJ hαp_lt_βp
    obtain ⟨hαk, hβk⟩ := hmore k hklt hα'J
    have hvk_lt : v k < u k := by rw [← hαk, ← hβk]; exact hklt
    have hkq : k = q := by
      by_contra hne
      by_cases hkp : k = p
      · subst hkp; omega
      · rw [huv, elemExch_apply_of_ne _ hkp hne] at hvk_lt; omega
    subst hkq
    refine ⟨hα'J, ?_⟩
    have hαp_lt_κ : α p < κ p := by
      have h1 : v p ≤ κ p := hβv ▸ kproj_le_right κ β p
      omega
    have hαk_le_κ : α k ≤ κ k := by
      have h1 : u k ≤ κ k := hαu ▸ kproj_le_right κ α k
      omega
    rw [kproj_elemExch_of_le hpq hαp_lt_κ hαk_le_κ, hαu, ← huv]
  ext β
  simp only [mem_ofPred_eq, mem_translateMConvex_iff]
  constructor
  · rintro ⟨hβJ, hβy⟩
    have hyi : 1 ≤ y i := by rw [hxy, elemExch_apply_left _ hij]; omega
    have hyx : x = elemExch y j i := by
      ext k
      by_cases hkj : k = j
      · subst hkj; rw [elemExch_apply_left _ hij.symm, hxy, elemExch_apply_right _ hij]; omega
      · by_cases hki : k = i
        · subst hki; rw [elemExch_apply_right _ hij.symm, hxy, elemExch_apply_left _ hij]; omega
        · rw [elemExch_apply_of_ne _ hkj hki, hxy, elemExch_apply_of_ne _ hki hkj]
    obtain ⟨hαJ, hαx⟩ := hinc hy hx hij.symm hyi hyx β hβJ hβy
    refine ⟨elemExch β j i, ⟨hαJ, hαx⟩, fun k ↦ ?_⟩
    have hβi : 1 ≤ β i := by
      have h1 : y i ≤ β i := hβy ▸ kproj_le_left κ β i
      omega
    by_cases hkj : k = j
    · subst hkj
      rw [elemExch_apply_left _ hij.symm, hxy, elemExch_apply_right _ hij]
      omega
    · by_cases hki : k = i
      · subst hki
        rw [elemExch_apply_right _ hij.symm, hxy, elemExch_apply_left _ hij]
        omega
      · rw [elemExch_apply_of_ne _ hkj hki, hxy, elemExch_apply_of_ne _ hki hkj]
        omega
  · rintro ⟨α, ⟨hαJ, hαx⟩, htr⟩
    obtain ⟨hα'J, hα'y⟩ := hinc hx hy hij hj hxy α hαJ hαx
    have hαj : 1 ≤ α j := by
      have h1 : x j ≤ α j := hαx ▸ kproj_le_left κ α j
      omega
    have hβeq : β = elemExch α i j := by
      ext k
      have hk := htr k
      rw [hxy] at hk
      by_cases hki : k = i
      · subst hki
        rw [elemExch_apply_left _ hij] at hk ⊢
        omega
      · by_cases hkj : k = j
        · subst hkj
          rw [elemExch_apply_right _ hij] at hk ⊢
          omega
        · rw [elemExch_apply_of_ne _ hki hkj] at hk ⊢
          omega
    exact hβeq ▸ ⟨hα'J, hα'y⟩

private lemma isValidTrans_fiber_diff {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ x y : Fin n → ℕ} (hx : x ∈ retract κ J) :
    IsValidTrans {α ∈ J | kproj κ α = x} (fun k ↦ (y k : ℤ) - (x k : ℤ)) := by
  rw [isValidTrans_def]
  intro k
  have hFx := isMConvexSet_kproj_fiber hJ hx
  obtain ⟨α, ⟨_, hαx⟩, hαk⟩ := exists_mem_eq_minVec hFx k
  have hle : x k ≤ α k := hαx ▸ kproj_le_left κ α k
  rw [hαk] at hle
  omega

/-- **Corollary 3.11**: for any `x, y ∈ retract κ J` and `v : Fin n → ℤ` with `y = x + v`, the
fiber over `y` is the `v`-translation of the fiber over `x`, and `v` is a valid translation. -/
theorem fibers_are_translations {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ x y : Fin n → ℕ} (hx : x ∈ retract κ J) (hy : y ∈ retract κ J) {v : Fin n → ℤ}
    (hv : ∀ i : Fin n, (y i : ℤ) = (x i : ℤ) + v i) :
    {α ∈ J | kproj κ α = y} = translateMConvex {α ∈ J | kproj κ α = x} v ∧
      IsValidTrans {α ∈ J | kproj κ α = x} v := by
  have hv_eq : v = fun k ↦ (y k : ℤ) - (x k : ℤ) := funext fun k ↦ by have := hv k; omega
  subst hv_eq
  refine ⟨?_, isValidTrans_fiber_diff hJ hx⟩
  have hRetM : IsMConvex (finsuppEquivFin.symm '' retract κ J) := by
    have h := (isMConvexSet_iff_isMConvex.mp (isMConvexSet_retract hJ κ)).2
    rwa [finsuppEquivFin_def]
  have hchain :=
    hRetM.reflTransGen_elemStep (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
  suffices hgen : ∀ {a b : Fin n →₀ ℕ}, Relation.ReflTransGen
      (IsMConvex.ElemStep (finsuppEquivFin.symm '' retract κ J)) a b →
      {α ∈ J | kproj κ α = finsuppEquivFin b} =
        translateMConvex {α ∈ J | kproj κ α = finsuppEquivFin a}
          (fun k ↦ (finsuppEquivFin b k : ℤ) - (finsuppEquivFin a k : ℤ)) by
    simpa using hgen hchain
  intro a b hab
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl =>
    ext β
    simp only [mem_ofPred_eq, mem_translateMConvex_iff, sub_self, add_zero, Int.ofNat_inj]
    exact ⟨fun ⟨hβJ, hβa⟩ ↦ ⟨β, ⟨hβJ, hβa⟩, fun _ ↦ rfl⟩,
      fun ⟨α, ⟨hαJ, hαa⟩, hEq⟩ ↦ (funext fun k ↦ (hEq k).symm) ▸ ⟨hαJ, hαa⟩⟩
  | @head u w hstep _ ih =>
    rcases IsMConvex.elemStep_iff.mp hstep with
      ⟨⟨x₁, hx₁, hux₁⟩, ⟨x₂, hx₂, hwx₂⟩, i, j, hij, hj, hstep_eq⟩
    have hxu : finsuppEquivFin u = x₁ := by rw [← hux₁]; simp
    have hxw : finsuppEquivFin w = x₂ := by rw [← hwx₂]; simp
    have hux_ret : finsuppEquivFin u ∈ retract κ J := hxu ▸ hx₁
    have hwx_ret : finsuppEquivFin w ∈ retract κ J := hxw ▸ hx₂
    have hj' : 1 ≤ finsuppEquivFin u j := by
      simpa only [finsuppEquivFin_apply] using hj
    have hweq : finsuppEquivFin w = elemExch (finsuppEquivFin u) i j := by
      ext k
      have hk := Finsupp.ext_iff.mp hstep_eq k
      simp only [finsuppEquivFin_apply, elemExch_apply, Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.single_apply] at hk ⊢
      by_cases hki : i = k
      · subst hki; simp only [hij, hij.symm, ↓reduceIte, tsub_zero] at hk ⊢; omega
      · by_cases hkj : j = k
        · subst hkj; simp only [hij, hij.symm, ↓reduceIte, add_zero] at hk ⊢; omega
        · simp only [hki, hkj, Ne.symm hki, Ne.symm hkj, ↓reduceIte, add_zero,
            tsub_zero] at hk ⊢; omega
    have hstep_tr := fiber_step_translation hJ hux_ret hwx_ret hij hj' hweq
    have hFu := isMConvexSet_kproj_fiber hJ hux_ret
    have hv1 := isValidTrans_fiber_diff hJ (y := finsuppEquivFin w) hux_ret
    rw [ih, hstep_tr, translateMConvex_add hFu hv1]
    congr 1
    ext k
    simp only [Pi.add_apply]
    omega

/-- Adding a section vector `τ` to any `y ∈ retract κ J` stays in `kmax κ J` and projects back
to `y`. -/
theorem mem_kmax_add_of_isSectionVector {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ) {y : Fin n → ℕ} (hy : y ∈ retract κ J) :
    y + τ ∈ kmax κ J ∧ kproj κ (y + τ) = y := by
  obtain ⟨α, hαmax, rfl⟩ := (isSectionVector_def κ J τ).mp hτ
  obtain ⟨hαJ, hαM⟩ := mem_kmax_iff.mp hαmax
  have hx : kproj κ α ∈ retract κ J := mem_retract_iff.mpr hαM
  let v : Fin n → ℤ := fun i ↦ (y i : ℤ) - (kproj κ α i : ℤ)
  have htr := (fibers_are_translations hJ hx hy (v := v) (fun i ↦ by dsimp [v]; omega)).1
  have hα_fib : α ∈ {β ∈ J | kproj κ β = kproj κ α} := ⟨hαJ, rfl⟩
  have hyt_eq : ∀ i : Fin n, ((y + (α - kproj κ α)) i : ℤ) = (α i : ℤ) + v i := fun i ↦ by
    have hle : kproj κ α i ≤ α i := kproj_le_left κ α i
    simp only [Pi.add_apply, Pi.sub_apply, v]
    omega
  have hmem : y + (α - kproj κ α) ∈ {β ∈ J | kproj κ β = y} :=
    htr ▸ mem_translateMConvex_iff.mpr ⟨α, hα_fib, hyt_eq⟩
  exact ⟨mem_kmax_iff.mpr ⟨hmem.1, hmem.2.symm ▸ mem_retract_iff.mp hy⟩, hmem.2⟩

/-- Every section vector `τ ∈ sectionVectors κ J` has total size
`mConvexRank J - mConvexRank (retract κ J)`. -/
theorem vecSize_isSectionVector {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ) :
    vecSize τ = mConvexRank J - mConvexRank (retract κ J) := by
  obtain ⟨α, hαmax, rfl⟩ := (isSectionVector_def κ J τ).mp hτ
  obtain ⟨hαJ, hαM⟩ := mem_kmax_iff.mp hαmax
  have hx : kproj κ α ∈ retract κ J := mem_retract_iff.mpr hαM
  have hRet := isMConvexSet_retract hJ κ
  have hrα : vecSize α = mConvexRank J := hJ.vecSize_eq_mConvexRank hαJ
  have hrx : vecSize (kproj κ α) = mConvexRank (retract κ J) := hRet.vecSize_eq_mConvexRank hx
  have hsum : vecSize (α - kproj κ α) + vecSize (kproj κ α) = vecSize α := by
    simp only [vecSize_def, Pi.sub_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : kproj κ α i ≤ α i := kproj_le_left κ α i
    omega
  omega

/-- **Theorem 3.12 (The Structure Theorem for Polymatroid Retractions)**:
(1) `kmax κ J` is partitioned by the nonempty M-convex fibers `{α ∈ J | kproj κ α = x}` over
`x ∈ retract κ J`;
(2) translations between elements of `retract κ J` induce bijections between their fibers;
(3) for every `α ∈ kmax κ J`, `τ = α - kproj κ α` has size
`mConvexRank J - mConvexRank (retract κ J)` and defines a global section `y ↦ y + τ`. -/
theorem structure_theorem_for_mconvex {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) :
    (kmax κ J = ⋃ x ∈ retract κ J, {α ∈ J | kproj κ α = x} ∧
      (retract κ J).PairwiseDisjoint (fun x ↦ {α ∈ J | kproj κ α = x}) ∧
      ∀ x ∈ retract κ J,
        {α ∈ J | kproj κ α = x}.Nonempty ∧ IsMConvexSet {α ∈ J | kproj κ α = x}) ∧
    (∀ x ∈ retract κ J, ∀ y ∈ retract κ J, ∀ v : Fin n → ℤ,
      (∀ i : Fin n, (y i : ℤ) = (x i : ℤ) + v i) →
      Set.BijOn (fun α i ↦ ((α i : ℤ) + v i).toNat)
        {α ∈ J | kproj κ α = x} {β ∈ J | kproj κ β = y}) ∧
    (∀ α ∈ kmax κ J, let τ := α - kproj κ α;
      vecSize τ = mConvexRank J - mConvexRank (retract κ J) ∧
      ∀ y ∈ retract κ J, y + τ ∈ kmax κ J ∧ kproj κ (y + τ) = y) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext α
    simp only [mem_kmax_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hαJ, hmax⟩
      exact ⟨kproj κ α, mem_retract_iff.mpr hmax, hαJ, rfl⟩
    · rintro ⟨x, hx, hαJ, hαx⟩
      exact ⟨hαJ, hαx.symm ▸ mem_retract_iff.mp hx⟩
  · intro x _ y _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α ⟨_, rfl⟩ ⟨_, rfl⟩
    exact hne rfl
  · intro x hx
    have hFx := isMConvexSet_kproj_fiber hJ hx
    exact ⟨hFx.nonempty, hFx⟩
  · intro x hx y hy v hv
    have htr := fibers_are_translations hJ hx hy hv
    have hmap : ∀ α ∈ {α ∈ J | kproj κ α = x},
        (fun i ↦ ((α i : ℤ) + v i).toNat) ∈ {β ∈ J | kproj κ β = y} := by
      intro α hα
      rw [htr.1, mem_translateMConvex_iff]
      refine ⟨α, hα, fun i ↦ ?_⟩
      have hle : x i ≤ α i := hα.2 ▸ kproj_le_left κ α i
      have hvi := hv i
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨hmap, ?_, ?_⟩
    · intro α₁ hα₁ α₂ hα₂ heq
      ext i
      have h1 : x i ≤ α₁ i := hα₁.2 ▸ kproj_le_left κ α₁ i
      have h2 : x i ≤ α₂ i := hα₂.2 ▸ kproj_le_left κ α₂ i
      have hvi := hv i
      have h3 := congrFun heq i
      dsimp only at h3
      have hn1 : (((α₁ i : ℤ) + v i).toNat : ℤ) = (α₁ i : ℤ) + v i :=
        Int.toNat_of_nonneg (by omega)
      have hn2 : (((α₂ i : ℤ) + v i).toNat : ℤ) = (α₂ i : ℤ) + v i :=
        Int.toNat_of_nonneg (by omega)
      omega
    · intro β hβ
      rw [htr.1, mem_translateMConvex_iff] at hβ
      obtain ⟨α, hα, hαβ⟩ := hβ
      refine ⟨α, hα, ?_⟩
      ext i
      have h1 := hαβ i
      have hnn : 0 ≤ (α i : ℤ) + v i := by
        have hle : x i ≤ α i := hα.2 ▸ kproj_le_left κ α i
        have hvi := hv i
        omega
      have hn : (((α i : ℤ) + v i).toNat : ℤ) = (α i : ℤ) + v i := Int.toNat_of_nonneg hnn
      dsimp only
      omega
  · intro α hαmax τ
    have hτ := (isSectionVector_def κ J _).mpr ⟨α, hαmax, rfl⟩
    exact ⟨vecSize_isSectionVector hJ hτ,
      fun y hy ↦ mem_kmax_add_of_isSectionVector hJ hτ hy⟩

/-- **Lemma 3.13**: if `τ` is a section vector for `kproj κ : kmax κ J → retract κ J` and
`0 < τ i`, then `x i = κ i` for every `x ∈ retract κ J`. -/
theorem sectionVectors_saturate_coordinates {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ τ : Fin n → ℕ} (hτ : IsSectionVector κ J τ) {i : Fin n} (hi : 0 < τ i)
    {x : Fin n → ℕ} (hx : x ∈ retract κ J) : x i = κ i := by
  have hproj := (mem_kmax_add_of_isSectionVector hJ hτ hx).2
  have hle : x i ≤ κ i := by
    obtain ⟨β, _, rfl⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx).prop
    exact kproj_le_right κ β i
  have hpi := congrFun hproj i
  rw [kproj_apply, Pi.add_apply] at hpi
  omega

/-- **Lemma 3.14**: if `κ₁ ≤ κ₂`, then `retract κ₁ (retract κ₂ J) = retract κ₁ J`. -/
theorem retract_retract_of_le {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {κ₁ κ₂ : Fin n → ℕ} (hκ : κ₁ ≤ κ₂) :
    retract κ₁ (retract κ₂ J) = retract κ₁ J := by
  have hkproj_comp : ∀ α : Fin n → ℕ, kproj κ₁ (kproj κ₂ α) = kproj κ₁ α := fun α ↦ by
    ext i
    simp only [kproj_apply]
    have hκi : κ₁ i ≤ κ₂ i := hκ i
    omega
  have hsub_proj : kprojSet κ₁ (retract κ₂ J) ⊆ kprojSet κ₁ J := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_kprojSet_iff.mp hx
    obtain ⟨β, hβJ, rfl⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hy).prop
    exact mem_kprojSet_iff.mpr ⟨β, hβJ, (hkproj_comp β).symm⟩
  have hsub_ret : retract κ₁ J ⊆ kprojSet κ₁ (retract κ₂ J) := by
    intro x hx
    obtain ⟨α, hαJ, rfl⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx).prop
    obtain ⟨β, hβmax, hle2⟩ := exists_kmax_ge_kproj hJ κ₂ hαJ
    have hle1 : kproj κ₁ α ≤ kproj κ₁ β := by
      rw [← hkproj_comp α, ← hkproj_comp β]
      exact kproj_mono κ₁ hle2
    have hβJ := (mem_kmax_iff.mp hβmax).1
    have hge1 := (mem_retract_iff.mp hx).2 (mem_kprojSet_iff.mpr ⟨β, hβJ, rfl⟩) hle1
    have heq : kproj κ₁ α = kproj κ₁ β := le_antisymm hle1 hge1
    rw [heq, ← hkproj_comp β]
    exact mem_kprojSet_iff.mpr ⟨kproj κ₂ β, mem_retract_iff.mpr (mem_kmax_iff.mp hβmax).2, rfl⟩
  ext x
  rw [mem_retract_iff, mem_retract_iff]
  constructor
  · intro hx
    have hxJ : x ∈ kprojSet κ₁ J := hsub_proj hx.prop
    refine ⟨hxJ, fun z hz hxz ↦ ?_⟩
    obtain ⟨γ, hγJ, rfl⟩ := mem_kprojSet_iff.mp hz
    obtain ⟨w, hw, hwz⟩ := exists_retract_ge_kproj hJ κ₁ hγJ
    have hle_w : x ≤ w := hxz.trans hwz
    have hge_w := hx.2 (hsub_ret hw) hle_w
    exact hwz.trans hge_w
  · intro hx
    refine ⟨hsub_ret (mem_retract_iff.mpr hx), fun z hz hxz ↦ hx.2 (hsub_proj hz) hxz⟩

/-- **Remark 3.15 (Projection equality)**: for every `α ∈ J`,
`kproj κ α = kproj (κ ⊓ maxVec J) α`. -/
theorem kproj_eq_kproj_inf_maxVec {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) {α : Fin n → ℕ} (hα : α ∈ J) :
    kproj κ α = kproj (κ ⊓ maxVec J) α := by
  ext i
  have hle : α i ≤ maxVec J i := le_maxVec hJ hα i
  simp only [kproj_apply, Pi.inf_apply]
  omega

/-- **Remark 3.15**: `retract κ J = retract (κ ⊓ maxVec J) J`. -/
theorem retract_eq_retract_inf_maxVec {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) :
    retract κ J = retract (κ ⊓ maxVec J) J := by
  have hproj : kprojSet κ J = kprojSet (κ ⊓ maxVec J) J := by
    ext x
    simp only [mem_kprojSet_iff]
    constructor <;> rintro ⟨α, hα, rfl⟩
    · exact ⟨α, hα, (kproj_eq_kproj_inf_maxVec hJ κ hα).symm⟩
    · exact ⟨α, hα, kproj_eq_kproj_inf_maxVec hJ κ hα⟩
  ext x
  rw [mem_retract_iff, mem_retract_iff, hproj]

end FiberStructure

section EmbeddedMinorRealization

private lemma isEffCoindep_single_of_lt {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {i : Fin n} (hlt : minVec J i < maxVec J i) :
    IsEffCoindep J (Pi.single i 1) := by
  obtain ⟨α₀, hα₀J, _⟩ := exists_mem_eq_minVec hJ i
  refine (isEffCoindep_def _ _).mpr ⟨α₀, hα₀J, fun k ↦ ?_⟩
  have hk : α₀ k ≤ maxVec J k := le_maxVec hJ hα₀J k
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases hki : k = i
  · subst hki; simp; omega
  · simp [hki, hk]

private lemma isValidTrans_neg_single {n : ℕ} {J : Set (Fin n → ℕ)}
    {i : Fin n} (hi : 0 < maxVec J i) (heq : minVec J i = maxVec J i) :
    IsValidTrans J (-fun k ↦ if k = i then (1 : ℤ) else 0) := by
  rw [isValidTrans_def]
  intro k
  simp only [Pi.neg_apply]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte]; rw [heq]; omega
  · simp [hki]

private lemma isEmbeddedMinor_deleteMConvex {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {ν : Fin n → ℕ} (hν : IsEffCoindep J ν) :
    IsEmbeddedMinor (deleteMConvex J ν) J := by
  obtain ⟨α₀, hα₀, hα₀ν⟩ := (isEffCoindep_def J ν).mp hν
  have hD := isMConvexSet_deleteMConvex hJ hν
  have hcon : contractMConvex (deleteMConvex J ν) 0 = deleteMConvex J ν := by
    ext β
    simp only [mem_contractMConvex_iff, zero_add]
    exact ⟨fun ⟨α, hα, _, hEq⟩ ↦ hEq ▸ hα, fun hβ ↦ ⟨β, hβ, minVec_le hD hβ, rfl⟩⟩
  have htr : translateMConvex (deleteMConvex J ν) 0 = deleteMConvex J ν := by
    ext β
    simp only [mem_translateMConvex_iff, Pi.zero_apply, add_zero, Int.ofNat_inj]
    exact ⟨fun ⟨α, hα, hEq⟩ ↦ (funext fun i ↦ (hEq i).symm) ▸ hα, fun hβ ↦ ⟨β, hβ, fun _ ↦ rfl⟩⟩
  rw [isEmbeddedMinor_def]
  refine ⟨⟨{
    carrier := deleteMConvex J ν
    μ := 0
    ν := ν
    τ := 0
    exists_witness :=
      ⟨α₀, hα₀, by simpa using minVec_le hD (mem_deleteMConvex_iff.mpr ⟨hα₀, hα₀ν⟩), hα₀ν⟩
    hτ := (isValidTrans_def _ _).mpr fun i ↦ by simp
    carrier_eq := by rw [hcon, htr] }, rfl⟩⟩

private lemma isEmbeddedMinor_translateMConvex {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {τ : Fin n → ℤ} (hτ : IsValidTrans J τ) :
    IsEmbeddedMinor (translateMConvex J τ) J := by
  have hdel : deleteMConvex J 0 = J := by
    ext α
    simp only [mem_deleteMConvex_iff, add_zero, and_iff_left_iff_imp]
    exact fun hα ↦ le_maxVec hJ hα
  have hcon : contractMConvex J 0 = J := by
    ext β
    simp only [mem_contractMConvex_iff, zero_add]
    exact ⟨fun ⟨α, hα, _, hEq⟩ ↦ hEq ▸ hα, fun hβ ↦ ⟨β, hβ, minVec_le hJ hβ, rfl⟩⟩
  obtain ⟨α₀, hα₀⟩ := hJ.nonempty
  rw [isEmbeddedMinor_def]
  refine ⟨⟨{
    carrier := translateMConvex J τ
    μ := 0
    ν := 0
    τ := τ
    exists_witness := ⟨α₀, hα₀, by simpa [hdel] using minVec_le hJ hα₀,
      by simpa using le_maxVec hJ hα₀⟩
    hτ := by simpa [hdel, hcon] using hτ
    carrier_eq := by rw [hdel, hcon] }, rfl⟩⟩

/-- **Elementary Retraction Dichotomy**: for `0 < maxVec J i`, retracting `J` to
`maxVec J - Pi.single i 1` equals `deleteMConvex J (Pi.single i 1)` if `minVec J i < maxVec J i`,
and equals `translateMConvex J (-fun k ↦ if k = i then (1 : ℤ) else 0)` if
`minVec J i = maxVec J i`. -/
theorem elemRetract_eq_delete_or_translate {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {i : Fin n} (hi : 0 < maxVec J i) :
    (minVec J i < maxVec J i →
      retract (maxVec J - Pi.single i 1) J = deleteMConvex J (Pi.single i 1)) ∧
    (minVec J i = maxVec J i →
      retract (maxVec J - Pi.single i 1) J =
        translateMConvex J (-fun k ↦ if k = i then (1 : ℤ) else 0)) := by
  let κ' : Fin n → ℕ := maxVec J - Pi.single i 1
  have hκ'_at : ∀ k, κ' k = if k = i then maxVec J i - 1 else maxVec J k := fun k ↦ by
    simp only [κ', Pi.sub_apply, Pi.single_apply]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  constructor
  · intro hlt
    obtain ⟨α₀, hα₀J, hα₀i⟩ := exists_mem_eq_minVec hJ i
    have hco := isEffCoindep_single_of_lt hJ hlt
    have hD := isMConvexSet_deleteMConvex hJ hco
    have hproj_del : ∀ α ∈ deleteMConvex J (Pi.single i 1), kproj κ' α = α := fun α hα ↦ by
      ext k
      have hk : α k + (Pi.single i (1 : ℕ) : Fin n → ℕ) k ≤ maxVec J k :=
        (mem_deleteMConvex_iff.mp hα).2 k
      rw [kproj_apply, hκ'_at k]
      by_cases hki : k = i
      · subst hki; simp only [Pi.single_eq_same, ↓reduceIte] at hk ⊢; omega
      · simp only [Pi.single_eq_of_ne hki, add_zero, hki, ↓reduceIte] at hk ⊢; omega
    have hproj_not : ∀ β ∈ J, β ∉ deleteMConvex J (Pi.single i 1) →
        vecSize (kproj κ' β) < mConvexRank J := by
      intro β hβJ hnot
      have hβi : β i = maxVec J i := by
        by_contra hne
        have hle : β i ≤ maxVec J i := le_maxVec hJ hβJ i
        apply hnot
        refine mem_deleteMConvex_iff.mpr ⟨hβJ, fun k ↦ ?_⟩
        have hk : β k ≤ maxVec J k := le_maxVec hJ hβJ k
        simp only [Pi.add_apply, Pi.single_apply]
        by_cases hki : k = i
        · subst hki; simp; omega
        · simp [hki, hk]
      have hlt_β : kproj κ' β < β := by
        refine lt_of_le_not_ge (kproj_le_left κ' β) fun hge ↦ ?_
        have hge_i : β i ≤ kproj κ' β i := hge i
        rw [kproj_apply, hκ'_at i] at hge_i
        simp only [↓reduceIte] at hge_i
        omega
      have hsz := vecSize_lt_of_lt hlt_β
      rwa [hJ.vecSize_eq_mConvexRank hβJ] at hsz
    ext x
    constructor
    · intro hx
      obtain ⟨α, hαJ, hαx⟩ := mem_kprojSet_iff.mp (mem_retract_iff.mp hx).prop
      have hαmax : α ∈ kmax κ' J := mem_kmax_iff.mpr ⟨hαJ, hαx.symm ▸ mem_retract_iff.mp hx⟩
      have hαdel : α ∈ deleteMConvex J (Pi.single i 1) := by
        by_contra hnot
        have hsz_lt := hproj_not α hαJ hnot
        have hmax := ((Jmax_size_description hJ κ' α).mp hαmax).2 α₀ hα₀J
        have hα₀_del : α₀ ∈ deleteMConvex J (Pi.single i 1) :=
          mem_deleteMConvex_iff.mpr ⟨hα₀J, fun k ↦ by
            have hk : α₀ k ≤ maxVec J k := le_maxVec hJ hα₀J k
            simp only [Pi.add_apply, Pi.single_apply]
            by_cases hki : k = i
            · subst hki; simp; omega
            · simp [hki, hk]⟩
        rw [hproj_del α₀ hα₀_del, hJ.vecSize_eq_mConvexRank hα₀J] at hmax
        omega
      rw [← hαx, hproj_del α hαdel]
      exact hαdel
    · intro hxD
      have hxJ := (mem_deleteMConvex_iff.mp hxD).1
      have hxmax : x ∈ kmax κ' J := (Jmax_size_description hJ κ' x).mpr ⟨hxJ, fun β hβJ ↦ by
        rw [hproj_del x hxD, hJ.vecSize_eq_mConvexRank hxJ]
        by_cases hβD : β ∈ deleteMConvex J (Pi.single i 1)
        · rw [hproj_del β hβD, hJ.vecSize_eq_mConvexRank (mem_deleteMConvex_iff.mp hβD).1]
        · exact (hproj_not β hβJ hβD).le⟩
      rw [← hproj_del x hxD]
      exact mem_retract_iff.mpr (mem_kmax_iff.mp hxmax).2
  · intro heq
    have hcoord : ∀ α ∈ J, α i = maxVec J i := fun α hα ↦ by
      have h1 : α i ≤ maxVec J i := le_maxVec hJ hα i
      have h2 : minVec J i ≤ α i := minVec_le hJ hα i
      omega
    have hproj_tr : ∀ α ∈ J, ∀ k : Fin n,
        (kproj κ' α k : ℤ) = (α k : ℤ) + (-(fun m ↦ if m = i then (1 : ℤ) else 0)) k :=
      fun α hα k ↦ by
        have hk : α k ≤ maxVec J k := le_maxVec hJ hα k
        have hαi := hcoord α hα
        rw [kproj_apply, hκ'_at k]
        simp only [Pi.neg_apply]
        by_cases hki : k = i
        · subst hki; simp only [↓reduceIte]; omega
        · simp only [hki, ↓reduceIte, neg_zero, add_zero]; omega
    have hkproj_eq_tr : kprojSet κ' J =
        translateMConvex J (-fun k ↦ if k = i then (1 : ℤ) else 0) := by
      ext β
      simp only [mem_kprojSet_iff, mem_translateMConvex_iff]
      constructor
      · rintro ⟨α, hα, rfl⟩
        exact ⟨α, hα, hproj_tr α hα⟩
      · rintro ⟨α, hα, hαβ⟩
        refine ⟨α, hα, funext fun k ↦ ?_⟩
        have h1 := hproj_tr α hα k
        have h2 := hαβ k
        omega
    have hT : IsMConvexSet (translateMConvex J (-fun k ↦ if k = i then (1 : ℤ) else 0)) :=
      isMConvexSet_translateMConvex hJ (isValidTrans_neg_single hi heq)
    ext x
    rw [mem_retract_iff, hkproj_eq_tr]
    refine ⟨fun hx ↦ hx.prop, fun hx ↦ ⟨hx, fun y hy hxy ↦ ?_⟩⟩
    by_contra hnot
    have hlt : x < y := lt_of_le_not_ge hxy hnot
    have hsz := vecSize_lt_of_lt hlt
    have heq_sz := hT.vecSize_eq hx hy
    omega

/-- The minimal cage of an elementary retraction `retract (maxVec J - Pi.single i 1) J` is
`maxVec J - Pi.single i 1` whenever `0 < maxVec J i`. -/
theorem maxVec_elemRetract {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    {i : Fin n} (hi : 0 < maxVec J i) :
    maxVec (retract (maxVec J - Pi.single i 1) J) = maxVec J - Pi.single i 1 := by
  have hdic := elemRetract_eq_delete_or_translate hJ hi
  rcases lt_or_eq_of_le (minVec_le_maxVec hJ i : minVec J i ≤ maxVec J i) with hlt | heq
  · rw [hdic.1 hlt]
    exact maxVec_deleteMConvex hJ (isEffCoindep_single_of_lt hJ hlt)
  · rw [hdic.2 heq]
    have hτ := isValidTrans_neg_single hi heq
    ext k
    have hm := maxVec_translateMConvex hJ hτ k
    simp only [Pi.sub_apply, Pi.single_apply, Pi.neg_apply] at hm ⊢
    by_cases hk : k = i
    · subst hk; simp only [↓reduceIte] at hm ⊢; omega
    · simp only [hk, ↓reduceIte, neg_zero, add_zero, Nat.sub_zero] at hm ⊢; omega

/-- **Theorem 3.16**: for any M-convex set `J` and cage `κ`, `retract κ J` is an embedded minor
of `J`. -/
theorem retract_isEmbeddedMinor {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsMConvexSet J)
    (κ : Fin n → ℕ) :
    IsEmbeddedMinor (retract κ J) J := by
  rw [retract_eq_retract_inf_maxVec hJ κ]
  suffices h : ∀ d : ℕ, ∀ K : Set (Fin n → ℕ), IsMConvexSet K →
      ∀ κ₀ : Fin n → ℕ, κ₀ ≤ maxVec K → vecSize (maxVec K - κ₀) = d →
      IsEmbeddedMinor (retract κ₀ K) K from
    h (vecSize (maxVec J - (κ ⊓ maxVec J))) J hJ (κ ⊓ maxVec J) inf_le_right rfl
  intro d
  induction d with
  | zero =>
    intro K hK κ₀ hκ₀ hd
    have hEq : κ₀ = maxVec K := funext fun i ↦ by
      have hle : κ₀ i ≤ maxVec K i := hκ₀ i
      rw [vecSize_def] at hd
      have h0 : (maxVec K - κ₀) i = 0 :=
        Finset.sum_eq_zero_iff.mp hd i (Finset.mem_univ i)
      simp only [Pi.sub_apply] at h0
      omega
    rw [hEq, retract_maxVec hK]
    exact IsEmbeddedMinor.refl hK
  | succ m ih =>
    intro K hK κ₀ hκ₀ hd
    have hex : ∃ i : Fin n, κ₀ i < maxVec K i := by
      by_contra! hge
      have h0 : vecSize (maxVec K - κ₀) = 0 := by
        rw [vecSize_def]
        exact Finset.sum_eq_zero fun k _ ↦ Nat.sub_eq_zero_of_le (hge k)
      omega
    obtain ⟨i, hi⟩ := hex
    have hi_pos : 0 < maxVec K i := lt_of_le_of_lt (Nat.zero_le _) hi
    let κ₁ : Fin n → ℕ := maxVec K - Pi.single i 1
    let K₁ : Set (Fin n → ℕ) := retract κ₁ K
    have hκ01 : κ₀ ≤ κ₁ := fun k ↦ by
      have hk : κ₀ k ≤ maxVec K k := hκ₀ k
      simp only [κ₁, Pi.sub_apply, Pi.single_apply]
      by_cases hki : k = i
      · subst hki; simp; omega
      · simp [hki, hk]
    have hK₁ : IsMConvexSet K₁ := isMConvexSet_retract hK κ₁
    have hmax₁ : maxVec K₁ = κ₁ := maxVec_elemRetract hK hi_pos
    have hstep : IsEmbeddedMinor K₁ K := by
      have hdic := elemRetract_eq_delete_or_translate hK hi_pos
      rcases lt_or_eq_of_le (minVec_le_maxVec hK i : minVec K i ≤ maxVec K i) with hlt | heq
      · rw [show K₁ = retract κ₁ K from rfl, hdic.1 hlt]
        exact isEmbeddedMinor_deleteMConvex hK (isEffCoindep_single_of_lt hK hlt)
      · rw [show K₁ = retract κ₁ K from rfl, hdic.2 heq]
        exact isEmbeddedMinor_translateMConvex hK (isValidTrans_neg_single hi_pos heq)
    have hd₁ : vecSize (maxVec K₁ - κ₀) = m := by
      rw [hmax₁]
      have hsum : vecSize (κ₁ - κ₀) + 1 = vecSize (maxVec K - κ₀) := by
        simp only [vecSize_def, κ₁, Pi.sub_apply]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ maxVec K k - κ₀ k) (Finset.mem_univ i)]
        have hrest : ∑ k ∈ Finset.univ.erase i,
            (maxVec K k - (Pi.single i (1 : ℕ) : Fin n → ℕ) k - κ₀ k) =
            ∑ k ∈ Finset.univ.erase i, (maxVec K k - κ₀ k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [Pi.single_eq_of_ne hki]
        have hsing : (Pi.single i (1 : ℕ) : Fin n → ℕ) i = 1 := Pi.single_eq_same i 1
        rw [hrest, hsing]
        have hκi : κ₀ i ≤ maxVec K i := hκ₀ i
        omega
      omega
    have hrec := ih K₁ hK₁ κ₀ (hmax₁ ▸ hκ01) hd₁
    rw [← retract_retract_of_le hK hκ01]
    exact IsEmbeddedMinor.trans hK hrec hstep

end EmbeddedMinorRealization

end

end Papers.arxiv_2608_17130
