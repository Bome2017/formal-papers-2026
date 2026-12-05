module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyue Liu, Taihei Oki, Chao Xu, "Proximity
   Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases", arXiv:2610.32798,
   https://arxiv.org/abs/2610.32798v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32798.LightComponents
public import Papers.arxiv_2610_32798.Proximity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Subproblem Kernel and Separated Component Lemma

This module formalizes the optimal recursive subproblem kernel `K`, its cardinality bounds via
the weighted proximity theorem, and the separated light-component lemma of Siyue Liu, Taihei
Oki, and Chao Xu, *Proximity Theorem and FPT
Algorithm for Minimum Group-labeled Matroid Bases* (`arXiv:2610.32798v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_32798.IsLightIncident`,
  `Papers.arxiv_2610_32798.isLightIncident_comm`: incidence between two vertex sets via a light
  exchangeable pair for `A`.
- `Papers.arxiv_2610_32798.optSubproblemKernel`,
  `Papers.arxiv_2610_32798.symmDiff_subset_optSubproblemKernel`,
  `Papers.arxiv_2610_32798.optSubproblemKernel_subset_ground`,
  `Papers.arxiv_2610_32798.optSubproblemKernel_finite`: the optimal recursive subproblem kernel
  `K = ⋃_{f ∈ F} (A ∆ B_f)` across minimum-cost `(F \ {f})`-avoiding bases `B_f`.
- `Papers.arxiv_2610_32798.ncard_optSubproblemKernel_le`,
  `Papers.arxiv_2610_32798.ncard_labelImage_optSubproblemKernel_insert_le`,
  `Papers.arxiv_2610_32798.ncard_labelImage_optSubproblemKernel_union_singleton_le`: proximity
  cardinality bounds `|K| ≤ 2 |F| (|F| - 1)` and `|ℓ[K] ∪ {ℓ(a)}| ≤ 2 |F|^2`.
- `Papers.arxiv_2610_32798.fpt_separated_optKernel`,
  `Papers.arxiv_2610_32798.symmDiff_subset_optSubproblemKernel_union_of_separated`: the
  separated component lemma showing that if a light component `Z` of `G^∘` neither intersects `K`
  nor is light-incident to `K`, then `B = symmDiff B_f Z` for some `f ∈ F` and minimum-cost
  `(F \ {f})`-avoiding base `B_f`, and hence `symmDiff A B ⊆ K ∪ Z`.

## Source correspondence

In `main.tex` (Section 4.3, lines 1232–1247, 1320–1350, and 1492):

- Light incidence and optimal subproblem kernel `K` (lines 1232–1234, 1246, 1320):
  `IsLightIncident`, `optSubproblemKernel`, `symmDiff_subset_optSubproblemKernel`,
  `optSubproblemKernel_subset_ground`, `optSubproblemKernel_finite`.
- Kernel cardinality bounds (lines 1234, 1492): `ncard_optSubproblemKernel_le`,
  `ncard_labelImage_optSubproblemKernel_insert_le`,
  `ncard_labelImage_optSubproblemKernel_union_singleton_le`.
- Lemma 22 (`\label{lem:fpt-separated}`, lines 1246, 1324–1350):
  `fpt_separated_optKernel`, `symmDiff_subset_optSubproblemKernel_union_of_separated`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function Matroid

namespace Papers.arxiv_2610_32798

/-! ### 1. Light Incidence and Optimal Subproblem Kernel -/

/-- Two subsets `Z` and `K` are *light-incident* with respect to a base `A`, cost `c : α → ℝ`,
and slack threshold `Δ : ℝ` if there exists a light exchangeable pair `(x, y)` for `A` with one
endpoint in `Z` and the other endpoint in `K`. -/
def IsLightIncident {α : Type*} (M : Matroid α) (c : α → ℝ) (Δ : ℝ) (A Z K : Set α) : Prop :=
  ∃ x y, IsLightExchangeablePair M c Δ A x y ∧ ((x ∈ Z ∧ y ∈ K) ∨ (x ∈ K ∧ y ∈ Z))

/-- Unfolded definition of `IsLightIncident`. -/
theorem isLightIncident_def {α : Type*} (M : Matroid α) (c : α → ℝ) (Δ : ℝ)
    (A Z K : Set α) :
    IsLightIncident M c Δ A Z K ↔
      ∃ x y, IsLightExchangeablePair M c Δ A x y ∧ ((x ∈ Z ∧ y ∈ K) ∨ (x ∈ K ∧ y ∈ Z)) :=
  Iff.rfl

/-- Simp/grind characterization of `IsLightIncident`. -/
@[simp, grind =]
theorem isLightIncident_iff {α : Type*} {M : Matroid α} {c : α → ℝ} {Δ : ℝ}
    {A Z K : Set α} :
    IsLightIncident M c Δ A Z K ↔
      ∃ x y, IsLightExchangeablePair M c Δ A x y ∧ ((x ∈ Z ∧ y ∈ K) ∨ (x ∈ K ∧ y ∈ Z)) :=
  Iff.rfl

/-- Symmetry of `IsLightIncident` in the two vertex sets `Z` and `K`. -/
theorem isLightIncident_comm {α : Type*} {M : Matroid α} {c : α → ℝ} {Δ : ℝ}
    {A Z K : Set α} :
    IsLightIncident M c Δ A Z K ↔ IsLightIncident M c Δ A K Z :=
  ⟨fun ⟨x, y, hxy, hmem⟩ ↦ ⟨x, y, hxy, hmem.symm⟩,
    fun ⟨x, y, hxy, hmem⟩ ↦ ⟨x, y, hxy, hmem.symm⟩⟩

/-- Optimal recursive subproblem kernel `K` consisting of all elements in `symmDiff A B_f` across
every `f ∈ F` and every minimum-cost `(F \ {f})`-avoiding base `B_f` of `M`. -/
def optSubproblemKernel {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (A : Set α) (F : Set G) : Set α :=
  {e : α | ∃ f ∈ F, ∃ B_f : Set α, IsMinCostAvoidingBase M ℓ c (F \ {f}) B_f ∧ e ∈ symmDiff A B_f}

/-- Unfolded definition of `optSubproblemKernel`. -/
theorem optSubproblemKernel_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (A : Set α) (F : Set G) :
    optSubproblemKernel M ℓ c A F =
      {e : α | ∃ f ∈ F, ∃ B_f : Set α,
        IsMinCostAvoidingBase M ℓ c (F \ {f}) B_f ∧ e ∈ symmDiff A B_f} :=
  rfl

/-- Membership characterization for `optSubproblemKernel M ℓ c A F`. -/
@[simp, grind =]
theorem mem_optSubproblemKernel_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {c : α → ℝ} {A : Set α} {F : Set G} {e : α} :
    e ∈ optSubproblemKernel M ℓ c A F ↔
      ∃ f ∈ F, ∃ B_f : Set α, IsMinCostAvoidingBase M ℓ c (F \ {f}) B_f ∧ e ∈ symmDiff A B_f :=
  Iff.rfl

/-- For an empty forbidden set, `optSubproblemKernel M ℓ c A ∅` is empty. -/
@[simp]
theorem optSubproblemKernel_empty {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (A : Set α) :
    optSubproblemKernel M ℓ c A (∅ : Set G) = ∅ := by
  ext e; simp

/-- Every symmetric difference `symmDiff A B_f` for `f ∈ F` and a minimum-cost
`(F \ {f})`-avoiding base `B_f` is contained in `optSubproblemKernel M ℓ c A F`. -/
theorem symmDiff_subset_optSubproblemKernel {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {c : α → ℝ} {A : Set α} {F : Set G} {f : G} {B_f : Set α}
    (hf : f ∈ F) (hBf : IsMinCostAvoidingBase M ℓ c (F \ {f}) B_f) :
    symmDiff A B_f ⊆ optSubproblemKernel M ℓ c A F :=
  fun _ he ↦ ⟨f, hf, B_f, hBf, he⟩

/-- Whenever `A` is a base of `M`, `optSubproblemKernel M ℓ c A F` is contained in the ground set
`M.E`. -/
theorem optSubproblemKernel_subset_ground {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {c : α → ℝ} {A : Set α} {F : Set G} (hA : M.IsBase A) :
    optSubproblemKernel M ℓ c A F ⊆ M.E := by
  rintro e ⟨_, _, B_f, hBf, he⟩
  rw [symmDiff_def] at he
  exact he.elim (fun h ↦ hA.subset_ground h.1) (fun h ↦ hBf.1.1.subset_ground h.1)

/-- On a finite matroid `M`, `optSubproblemKernel M ℓ c A F` is finite for every base `A` of
`M`. -/
theorem optSubproblemKernel_finite {α G : Type*} [AddCommMonoid G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} {A : Set α} {F : Set G} (hA : M.IsBase A) :
    (optSubproblemKernel M ℓ c A F).Finite :=
  M.set_finite _ (optSubproblemKernel_subset_ground hA)

/-! ### 2. Kernel Cardinality Bounds via Proximity -/

private lemma ncard_biUnion_le_sum {α ι : Type*} (s : Finset ι) (g : ι → Set α) :
    (⋃ i ∈ s, g i).ncard ≤ ∑ i ∈ s, (g i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Under distinct base costs on a finite matroid `M`, if `A` is a minimum-cost base and `F` is a
finite forbidden label set, then `(optSubproblemKernel M ℓ c A F).ncard ≤
2 * F.ncard * (F.ncard - 1)`. -/
theorem ncard_optSubproblemKernel_le {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} {A : Set α} {F : Set G}
    (hdist : HasDistinctBaseCosts M c) (hA : IsMinCostBase M c A) (hF : F.Finite) :
    (optSubproblemKernel M ℓ c A F).ncard ≤ 2 * F.ncard * (F.ncard - 1) := by
  classical
  let K_slice : G → Set α := fun f ↦
    {e : α | ∃ B_f : Set α, IsMinCostAvoidingBase M ℓ c (F \ {f}) B_f ∧ e ∈ symmDiff A B_f}
  have hK_eq : optSubproblemKernel M ℓ c A F = ⋃ f ∈ hF.toFinset, K_slice f := by
    ext e
    simp only [mem_optSubproblemKernel_iff, mem_iUnion, Finite.mem_toFinset, K_slice,
      mem_ofPred_eq, exists_prop]
  have hslice_le : ∀ f ∈ F, (K_slice f).ncard ≤ 2 * (F.ncard - 1) := fun f hf ↦ by
    by_cases hex : ∃ B₀, IsAvoidingBase M ℓ (F \ {f}) B₀
    · obtain ⟨B', hB', hdist_le⟩ := proximity M hF.sdiff ℓ c hA hex
      have huniq : ∀ B_f, IsMinCostAvoidingBase M ℓ c (F \ {f}) B_f → B_f = B' :=
        fun B_f hBf ↦ hdist hBf.1.1 hB'.1.1 (le_antisymm (hBf.2 B' hB'.1) (hB'.2 B_f hBf.1))
      have hslice_eq : K_slice f = symmDiff A B' := by
        ext e
        simp only [K_slice, mem_ofPred_eq]
        exact ⟨fun ⟨B_f, hBf, he⟩ ↦ huniq B_f hBf ▸ he, fun he ↦ ⟨B', hB', he⟩⟩
      have hcard_sdiff : (F \ {f}).ncard = F.ncard - 1 := by
        have h1 := ncard_sdiff_singleton_add_one hf hF
        omega
      rw [hslice_eq, ncard_symmDiff_eq_two_mul_baseDist hA.1 hB'.1.1]
      omega
    · have hslice_empty : K_slice f = ∅ := by
        ext e
        simp only [K_slice, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        exact fun B_f hBf _ ↦ hex ⟨B_f, hBf.1⟩
      rw [hslice_empty, ncard_empty]
      exact Nat.zero_le _
  calc (optSubproblemKernel M ℓ c A F).ncard
      = (⋃ f ∈ hF.toFinset, K_slice f).ncard := by rw [hK_eq]
    _ ≤ ∑ f ∈ hF.toFinset, (K_slice f).ncard := ncard_biUnion_le_sum _ _
    _ ≤ ∑ _ ∈ hF.toFinset, 2 * (F.ncard - 1) :=
        Finset.sum_le_sum fun f hf ↦ hslice_le f (hF.mem_toFinset.mp hf)
    _ = hF.toFinset.card * (2 * (F.ncard - 1)) := by simp
    _ = 2 * F.ncard * (F.ncard - 1) := by
        rw [← ncard_eq_toFinset_card F hF]
        ring

/-- Under distinct base costs on a finite matroid `M`, for any minimum-cost base `A`, finite
nonempty forbidden set `F`, and element `a : α`, the augmented kernel label set
`insert (ℓ a) (labelImage ℓ (optSubproblemKernel M ℓ c A F))` has cardinality at most
`2 * F.ncard ^ 2`. -/
theorem ncard_labelImage_optSubproblemKernel_insert_le {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ} {A : Set α} {F : Set G}
    (hdist : HasDistinctBaseCosts M c) (hA : IsMinCostBase M c A)
    (hF : F.Finite) (hFne : F.Nonempty) (a : α) :
    (insert (ℓ a) (labelImage ℓ (optSubproblemKernel M ℓ c A F))).ncard ≤ 2 * F.ncard ^ 2 := by
  have hK_fin : (optSubproblemKernel M ℓ c A F).Finite := optSubproblemKernel_finite hA.1
  have hK_le := ncard_optSubproblemKernel_le (ℓ := ℓ) hdist hA hF
  have himg_le : (labelImage ℓ (optSubproblemKernel M ℓ c A F)).ncard ≤
      (optSubproblemKernel M ℓ c A F).ncard := ncard_image_le hK_fin
  have hins_le : (insert (ℓ a) (labelImage ℓ (optSubproblemKernel M ℓ c A F))).ncard ≤
      (labelImage ℓ (optSubproblemKernel M ℓ c A F)).ncard + 1 := ncard_insert_le _ _
  have hF_pos : 0 < F.ncard := hFne.ncard_pos hF
  obtain ⟨m, hm⟩ : ∃ m : ℕ, F.ncard = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have harith : 2 * F.ncard * (F.ncard - 1) + 1 ≤ 2 * F.ncard ^ 2 := by
    rw [hm]
    have h1 : 2 * (m + 1) * (m + 1 - 1) + 1 = 2 * m ^ 2 + 2 * m + 1 := by
      simp only [Nat.add_sub_cancel]; ring
    have h2 : 2 * (m + 1) ^ 2 = 2 * m ^ 2 + 4 * m + 2 := by ring
    omega
  omega

/-- Union-singleton form of `ncard_labelImage_optSubproblemKernel_insert_le`: for any finite
nonempty forbidden set `F` and element `a : α`,
`(labelImage ℓ (optSubproblemKernel M ℓ c A F) ∪ {ℓ a}).ncard ≤ 2 * F.ncard ^ 2`. -/
theorem ncard_labelImage_optSubproblemKernel_union_singleton_le {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ} {A : Set α} {F : Set G}
    (hdist : HasDistinctBaseCosts M c) (hA : IsMinCostBase M c A)
    (hF : F.Finite) (hFne : F.Nonempty) (a : α) :
    (labelImage ℓ (optSubproblemKernel M ℓ c A F) ∪ {ℓ a}).ncard ≤ 2 * F.ncard ^ 2 := by
  rw [union_singleton]
  exact ncard_labelImage_optSubproblemKernel_insert_le hdist hA hF hFne a

/-! ### 3. Separated Component Lemma -/

private lemma setSum_sdiff_union_disjoint {α M₀ : Type*} [AddCommGroup M₀] (g : α → M₀)
    {S U V : Set α} (hS : S.Finite) (hV : V.Finite) (hUS : U ⊆ S) (hdj : Disjoint (S \ U) V) :
    setSum g ((S \ U) ∪ V) = setSum g S - setSum g U + setSum g V := by
  rw [setSum_union_disjoint g hS.sdiff hV hdj, setSum_sdiff g hS hUS]

/-- **Separated component lemma**: under distinct base costs on a finite matroid `M`, if `A` is a
minimum-cost base, `B` is a minimum-cost `F`-avoiding base, and `Z` is a connected component of
the light exchangeability graph `G^∘` that neither intersects `optSubproblemKernel M ℓ c A F` nor
is light-incident to `optSubproblemKernel M ℓ c A F` at threshold `setSum c B - setSum c A`, then
there exist `f ∈ F` and a minimum-cost `(F \ {f})`-avoiding base `B_f` such that
`symmDiff B_f Z = B`. -/
theorem fpt_separated_optKernel {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c)
    {F : Set G} {A B Z : Set α}
    (hA : IsMinCostBase M c A) (hB : IsMinCostAvoidingBase M ℓ c F B)
    (hZ : IsLightComponent M c A B Z)
    (hdj : Disjoint Z (optSubproblemKernel M ℓ c A F))
    (hinc : ¬ IsLightIncident M c (setSum c B - setSum c A) A Z
      (optSubproblemKernel M ℓ c A F)) :
    ∃ f ∈ F, ∃ B_f : Set α,
      IsMinCostAvoidingBase M ℓ c (F \ {f}) B_f ∧ symmDiff B_f Z = B := by
  classical
  have hA_base : M.IsBase A := hA.1
  have hB_base : M.IsBase B := hB.1.1
  have hB_notF : setSum ℓ B ∉ F := hB.1.2
  have hA_fin : A.Finite := hA_base.finite
  have hB_fin : B.Finite := hB_base.finite
  let A' : Set α := symmDiff A Z
  let B' : Set α := symmDiff B Z
  have hZ_exA : IsExchangeable M A Z := hZ.isExchangeable_left hA hB_base
  have hZ_exB : IsExchangeable M B Z := hZ.isExchangeable_right hA hB_base
  have hA'_base : M.IsBase A' := hZ_exA
  have hB'_base : M.IsBase B' := hZ_exB
  have hA'_ne : A' ≠ A := by
    obtain ⟨u₀, hu₀Z⟩ := hZ.nonempty
    intro hEq
    by_cases hu₀A : u₀ ∈ A
    · have : u₀ ∉ A' := by
        simp only [A', symmDiff_def, mem_union, mem_sdiff]
        tauto
      exact this (hEq.symm ▸ hu₀A)
    · have : u₀ ∈ A' := Or.inr ⟨hu₀Z, hu₀A⟩
      exact hu₀A (hEq ▸ this)
  have hcA_lt_A' : setSum c A < setSum c A' :=
    lt_of_le_of_ne (hA.2 A' hA'_base) fun heq ↦ hA'_ne (hdist hA'_base hA_base heq.symm)
  let X : Set α := Z ∩ A
  let Y : Set α := Z \ A
  have hZ_sub : Z ⊆ symmDiff A B := hZ.subset_symmDiff
  have hX_sub_AB : X ⊆ A \ B := fun x ⟨hxZ, hxA⟩ ↦
    ⟨hxA, fun hxB ↦ (hZ_sub hxZ).elim (fun h ↦ h.2 hxB) (fun h ↦ h.2 hxA)⟩
  have hY_sub_BA : Y ⊆ B \ A := fun y ⟨hyZ, hyA⟩ ↦
    ⟨(hZ_sub hyZ).elim (fun h ↦ (hyA h.1).elim) And.left, hyA⟩
  have hX_fin : X.Finite := hA_fin.subset inter_subset_right
  have hY_fin : Y.Finite := hB_fin.subset (hY_sub_BA.trans sdiff_subset)
  have hA'_eq : A' = (A \ X) ∪ Y := symmDiff_eq_sdiff_union A Z
  have hB'_eq : B' = (B \ Y) ∪ X := by
    ext z
    have hzZ : z ∈ Z → z ∈ symmDiff A B := fun h ↦ hZ_sub h
    simp only [B', X, Y, symmDiff_def, mem_union, mem_sdiff, mem_inter_iff] at hzZ ⊢
    tauto
  have hdj_AXY : Disjoint (A \ X) Y :=
    disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.1
  have hdj_BYX : Disjoint (B \ Y) X :=
    disjoint_left.mpr fun _ hb hx ↦ (hX_sub_AB hx).2 hb.1
  have hcA'_sum : setSum c A' = setSum c A - setSum c X + setSum c Y := by
    rw [hA'_eq]
    exact setSum_sdiff_union_disjoint c hA_fin hY_fin inter_subset_right hdj_AXY
  have hcB'_sum : setSum c B' = setSum c B - setSum c Y + setSum c X := by
    rw [hB'_eq]
    exact setSum_sdiff_union_disjoint c hB_fin hX_fin (hY_sub_BA.trans sdiff_subset) hdj_BYX
  have hℓB'_sum : setSum ℓ B' = setSum ℓ B - setSum ℓ Y + setSum ℓ X := by
    rw [hB'_eq]
    exact setSum_sdiff_union_disjoint ℓ hB_fin hX_fin (hY_sub_BA.trans sdiff_subset) hdj_BYX
  have hcB'_lt_B : setSum c B' < setSum c B := by linarith
  let f : G := setSum ℓ B'
  have hf : f ∈ F := by
    by_contra hf_not
    have hle := hB.2 B' ⟨hB'_base, hf_not⟩
    linarith
  have hB'_av_f : IsAvoidingBase M ℓ (F \ {f}) B' := ⟨hB'_base, fun h ↦ h.2 rfl⟩
  obtain ⟨B_f, hBf⟩ := exists_isMinCostAvoidingBase M ℓ c (F \ {f}) ⟨B', hB'_av_f⟩
  have hBf_base : M.IsBase B_f := hBf.1.1
  have hBf_fin : B_f.Finite := hBf_base.finite
  have hcBf_le_B' : setSum c B_f ≤ setSum c B' := hBf.2 B' hB'_av_f
  have hℓBf_mem_F : setSum ℓ B_f ∈ F := by
    by_contra hnot
    have hle := hB.2 B_f ⟨hBf_base, hnot⟩
    linarith
  have hℓBf_eq_f : setSum ℓ B_f = f := by
    by_contra hne
    exact hBf.1.2 ⟨hℓBf_mem_F, hne⟩
  let K : Set α := optSubproblemKernel M ℓ c A F
  let Z' : Set α := symmDiff A B_f
  have hZ'_sub_K : Z' ⊆ K := symmDiff_subset_optSubproblemKernel hf hBf
  have hdj_ZZ' : Disjoint Z Z' := hdj.mono_right hZ'_sub_K
  have hX_sub_Bf : X ⊆ B_f := fun x ⟨hxZ, hxA⟩ ↦ by
    by_contra hxBf
    exact hdj_ZZ'.le_bot ⟨hxZ, Or.inl ⟨hxA, hxBf⟩⟩
  have hdj_BfXY : Disjoint (B_f \ X) Y :=
    disjoint_left.mpr fun y hyBf ⟨hyZ, hyA⟩ ↦
      hdj_ZZ'.le_bot ⟨hyZ, Or.inr ⟨hyBf.1, hyA⟩⟩
  let B_f' : Set α := symmDiff B_f Z
  have hBf'_eq_sdiff : B_f' = (B_f \ X) ∪ Y := by
    ext z
    have hzdisj : ¬ (z ∈ Z ∧ z ∈ Z') := fun h ↦ hdj_ZZ'.le_bot h
    simp only [B_f', Z', X, Y, symmDiff_def, mem_union, mem_sdiff, mem_inter_iff] at hzdisj ⊢
    tauto
  have hBf'_eq_W : B_f' = symmDiff A (Z ∪ Z') := by
    ext z
    have hzdisj : ¬ (z ∈ Z ∧ z ∈ Z') := fun h ↦ hdj_ZZ'.le_bot h
    simp only [B_f', Z', symmDiff_def, mem_union, mem_sdiff] at hzdisj ⊢
    tauto
  have hcBf'_sum : setSum c B_f' = setSum c B_f - setSum c X + setSum c Y := by
    rw [hBf'_eq_sdiff]
    exact setSum_sdiff_union_disjoint c hBf_fin hY_fin hX_sub_Bf hdj_BfXY
  have hℓBf'_sum : setSum ℓ B_f' = setSum ℓ B_f - setSum ℓ X + setSum ℓ Y := by
    rw [hBf'_eq_sdiff]
    exact setSum_sdiff_union_disjoint ℓ hBf_fin hY_fin hX_sub_Bf hdj_BfXY
  have hcBf'_le_B : setSum c B_f' ≤ setSum c B := by linarith
  have hℓBf'_eq_B : setSum ℓ B_f' = setSum ℓ B := by
    rw [hℓBf'_sum, hℓBf_eq_f]
    dsimp [f]
    rw [hℓB'_sum]
    abel
  -- Show `IsExchangeable M A (Z ∪ Z')` via the auxiliary digraph `D^π(A)`.
  let W : Set α := Z ∪ Z'
  have hZ_ground : Z ⊆ M.E := hZ_exA.subset_ground hA_base
  have hZ'_ground : Z' ⊆ M.E := hZ'_sub_K.trans (optSubproblemKernel_subset_ground hA_base)
  have hW_ground : W ⊆ M.E := union_subset hZ_ground hZ'_ground
  have hA_A' : A \ A' = X := by
    ext z; simp only [A', X, symmDiff_def, mem_sdiff, mem_union, mem_inter_iff]; tauto
  have hA'_A : A' \ A = Y := by
    ext z; simp only [A', Y, symmDiff_def, mem_sdiff, mem_union]; tauto
  have hA_Bf : A \ B_f = Z' ∩ A := by
    ext z; simp only [Z', symmDiff_def, mem_sdiff, mem_union, mem_inter_iff]; tauto
  have hBf_A : B_f \ A = Z' \ A := by
    ext z; simp only [Z', symmDiff_def, mem_sdiff, mem_union]; tauto
  obtain ⟨π₁₀, hπ₁₀⟩ := exists_perfect_matching_exchange hA_base hA'_base
  obtain ⟨π₂₀, hπ₂₀⟩ := exists_perfect_matching_exchange hA_base hBf_base
  let π : α → α := fun x ↦
    if hx1 : x ∈ A \ A' then (π₁₀ ⟨x, hx1⟩).1
    else if hx2 : x ∈ A \ B_f then (π₂₀ ⟨x, hx2⟩).1
    else x
  have hπ_left : ∀ {x : α} (hx : x ∈ A \ A'), π x = (π₁₀ ⟨x, hx⟩).1 := by
    intro x hx
    simp only [π, hx, ↓reduceDIte]
  have hπ_right : ∀ {x : α} (hx : x ∈ A \ B_f), π x = (π₂₀ ⟨x, hx⟩).1 := by
    intro x hx
    have hx1 : x ∉ A \ A' := fun h1 ↦
      hdj_ZZ'.le_bot ⟨(hA_A'.subset h1).1, (hA_Bf.subset hx).1⟩
    simp only [π, hx1, hx, ↓reduceDIte]
  have hπ_bij : Set.BijOn π (W ∩ A) (W \ A) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨hxZ | hxZ', hxA⟩
      · have hx1 : x ∈ A \ A' := hA_A'.symm.subset ⟨hxZ, hxA⟩
        rw [hπ_left hx1]
        have hy : (π₁₀ ⟨x, hx1⟩).1 ∈ Y := hA'_A.subset (π₁₀ ⟨x, hx1⟩).2
        exact ⟨Or.inl hy.1, hy.2⟩
      · have hx2 : x ∈ A \ B_f := hA_Bf.symm.subset ⟨hxZ', hxA⟩
        rw [hπ_right hx2]
        have hy : (π₂₀ ⟨x, hx2⟩).1 ∈ Z' \ A := hBf_A.subset (π₂₀ ⟨x, hx2⟩).2
        exact ⟨Or.inr hy.1, hy.2⟩
    · rintro x₁ ⟨hx₁Z | hx₁Z', hx₁A⟩ x₂ ⟨hx₂Z | hx₂Z', hx₂A⟩ heq
      · have h1 : x₁ ∈ A \ A' := hA_A'.symm.subset ⟨hx₁Z, hx₁A⟩
        have h2 : x₂ ∈ A \ A' := hA_A'.symm.subset ⟨hx₂Z, hx₂A⟩
        rw [hπ_left h1, hπ_left h2] at heq
        exact Subtype.mk.inj (π₁₀.injective (Subtype.ext heq))
      · have h1 : x₁ ∈ A \ A' := hA_A'.symm.subset ⟨hx₁Z, hx₁A⟩
        have h2 : x₂ ∈ A \ B_f := hA_Bf.symm.subset ⟨hx₂Z', hx₂A⟩
        rw [hπ_left h1, hπ_right h2] at heq
        have hy1 : (π₁₀ ⟨x₁, h1⟩).1 ∈ Z := (hA'_A.subset (π₁₀ ⟨x₁, h1⟩).2).1
        have hy2 : (π₂₀ ⟨x₂, h2⟩).1 ∈ Z' := (hBf_A.subset (π₂₀ ⟨x₂, h2⟩).2).1
        exact False.elim (hdj_ZZ'.le_bot ⟨hy1, heq ▸ hy2⟩)
      · have h1 : x₁ ∈ A \ B_f := hA_Bf.symm.subset ⟨hx₁Z', hx₁A⟩
        have h2 : x₂ ∈ A \ A' := hA_A'.symm.subset ⟨hx₂Z, hx₂A⟩
        rw [hπ_right h1, hπ_left h2] at heq
        have hy1 : (π₂₀ ⟨x₁, h1⟩).1 ∈ Z' := (hBf_A.subset (π₂₀ ⟨x₁, h1⟩).2).1
        have hy2 : (π₁₀ ⟨x₂, h2⟩).1 ∈ Z := (hA'_A.subset (π₁₀ ⟨x₂, h2⟩).2).1
        exact False.elim (hdj_ZZ'.le_bot ⟨heq ▸ hy2, hy1⟩)
      · have h1 : x₁ ∈ A \ B_f := hA_Bf.symm.subset ⟨hx₁Z', hx₁A⟩
        have h2 : x₂ ∈ A \ B_f := hA_Bf.symm.subset ⟨hx₂Z', hx₂A⟩
        rw [hπ_right h1, hπ_right h2] at heq
        exact Subtype.mk.inj (π₂₀.injective (Subtype.ext heq))
    · rintro y ⟨hyZ | hyZ', hyA⟩
      · have hy1 : y ∈ A' \ A := hA'_A.symm.subset ⟨hyZ, hyA⟩
        let x := π₁₀.symm ⟨y, hy1⟩
        have hxX : x.1 ∈ X := hA_A'.subset x.2
        refine ⟨x.1, ⟨Or.inl hxX.1, hxX.2⟩, ?_⟩
        rw [hπ_left x.2]
        simp [x]
      · have hy2 : y ∈ B_f \ A := hBf_A.symm.subset ⟨hyZ', hyA⟩
        let x := π₂₀.symm ⟨y, hy2⟩
        have hxZ' : x.1 ∈ Z' ∩ A := hA_Bf.subset x.2
        refine ⟨x.1, ⟨Or.inr hxZ'.1, hxZ'.2⟩, ?_⟩
        rw [hπ_right x.2]
        simp [x]
  have hπ_base : ∀ x ∈ W ∩ A, M.IsBase (insert (π x) (A \ {x})) := by
    rintro x ⟨hxZ | hxZ', hxA⟩
    · have hx1 : x ∈ A \ A' := hA_A'.symm.subset ⟨hxZ, hxA⟩
      rw [hπ_left hx1]
      exact hπ₁₀ ⟨x, hx1⟩
    · have hx2 : x ∈ A \ B_f := hA_Bf.symm.subset ⟨hxZ', hxA⟩
      rw [hπ_right hx2]
      exact hπ₂₀ ⟨x, hx2⟩
  have hnonneg : ∀ x ∈ W ∩ A, c x ≤ c (π x) := fun x hx ↦ by
    have hle := hA.2 _ (hπ_base x hx)
    rw [setSum_insert_sdiff_singleton c hA_fin hx.2 (hπ_bij.mapsTo hx).2] at hle
    linarith
  let Δ : ℝ := setSum c B - setSum c A
  have hsum_le_Δ : setSum c (W \ A) - setSum c (W ∩ A) ≤ Δ := by
    have hWA_fin : (W \ A).Finite := (M.set_finite W hW_ground).sdiff
    have hdj_W : Disjoint (A \ (W ∩ A)) (W \ A) :=
      disjoint_left.mpr fun _ ha hw ↦ hw.2 ha.1
    have hBf'_W_sum : setSum c B_f' = setSum c A - setSum c (W ∩ A) + setSum c (W \ A) := by
      rw [hBf'_eq_W, symmDiff_eq_sdiff_union]
      exact setSum_sdiff_union_disjoint c hA_fin hWA_fin inter_subset_right hdj_W
    dsimp [Δ]
    linarith
  have hZ_closed_mut : ∀ {e₁ e₂ : α × α},
      AuxMutuallyReachable M A W π e₁ e₂ → e₁.1 ∈ Z → e₂.1 ∈ Z := by
    intro e₁ e₂ hmut he₁Z
    obtain ⟨Q, hQ, he₁Q⟩ := exists_isAuxSCC_mem (M := M) hmut.1.1
    have he₂Q : e₂ ∈ Q := hQ.mem_of_mutuallyReachable he₁Q hmut
    have hstep : ∀ {a b : α × α}, Relation.ReflTransGen (auxArc M A W π) a b →
        a ∈ Q → b ∈ Q → a.1 ∈ Z → b.1 ∈ Z := by
      intro a b hab
      induction hab with
      | refl => intro _ _ haZ; exact haZ
      | @tail u v hau huv ih =>
        intro haQ hvQ haZ
        have huQ : u ∈ Q := hQ.mem_of_mutuallyReachable haQ
          ⟨⟨hQ.subset_pairSet haQ, huv.1, hau⟩,
            (AuxReachable.single huv).trans (hQ.mutuallyReachable hvQ haQ).1⟩
        have huZ : u.1 ∈ Z := ih haQ huQ haZ
        by_contra hv_notZ
        obtain ⟨xv, hxv, rfl⟩ := huv.2.1
        have hxvZ' : xv ∈ Z' := hxv.1.resolve_left hv_notZ
        have hxvK : xv ∈ K := hZ'_sub_K hxvZ'
        obtain ⟨xu, hxu, rfl⟩ := huv.1
        have hxu1 : xu ∈ A \ A' := hA_A'.symm.subset ⟨huZ, hxu.2⟩
        have hu2Z : π xu ∈ Z := by
          rw [hπ_left hxu1]
          exact (hA'_A.subset (π₁₀ ⟨xu, hxu1⟩).2).1
        have hlight := isLightExchangeablePair_of_auxArc_in_scc hA hW_ground hπ_bij
          hnonneg hsum_le_Δ hQ huQ hvQ huv
        exact hinc ⟨xv, π xu, hlight, Or.inr ⟨hxvK, hu2Z⟩⟩
    exact hstep hmut.1.2.2 he₁Q he₂Q he₁Z
  let P₁ : Set (α × α) := {e ∈ pairSet A W π | e.1 ∈ Z}
  let P₂ : Set (α × α) := {e ∈ pairSet A W π | e.1 ∈ Z'}
  have hP₁_sub : P₁ ⊆ pairSet A W π := fun _ h ↦ h.1
  have hP₂_sub : P₂ ⊆ pairSet A W π := fun _ h ↦ h.1
  have hP₁_closed : ∀ e ∈ P₁, ∀ e' ∈ pairSet A W π,
      AuxMutuallyReachable M A W π e e' → e' ∈ P₁ :=
    fun _ he _ he'P hmut ↦ ⟨he'P, hZ_closed_mut hmut he.2⟩
  have hP₂_closed : ∀ e ∈ P₂, ∀ e' ∈ pairSet A W π,
      AuxMutuallyReachable M A W π e e' → e' ∈ P₂ := by
    intro e he e' he'P hmut
    refine ⟨he'P, ?_⟩
    obtain ⟨x', hx', rfl⟩ := he'P
    exact hx'.1.resolve_left fun hx'Z ↦
      hdj_ZZ'.le_bot ⟨hZ_closed_mut hmut.symm hx'Z, he.2⟩
  have hsupp₁ : pairSupport P₁ = Z := by
    ext z
    simp only [mem_pairSupport_iff, mem_pairLeft_iff, mem_pairRight_iff, P₁, mem_ofPred_eq,
      mem_pairSet_iff]
    constructor
    · rintro (⟨e, ⟨⟨x, _, rfl⟩, hxZ⟩, rfl⟩ | ⟨e, ⟨⟨x, hxW, rfl⟩, hxZ⟩, rfl⟩)
      · exact hxZ
      · have hx1 : x ∈ A \ A' := hA_A'.symm.subset ⟨hxZ, hxW.2⟩
        rw [hπ_left hx1]
        exact (hA'_A.subset (π₁₀ ⟨x, hx1⟩).2).1
    · intro hzZ
      by_cases hzA : z ∈ A
      · exact Or.inl ⟨(z, π z), ⟨⟨z, ⟨Or.inl hzZ, hzA⟩, rfl⟩, hzZ⟩, rfl⟩
      · have hz1 : z ∈ A' \ A := hA'_A.symm.subset ⟨hzZ, hzA⟩
        let x := π₁₀.symm ⟨z, hz1⟩
        have hxX : x.1 ∈ X := hA_A'.subset x.2
        have hπx : π x.1 = z := by rw [hπ_left x.2]; simp [x]
        exact Or.inr ⟨(x.1, π x.1), ⟨⟨x.1, ⟨Or.inl hxX.1, hxX.2⟩, rfl⟩, hxX.1⟩, hπx⟩
  have hsupp₂ : pairSupport P₂ = Z' := by
    ext z
    simp only [mem_pairSupport_iff, mem_pairLeft_iff, mem_pairRight_iff, P₂, mem_ofPred_eq,
      mem_pairSet_iff]
    constructor
    · rintro (⟨e, ⟨⟨x, _, rfl⟩, hxZ'⟩, rfl⟩ | ⟨e, ⟨⟨x, hxW, rfl⟩, hxZ'⟩, rfl⟩)
      · exact hxZ'
      · have hx2 : x ∈ A \ B_f := hA_Bf.symm.subset ⟨hxZ', hxW.2⟩
        rw [hπ_right hx2]
        exact (hBf_A.subset (π₂₀ ⟨x, hx2⟩).2).1
    · intro hzZ'
      by_cases hzA : z ∈ A
      · exact Or.inl ⟨(z, π z), ⟨⟨z, ⟨Or.inr hzZ', hzA⟩, rfl⟩, hzZ'⟩, rfl⟩
      · have hz2 : z ∈ B_f \ A := hBf_A.symm.subset ⟨hzZ', hzA⟩
        let x := π₂₀.symm ⟨z, hz2⟩
        have hxZ'A : x.1 ∈ Z' ∩ A := hA_Bf.subset x.2
        have hπx : π x.1 = z := by rw [hπ_right x.2]; simp [x]
        exact Or.inr ⟨(x.1, π x.1), ⟨⟨x.1, ⟨Or.inr hxZ'A.1, hxZ'A.2⟩, rfl⟩, hxZ'A.1⟩, hπx⟩
  obtain ⟨hπ₁, _, hSCC₁⟩ := auxSCC_restrict_union hπ_bij hP₁_sub hP₁_closed
  obtain ⟨hπ₂, _, hSCC₂⟩ := auxSCC_restrict_union hπ_bij hP₂_sub hP₂_closed
  rw [hsupp₁] at hπ₁ hSCC₁
  rw [hsupp₂] at hπ₂ hSCC₂
  have hall_Z : ∀ Q, IsAuxSCC M A Z π Q → IsExchangeable M A (pairSupport Q) :=
    (isExchangeable_iff_forall_isAuxSCC hA_base hπ₁).mp hZ_exA
  have hall_Z' : ∀ Q, IsAuxSCC M A Z' π Q → IsExchangeable M A (pairSupport Q) :=
    (isExchangeable_iff_forall_isAuxSCC hA_base hπ₂).mp (isExchangeable_symmDiff_self hBf_base)
  have hW_ex : IsExchangeable M A W := by
    rw [isExchangeable_iff_forall_isAuxSCC hA_base hπ_bij]
    intro Q hQ
    obtain ⟨e₀, he₀Q⟩ := hQ.nonempty
    have he₀P : e₀ ∈ pairSet A W π := hQ.subset_pairSet he₀Q
    obtain ⟨x₀, hx₀W, rfl⟩ := he₀P
    rcases hx₀W.1 with hx₀Z | hx₀Z'
    · have hQ_sub₁ : Q ⊆ P₁ := fun e heQ ↦
        hP₁_closed (x₀, π x₀) ⟨⟨x₀, hx₀W, rfl⟩, hx₀Z⟩ e (hQ.subset_pairSet heQ)
          (hQ.mutuallyReachable he₀Q heQ)
      exact hall_Z Q ((hSCC₁ Q).mpr ⟨hQ, hQ_sub₁⟩)
    · have hQ_sub₂ : Q ⊆ P₂ := fun e heQ ↦
        hP₂_closed (x₀, π x₀) ⟨⟨x₀, hx₀W, rfl⟩, hx₀Z'⟩ e (hQ.subset_pairSet heQ)
          (hQ.mutuallyReachable he₀Q heQ)
      exact hall_Z' Q ((hSCC₂ Q).mpr ⟨hQ, hQ_sub₂⟩)
  have hBf'_base : M.IsBase B_f' := by
    rw [hBf'_eq_W]
    exact hW_ex
  have hBf'_av : IsAvoidingBase M ℓ F B_f' := ⟨hBf'_base, hℓBf'_eq_B ▸ hB_notF⟩
  have hcBf'_eq : setSum c B_f' = setSum c B := le_antisymm hcBf'_le_B (hB.2 B_f' hBf'_av)
  exact ⟨f, hf, B_f, hBf, hdist hBf'_base hB_base hcBf'_eq⟩

/-- Under the hypotheses of `fpt_separated_optKernel`, `symmDiff A B` is contained in
`optSubproblemKernel M ℓ c A F ∪ Z`. -/
theorem symmDiff_subset_optSubproblemKernel_union_of_separated {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c)
    {F : Set G} {A B Z : Set α}
    (hA : IsMinCostBase M c A) (hB : IsMinCostAvoidingBase M ℓ c F B)
    (hZ : IsLightComponent M c A B Z)
    (hdj : Disjoint Z (optSubproblemKernel M ℓ c A F))
    (hinc : ¬ IsLightIncident M c (setSum c B - setSum c A) A Z
      (optSubproblemKernel M ℓ c A F)) :
    symmDiff A B ⊆ optSubproblemKernel M ℓ c A F ∪ Z := by
  obtain ⟨f, hf, B_f, hBf, rfl⟩ := fpt_separated_optKernel hdist hA hB hZ hdj hinc
  have hsub := symmDiff_subset_optSubproblemKernel (A := A) hf hBf
  intro e he
  by_cases heZ : e ∈ Z
  · exact Or.inr heZ
  · refine Or.inl (hsub ?_)
    simp only [symmDiff_def, mem_union, mem_sdiff] at he ⊢
    tauto

end Papers.arxiv_2610_32798
