module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.SemidirectProduct
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import Papers.arxiv_2605_24379.HierarchyPermanence
public import Papers.arxiv_2605_24379.BalancedEquivalence

/-!
# Semidirect and Wreath Product $\alpha$-CLI Upper Bounds

This module formalizes in Lean with standard axioms Section 4.1 of `arXiv:2605.24379v1`:

1. **Topological semidirect products**: Polish and non-archimedean group structure on
   `H ⋊[ρ] G` under `SemidirectProduct.ContinuousAction ρ`, together with Proposition 4.1
   (`exists_isDGNB_prod_semidirectProduct`) constructing product-form decreasing open-subgroup
   neighborhood bases $(H'_n \times G'_n)$.
2. **Semidirect product $\alpha$-CLI bound**: Theorem 4.3 (`isAlphaCLI_semidirectProduct` and
   universe-polymorphic `isAlphaCLI_semidirectProduct_lift`), showing that if $G$ is $\alpha$-CLI,
   $H$ is $\beta$-CLI, and $(A_n) = (H_n \times G_n) \in \mathrm{dgnb}(H \rtimes_\rho G)$
   satisfies $\rho(x)(y H_n) = y H_n$ for all $n \in \mathbb{N}$, $x \in G_n$, $y \in H$, then
   $H \rtimes_\rho G$ is $(\beta + \alpha)$-CLI.
3. **Wreath products**: joint continuity of the coordinate-shift action `mulAutArrow` for any
   subgroup $G \le \mathrm{Sym}(\mathbb{N})$ acting on $\mathbb{N} \to H$, and Theorem 4.4
   (`isAlphaCLI_permSubgroupWreathProduct`, `isAlphaCLI_permSubgroupWreathProduct_permSubgroup`)
   bounding the CLI complexity of `TauCeti.PermSubgroupWreathProduct H ℕ G`.

## Main declarations

- `Papers.arxiv_2605_24379.polishSpace_semidirectProduct`,
  `Papers.arxiv_2605_24379.semidirectProductOpenSubgroup`,
  `Papers.arxiv_2605_24379.nonarchimedeanGroup_semidirectProduct`,
  `Papers.arxiv_2605_24379.isDGNB_semidirectProductOpenSubgroup`,
  `Papers.arxiv_2605_24379.exists_isDGNB_prod_semidirectProduct`.
- `Papers.arxiv_2605_24379.isAlphaCLI_semidirectProduct`,
  `Papers.arxiv_2605_24379.isAlphaCLI_semidirectProduct_lift`.
- `Papers.arxiv_2605_24379.continuousAction_mulAutArrow_permSubgroup`,
  `Papers.arxiv_2605_24379.isAlphaCLI_permSubgroupWreathProduct`,
  `Papers.arxiv_2605_24379.isAlphaCLI_permSubgroupWreathProduct_permSubgroup`.

## Source correspondence

- `manuV1.tex`, Section 4.1 (lines 660–885): Proposition 4.1, Lemma 4.2 (formalized in
  `TreeRank.lean` as
  `treeRank_le_add_of_downwardClosed`), Theorem 4.3, and Theorem 4.4 (lines 864–884).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology
open scoped Pointwise

/-! ### 1. Non-Archimedean Polish Semidirect Products and Product Neighborhood Bases -/

section SemidirectDGNB

universe u v

/-- A topological semidirect product `H ⋊[ρ] G` of Polish spaces `H` and `G` is Polish. -/
theorem polishSpace_semidirectProduct (H : Type u) (G : Type v) [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [PolishSpace H] [PolishSpace G]
    (ρ : G →* MulAut H) :
    PolishSpace (H ⋊[ρ] G) :=
  (SemidirectProduct.homeomorphProd (N := H) (G := G) (φ := ρ)).isClosedEmbedding.polishSpace

/-- Scoped `PolishSpace` instance on topological semidirect products `H ⋊[ρ] G`. -/
scoped instance instPolishSpaceSemidirectProduct (H : Type u) (G : Type v) [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [PolishSpace H] [PolishSpace G]
    (ρ : G →* MulAut H) :
    PolishSpace (H ⋊[ρ] G) :=
  polishSpace_semidirectProduct H G ρ

/-- Product open subgroup `{a : H ⋊[ρ] G | a.left ∈ U ∧ a.right ∈ V}` when `U` is invariant under
the `ρ`-action of `V`. -/
def semidirectProductOpenSubgroup {H : Type u} {G : Type v} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] (ρ : G →* MulAut H)
    (U : OpenSubgroup H) (V : OpenSubgroup G) (hUV : ∀ g ∈ V, ∀ y ∈ U, ρ g y ∈ U) :
    OpenSubgroup (H ⋊[ρ] G) where
  carrier := {a : H ⋊[ρ] G | a.left ∈ U ∧ a.right ∈ V}
  one_mem' := ⟨U.one_mem, V.one_mem⟩
  mul_mem' {a b} ha hb :=
    ⟨U.toSubgroup.mul_mem ha.1 (hUV a.right ha.2 b.left hb.1), V.toSubgroup.mul_mem ha.2 hb.2⟩
  inv_mem' {a} ha :=
    ⟨hUV a.right⁻¹ (V.toSubgroup.inv_mem ha.2) a.left⁻¹ (U.toSubgroup.inv_mem ha.1),
      V.toSubgroup.inv_mem ha.2⟩
  isOpen' :=
    (U.isOpen.preimage SemidirectProduct.continuous_left).inter
      (V.isOpen.preimage SemidirectProduct.continuous_right)

/-- Definitional unfolding of `semidirectProductOpenSubgroup`. -/
theorem semidirectProductOpenSubgroup_def {H : Type u} {G : Type v} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] (ρ : G →* MulAut H)
    (U : OpenSubgroup H) (V : OpenSubgroup G) (hUV : ∀ g ∈ V, ∀ y ∈ U, ρ g y ∈ U) :
    (semidirectProductOpenSubgroup ρ U V hUV : Set (H ⋊[ρ] G)) =
      {a : H ⋊[ρ] G | a.left ∈ U ∧ a.right ∈ V} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `semidirectProductOpenSubgroup`. -/
@[simp, grind =]
theorem mem_semidirectProductOpenSubgroup_iff {H : Type u} {G : Type v} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] {ρ : G →* MulAut H}
    {U : OpenSubgroup H} {V : OpenSubgroup G}
    {hUV : ∀ g ∈ V, ∀ y ∈ U, ρ g y ∈ U} {a : H ⋊[ρ] G} :
    a ∈ semidirectProductOpenSubgroup ρ U V hUV ↔ a.left ∈ U ∧ a.right ∈ V :=
  Iff.rfl

private def closureImageOpenSubgroup {H : Type u} {G : Type v} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup H]
    (ρ : G →* MulAut H) (U : OpenSubgroup H) (V : OpenSubgroup G) :
    OpenSubgroup H where
  toSubgroup := Subgroup.closure (⋃ g ∈ V, (ρ g) '' (U : Set H))
  isOpen' := by
    let K : Subgroup H := Subgroup.closure (⋃ g ∈ V, (ρ g) '' (U : Set H))
    have hUK : U.toSubgroup ≤ K := fun y hy ↦
      Subgroup.subset_closure (Set.mem_biUnion V.one_mem ⟨y, hy, by simp⟩)
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦
      ⟨(fun z : H ↦ x * z) '' (U : Set H), ?_, isOpenMap_mul_left x _ U.isOpen,
        ⟨1, U.one_mem, mul_one x⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    exact K.mul_mem hx (hUK hu)

private theorem closureImageOpenSubgroup_le {H : Type u} {G : Type v} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup H]
    (ρ : G →* MulAut H) (U : OpenSubgroup H) (V : OpenSubgroup G) :
    U ≤ closureImageOpenSubgroup ρ U V := fun y hy ↦
  Subgroup.subset_closure (Set.mem_biUnion V.one_mem ⟨y, hy, by simp⟩)

private theorem closureImageOpenSubgroup_invariant {H : Type u} {G : Type v} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup H]
    (ρ : G →* MulAut H) (U : OpenSubgroup H) (V : OpenSubgroup G) :
    ∀ g ∈ V, ∀ y ∈ closureImageOpenSubgroup ρ U V,
      ρ g y ∈ closureImageOpenSubgroup ρ U V := fun g hg _ hy ↦ by
  have hle : (closureImageOpenSubgroup ρ U V).toSubgroup ≤
      (closureImageOpenSubgroup ρ U V).toSubgroup.comap (ρ g).toMonoidHom := by
    change Subgroup.closure (⋃ x ∈ V, (ρ x) '' (U : Set H)) ≤ _
    rw [Subgroup.closure_le]
    intro _ hmem
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hmem
    rcases hmem with ⟨x, hxV, z, hzU, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_comap]
    change (ρ g) ((ρ x) z) ∈ closureImageOpenSubgroup ρ U V
    rw [← MulAut.mul_apply, ← map_mul]
    exact Subgroup.subset_closure (Set.mem_biUnion (V.toSubgroup.mul_mem hg hxV) ⟨z, hzU, rfl⟩)
  exact hle hy

/-- A topological semidirect product `H ⋊[ρ] G` of non-archimedean groups with jointly
continuous action `ρ` is non-archimedean. -/
theorem nonarchimedeanGroup_semidirectProduct (H : Type u) (G : Type v) [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] [NonarchimedeanGroup H] [NonarchimedeanGroup G]
    (ρ : G →* MulAut H) [SemidirectProduct.ContinuousAction ρ] :
    NonarchimedeanGroup (H ⋊[ρ] G) where
  is_nonarchimedean S hS := by
    rw [SemidirectProduct.nhds_eq] at hS
    obtain ⟨A, hA, B, hB, rfl⟩ := Filter.mem_inf_iff.mp hS
    obtain ⟨U_H, hUH_nhds, hUH_sub⟩ := Filter.mem_comap.mp hA
    obtain ⟨U_G, hUG_nhds, hUG_sub⟩ := Filter.mem_comap.mp hB
    obtain ⟨V_H, hVH⟩ := NonarchimedeanGroup.is_nonarchimedean U_H hUH_nhds
    have hact_pre : (fun p : G × H ↦ ρ p.1 p.2) ⁻¹' (V_H : Set H) ∈ 𝓝 ((1 : G), (1 : H)) :=
      (SemidirectProduct.ContinuousAction.continuous_apply
        (φ := ρ)).continuousAt.preimage_mem_nhds
        (by simpa only [map_one, MulAut.one_apply] using V_H.mem_nhds_one)
    rw [nhds_prod_eq] at hact_pre
    obtain ⟨W_G, hWG_nhds, W_H, hWH_nhds, hWGWH⟩ := Filter.mem_prod_iff.mp hact_pre
    obtain ⟨K_G, hKG⟩ :=
      NonarchimedeanGroup.is_nonarchimedean _ (Filter.inter_mem hUG_nhds hWG_nhds)
    obtain ⟨K_H, hKH⟩ :=
      NonarchimedeanGroup.is_nonarchimedean _ (Filter.inter_mem V_H.mem_nhds_one hWH_nhds)
    have hH'_le : closureImageOpenSubgroup ρ K_H K_G ≤ V_H := by
      change Subgroup.closure (⋃ g ∈ K_G, (ρ g) '' (K_H : Set H)) ≤ V_H.toSubgroup
      rw [Subgroup.closure_le]
      intro _ hmem
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hmem
      rcases hmem with ⟨g, hg, y, hy, rfl⟩
      exact hWGWH (Set.mk_mem_prod (hKG hg).2 (hKH hy).2)
    refine ⟨semidirectProductOpenSubgroup ρ (closureImageOpenSubgroup ρ K_H K_G) K_G
        (closureImageOpenSubgroup_invariant ρ K_H K_G),
      fun _ ha ↦ ⟨hUH_sub (hVH (hH'_le ha.1)), hUG_sub (hKG ha.2).1⟩⟩

/-- Scoped `NonarchimedeanGroup` instance on topological semidirect products `H ⋊[ρ] G`. -/
scoped instance instNonarchimedeanGroupSemidirectProduct (H : Type u) (G : Type v) [Group H]
    [Group G] [TopologicalSpace H] [TopologicalSpace G] [NonarchimedeanGroup H]
    [NonarchimedeanGroup G] (ρ : G →* MulAut H) [SemidirectProduct.ContinuousAction ρ] :
    NonarchimedeanGroup (H ⋊[ρ] G) :=
  nonarchimedeanGroup_semidirectProduct H G ρ

/-- Componentwise `semidirectProductOpenSubgroup` bases formed from `IsDGNB` sequences on `H` and
`G` form an `IsDGNB` sequence on `H ⋊[ρ] G`. -/
theorem isDGNB_semidirectProductOpenSubgroup {H : Type u} {G : Type v} [Group H] [Group G]
    [TopologicalSpace H] [TopologicalSpace G] (ρ : G →* MulAut H)
    {H_seq : ℕ → OpenSubgroup H} {G_seq : ℕ → OpenSubgroup G}
    (hH : IsDGNB H_seq) (hG : IsDGNB G_seq)
    (hinv : ∀ n : ℕ, ∀ g ∈ G_seq n, ∀ y ∈ H_seq n, ρ g y ∈ H_seq n) :
    IsDGNB (fun n ↦ semidirectProductOpenSubgroup ρ (H_seq n) (G_seq n) (hinv n)) where
  zero_eq_top := by
    ext a
    simp only [mem_semidirectProductOpenSubgroup_iff, OpenSubgroup.mem_top, iff_true]
    exact ⟨hH.zero_eq_top ▸ trivial, hG.zero_eq_top ▸ trivial⟩
  antitone _ _ hmn _ ha := ⟨hH.antitone hmn ha.1, hG.antitone hmn ha.2⟩
  hasBasis := Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ by
    rw [SemidirectProduct.nhds_eq] at hS
    obtain ⟨A, hA, B, hB, rfl⟩ := Filter.mem_inf_iff.mp hS
    obtain ⟨U, hU_nhds, hUA⟩ := Filter.mem_comap.mp hA
    obtain ⟨V, hV_nhds, hVB⟩ := Filter.mem_comap.mp hB
    obtain ⟨n₁, hn₁⟩ := hH.exists_subset hU_nhds
    obtain ⟨n₂, hn₂⟩ := hG.exists_subset hV_nhds
    exact ⟨max n₁ n₂, trivial, fun _ ha ↦
      ⟨hUA (hn₁ (hH.antitone (le_max_left _ _) ha.1)),
       hVB (hn₂ (hG.antitone (le_max_right _ _) ha.2))⟩⟩,
    fun ⟨n, _, hn⟩ ↦ mem_of_superset
      (semidirectProductOpenSubgroup ρ (H_seq n) (G_seq n) (hinv n)).mem_nhds_one hn⟩

/-- Every topological semidirect product `H ⋊[ρ] G` of non-archimedean Polish groups with jointly
continuous twisting action admits `IsDGNB` bases `G_seq'` on `G`, `H_seq'` on `H`, and `A_seq` on
`H ⋊[ρ] G` of the product form `a ∈ A_seq n ↔ a.left ∈ H_seq' n ∧ a.right ∈ G_seq' n`. -/
theorem exists_isDGNB_prod_semidirectProduct {G : Type u} {H : Type v} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [PolishSpace G] [NonarchimedeanGroup G]
    [PolishSpace H] [NonarchimedeanGroup H] (ρ : G →* MulAut H)
    [SemidirectProduct.ContinuousAction ρ] :
    ∃ (G_seq' : ℕ → OpenSubgroup G) (H_seq' : ℕ → OpenSubgroup H)
      (A_seq : ℕ → OpenSubgroup (H ⋊[ρ] G)),
      IsDGNB G_seq' ∧ IsDGNB H_seq' ∧ IsDGNB A_seq ∧
        ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq' n ∧ a.right ∈ G_seq' n := by
  obtain ⟨G_seq, hG⟩ := exists_isDGNB G
  obtain ⟨H_seq, hH⟩ := exists_isDGNB H
  let H_cl : ℕ → OpenSubgroup H := fun n ↦ closureImageOpenSubgroup ρ (H_seq n) (G_seq n)
  have hstep : ∀ r : ℕ, ∃ m > r, H_cl m ≤ H_seq r := fun r ↦ by
    have hact_pre : (fun p : G × H ↦ ρ p.1 p.2) ⁻¹' (H_seq r : Set H) ∈ 𝓝 ((1 : G), (1 : H)) :=
      (SemidirectProduct.ContinuousAction.continuous_apply
        (φ := ρ)).continuousAt.preimage_mem_nhds
        (by simpa only [map_one, MulAut.one_apply] using (H_seq r).mem_nhds_one)
    rw [nhds_prod_eq] at hact_pre
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hact_pre
    obtain ⟨m₁, hm₁⟩ := hG.exists_subset hU
    obtain ⟨m₂, hm₂⟩ := hH.exists_subset hV
    let m : ℕ := max (r + 1) (max m₁ m₂)
    refine ⟨m, by omega, ?_⟩
    change Subgroup.closure (⋃ g ∈ G_seq m, (ρ g) '' (H_seq m : Set H)) ≤ (H_seq r).toSubgroup
    rw [Subgroup.closure_le]
    intro _ hmem
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hmem
    rcases hmem with ⟨g, hg, y, hy, rfl⟩
    exact hUV (Set.mk_mem_prod
      (hm₁ (hG.antitone ((le_max_left m₁ m₂).trans (le_max_right _ _)) hg))
      (hm₂ (hH.antitone ((le_max_right m₁ m₂).trans (le_max_right _ _)) hy)))
  let k : ℕ → ℕ := Nat.rec 0 fun n prev ↦ (hstep (max prev (n + 1))).choose
  have hk_step : ∀ n : ℕ, max (k n) (n + 1) < k (n + 1) ∧
      H_cl (k (n + 1)) ≤ H_seq (max (k n) (n + 1)) :=
    fun n ↦ (hstep (max (k n) (n + 1))).choose_spec
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun n ↦
    (le_max_left (k n) (n + 1)).trans_lt (hk_step n).1
  let G_seq' : ℕ → OpenSubgroup G := fun n ↦ G_seq (k n)
  let H_seq' : ℕ → OpenSubgroup H := fun n ↦ H_cl (k n)
  have hG' : IsDGNB G_seq' :=
    ⟨by change G_seq 0 = ⊤; exact hG.zero_eq_top, hG.antitone.comp_monotone hk_mono.monotone,
      Filter.hasBasis_iff.mpr fun S ↦
        ⟨fun hS ↦ let ⟨m, hm⟩ := hG.exists_subset hS;
          ⟨m, trivial, (SetLike.coe_subset_coe.mpr (hG.antitone (hk_mono.id_le m))).trans hm⟩,
         fun ⟨m, _, hm⟩ ↦ mem_of_superset (G_seq' m).mem_nhds_one hm⟩⟩
  have hH'_zero : H_seq' 0 = ⊤ := by
    ext y; change y ∈ H_cl 0 ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦
      closureImageOpenSubgroup_le ρ (H_seq 0) (G_seq 0) (hH.zero_eq_top ▸ trivial)⟩
  have hH'_le : ∀ n : ℕ, H_seq' n ≤ H_seq n := fun n ↦ by
    cases n with
    | zero => rw [hH'_zero, hH.zero_eq_top]
    | succ n => exact (hk_step n).2.trans (hH.antitone (le_max_right (k n) (n + 1)))
  have hH' : IsDGNB H_seq' :=
    ⟨hH'_zero, antitone_nat_of_succ_le fun n ↦
      ((hk_step n).2.trans (hH.antitone (le_max_left (k n) (n + 1)))).trans
        (closureImageOpenSubgroup_le ρ (H_seq (k n)) (G_seq (k n))),
      Filter.hasBasis_iff.mpr fun S ↦
        ⟨fun hS ↦ let ⟨m, hm⟩ := hH.exists_subset hS;
          ⟨m, trivial, (SetLike.coe_subset_coe.mpr (hH'_le m)).trans hm⟩,
         fun ⟨m, _, hm⟩ ↦ mem_of_superset (H_seq' m).mem_nhds_one hm⟩⟩
  have hinv : ∀ n : ℕ, ∀ g ∈ G_seq' n, ∀ y ∈ H_seq' n, ρ g y ∈ H_seq' n := fun n ↦
    closureImageOpenSubgroup_invariant ρ (H_seq (k n)) (G_seq (k n))
  exact ⟨G_seq', H_seq', fun n ↦ semidirectProductOpenSubgroup ρ (H_seq' n) (G_seq' n) (hinv n),
    hG', hH', isDGNB_semidirectProductOpenSubgroup ρ hH' hG' hinv, fun _ _ ↦ Iff.rfl⟩

end SemidirectDGNB

/-! ### 2. The $(\beta + \alpha)$-CLI Theorem for Semidirect Products -/

section SemidirectPositiveTheorem

universe u v

section SemidirectHelpers

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {ρ : G →* MulAut H} {G_seq : ℕ → OpenSubgroup G} {H_seq : ℕ → OpenSubgroup H}
  {A_seq : ℕ → OpenSubgroup (H ⋊[ρ] G)}

private lemma rho_mem_of_semidirect_mem
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    {n : ℕ} {g : G} (hg : g ∈ G_seq n) {h : H} (hh : h ∈ H_seq n) : ρ g h ∈ H_seq n := by
  have hmul : (⟨1, g⟩ * ⟨h, 1⟩ : H ⋊[ρ] G) ∈ A_seq n :=
    (A_seq n).toSubgroup.mul_mem ((hA_mem n ⟨1, g⟩).mpr ⟨(H_seq n).one_mem, hg⟩)
      ((hA_mem n ⟨h, 1⟩).mpr ⟨hh, (G_seq n).one_mem⟩)
  simpa using ((hA_mem n _).mp hmul).1

private def semidirectCosetProj
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    (n : ℕ) (q : (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup) : G ⧸ (G_seq n).toSubgroup :=
  Quotient.map' SemidirectProduct.right (fun _ _ hrel ↦
    QuotientGroup.leftRel_apply.mpr ((hA_mem n _).mp (QuotientGroup.leftRel_apply.mp hrel)).2) q

private theorem semidirectCosetProj_smul
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    (n : ℕ) (u : H ⋊[ρ] G) (q : (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup) :
    semidirectCosetProj hA_mem n (u • q) = u.right • semidirectCosetProj hA_mem n q := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; rfl

private theorem image_semidirectCosetProj_equivClass
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    (n p : ℕ) (q : (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup) :
    semidirectCosetProj hA_mem n ''
        equivClass (groupOrbitSeq A_seq ((H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup) p) q =
      equivClass (groupOrbitSeq G_seq (G ⧸ (G_seq n).toSubgroup) p)
        (semidirectCosetProj hA_mem n q) := by
  ext w
  simp only [Set.mem_image, mem_equivClass_iff, groupOrbitSeq_rel]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u.right, ((hA_mem p u).mp hu).2, (semidirectCosetProj_smul hA_mem n u q).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(⟨1, g⟩ : H ⋊[ρ] G) • q,
      ⟨⟨1, g⟩, (hA_mem p ⟨1, g⟩).mpr ⟨(H_seq p).one_mem, hg⟩, rfl⟩,
      semidirectCosetProj_smul hA_mem n ⟨1, g⟩ q⟩

private def conjActionOpenSubgroup [SemidirectProduct.ContinuousAction ρ]
    (U : OpenSubgroup H) (x₀ : G) : OpenSubgroup H where
  toSubgroup := Subgroup.map (ρ x₀).toMonoidHom U.toSubgroup
  isOpen' := by
    change IsOpen (Subgroup.map (ρ x₀).toMonoidHom U.toSubgroup : Set H)
    have heq : (Subgroup.map (ρ x₀).toMonoidHom U.toSubgroup : Set H) =
        (SemidirectProduct.homeomorphOfContinuousAction ρ x₀) '' (U : Set H) := by
      ext y; simp [SemidirectProduct.homeomorphOfContinuousAction_apply]
    rw [heq]
    exact (SemidirectProduct.homeomorphOfContinuousAction ρ x₀).isOpenMap _ U.isOpen

private noncomputable def semidirectFiberCoord [SemidirectProduct.ContinuousAction ρ]
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    {n : ℕ} (x₀ : G) :
    { q : (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup //
        semidirectCosetProj hA_mem n q = QuotientGroup.mk x₀ } →
      H ⧸ (conjActionOpenSubgroup (ρ := ρ) (H_seq n) x₀).toSubgroup :=
  fun q ↦ QuotientGroup.mk (Quotient.out q.1).left

private theorem semidirectFiberCoord_mk [SemidirectProduct.ContinuousAction ρ]
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    {n : ℕ} {x₀ : G} (q : { q : (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup //
      semidirectCosetProj hA_mem n q = QuotientGroup.mk x₀ })
    {y : H} {x : G} (hq : QuotientGroup.mk (⟨y, x⟩ : H ⋊[ρ] G) = q.1) :
    semidirectFiberCoord hA_mem x₀ q = QuotientGroup.mk y := by
  let p' : H ⋊[ρ] G := Quotient.out q.1
  have hp' : (QuotientGroup.mk ⟨y, x⟩ : (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup) =
      QuotientGroup.mk p' := hq.trans (Quotient.out_eq q.1).symm
  have hρx : ρ x⁻¹ (y⁻¹ * p'.left) ∈ H_seq n := by
    have h1 := ((hA_mem n _).mp (QuotientGroup.eq.mp hp')).1
    simpa [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, map_mul] using h1
  have hx₀x : x₀⁻¹ * x ∈ G_seq n :=
    QuotientGroup.eq.mp (show (QuotientGroup.mk x₀ : G ⧸ (G_seq n).toSubgroup) =
      QuotientGroup.mk x from q.2.symm.trans (congrArg (semidirectCosetProj hA_mem n) hq.symm))
  have hρx₀ : ρ x₀⁻¹ (y⁻¹ * p'.left) ∈ H_seq n := by
    have hcomp : ρ (x₀⁻¹ * x) (ρ x⁻¹ (y⁻¹ * p'.left)) = ρ x₀⁻¹ (y⁻¹ * p'.left) := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_right]
    exact hcomp ▸ rho_mem_of_semidirect_mem hA_mem hx₀x hρx
  symm
  change (QuotientGroup.mk y : H ⧸ (conjActionOpenSubgroup (ρ := ρ) (H_seq n) x₀).toSubgroup) =
    QuotientGroup.mk p'.left
  rw [QuotientGroup.eq]
  refine ⟨ρ x₀⁻¹ (y⁻¹ * p'.left), hρx₀, ?_⟩
  change (ρ x₀) (ρ x₀⁻¹ (y⁻¹ * p'.left)) = y⁻¹ * p'.left
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

private theorem semidirectFiberCoord_injective [SemidirectProduct.ContinuousAction ρ]
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    {n : ℕ} (x₀ : G) :
    Function.Injective (semidirectFiberCoord hA_mem (H_seq := H_seq) (n := n) x₀) := by
  intro q₁ q₂ heq
  obtain ⟨⟨y₁, x₁⟩, hx₁⟩ := QuotientGroup.mk_surjective q₁.1
  obtain ⟨⟨y₂, x₂⟩, hx₂⟩ := QuotientGroup.mk_surjective q₂.1
  rw [semidirectFiberCoord_mk hA_mem q₁ hx₁, semidirectFiberCoord_mk hA_mem q₂ hx₂,
    QuotientGroup.eq] at heq
  obtain ⟨h₀, hh₀, hh₀_eq⟩ := heq
  have hy_mem : ρ x₀⁻¹ (y₁⁻¹ * y₂) ∈ H_seq n := by
    have h1 : (ρ x₀) h₀ = y₁⁻¹ * y₂ := hh₀_eq
    have h2 : ρ x₀⁻¹ ((ρ x₀) h₀) = h₀ := by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    rwa [← h1, h2]
  have hqx₁ : (QuotientGroup.mk x₁ : G ⧸ (G_seq n).toSubgroup) = QuotientGroup.mk x₀ :=
    (congrArg (semidirectCosetProj hA_mem n) hx₁).trans q₁.2
  have hqx₂ : (QuotientGroup.mk x₂ : G ⧸ (G_seq n).toSubgroup) = QuotientGroup.mk x₀ :=
    (congrArg (semidirectCosetProj hA_mem n) hx₂).trans q₂.2
  have hρx₁ : ρ x₁⁻¹ (y₁⁻¹ * y₂) ∈ H_seq n := by
    have hcomp : ρ (x₁⁻¹ * x₀) (ρ x₀⁻¹ (y₁⁻¹ * y₂)) = ρ x₁⁻¹ (y₁⁻¹ * y₂) := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel_right]
    exact hcomp ▸ rho_mem_of_semidirect_mem hA_mem (QuotientGroup.eq.mp hqx₁) hy_mem
  refine Subtype.ext (hx₁.symm.trans (Eq.trans ?_ hx₂))
  refine QuotientGroup.eq.mpr ((hA_mem n _).mpr ⟨?_, ?_⟩)
  · simpa [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, map_mul] using hρx₁
  · simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right] using
      QuotientGroup.eq.mp (hqx₁.trans hqx₂.symm)

private theorem semidirectFiberCoord_orbit_iff [SemidirectProduct.ContinuousAction ρ]
    (hA_anti : Antitone A_seq)
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    (hcond : ∀ (n : ℕ) (x : G), x ∈ G_seq n →
      ∀ y : H, (ρ x) '' (y • (H_seq n : Set H)) = y • (H_seq n : Set H))
    {n p k : ℕ} (hpk : p ≤ k) {C : Set ((H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup)}
    (hC_eq : ∃ q₀, C = equivClass (groupOrbitSeq A_seq _ p) q₀)
    {x₀ : G} (hCW : ∀ q ∈ C, semidirectCosetProj hA_mem n q = QuotientGroup.mk x₀)
    {q₁ q₂ : (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup} (hq₁ : q₁ ∈ C) (hq₂ : q₂ ∈ C) :
    groupOrbitSeq A_seq ((H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup) k q₁ q₂ ↔
      groupOrbitSeq H_seq (H ⧸ (conjActionOpenSubgroup (ρ := ρ) (H_seq n) x₀).toSubgroup) k
        (semidirectFiberCoord hA_mem x₀ ⟨q₁, hCW q₁ hq₁⟩)
        (semidirectFiberCoord hA_mem x₀ ⟨q₂, hCW q₂ hq₂⟩) := by
  let H'_n := (conjActionOpenSubgroup (ρ := ρ) (H_seq n) x₀).toSubgroup
  obtain ⟨⟨y₁, x₁⟩, hyx₁⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨⟨y₂, x₂⟩, hyx₂⟩ := QuotientGroup.mk_surjective q₂
  have hθ₁ := semidirectFiberCoord_mk hA_mem ⟨q₁, hCW q₁ hq₁⟩ hyx₁
  have hθ₂ := semidirectFiberCoord_mk hA_mem ⟨q₂, hCW q₂ hq₂⟩ hyx₂
  rw [hθ₁, hθ₂, groupOrbitSeq_rel, groupOrbitSeq_rel]
  constructor
  · rintro ⟨⟨b, a⟩, hba, hq_eq⟩
    have hact_q₁ : (⟨1, a⟩ : H ⋊[ρ] G) • q₁ ∈ C := by
      rw [eq_equivClass_of_mem hC_eq hq₁, mem_equivClass_iff, groupOrbitSeq_rel]
      exact ⟨⟨1, a⟩, (hA_mem p ⟨1, a⟩).mpr ⟨(H_seq p).one_mem, ((hA_mem p _).mp (hA_anti hpk
        hba)).2⟩, rfl⟩
    have hxax : x₀⁻¹ * (a * x₀) ∈ G_seq n := by
      change x₀⁻¹ * (a * x₀) ∈ (G_seq n).toSubgroup
      rw [← QuotientGroup.eq]
      calc (QuotientGroup.mk x₀ : G ⧸ (G_seq n).toSubgroup)
          = semidirectCosetProj hA_mem n ((⟨1, a⟩ : H ⋊[ρ] G) • q₁) := (hCW _ hact_q₁).symm
        _ = a • semidirectCosetProj hA_mem n q₁ := semidirectCosetProj_smul hA_mem n ⟨1, a⟩ q₁
        _ = QuotientGroup.mk (a * x₀) := congrArg (a • ·) (hCW q₁ hq₁)
    let z : H := ρ x₀⁻¹ y₁
    obtain ⟨h_step, hh_step, hh_eq⟩ := show ρ (x₀⁻¹ * (a * x₀)) z ∈ z • (H_seq n : Set H) from
      (hcond n (x₀⁻¹ * (a * x₀)) hxax z) ▸ ⟨z, ⟨1, (H_seq n).one_mem, mul_one z⟩, rfl⟩
    have h_diff_Hn : ρ x₀⁻¹ (y₁⁻¹ * ρ a y₁) ∈ H_seq n := by
      have h1 : z⁻¹ * ρ (x₀⁻¹ * (a * x₀)) z = h_step := by
        change z * h_step = _ at hh_eq; rw [← hh_eq, inv_mul_cancel_left]
      have hzz : (ρ x₀) (ρ x₀⁻¹ y₁) = y₁ := by
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      have h2 : ρ x₀⁻¹ (y₁⁻¹ * ρ a y₁) = z⁻¹ * ρ (x₀⁻¹ * (a * x₀)) z := by
        rw [map_mul, map_inv, map_mul, map_mul]; simp only [z, MulAut.mul_apply, hzz]
      rwa [h2, h1]
    have hmk_ρ : (QuotientGroup.mk y₁ : H ⧸ H'_n) = QuotientGroup.mk (ρ a y₁) := by
      rw [QuotientGroup.eq]
      refine ⟨ρ x₀⁻¹ (y₁⁻¹ * ρ a y₁), h_diff_Hn, ?_⟩
      change (ρ x₀) (ρ x₀⁻¹ (y₁⁻¹ * ρ a y₁)) = y₁⁻¹ * ρ a y₁
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have hq₂_mk : QuotientGroup.mk (⟨b * ρ a y₁, a * x₁⟩ : H ⋊[ρ] G) = q₂ := by
      change (⟨b, a⟩ : H ⋊[ρ] G) • QuotientGroup.mk ⟨y₁, x₁⟩ = q₂; rw [hyx₁, hq_eq]
    have hθ_bρ := semidirectFiberCoord_mk hA_mem ⟨q₂, hCW q₂ hq₂⟩ hq₂_mk
    rw [hθ₂] at hθ_bρ
    refine ⟨b, ((hA_mem k _).mp hba).1, ?_⟩
    have hby₁ : (QuotientGroup.mk (b * y₁) : H ⧸ H'_n) = QuotientGroup.mk (b * ρ a y₁) := by
      change b • (QuotientGroup.mk y₁ : H ⧸ H'_n) = b • QuotientGroup.mk (ρ a y₁); rw [hmk_ρ]
    exact hby₁.trans hθ_bρ.symm
  · rintro ⟨b, hb, hbeq⟩
    let q' : (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup := QuotientGroup.mk ⟨b * y₁, x₁⟩
    have hq'W : semidirectCosetProj hA_mem n q' = QuotientGroup.mk x₀ :=
      (congrArg (semidirectCosetProj hA_mem n) hyx₁).trans (hCW q₁ hq₁)
    have hθ' : semidirectFiberCoord hA_mem x₀ ⟨q', hq'W⟩ =
        semidirectFiberCoord hA_mem x₀ ⟨q₂, hCW q₂ hq₂⟩ := by
      rw [semidirectFiberCoord_mk hA_mem ⟨q', hq'W⟩ rfl, hθ₂]; exact hbeq
    have hq'_eq : q' = q₂ := congrArg Subtype.val (semidirectFiberCoord_injective hA_mem x₀ hθ')
    refine ⟨⟨b, 1⟩, (hA_mem k ⟨b, 1⟩).mpr ⟨hb, (G_seq k).one_mem⟩, ?_⟩
    have hact : (⟨b, 1⟩ : H ⋊[ρ] G) • q₁ = q' := by
      rw [← hyx₁]
      change QuotientGroup.mk ((⟨b, 1⟩ : H ⋊[ρ] G) * ⟨y₁, x₁⟩) = _
      simp [q', mul_assoc]
    exact hact.trans hq'_eq

end SemidirectHelpers

private theorem semidirect_subtree_rank_lt {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [PolishSpace H] [NonarchimedeanGroup H] {ρ : G →* MulAut H}
    [SemidirectProduct.ContinuousAction ρ] {β : Ordinal.{u}} (hβ_pos : 0 < β)
    {G_seq : ℕ → OpenSubgroup G} {H_seq : ℕ → OpenSubgroup H} (hH : IsDGNB H_seq)
    {A_seq : ℕ → OpenSubgroup (H ⋊[ρ] G)} (hA : IsDGNB A_seq)
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    (hcond : ∀ (n : ℕ) (x : G), x ∈ G_seq n →
      ∀ y : H, (ρ x) '' (y • (H_seq n : Set H)) = y • (H_seq n : Set H))
    (hH_CLI : IsAlphaCLI H β) (n : ℕ)
    (s : GroupOrbitTree A_seq ((H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup))
    (hs_not : ¬ (semidirectCosetProj hA_mem n '' s.val.2).Nontrivial) :
    IsWellFoundedTree (treeSubtreeRel (GroupOrbitTreeRel A_seq _) s) ∧
      treeRank (treeSubtreeRel (GroupOrbitTreeRel A_seq _) s) < Ordinal.omega0 * β := by
  let X_n := (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup
  let r_T := GroupOrbitTreeRel A_seq X_n
  obtain ⟨q₀, hq₀⟩ := s.2.2.nonempty
  obtain ⟨⟨y₀, x₀⟩, hyx₀⟩ := QuotientGroup.mk_surjective q₀
  have hs_W : ∀ q ∈ s.val.2, semidirectCosetProj hA_mem n q = QuotientGroup.mk x₀ := fun q hq ↦ by
    by_contra hne
    exact hs_not ⟨semidirectCosetProj hA_mem n q₀, ⟨q₀, hq₀, rfl⟩,
      semidirectCosetProj hA_mem n q, ⟨q, hq, rfl⟩,
      by rw [← hyx₀]; exact Ne.symm hne⟩
  let U'_n : OpenSubgroup H := conjActionOpenSubgroup (ρ := ρ) (H_seq n) x₀
  let Q := H ⧸ U'_n.toSubgroup
  have _ : DiscreteTopology Q := discreteTopology_quotient_openSubgroup U'_n
  have _ : ContinuousSMul H Q := continuousSMul_quotient_openSubgroup U'_n
  have hwfQ : IsWellFoundedTree (GroupOrbitTreeRel H_seq Q) :=
    hH_CLI.isCLIGroup.isWellFoundedTree_groupOrbitTreeRel hH
  have hrankQ_lt : treeRank (GroupOrbitTreeRel H_seq Q) < Ordinal.omega0 * β :=
    treeRank_groupOrbitTreeRel_quotient_lt_of_isSuccLimit hH.zero_eq_top U'_n.toSubgroup hwfQ
      (Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hβ_pos)
      ((treeRank_groupOrbitTreeRel_le_dgnbRank hH_CLI.isCLIGroup hH).trans
        ((isAlphaCLI_iff_of_isDGNB hH β).mp hH_CLI).2)
  let θ := semidirectFiberCoord hA_mem (H_seq := H_seq) (n := n) x₀
  have hθ_red : ∀ (u : treeSubtree r_T s) (k : ℕ), s.val.1 ≤ k →
      ∀ {q₁ q₂ : X_n} (hq₁ : q₁ ∈ s.val.2) (hq₂ : q₂ ∈ s.val.2),
        groupOrbitSeq A_seq X_n k q₁ q₂ ↔
          groupOrbitSeq H_seq Q k (θ ⟨q₁, hs_W q₁ hq₁⟩) (θ ⟨q₂, hs_W q₂ hq₂⟩) :=
    fun _ _ hk _ _ hq₁ hq₂ ↦
      semidirectFiberCoord_orbit_iff hA.antitone hA_mem hcond hk s.2.1 hs_W hq₁ hq₂
  have hu_sub : ∀ u : treeSubtree r_T s, s.val.1 ≤ u.1.val.1 ∧ u.1.val.2 ⊆ s.val.2 := by
    rintro ⟨u, rfl | hsu⟩ <;> [exact ⟨le_rfl, Subset.rfl⟩; exact ⟨hsu.1.le, hsu.2⟩]
  let φ : treeSubtree r_T s → GroupOrbitTree H_seq Q := fun u ↦ by
    let q₁ := u.1.2.2.nonempty.some
    have hq₁_u : q₁ ∈ u.1.val.2 := u.1.2.2.nonempty.some_mem
    have hq₁_s : q₁ ∈ s.val.2 := (hu_sub u).2 hq₁_u
    refine ⟨(u.1.val.1, equivClass (groupOrbitSeq H_seq Q u.1.val.1) (θ ⟨q₁, hs_W q₁ hq₁_s⟩)), ?_⟩
    obtain ⟨q₂, hq₂_u, hq₂_ne⟩ := u.1.2.2.exists_ne q₁
    have hq₂_s : q₂ ∈ s.val.2 := (hu_sub u).2 hq₂_u
    have hrelA : groupOrbitSeq A_seq X_n u.1.val.1 q₁ q₂ := by
      rw [← mem_equivClass_iff, ← eq_equivClass_of_mem u.1.2.1 hq₁_u]; exact hq₂_u
    exact isNonsingletonEquivClass_equivClass_iff.mpr ⟨θ ⟨q₂, hs_W q₂ hq₂_s⟩,
      fun heq ↦ hq₂_ne (congrArg Subtype.val (semidirectFiberCoord_injective hA_mem x₀ heq)),
      (hθ_red u u.1.val.1 (hu_sub u).1 hq₁_s hq₂_s).mp hrelA⟩
  have hφ_ord : IsTreeOrderPreserving (treeSubtreeRel r_T s) (GroupOrbitTreeRel H_seq Q) φ := by
    intro u v huv
    let q_u := u.1.2.2.nonempty.some; have hq_u := u.1.2.2.nonempty.some_mem
    let q_v := v.1.2.2.nonempty.some; have hq_v := v.1.2.2.nonempty.some_mem
    have hrelA : groupOrbitSeq A_seq X_n u.1.val.1 q_u q_v := by
      rw [← mem_equivClass_iff, ← eq_equivClass_of_mem u.1.2.1 hq_u]; exact huv.2 hq_v
    have hrelH := (hθ_red u u.1.val.1 (hu_sub u).1
      ((hu_sub u).2 hq_u) ((hu_sub v).2 hq_v)).mp hrelA
    refine ⟨huv.1, ?_⟩
    change equivClass (groupOrbitSeq H_seq Q v.1.val.1) (θ _) ⊆
      equivClass (groupOrbitSeq H_seq Q u.1.val.1) (θ _)
    rw [equivClass_eq_iff.mpr hrelH]
    exact equivClass_mono (antitone_groupOrbitSeq hH.antitone Q huv.1.le) _
  exact ⟨hφ_ord.isWellFoundedTree hwfQ,
    (treeRank_le_of_orderPreserving hφ_ord hwfQ).trans_lt hrankQ_lt⟩

private lemma subsingleton_of_isAlphaCLI_zero {H : Type u} [Group H] [TopologicalSpace H]
    [PolishSpace H] [NonarchimedeanGroup H] {H_seq : ℕ → OpenSubgroup H} (hH : IsDGNB H_seq)
    (hH_CLI : IsAlphaCLI H 0) : Subsingleton H := by
  obtain ⟨hCLI_H, hrank_H⟩ := (isAlphaCLI_iff_of_isDGNB hH 0).mp hH_CLI
  rw [mul_zero, nonpos_iff_eq_zero] at hrank_H
  have hwfH := hCLI_H.isWellFoundedTree_groupOrbitTreeRel hH (X := CanonCosetSpace H_seq)
  have hemp : IsEmpty (GroupOrbitTree H_seq (CanonCosetSpace H_seq)) :=
    (treeRank_eq_zero_iff hwfH).mp hrank_H
  refine (subsingleton_iff_forall_eq 1).mpr fun y ↦ by_contra fun hy1 ↦ ?_
  obtain ⟨k, hyk⟩ := not_forall.mp (Set.mem_iInter.not.mp
    (show ¬ y ∈ ⋂ k : ℕ, (H_seq k : Set H) from hH.iInter_eq_singleton_one.symm ▸ hy1))
  let x₁ : CanonCosetSpace H_seq := CanonCosetSpace.mk k (QuotientGroup.mk 1)
  let xy : CanonCosetSpace H_seq := CanonCosetSpace.mk k (QuotientGroup.mk y)
  have hne : xy ≠ x₁ := fun heq ↦ hyk <| by
    have hq : (QuotientGroup.mk y : H ⧸ (H_seq k).toSubgroup) = QuotientGroup.mk 1 :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    simpa using QuotientGroup.eq.mp hq.symm
  exact hemp.false ⟨(0, equivClass (groupOrbitSeq H_seq _ 0) x₁),
    isNonsingletonEquivClass_equivClass_iff.mpr ⟨xy, hne, groupOrbitSeq_rel.mpr ⟨y,
      hH.zero_eq_top ▸ trivial,
      by change CanonCosetSpace.mk k (QuotientGroup.mk (y * 1)) = xy; simp [xy]⟩⟩⟩

private theorem semidirect_fiber_wellFounded_and_rank_le {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [PolishSpace G] [NonarchimedeanGroup G]
    [PolishSpace H] [NonarchimedeanGroup H] {ρ : G →* MulAut H}
    [SemidirectProduct.ContinuousAction ρ] {α β : Ordinal.{u}}
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    {H_seq : ℕ → OpenSubgroup H} (hH : IsDGNB H_seq)
    {A_seq : ℕ → OpenSubgroup (H ⋊[ρ] G)} (hA : IsDGNB A_seq)
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    (hcond : ∀ (n : ℕ) (x : G), x ∈ G_seq n →
      ∀ y : H, (ρ x) '' (y • (H_seq n : Set H)) = y • (H_seq n : Set H))
    (hG_CLI : IsAlphaCLI G α) (hH_CLI : IsAlphaCLI H β) (n : ℕ) :
    IsWellFoundedTree (GroupOrbitTreeRel A_seq ((H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup)) ∧
      treeRank (GroupOrbitTreeRel A_seq ((H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup)) ≤
        Ordinal.omega0 * (β + α) := by
  let X_n := (H ⋊[ρ] G) ⧸ (A_seq n).toSubgroup
  let Y_n := G ⧸ (G_seq n).toSubgroup
  let r_T := GroupOrbitTreeRel A_seq X_n
  let r_S := GroupOrbitTreeRel G_seq Y_n
  have hr_T : IsTree r_T := isTree_groupOrbitTreeRel hA.antitone X_n
  have hwf_S : IsWellFoundedTree r_S := hG_CLI.isCLIGroup.isWellFoundedTree_groupOrbitTreeRel hG
  let T₁ : Set (GroupOrbitTree A_seq X_n) :=
    { s | (semidirectCosetProj hA_mem n '' s.val.2).Nontrivial }
  let ψ : T₁ → GroupOrbitTree G_seq Y_n := fun s ↦
    let q₀ := s.1.2.2.nonempty.some
    have himg : semidirectCosetProj hA_mem n '' s.1.val.2 =
        equivClass (groupOrbitSeq G_seq Y_n s.1.val.1) (semidirectCosetProj hA_mem n q₀) := by
      rw [eq_equivClass_of_mem s.1.2.1 s.1.2.2.nonempty.some_mem]
      exact image_semidirectCosetProj_equivClass hA_mem n s.1.val.1 q₀
    ⟨(s.1.val.1, semidirectCosetProj hA_mem n '' s.1.val.2),
      ⟨⟨semidirectCosetProj hA_mem n q₀, himg⟩, s.2⟩⟩
  have hψ_ord : IsTreeOrderPreserving (fun a b : T₁ ↦ r_T a.1 b.1) r_S ψ :=
    fun _ _ hab ↦ ⟨hab.1, Set.image_mono hab.2⟩
  have hwf_T₁ : IsWellFoundedTree (fun a b : T₁ ↦ r_T a.1 b.1) :=
    hψ_ord.isWellFoundedTree hwf_S
  have hrank_T₁ : treeRank (fun a b : T₁ ↦ r_T a.1 b.1) ≤ Ordinal.omega0 * α :=
    (treeRank_le_of_orderPreserving hψ_ord hwf_S).trans
      ((treeRank_groupOrbitTreeRel_le_dgnbRank hG_CLI.isCLIGroup hG).trans
        ((isAlphaCLI_iff_of_isDGNB hG α).mp hG_CLI).2)
  by_cases hβ0 : β = 0
  · subst hβ0
    have hsubH : Subsingleton H := subsingleton_of_isAlphaCLI_zero hH hH_CLI
    have hall_T₁ : ∀ s : GroupOrbitTree A_seq X_n, s ∈ T₁ := fun s ↦ by
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := s.2.2
      refine ⟨semidirectCosetProj hA_mem n q₁, ⟨q₁, hq₁, rfl⟩,
        semidirectCosetProj hA_mem n q₂, ⟨q₂, hq₂, rfl⟩, fun heq ↦ hne ?_⟩
      obtain ⟨⟨y₁, x₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨⟨y₂, x₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
      have heq' : (QuotientGroup.mk x₁ : G ⧸ (G_seq n).toSubgroup) = QuotientGroup.mk x₂ := heq
      refine QuotientGroup.eq.mpr ((hA_mem n _).mpr ⟨?_, ?_⟩)
      · have hy12 : y₁ = y₂ := Subsingleton.elim y₁ y₂
        subst hy12; simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left]
      · simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right] using
          QuotientGroup.eq.mp heq'
    let φ : GroupOrbitTree A_seq X_n → T₁ := fun s ↦ ⟨s, hall_T₁ s⟩
    have hφ_ord : IsTreeOrderPreserving r_T (fun a b : T₁ ↦ r_T a.1 b.1) φ := fun _ _ h ↦ h
    refine ⟨hφ_ord.isWellFoundedTree hwf_T₁, ?_⟩
    rw [zero_add]
    exact (treeRank_le_of_orderPreserving hφ_ord hwf_T₁).trans hrank_T₁
  · have hwf_compl : ∀ s : GroupOrbitTree A_seq X_n, s ∉ T₁ →
        IsWellFoundedTree (treeSubtreeRel r_T s) ∧
          treeRank (treeSubtreeRel r_T s) < Ordinal.omega0 * β :=
      fun s hs ↦ semidirect_subtree_rank_lt (pos_iff_ne_zero.mpr hβ0) hH hA hA_mem hcond
        hH_CLI n s hs
    have hwf_T : IsWellFoundedTree r_T := by
      rw [isWellFoundedTree_iff_no_strictMono_chain]
      rintro ⟨f, hf⟩
      by_cases hall : ∀ i : ℕ, f i ∈ T₁
      · exact (isWellFoundedTree_iff_no_strictMono_chain.mp hwf_T₁)
          ⟨fun i ↦ ⟨f i, hall i⟩, fun i ↦ hf i⟩
      · obtain ⟨i, hi⟩ := not_forall.mp hall
        have hchain : ∀ k : ℕ, f i = f (i + k) ∨ r_T (f i) (f (i + k)) := fun k ↦ by
          induction k with
          | zero => exact Or.inl rfl
          | succ k ih =>
            rcases ih with heq | hrel
            · exact Or.inr (heq ▸ hf (i + k))
            · exact Or.inr (hr_T.trans hrel (hf (i + k)))
        exact (isWellFoundedTree_iff_no_strictMono_chain.mp (hwf_compl (f i) hi).1)
          ⟨fun k ↦ ⟨f (i + k), hchain k⟩, fun k ↦ hf (i + k)⟩
    have hcompl : ∀ s : GroupOrbitTree A_seq X_n, s ∉ T₁ →
        treeNodeRank r_T s < Ordinal.omega0 * β := fun s hs ↦ by
      have hsub_lt := (hwf_compl s hs).2
      rw [treeRank_treeSubtree_eq_succ hr_T hwf_T s] at hsub_lt
      exact (Order.lt_succ _).trans hsub_lt
    refine ⟨hwf_T, ?_⟩
    calc treeRank r_T
        ≤ Ordinal.omega0 * β + treeRank (fun a b : T₁ ↦ r_T a.1 b.1) :=
          treeRank_le_add_of_downwardClosed hwf_T hcompl
      _ ≤ Ordinal.omega0 * β + Ordinal.omega0 * α := add_le_add le_rfl hrank_T₁
      _ = Ordinal.omega0 * (β + α) := (mul_add Ordinal.omega0 β α).symm

/-- If $G$ is $\alpha$-CLI, $H$ is $\beta$-CLI, and $\mathcal{A} = (H_n \times G_n) \in
\mathrm{dgnb}(H \rtimes_\rho G)$ satisfies $\rho(x)(y H_n) = y H_n$ for all $n \in \mathbb{N}$,
$x \in G_n$, and $y \in H$, then $H \rtimes_\rho G$ is $(\beta + \alpha)$-CLI. -/
theorem isAlphaCLI_semidirectProduct {G H : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [PolishSpace H] [NonarchimedeanGroup H]
    {ρ : G →* MulAut H} [SemidirectProduct.ContinuousAction ρ] {α β : Ordinal.{u}}
    (G_seq : ℕ → OpenSubgroup G) (hG : IsDGNB G_seq)
    (H_seq : ℕ → OpenSubgroup H) (hH : IsDGNB H_seq)
    (A_seq : ℕ → OpenSubgroup (H ⋊[ρ] G)) (hA : IsDGNB A_seq)
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    (hcond : ∀ (n : ℕ) (x : G), x ∈ G_seq n →
      ∀ y : H, (ρ x) '' (y • (H_seq n : Set H)) = y • (H_seq n : Set H))
    (hG_CLI : IsAlphaCLI G α) (hH_CLI : IsAlphaCLI H β) :
    IsAlphaCLI (H ⋊[ρ] G) (β + α) := by
  have hres := semidirect_fiber_wellFounded_and_rank_le hG hH hA hA_mem hcond hG_CLI hH_CLI
  have hwfC : IsWellFoundedTree (GroupOrbitTreeRel A_seq (CanonCosetSpace A_seq)) :=
    (isWellFoundedTree_canonCosetSpace_iff A_seq).mpr fun n ↦ (hres n).1
  refine (isAlphaCLI_iff_of_isDGNB hA (β + α)).mpr
    ⟨(isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hA).mpr hwfC, ?_⟩
  rw [dgnbRank_eq_iSup hwfC]
  exact Ordinal.iSup_le fun n ↦ (hres n).2

private def uliftContinuousMulEquiv (G : Type u) [Group G] [TopologicalSpace G] :
    ULift.{v} G ≃ₜ* G where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Homeomorph.ulift.continuous
  continuous_invFun := Homeomorph.ulift.symm.continuous

/-- Cross-universe variant of `isAlphaCLI_semidirectProduct` for `G : Type u` and `H : Type v`. -/
theorem isAlphaCLI_semidirectProduct_lift {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [PolishSpace H] [NonarchimedeanGroup H]
    {ρ : G →* MulAut H} [SemidirectProduct.ContinuousAction ρ]
    {α : Ordinal.{u}} {β : Ordinal.{v}}
    (G_seq : ℕ → OpenSubgroup G) (hG : IsDGNB G_seq)
    (H_seq : ℕ → OpenSubgroup H) (hH : IsDGNB H_seq)
    (A_seq : ℕ → OpenSubgroup (H ⋊[ρ] G)) (hA : IsDGNB A_seq)
    (hA_mem : ∀ n (a : H ⋊[ρ] G), a ∈ A_seq n ↔ a.left ∈ H_seq n ∧ a.right ∈ G_seq n)
    (hcond : ∀ (n : ℕ) (x : G), x ∈ G_seq n →
      ∀ y : H, (ρ x) '' (y • (H_seq n : Set H)) = y • (H_seq n : Set H))
    (hG_CLI : IsAlphaCLI G α) (hH_CLI : IsAlphaCLI H β) :
    IsAlphaCLI (H ⋊[ρ] G) (Ordinal.lift.{u} β + Ordinal.lift.{v} α) := by
  let eG : ULift.{v} G ≃ₜ* G := uliftContinuousMulEquiv G
  let eH : ULift.{u} H ≃ₜ* H := uliftContinuousMulEquiv H
  have _ : PolishSpace (ULift.{v} G) := (Homeomorph.ulift (X := G)).isClosedEmbedding.polishSpace
  have _ : PolishSpace (ULift.{u} H) := (Homeomorph.ulift (X := H)).isClosedEmbedding.polishSpace
  have _ : NonarchimedeanGroup (ULift.{v} G) := nonarchimedeanGroup_of_continuousMulEquiv eG
  have _ : NonarchimedeanGroup (ULift.{u} H) := nonarchimedeanGroup_of_continuousMulEquiv eH
  let ρ' : ULift.{v} G →* MulAut (ULift.{u} H) :=
    { toFun g := eH.toMulEquiv.trans ((ρ (eG g)).trans eH.symm.toMulEquiv)
      map_one' := MulEquiv.ext fun y ↦ by
        change eH.symm ((ρ (eG 1)) (eH y)) = y
        rw [map_one, map_one, MulAut.one_apply, eH.symm_apply_apply]
      map_mul' g₁ g₂ := MulEquiv.ext fun y ↦ by
        change eH.symm ((ρ (eG (g₁ * g₂))) (eH y)) =
          eH.symm ((ρ (eG g₁)) (eH (eH.symm ((ρ (eG g₂)) (eH y)))))
        rw [map_mul, map_mul, MulAut.mul_apply, eH.apply_symm_apply] }
  have _ : SemidirectProduct.ContinuousAction ρ' :=
    ⟨eH.symm.continuous.comp ((SemidirectProduct.ContinuousAction.continuous_apply (φ := ρ)).comp
      (eG.continuous.prodMap eH.continuous))⟩
  let eA : (ULift.{u} H ⋊[ρ'] ULift.{v} G) ≃ₜ* (H ⋊[ρ] G) :=
    SemidirectProduct.congrContinuousMulEquiv eH eG fun g n ↦ by
      change eH (eH.symm ((ρ (eG g)) (eH n))) = (ρ (eG g)) (eH n); exact eH.apply_symm_apply _
  let G_seq' : ℕ → OpenSubgroup (ULift.{v} G) :=
    fun n ↦ (G_seq n).comap eG.toMonoidHom eG.continuous
  let H_seq' : ℕ → OpenSubgroup (ULift.{u} H) :=
    fun n ↦ (H_seq n).comap eH.toMonoidHom eH.continuous
  let A_seq' : ℕ → OpenSubgroup (ULift.{u} H ⋊[ρ'] ULift.{v} G) :=
    fun n ↦ (A_seq n).comap eA.toMonoidHom eA.continuous
  have hA'_mem : ∀ n (a : ULift.{u} H ⋊[ρ'] ULift.{v} G),
      a ∈ A_seq' n ↔ a.left ∈ H_seq' n ∧ a.right ∈ G_seq' n := fun n a ↦ by
    change eA a ∈ A_seq n ↔ eH a.left ∈ H_seq n ∧ eG a.right ∈ G_seq n
    rw [hA_mem n (eA a)]; dsimp only [eA]; rw [SemidirectProduct.congrContinuousMulEquiv_apply]
  have hcond' : ∀ (n : ℕ) (x : ULift.{v} G), x ∈ G_seq' n →
      ∀ y : ULift.{u} H, (ρ' x) '' (y • (H_seq' n : Set (ULift.{u} H))) =
        y • (H_seq' n : Set (ULift.{u} H)) := fun n x hx y ↦ by
    have himg := hcond n (eG x) hx (eH y)
    ext z; constructor
    · rintro ⟨w, ⟨k, hk, hw_eq⟩, rfl⟩
      change y * k = w at hw_eq
      have hmem : eH (ρ' x w) ∈ eH y • (H_seq n : Set H) := by
        rw [← himg]
        exact ⟨eH w, ⟨eH k, hk, by change eH y * eH k = eH w; rw [← map_mul, hw_eq]⟩, rfl⟩
      obtain ⟨m, hm, hm_eq⟩ := hmem
      change eH y * m = eH (ρ' x w) at hm_eq
      refine ⟨eH.symm m, hm, eH.injective ?_⟩
      change eH (y * eH.symm m) = eH (ρ' x w); rw [map_mul, eH.apply_symm_apply, hm_eq]
    · rintro ⟨k, hk, rfl⟩
      have hmem : eH y * eH k ∈ (ρ (eG x)) '' (eH y • (H_seq n : Set H)) := by
        rw [himg]; exact ⟨eH k, hk, smul_eq_mul _ _⟩
      obtain ⟨w, ⟨m, hm, hw_eq⟩, hweq⟩ := hmem
      change eH y * m = w at hw_eq
      refine ⟨eH.symm w, ⟨eH.symm m, hm, eH.injective ?_⟩, eH.injective ?_⟩
      · change eH (y * eH.symm m) = eH (eH.symm w)
        rw [map_mul, eH.apply_symm_apply, eH.apply_symm_apply, hw_eq]
      · change eH (eH.symm ((ρ (eG x)) (eH (eH.symm w)))) = eH (y * k)
        rw [eH.apply_symm_apply, eH.apply_symm_apply, hweq, map_mul]
  have hG'_CLI : IsAlphaCLI (ULift.{v} G) (Ordinal.lift.{v} α) :=
    (isAlphaCLI_iff_of_lift_eq eG (by simp)).mpr hG_CLI
  have hH'_CLI : IsAlphaCLI (ULift.{u} H) (Ordinal.lift.{u} β) :=
    (isAlphaCLI_iff_of_lift_eq eH (by simp)).mpr hH_CLI
  have hCLI' := isAlphaCLI_semidirectProduct G_seq' (hG.comap_continuousMulEquiv eG)
    H_seq' (hH.comap_continuousMulEquiv eH) A_seq' (hA.comap_continuousMulEquiv eA)
    hA'_mem hcond' hG'_CLI hH'_CLI
  exact (isAlphaCLI_iff_of_lift_eq eA (by simp)).mp hCLI'

end SemidirectPositiveTheorem

/-! ### 3. Wreath Products of Non-Archimedean Polish Groups -/

section WreathProductPositive

universe u

/-- For any topological group `H` and subgroup `G ≤ Equiv.Perm ℕ`, the coordinate-shift action
`mulAutArrow : G →* MulAut (ℕ → H)` is jointly continuous on `G × (ℕ → H)`. -/
theorem continuousAction_mulAutArrow_permSubgroup (H : Type u) [Group H] [TopologicalSpace H]
    (G : Subgroup (Equiv.Perm ℕ)) :
    SemidirectProduct.ContinuousAction (mulAutArrow : G →* MulAut (ℕ → H)) where
  continuous_apply := by
    rw [continuous_pi_iff]; intro i; rw [continuous_iff_continuousAt]; rintro ⟨g₀, f₀⟩
    let j₀ : ℕ := (g₀ : Equiv.Perm ℕ)⁻¹ i
    have hU_nhds : { g : G | (g : Equiv.Perm ℕ)⁻¹ i = j₀ } ∈ 𝓝 g₀ :=
      ((isOpen_discrete ({j₀} : Set ℕ)).preimage
        ((Equiv.Perm.continuous_inv_apply i).comp continuous_subtype_val)).mem_nhds rfl
    refine ((continuous_apply j₀).comp continuous_snd).continuousAt.congr ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds hU_nhds] with ⟨g, f⟩ hg
    change f j₀ = mulAutArrow g f i
    rw [TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul]
    exact congrArg f hg.symm

/-- Scoped `SemidirectProduct.ContinuousAction` instance for `mulAutArrow` on
`TauCeti.PermSubgroupWreathProduct H ℕ G`. -/
scoped instance instContinuousActionMulAutArrowPermSubgroup (H : Type u) [Group H]
    [TopologicalSpace H] (G : Subgroup (Equiv.Perm ℕ)) :
    SemidirectProduct.ContinuousAction (mulAutArrow : G →* MulAut (ℕ → H)) :=
  continuousAction_mulAutArrow_permSubgroup H G

/-- For any non-archimedean $\beta$-CLI Polish group $H$ and closed $\alpha$-CLI subgroup
$G \le \mathrm{Sym}(\mathbb{N})$, the permutation wreath product
`TauCeti.PermSubgroupWreathProduct H ℕ G` is $(\beta + \mathrm{lift}(\alpha))$-CLI. -/
theorem isAlphaCLI_permSubgroupWreathProduct {H : Type u} [Group H] [TopologicalSpace H]
    [PolishSpace H] [NonarchimedeanGroup H] {G : Subgroup (Equiv.Perm ℕ)}
    (hG_closed : IsClosed (G : Set (Equiv.Perm ℕ))) {α : Ordinal.{0}} {β : Ordinal.{u}}
    (hG_CLI : IsAlphaCLI G α) (hH_CLI : IsAlphaCLI H β) :
    IsAlphaCLI (TauCeti.PermSubgroupWreathProduct H ℕ G) (β + Ordinal.lift.{u} α) := by
  have _ : PolishSpace G := hG_closed.polishSpace
  obtain ⟨-, H_seq, hH, -⟩ := id hH_CLI
  let G_seq : ℕ → OpenSubgroup G := permSubgroupOpenSubgroup G
  have hG : IsDGNB G_seq := isDGNB_permSubgroupOpenSubgroup G
  let K_seq : ℕ → OpenSubgroup (ℕ → H) := piNatOpenSubgroup (fun _ ↦ H_seq)
  have hK : IsDGNB K_seq := IsDGNB.pi_nat (fun _ ↦ hH)
  have hinv : ∀ n : ℕ, ∀ g ∈ G_seq n, ∀ F ∈ K_seq n,
      (mulAutArrow : G →* MulAut (ℕ → H)) g F ∈ K_seq n := fun n g hg F hF ↦ by
    rw [mem_piNatOpenSubgroup_iff] at hF ⊢
    intro i hi
    have hgi : (g : Equiv.Perm ℕ)⁻¹ i = i :=
      (g : Equiv.Perm ℕ).symm_apply_eq.mpr ((mem_permSubgroupOpenSubgroup_iff.mp hg i hi).symm)
    rw [TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul]
    change F ((g : Equiv.Perm ℕ)⁻¹ i) ∈ H_seq n
    rw [hgi]; exact hF i hi
  let A_seq : ℕ → OpenSubgroup (TauCeti.PermSubgroupWreathProduct H ℕ G) :=
    fun n ↦ semidirectProductOpenSubgroup mulAutArrow (K_seq n) (G_seq n) (hinv n)
  have hcond : ∀ (n : ℕ) (x : G), x ∈ G_seq n → ∀ F : ℕ → H,
      (mulAutArrow x) '' (F • (K_seq n : Set (ℕ → H))) = F • (K_seq n : Set (ℕ → H)) := by
    intro n x hx F
    have hF_diff : F⁻¹ * mulAutArrow x F ∈ K_seq n := by
      rw [mem_piNatOpenSubgroup_iff]; intro i hi
      have hxi : (x : Equiv.Perm ℕ)⁻¹ i = i :=
        (x : Equiv.Perm ℕ).symm_apply_eq.mpr ((mem_permSubgroupOpenSubgroup_iff.mp hx i hi).symm)
      change (F i)⁻¹ * mulAutArrow x F i ∈ H_seq n
      rw [TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul]
      change (F i)⁻¹ * F ((x : Equiv.Perm ℕ)⁻¹ i) ∈ H_seq n
      rw [hxi, inv_mul_cancel]; exact (H_seq n).one_mem
    ext L; constructor
    · rintro ⟨_, ⟨K, hK_mem, rfl⟩, rfl⟩
      refine ⟨(F⁻¹ * mulAutArrow x F) * mulAutArrow x K,
        (K_seq n).toSubgroup.mul_mem hF_diff (hinv n x hx K hK_mem), ?_⟩
      change F * (F⁻¹ * mulAutArrow x F * mulAutArrow x K) = mulAutArrow x (F * K)
      rw [map_mul, ← mul_assoc, mul_inv_cancel_left]
    · rintro ⟨K, hK_mem, rfl⟩
      have hK' : mulAutArrow x⁻¹ ((mulAutArrow x F)⁻¹ * F * K) ∈ K_seq n :=
        hinv n x⁻¹ ((G_seq n).toSubgroup.inv_mem hx) _ ((K_seq n).toSubgroup.mul_mem
          (by simpa [mul_inv_rev] using (K_seq n).toSubgroup.inv_mem hF_diff) hK_mem)
      refine ⟨F * mulAutArrow x⁻¹ ((mulAutArrow x F)⁻¹ * F * K), ⟨_, hK', rfl⟩, ?_⟩
      change mulAutArrow x (F * mulAutArrow x⁻¹ ((mulAutArrow x F)⁻¹ * F * K)) = F * K
      rw [map_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
        mul_assoc _ F K, mul_inv_cancel_left]
  simpa using isAlphaCLI_semidirectProduct_lift G_seq hG K_seq hK A_seq
    (isDGNB_semidirectProductOpenSubgroup mulAutArrow hK hG hinv) (fun _ _ ↦ Iff.rfl) hcond hG_CLI
    (IsAlphaCLI.pi_nat (G := fun _ ↦ H) fun _ ↦ hH_CLI)

/-- For closed subgroups $G, H \le \mathrm{Sym}(\mathbb{N})$ that are $\alpha$-CLI and $\beta$-CLI
respectively, the permutation wreath product `TauCeti.PermSubgroupWreathProduct H ℕ G` is
$(\beta + \alpha)$-CLI. -/
theorem isAlphaCLI_permSubgroupWreathProduct_permSubgroup {G H : Subgroup (Equiv.Perm ℕ)}
    (hG_closed : IsClosed (G : Set (Equiv.Perm ℕ)))
    (hH_closed : IsClosed (H : Set (Equiv.Perm ℕ))) {α β : Ordinal.{0}}
    (hG_CLI : IsAlphaCLI G α) (hH_CLI : IsAlphaCLI H β) :
    IsAlphaCLI (TauCeti.PermSubgroupWreathProduct H ℕ G) (β + α) := by
  have _ : PolishSpace H := hH_closed.polishSpace
  simpa using isAlphaCLI_permSubgroupWreathProduct hG_closed hG_CLI hH_CLI

end WreathProductPositive

end Papers.arxiv_2605_24379
