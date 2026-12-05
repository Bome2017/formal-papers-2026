module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23490.TreeGeometry

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cluster-Tree Contraction: Phases 1a, 1b, and Skinny Caterpillar Lemma

This module proves the first half of the single-level cluster-tree contraction engine for our
unconditional proof of the greedy spanner lightness bound ([BLW19]):

* Weighted tree balls `treeBall`, downward balls `downBall`, large components `largeComps`, and
  certified `ContractedBlock` / `ValidBlock`.
* Unified antichain exit-subtree bound (`card_largeComps_sdiff_phase1a` and
  `card_largeComps_sdiff_phase1b`).
* `skinny_caterpillar_hair_lt` and `skinny_caterpillar_sdiff_le_two`: every skinny tree component
  stays within `3.5 L` of its diameter path and removing any subtree leaves at most `2` large
  components.
* Iterative loops `run_phase1a` and `run_phase1b` maintaining `ContractionRun`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_23490

section Phases

variable {U : Type*}

/-! ### Balls, Large Components, and Valid Contracted Blocks -/

/-- Weighted tree ball `B_K(x, R) = { y ∈ K | treeDist x y ≤ R }` inside a subtree `K`. -/
noncomputable def treeBall {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    (K : Finset U) (x : U) (R : ℝ) : Finset U := by
  classical
  exact K.filter fun y ↦ treeDist hT ω w_e x y ≤ R

theorem mem_treeBall {T : SimpleGraph U} {hT : T.IsTree} {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    {K : Finset U} {x y : U} {R : ℝ} :
    y ∈ treeBall hT ω w_e K x R ↔ y ∈ K ∧ treeDist hT ω w_e x y ≤ R := by
  classical
  simp [treeBall]

theorem treeBall_subset {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    (K : Finset U) (x : U) (R : ℝ) : treeBall hT ω w_e K x R ⊆ K :=
  fun _ hy ↦ (mem_treeBall.mp hy).1

theorem treeBall_mono {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    {K₁ K₂ : Finset U} (hK : K₁ ⊆ K₂) (x : U) (R : ℝ) :
    treeBall hT ω w_e K₁ x R ⊆ treeBall hT ω w_e K₂ x R := by
  intro y hy
  obtain ⟨hy1, hd⟩ := mem_treeBall.mp hy
  exact mem_treeBall.mpr ⟨hK hy1, hd⟩

theorem treeBall_isTreeSubtree {T : SimpleGraph U} (hT : T.IsTree) {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e)
    {K : Finset U} (hK : IsTreeSubtree hT K) (x : U) (R : ℝ) :
    IsTreeSubtree hT (treeBall hT ω w_e K x R) := by
  classical
  intro a ha b hb z hz
  obtain ⟨haK, had⟩ := mem_treeBall.mp ha
  obtain ⟨hbK, hbd⟩ := mem_treeBall.mp hb
  refine mem_treeBall.mpr ⟨hK a haK b hbK hz, ?_⟩
  have hsub : pathVerts hT a b ⊆ pathVerts hT x a ∪ pathVerts hT x b := by
    rw [pathVerts_comm hT x a]
    exact pathVerts_subset_union hT a x b
  rcases Finset.mem_union.mp (hsub hz) with hza | hzb
  · exact (treeDist_mono_mem hT hω hw hza).trans had
  · exact (treeDist_mono_mem hT hω hw hzb).trans hbd

/-- Downward connected component of `u` inside `A ∩ desc r₀ u`. -/
noncomputable def downComp [Fintype U] [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (r₀ : U) (A : Finset U) (u : U) : Finset U :=
  treeComp hT (A ∩ desc hT r₀ u) u

/-- Downward weighted tree ball `B^↓_A(u, R)` rooted at `u`. -/
noncomputable def downBall [Fintype U] [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (ω : U → ℝ) (w_e : Sym2 U → ℝ) (r₀ : U) (A : Finset U) (u : U) (R : ℝ) : Finset U :=
  treeBall hT ω w_e (downComp hT r₀ A u) u R

theorem downBall_subset_comp [Fintype U] [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (ω : U → ℝ) (w_e : Sym2 U → ℝ) (r₀ : U) (A : Finset U) (u : U) (R : ℝ) :
    downBall hT ω w_e r₀ A u R ⊆ treeComp hT A u := by
  intro y hy
  have hyc : y ∈ downComp hT r₀ A u := treeBall_subset hT ω w_e _ u R hy
  obtain ⟨hyI, hpath⟩ := mem_treeComp.mp hyc
  exact mem_treeComp.mpr ⟨(Finset.mem_inter.mp hyI).1, hpath.trans Finset.inter_subset_left⟩

theorem downBall_mono [Fintype U] [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (ω : U → ℝ) (w_e : Sym2 U → ℝ) (r₀ : U) {A₁ A₂ : Finset U} (hA : A₁ ⊆ A₂) (u : U) (R : ℝ) :
    downBall hT ω w_e r₀ A₁ u R ⊆ downBall hT ω w_e r₀ A₂ u R := by
  refine treeBall_mono hT ω w_e ?_ u R
  intro y hy
  obtain ⟨hyI, hpath⟩ := mem_treeComp.mp hy
  have hsub : A₁ ∩ desc hT r₀ u ⊆ A₂ ∩ desc hT r₀ u :=
    Finset.inter_subset_inter_right hA
  exact mem_treeComp.mpr ⟨hsub hyI, hpath.trans hsub⟩

theorem downBall_isTreeSubtree [Fintype U] [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e)
    (r₀ : U) (A : Finset U) (u : U) (R : ℝ) :
    IsTreeSubtree hT (downBall hT ω w_e r₀ A u R) :=
  treeBall_isTreeSubtree hT hω hw (treeComp_isTreeSubtree hT _ u) u R

/-- Large connected components of `A` (those with weight `≥ 10 * L`). -/
noncomputable def largeComps {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    (L : ℝ) (A : Finset U) : Finset (Finset U) := by
  classical
  exact (treeComps hT A).filter fun K ↦ 10 * L ≤ treeWeight T ω w_e K

theorem mem_largeComps {T : SimpleGraph U} {hT : T.IsTree} {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    {L : ℝ} {A K : Finset U} :
    K ∈ largeComps hT ω w_e L A ↔ K ∈ treeComps hT A ∧ 10 * L ≤ treeWeight T ω w_e K := by
  classical
  simp [largeComps]

/-- Removing a subset `S ⊆ K` of a single component `K ∈ treeComps hT A` only splits `K` and
leaves every other component of `A` unchanged. -/
theorem treeComps_sdiff_subset [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {A K S : Finset U} (hK : K ∈ treeComps hT A) (hSK : S ⊆ K) :
    treeComps hT (A \ S) ⊆ (treeComps hT A).erase K ∪ treeComps hT (K \ S) := by
  intro C hC
  obtain ⟨x, hxAS, rfl⟩ := mem_treeComps.mp hC
  obtain ⟨hxA, hxnotS⟩ := Finset.mem_sdiff.mp hxAS
  rw [Finset.mem_union]
  by_cases hxK : x ∈ K
  · right
    have hKeq : K = treeComp hT A x := mem_treeComps_eq_of_mem hT hK hxK
    have heq : treeComp hT (A \ S) x = treeComp hT (K \ S) x := by
      ext y
      rw [mem_treeComp, mem_treeComp]
      constructor
      · rintro ⟨hyAS, hxy⟩
        have hyK : y ∈ K := by
          rw [hKeq]
          exact mem_treeComp.mpr ⟨(Finset.mem_sdiff.mp hyAS).1, hxy.trans Finset.sdiff_subset⟩
        refine ⟨Finset.mem_sdiff.mpr ⟨hyK, (Finset.mem_sdiff.mp hyAS).2⟩, fun z hz ↦ ?_⟩
        have hzAS := hxy hz
        have hzK : z ∈ K := by
          rw [hKeq]
          exact mem_treeComp.mpr ⟨(Finset.mem_sdiff.mp hzAS).1,
            (pathVerts_subset_of_mem hT hz).trans (hxy.trans Finset.sdiff_subset)⟩
        exact Finset.mem_sdiff.mpr ⟨hzK, (Finset.mem_sdiff.mp hzAS).2⟩
      · rintro ⟨hyKS, hxy⟩
        have hsub : K \ S ⊆ A \ S := Finset.sdiff_subset_sdiff (mem_treeComps_subset hT hK)
          Finset.Subset.rfl
        exact ⟨hsub hyKS, hxy.trans hsub⟩
    rw [heq]
    exact mem_treeComps.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hxnotS⟩, rfl⟩
  · left
    let K' := treeComp hT A x
    have hK'_mem : K' ∈ treeComps hT A := mem_treeComps.mpr ⟨x, hxA, rfl⟩
    have hK'_ne : K' ≠ K := fun h ↦ hxK (h ▸ self_mem_treeComp hT hxA)
    have hdisj : Disjoint K' K :=
      treeComps_pairwiseDisjoint hT A hK'_mem hK hK'_ne
    have hK'_sub_AS : K' ⊆ A \ S := by
      intro y hy
      exact Finset.mem_sdiff.mpr ⟨mem_treeComps_subset hT hK'_mem hy,
        fun hyS ↦ Finset.disjoint_left.mp hdisj hy (hSK hyS)⟩
    have heq : treeComp hT (A \ S) x = K' := by
      ext y
      rw [mem_treeComp]
      constructor
      · rintro ⟨hyAS, hxy⟩
        exact mem_treeComp.mpr ⟨(Finset.mem_sdiff.mp hyAS).1, hxy.trans Finset.sdiff_subset⟩
      · intro hyK'
        refine ⟨hK'_sub_AS hyK', fun z hz ↦ hK'_sub_AS ?_⟩
        exact mem_treeComps_isTreeSubtree hT hK'_mem x (self_mem_treeComp hT hxA) y hyK' hz
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hK'_ne, hK'_mem⟩

theorem card_largeComps_sdiff_le [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {L : ℝ} {A K S : Finset U}
    (hK : K ∈ largeComps hT ω w_e L A) (hSK : S ⊆ K) :
    ((largeComps hT ω w_e L (A \ S)).card : ℝ) + 1 ≤
      ((largeComps hT ω w_e L A).card : ℝ) + ((largeComps hT ω w_e L (K \ S)).card : ℝ) := by
  have hsub : largeComps hT ω w_e L (A \ S) ⊆
      (largeComps hT ω w_e L A).erase K ∪ largeComps hT ω w_e L (K \ S) := by
    intro C hC
    obtain ⟨hCcomp, hCw⟩ := mem_largeComps.mp hC
    have hmem := treeComps_sdiff_subset hT (mem_largeComps.mp hK).1 hSK hCcomp
    rw [Finset.mem_union] at hmem ⊢
    rcases hmem with h1 | h2
    · obtain ⟨hne, hCA⟩ := Finset.mem_erase.mp h1
      exact Or.inl (Finset.mem_erase.mpr ⟨hne, mem_largeComps.mpr ⟨hCA, hCw⟩⟩)
    · exact Or.inr (mem_largeComps.mpr ⟨h2, hCw⟩)
  have hcard_nat : (largeComps hT ω w_e L (A \ S)).card + 1 ≤
      (largeComps hT ω w_e L A).card + (largeComps hT ω w_e L (K \ S)).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((largeComps hT ω w_e L A).erase K)
      (largeComps hT ω w_e L (K \ S))
    have h3 : ((largeComps hT ω w_e L A).erase K).card + 1 = (largeComps hT ω w_e L A).card :=
      Finset.card_erase_add_one hK
    omega
  exact_mod_cast hcard_nat

/-- A contracted cluster `verts ⊆ U` with its certified diameter bound `diamBound`. -/
structure ContractedBlock (U : Type*) where
  /-- Nonempty vertex subset forming the contracted cluster. -/
  verts : Finset U
  /-- Certified upper bound on the diameter of the contracted cluster. -/
  diamBound : ℝ

/-- Structural certificate for a contracted block `b` at scale `L`, error `ε`. -/
@[expose] def ValidBlock [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (ω : U → ℝ) (w_e : Sym2 U → ℝ) (E : Finset (U × U)) (L ε : ℝ)
    (b : ContractedBlock U) : Prop :=
  b.verts.Nonempty ∧ 0 ≤ b.diamBound ∧ b.diamBound ≤ 20 * L ∧
    ((IsTreeSubtree hT b.verts ∧
        ∀ x ∈ b.verts, ∀ y ∈ b.verts, treeDist hT ω w_e x y ≤ b.diamBound) ∨
     (∃ a b' : U, (a, b') ∈ E ∧ b.verts = pathVerts hT a b' ∧
        b.diamBound = (treeWeight T ω w_e b.verts + (1 + ε / 16) * L) / 2 + (ε / 50) * L) ∨
     (∃ (B₁ B₂ : Finset U) (a b' p : U), (a, b') ∈ E ∧
        b.verts = B₁ ∪ B₂ ∧ Disjoint B₁ B₂ ∧
        IsTreeSubtree hT B₁ ∧ IsTreeSubtree hT B₂ ∧
        a ∈ B₁ ∧ p ∈ B₁ ∧ b' ∈ B₂ ∧
        (∀ x ∈ B₁, treeDist hT ω w_e p x ≤ 5 * L) ∧
        (∀ y ∈ B₂, treeDist hT ω w_e b' y ≤ 3 * L) ∧
        b.diamBound = max (10 * L) ((9 + ε / 16) * L + treeDist hT ω w_e p a)))

/-- Combined invariant for a sequence of disjoint valid blocks removed from `A_start` leaving
`A_end`. -/
@[expose] def ContractionRun [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (ω : U → ℝ) (w_e : Sym2 U → ℝ) (E : Finset (U × U)) (L ε : ℝ)
    (A_start A_end : Finset U) (blocks : List (ContractedBlock U)) : Prop :=
  A_end ⊆ A_start ∧
  (∀ b ∈ blocks, ValidBlock hT ω w_e E L ε b ∧ b.verts ⊆ A_start ∧ Disjoint b.verts A_end) ∧
  blocks.Pairwise (fun b₁ b₂ ↦ Disjoint b₁.verts b₂.verts) ∧
  (∀ u ∈ A_start, u ∈ A_end ∨ ∃ b ∈ blocks, u ∈ b.verts) ∧
  (blocks.length : ℝ) + ((largeComps hT ω w_e L A_end).card : ℝ) ≤
    ((largeComps hT ω w_e L A_start).card : ℝ) +
      (1000 / (ε * L)) * (blocks.map fun b ↦ treeWeight T ω w_e b.verts - b.diamBound).sum

theorem contractionRun_nil [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (ω : U → ℝ) (w_e : Sym2 U → ℝ) (E : Finset (U × U)) (L ε : ℝ) (A : Finset U) :
    ContractionRun hT ω w_e E L ε A A [] := by
  refine ⟨Finset.Subset.rfl, by simp, List.Pairwise.nil, fun u hu ↦ Or.inl hu, by simp⟩

theorem contractionRun_trans [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {E : Finset (U × U)} {L ε : ℝ}
    {A₁ A₂ A₃ : Finset U} {bs₁ bs₂ : List (ContractedBlock U)}
    (h1 : ContractionRun hT ω w_e E L ε A₁ A₂ bs₁)
    (h2 : ContractionRun hT ω w_e E L ε A₂ A₃ bs₂) :
    ContractionRun hT ω w_e E L ε A₁ A₃ (bs₁ ++ bs₂) := by
  obtain ⟨hsub1, hval1, hpw1, hcov1, hpot1⟩ := h1
  obtain ⟨hsub2, hval2, hpw2, hcov2, hpot2⟩ := h2
  refine ⟨hsub2.trans hsub1, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb1 | hb2
    · obtain ⟨hv, hsub, hdisj⟩ := hval1 b hb1
      exact ⟨hv, hsub, Finset.disjoint_of_subset_right hsub2 hdisj⟩
    · obtain ⟨hv, hsub, hdisj⟩ := hval2 b hb2
      exact ⟨hv, hsub.trans hsub1, hdisj⟩
  · refine List.pairwise_append.mpr ⟨hpw1, hpw2, fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    exact Finset.disjoint_of_subset_right (hval2 b₂ hb₂).2.1 (hval1 b₁ hb₁).2.2
  · intro u hu
    rcases hcov1 u hu with hu2 | ⟨b, hb, hub⟩
    · rcases hcov2 u hu2 with hu3 | ⟨b, hb, hub⟩
      · exact Or.inl hu3
      · exact Or.inr ⟨b, List.mem_append_right _ hb, hub⟩
    · exact Or.inr ⟨b, List.mem_append_left _ hb, hub⟩
  · simp only [List.length_append, Nat.cast_add, List.map_append, List.sum_append]
    linarith

theorem contractionRun_cons_step [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {E : Finset (U × U)} {L ε : ℝ}
    {A A_end : Finset U} {b : ContractedBlock U} {bs : List (ContractedBlock U)}
    (hvalid : ValidBlock hT ω w_e E L ε b) (hbA : b.verts ⊆ A)
    (hstep : 1 + ((largeComps hT ω w_e L (A \ b.verts)).card : ℝ) ≤
      ((largeComps hT ω w_e L A).card : ℝ) +
        (1000 / (ε * L)) * (treeWeight T ω w_e b.verts - b.diamBound))
    (hrest : ContractionRun hT ω w_e E L ε (A \ b.verts) A_end bs) :
    ContractionRun hT ω w_e E L ε A A_end (b :: bs) := by
  have hsingle : ContractionRun hT ω w_e E L ε A (A \ b.verts) [b] := by
    refine ⟨Finset.sdiff_subset, ?_, List.pairwise_singleton _ _, ?_, ?_⟩
    · intro b' hb'
      rw [List.mem_singleton.mp hb']
      exact ⟨hvalid, hbA, Finset.disjoint_sdiff⟩
    · intro u hu
      by_cases hub : u ∈ b.verts
      · exact Or.inr ⟨b, List.mem_singleton_self b, hub⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hu, hub⟩)
    · simpa using hstep
  simpa using contractionRun_trans hT hsingle hrest

/-! ### Unified Antichain Exit-Count Lemma (Phases 1a and 1b) -/

private theorem exists_child_comp_prefix [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {L ε : ℝ} (hL : 0 < L) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    {r₀ : U} {A K S C : Finset U} {p c : U}
    (hK : K ∈ treeComps hT A) (hC : C ∈ largeComps hT ω w_e L (K \ S))
    (hcC : c ∈ C) (hpS : p ∈ S) (hadj : T.Adj c p) (hanc : IsAnc hT r₀ p c)
    (hdown_c : treeWeight T ω w_e (downBall hT ω w_e r₀ A c (4 * L)) < 10 * L) :
    ∃ z ∈ C,
      0.5 * L ≤ treeDist hT ω w_e c z ∧
      treeDist hT ω w_e c z ≤ 0.5 * L + 2 * ((ε / 50) * L) := by
  have hC_sub_KS : C ⊆ K \ S := mem_treeComps_subset hT (mem_largeComps.mp hC).1
  have hC_sub_K : C ⊆ K := hC_sub_KS.trans Finset.sdiff_subset
  have hC_sub_A : C ⊆ A := hC_sub_K.trans (mem_treeComps_subset hT hK)
  have hC_tree : IsTreeSubtree hT C := mem_treeComps_isTreeSubtree hT (mem_largeComps.mp hC).1
  have hp_not_C : p ∉ C := fun h ↦ (Finset.mem_sdiff.mp (hC_sub_KS h)).2 hpS
  have hC_desc : C ⊆ desc hT r₀ c :=
    subset_desc_of_disjoint_parent hT hC_tree hcC hp_not_C hanc hadj.symm
  have hC_down : C ⊆ downComp hT r₀ A c := by
    intro y hy
    refine mem_treeComp.mpr ⟨Finset.mem_inter.mpr ⟨hC_sub_A hy, hC_desc hy⟩, fun z hz ↦ ?_⟩
    have hzC : z ∈ C := hC_tree c hcC y hy hz
    exact Finset.mem_inter.mpr ⟨hC_sub_A hzC, hC_desc hzC⟩
  have hex_far : ∃ v ∈ C, 4 * L < treeDist hT ω w_e c v := by
    by_contra hnot
    push Not at hnot
    have hsub : C ⊆ downBall hT ω w_e r₀ A c (4 * L) := fun y hy ↦
      mem_treeBall.mpr ⟨hC_down hy, hnot y hy⟩
    linarith [treeWeight_mono hω0 hw0 hsub, (mem_largeComps.mp hC).2]
  obtain ⟨v, hvC, hv_far⟩ := hex_far
  have hδR : (ε / 50) * L ≤ 0.5 * L := by nlinarith
  obtain ⟨z, hz_path, hz_ge, hz_le, _⟩ :=
    exists_first_ge_on_path hT hω0 hωδ hw0 hwδ hδR (by linarith : 0.5 * L ≤ treeDist hT ω w_e c v)
  exact ⟨z, hC_tree c hcC v hvC hz_path, hz_ge, hz_le⟩

private theorem exists_parent_or_child_edge [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {r₀ t : U} {K S C : Finset U}
    (hK_tree : IsTreeSubtree hT K) (hSK : S ⊆ K) (hS_tree : IsTreeSubtree hT S) (hSne : S.Nonempty)
    (htS : t ∈ S) (ht_top : ∀ v ∈ S, IsAnc hT r₀ t v)
    (hC : C ∈ treeComps hT (K \ S)) :
    (∃ c ∈ C, T.Adj c t ∧ IsAnc hT r₀ c t) ∨
    (∃ c ∈ C, ∃ p ∈ S, T.Adj c p ∧ IsAnc hT r₀ p c) := by
  have hconn : ∀ c ∈ C, ∀ s ∈ S, pathVerts hT c s ⊆ K := fun c hc s hs ↦
    hK_tree c (Finset.sdiff_subset (mem_treeComps_subset hT hC hc)) s (hSK hs)
  obtain ⟨c, hcC, p, hpS, hadj, _⟩ :=
    exists_boundary_edge_of_sdiff_comp hT hS_tree hSne hC hconn
  have hc_not_S : c ∉ S := (Finset.mem_sdiff.mp (mem_treeComps_subset hT hC hcC)).2
  by_cases hanc : IsAnc hT r₀ p c
  · exact Or.inr ⟨c, hcC, p, hpS, hadj, hanc⟩
  · left
    have hanc_cp : IsAnc hT r₀ c p := by
      have hpc_eq : treePath hT p c = hadj.symm.toWalk :=
        (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simpa using hadj.ne.symm))).symm
      by_contra hnot
      have hdisj : ∀ z ∈ (treePath hT r₀ p).support, z ∈ (treePath hT p c).support → z = p := by
        intro z hzp hzc
        rw [hpc_eq] at hzc
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzc
        rcases hzc with rfl | rfl
        · rfl
        · exact (hnot (mem_pathVerts.mpr hzp)).elim
      have hmem : p ∈ (treePath hT r₀ c).support := by
        rw [← treePath_append_eq hT hdisj, SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inl (SimpleGraph.Walk.end_mem_support _)
      exact hanc (mem_pathVerts.mpr hmem)
    have hpt : p = t := by
      by_contra hne
      have ht_anc_p : IsAnc hT r₀ t p := ht_top p hpS
      have hsplit_t := treePath_append_of_mem hT (mem_pathVerts.mp ht_anc_p)
      have hc_on : c ∈ (treePath hT r₀ p).support := mem_pathVerts.mp hanc_cp
      rw [← hsplit_t, SimpleGraph.Walk.mem_support_append_iff] at hc_on
      rcases hc_on with hc_rt | hc_tp
      · have ht_on_cp : t ∈ (treePath hT c p).support := by
          have hsplit_c := treePath_append_of_mem hT (mem_pathVerts.mp hanc_cp)
          have ht_in : t ∈ (treePath hT r₀ p).support := mem_pathVerts.mp ht_anc_p
          rw [← hsplit_c, SimpleGraph.Walk.mem_support_append_iff] at ht_in
          rcases ht_in with ht1 | ht2
          · have hceqt := isAnc_antisymm hT (mem_pathVerts.mpr hc_rt) (mem_pathVerts.mpr ht1)
            subst hceqt
            exact (hc_not_S htS).elim
          · exact ht2
        have hcp_eq : treePath hT c p = hadj.toWalk :=
          (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
            (by simpa using hadj.ne))).symm
        rw [hcp_eq] at ht_on_cp
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at ht_on_cp
        rcases ht_on_cp with rfl | rfl
        · exact hc_not_S htS
        · exact hne rfl
      · exact hc_not_S (hS_tree t htS p hpS (mem_pathVerts.mpr hc_tp))
    subst hpt
    exact ⟨c, hcC, hadj, hanc_cp⟩

private theorem card_parent_comps_le_one [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {r₀ t : U} {K S : Finset U}
    [DecidablePred fun C : Finset U ↦ ∃ c ∈ C, T.Adj c t ∧ IsAnc hT r₀ c t] :
    ((treeComps hT (K \ S)).filter fun C ↦ ∃ c ∈ C, T.Adj c t ∧ IsAnc hT r₀ c t).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun C₁ hC₁ C₂ hC₂ ↦ ?_
  obtain ⟨hC₁_comp, c₁, hc₁, hadj₁, hanc₁⟩ := Finset.mem_filter.mp hC₁
  obtain ⟨hC₂_comp, c₂, hc₂, hadj₂, hanc₂⟩ := Finset.mem_filter.mp hC₂
  have hc_eq : c₁ = c₂ := by
    have hstep : ∀ c, T.Adj c t → IsAnc hT r₀ c t →
        (treePath hT r₀ c).length + 1 = (treePath hT r₀ t).length := by
      intro c hadj hanc
      have hsplit := treePath_append_of_mem hT (mem_pathVerts.mp hanc)
      have hct : treePath hT c t = hadj.toWalk :=
        (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simpa using hadj.ne))).symm
      rw [← hsplit, SimpleGraph.Walk.length_append, hct]
      simp [SimpleGraph.Adj.toWalk]
    have h1 := hstep c₁ hadj₁ hanc₁
    have h2 := hstep c₂ hadj₂ hanc₂
    have hsplit₁ := treePath_append_of_mem hT (mem_pathVerts.mp hanc₁)
    have hct₁ : treePath hT c₁ t = hadj₁.toWalk :=
      (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
        (by simpa using hadj₁.ne))).symm
    have hc₂_on : c₂ ∈ (treePath hT r₀ t).support := mem_pathVerts.mp hanc₂
    rw [← hsplit₁, SimpleGraph.Walk.mem_support_append_iff, hct₁] at hc₂_on
    rcases hc₂_on with hc₂_1 | hc₂_2
    · by_contra hne
      have hlt := treePath_length_lt_of_mem_ne hT hc₂_1 (Ne.symm hne)
      omega
    · simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hc₂_2
      rcases hc₂_2 with rfl | rfl
      · rfl
      · exact (hadj₂.ne rfl).elim
  subst hc_eq
  by_contra hne
  exact Finset.disjoint_left.mp
    (treeComps_pairwiseDisjoint hT (K \ S) hC₁_comp hC₂_comp hne) hc₁ hc₂

private theorem card_child_comps_slice_le [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {L ε R_mid R_lo R_hi : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    (hRmid_gt : (ε / 50) * L < R_mid)
    (hRlo_ge : R_mid + 2 * ((ε / 50) * L) + 0.9 * L ≤ R_lo)
    (hRhi_le : R_hi - R_mid ≤ 3 * L)
    {r₀ t : U} {A K S : Finset U}
    (hK : K ∈ treeComps hT A) (hSK : S ⊆ K) (hS_tree : IsTreeSubtree hT S) (htS : t ∈ S)
    (ht_top : ∀ v ∈ S, IsAnc hT r₀ t v)
    (hdown : ∀ v ∈ K, IsAnc hT r₀ t v → v ≠ t →
      treeWeight T ω w_e (downBall hT ω w_e r₀ A v (4 * L)) < 10 * L)
    [DecidablePred fun C : Finset U ↦
      ∃ c ∈ C, ∃ p ∈ S, T.Adj c p ∧ IsAnc hT r₀ p c ∧
        R_lo ≤ treeDist hT ω w_e t p ∧ treeDist hT ω w_e t p < R_hi] :
    (((largeComps hT ω w_e L (K \ S)).filter fun C ↦
        ∃ c ∈ C, ∃ p ∈ S, T.Adj c p ∧ IsAnc hT r₀ p c ∧
          R_lo ≤ treeDist hT ω w_e t p ∧ treeDist hT ω w_e t p < R_hi).card : ℝ) ≤
      25 * treeWeight T ω w_e S / L := by
  let sliceComps := (largeComps hT ω w_e L (K \ S)).filter fun C ↦
    ∃ c ∈ C, ∃ p ∈ S, T.Adj c p ∧ IsAnc hT r₀ p c ∧
      R_lo ≤ treeDist hT ω w_e t p ∧ treeDist hT ω w_e t p < R_hi
  classical
  have hex : ∀ C ∈ sliceComps,
      ∃ (c p a z : U), c ∈ C ∧ p ∈ S ∧ a ∈ pathVerts hT t p ∧ z ∈ C ∧
        T.Adj c p ∧ IsAnc hT r₀ p c ∧
        R_mid ≤ treeDist hT ω w_e t a ∧ treeDist hT ω w_e t a ≤ R_mid + 2 * ((ε / 50) * L) ∧
        (∀ y ∈ pathVerts hT t a, y ≠ a → treeDist hT ω w_e t y < R_mid) ∧
        0.9 * L ≤ treeDist hT ω w_e a p ∧
        0.5 * L ≤ treeDist hT ω w_e c z ∧
        pathVerts hT c z ⊆ C ∩ downBall hT ω w_e r₀ A a (4 * L) := by
    intro C hC_sl
    obtain ⟨hC_lg, c, hcC, p, hpS, hadj, hanc, hlo, hhi⟩ := Finset.mem_filter.mp hC_sl
    have hδ0 : 0 ≤ (ε / 50) * L := by positivity
    have hRmid_le_tp : R_mid ≤ treeDist hT ω w_e t p := by linarith
    obtain ⟨a, ha_path, ha_ge, ha_le, ha_first⟩ :=
      exists_first_ge_on_path hT hω0 hωδ hw0 hwδ hRmid_gt.le hRmid_le_tp
    have hsplit_ap := treeDist_split hT ω w_e ha_path
    have hap_lo : 0.9 * L ≤ treeDist hT ω w_e a p := by linarith [hω0 a]
    have hap_hi : treeDist hT ω w_e a p ≤ 3 * L + (ε / 50) * L := by linarith [hωδ a]
    have hc_in_K : c ∈ K :=
      Finset.sdiff_subset (mem_treeComps_subset hT (mem_largeComps.mp hC_lg).1 hcC)
    have hc_anc_t : IsAnc hT r₀ t c := isAnc_trans hT (ht_top p hpS) hanc
    have hc_ne_t : c ≠ t := fun h ↦
      (Finset.mem_sdiff.mp (mem_treeComps_subset hT (mem_largeComps.mp hC_lg).1 hcC)).2 (h ▸ htS)
    obtain ⟨z, hzC, hcz_lo, hcz_hi⟩ :=
      exists_child_comp_prefix hT hL hε2 hω0 hωδ hw0 hwδ hK hC_lg hcC hpS hadj hanc
        (hdown c hc_in_K hc_anc_t hc_ne_t)
    have hC_tree : IsTreeSubtree hT C := mem_treeComps_isTreeSubtree hT (mem_largeComps.mp hC_lg).1
    have hC_sub_K : C ⊆ K :=
      (mem_treeComps_subset hT (mem_largeComps.mp hC_lg).1).trans Finset.sdiff_subset
    have hK_tree : IsTreeSubtree hT K := mem_treeComps_isTreeSubtree hT hK
    have hK_sub_A : K ⊆ A := mem_treeComps_subset hT hK
    have hp_not_C : p ∉ C := fun h ↦
      (Finset.mem_sdiff.mp (mem_treeComps_subset hT (mem_largeComps.mp hC_lg).1 h)).2 hpS
    have hC_desc_c : C ⊆ desc hT r₀ c :=
      subset_desc_of_disjoint_parent hT hC_tree hcC hp_not_C hanc hadj.symm
    have hanc_ap : IsAnc hT r₀ a p := by
      have ht_anc_p : IsAnc hT r₀ t p := ht_top p hpS
      have hsplit_tp := treePath_append_of_mem hT (mem_pathVerts.mp ht_anc_p)
      rw [isAnc_iff, mem_pathVerts, ← hsplit_tp, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr (mem_pathVerts.mp ha_path)
    have hanc_ac : IsAnc hT r₀ a c := isAnc_trans hT hanc_ap hanc
    have ha_in_S : a ∈ S := hS_tree t htS p hpS ha_path
    have hsub_Cz : pathVerts hT c z ⊆ C ∩ downBall hT ω w_e r₀ A a (4 * L) := by
      intro y hy
      have hyC : y ∈ C := hC_tree c hcC z hzC hy
      have hy_desc_a : y ∈ desc hT r₀ a :=
        mem_desc.mpr (isAnc_trans hT hanc_ac (mem_desc.mp (hC_desc_c hyC)))
      have hy_down_a : y ∈ downComp hT r₀ A a := by
        refine mem_treeComp.mpr ⟨Finset.mem_inter.mpr ⟨hK_sub_A (hC_sub_K hyC), hy_desc_a⟩, ?_⟩
        intro w hw
        exact Finset.mem_inter.mpr
          ⟨hK_sub_A (hK_tree a (hSK ha_in_S) y (hC_sub_K hyC) hw),
           desc_isTreeSubtree hT r₀ a a (self_mem_desc hT r₀ a) y hy_desc_a hw⟩
      have hdist_ay : treeDist hT ω w_e a y ≤ 4 * L := by
        have hstep_c : treeDist hT ω w_e a c ≤ treeDist hT ω w_e a p + w_e s(p, c) + ω c :=
          treeDist_step_le hT hω0 hw0 a hadj.symm
        have hc_on_ay : c ∈ pathVerts hT a y := by
          have hsplit_ac := treePath_append_of_mem hT (mem_pathVerts.mp hanc_ac)
          have hsplit_cy :=
            treePath_append_of_mem hT (mem_pathVerts.mp (mem_desc.mp (hC_desc_c hyC)))
          have hdisj : ∀ w ∈ (treePath hT a c).support, w ∈ (treePath hT c y).support → w = c := by
            intro w hw1 hw2
            have hw_rc : w ∈ (treePath hT r₀ c).support := by
              rw [← hsplit_ac, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inr hw1
            have hnodup := (treePath_isPath hT r₀ y).support_nodup
            rw [← hsplit_cy, SimpleGraph.Walk.support_append] at hnodup
            have hcons : (treePath hT c y).support = c :: (treePath hT c y).support.tail := by
              cases treePath hT c y <;> simp
            rw [hcons] at hw2
            rcases List.mem_cons.mp hw2 with rfl | htail
            · rfl
            · exact ((List.nodup_append.mp hnodup).2.2 w hw_rc w htail rfl).elim
          rw [mem_pathVerts, ← treePath_append_eq hT hdisj,
            SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inl (SimpleGraph.Walk.end_mem_support _)
        have hsplit_ay := treeDist_split hT ω w_e hc_on_ay
        have hcy_le : treeDist hT ω w_e c y ≤ treeDist hT ω w_e c z :=
          treeDist_mono_mem hT hω0 hw0 hy
        have hwe_le : w_e s(p, c) ≤ (ε / 50) * L := hwδ s(p, c) (T.mem_edgeSet.mpr hadj.symm)
        nlinarith
      exact Finset.mem_inter.mpr ⟨hyC, mem_treeBall.mpr ⟨hy_down_a, hdist_ay⟩⟩
    exact ⟨c, p, a, z, hcC, hpS, ha_path, hzC, hadj, hanc, ha_ge, ha_le, ha_first,
      hap_lo, hcz_lo, hsub_Cz⟩
  choose fc fp fa fz hfc hfp hfa_path hfz hfad hfan hfa_ge hfa_le hfa_first
    hfap_lo hfcz_lo hfsub using hex
  let A_set : Finset U := sliceComps.attach.image fun q ↦ fa q.1 q.2
  have hfiber_le : ∀ a ∈ A_set,
      ((sliceComps.attach.filter fun q ↦ fa q.1 q.2 = a).card : ℝ) ≤ 20 := by
    intro a haA
    obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.mp haA
    let fib := sliceComps.attach.filter fun q ↦ fa q.1 q.2 = fa q₀.1 q₀.2
    have ha₀_in_S : fa q₀.1 q₀.2 ∈ S :=
      hS_tree t htS (fp q₀.1 q₀.2) (hfp q₀.1 q₀.2) (hfa_path q₀.1 q₀.2)
    have ha₀_ne_t : fa q₀.1 q₀.2 ≠ t := by
      intro heq
      have hge := hfa_ge q₀.1 q₀.2
      rw [heq, treeDist_self] at hge
      linarith [hωδ t]
    have hdown_a : treeWeight T ω w_e (downBall hT ω w_e r₀ A (fa q₀.1 q₀.2) (4 * L)) < 10 * L :=
      hdown (fa q₀.1 q₀.2) (hSK ha₀_in_S) (ht_top _ ha₀_in_S) ha₀_ne_t
    have hdisj_fib : (fib : Set { C // C ∈ sliceComps }).PairwiseDisjoint
        (fun q ↦ pathVerts hT (fc q.1 q.2) (fz q.1 q.2)) := by
      intro q₁ _ q₂ _ hne
      have hC₁ := (mem_largeComps.mp (Finset.mem_filter.mp q₁.2).1).1
      have hC₂ := (mem_largeComps.mp (Finset.mem_filter.mp q₂.2).1).1
      have hdisjC := treeComps_pairwiseDisjoint hT (K \ S) hC₁ hC₂ fun h ↦ hne (Subtype.ext h)
      exact hdisjC.mono ((hfsub q₁.1 q₁.2).trans Finset.inter_subset_left)
        ((hfsub q₂.1 q₂.2).trans Finset.inter_subset_left)
    have hsub_fib : ∀ q ∈ fib,
        pathVerts hT (fc q.1 q.2) (fz q.1 q.2) ⊆ downBall hT ω w_e r₀ A (fa q₀.1 q₀.2) (4 * L) := by
      intro q hq
      have heq : fa q.1 q.2 = fa q₀.1 q₀.2 := (Finset.mem_filter.mp hq).2
      rw [← heq]
      exact (hfsub q.1 q.2).trans Finset.inter_subset_right
    have hsum_le := sum_treeWeight_le_of_pairwiseDisjoint hω0 hw0 hdisj_fib hsub_fib
    have hsum_ge : (fib.card : ℝ) * (0.5 * L) ≤
        ∑ q ∈ fib, treeWeight T ω w_e (pathVerts hT (fc q.1 q.2) (fz q.1 q.2)) := by
      calc
        (fib.card : ℝ) * (0.5 * L) = ∑ _q ∈ fib, (0.5 * L) := by simp
        _ ≤ ∑ q ∈ fib, treeWeight T ω w_e (pathVerts hT (fc q.1 q.2) (fz q.1 q.2)) :=
          Finset.sum_le_sum fun q _ ↦ by
            rw [← treeDist_eq_treeWeight]; exact hfcz_lo q.1 q.2
    nlinarith
  have hA_card : (A_set.card : ℝ) * (0.9 * L) ≤ treeWeight T ω w_e S := by
    have hdisj_A : (A_set : Set U).PairwiseDisjoint (fun a ↦ desc hT r₀ a ∩ S) := by
      intro a₁ ha₁ a₂ ha₂ hne
      obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₁)
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₂)
      have hnot_anc : ∀ (p₁ p₂ : { C // C ∈ sliceComps }), fa p₁.1 p₁.2 ≠ fa p₂.1 p₂.2 →
          ¬ IsAnc hT r₀ (fa p₁.1 p₁.2) (fa p₂.1 p₂.2) := by
        intro p₁ p₂ hne' hanc12
        have ht_anc_a₂ : IsAnc hT r₀ t (fa p₂.1 p₂.2) :=
          ht_top _ (hS_tree t htS _ (hfp p₂.1 p₂.2) (hfa_path p₂.1 p₂.2))
        have ht_anc_a₁ : IsAnc hT r₀ t (fa p₁.1 p₁.2) :=
          ht_top _ (hS_tree t htS _ (hfp p₁.1 p₁.2) (hfa_path p₁.1 p₁.2))
        have ha₁_on_ta₂ : fa p₁.1 p₁.2 ∈ pathVerts hT t (fa p₂.1 p₂.2) := by
          have hsplit := treePath_append_of_mem hT (mem_pathVerts.mp ht_anc_a₂)
          have hmem : fa p₁.1 p₁.2 ∈ (treePath hT r₀ (fa p₂.1 p₂.2)).support :=
            mem_pathVerts.mp hanc12
          rw [← hsplit, SimpleGraph.Walk.mem_support_append_iff] at hmem
          rcases hmem with h1 | h2
          · rw [← isAnc_antisymm hT ht_anc_a₁ (mem_pathVerts.mpr h1)]
            exact left_mem_pathVerts hT _ _
          · exact mem_pathVerts.mpr h2
        linarith [hfa_first p₂.1 p₂.2 (fa p₁.1 p₁.2) ha₁_on_ta₂ hne', hfa_ge p₁.1 p₁.2]
      exact (desc_disjoint_of_incomparable hT (hnot_anc q₁ q₂ hne) (hnot_anc q₂ q₁ hne.symm)).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hsum_le := sum_treeWeight_le_of_pairwiseDisjoint hω0 hw0 hdisj_A
      (fun _ _ ↦ Finset.inter_subset_right)
    have hterm_ge : ∀ a ∈ A_set, 0.9 * L ≤ treeWeight T ω w_e (desc hT r₀ a ∩ S) := by
      intro a haA
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp haA
      have ha_in_S : fa q.1 q.2 ∈ S :=
        hS_tree t htS (fp q.1 q.2) (hfp q.1 q.2) (hfa_path q.1 q.2)
      have hanc_ap : IsAnc hT r₀ (fa q.1 q.2) (fp q.1 q.2) := by
        have ht_anc_p : IsAnc hT r₀ t (fp q.1 q.2) := ht_top _ (hfp q.1 q.2)
        have hsplit := treePath_append_of_mem hT (mem_pathVerts.mp ht_anc_p)
        rw [isAnc_iff, mem_pathVerts, ← hsplit, SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inr (mem_pathVerts.mp (hfa_path q.1 q.2))
      have hpath_sub : pathVerts hT (fa q.1 q.2) (fp q.1 q.2) ⊆ desc hT r₀ (fa q.1 q.2) ∩ S := by
        intro w hw
        exact Finset.mem_inter.mpr
          ⟨desc_isTreeSubtree hT r₀ _ _ (self_mem_desc hT r₀ _) _ (mem_desc.mpr hanc_ap) hw,
           hS_tree _ ha_in_S _ (hfp q.1 q.2) hw⟩
      have hle_w := treeWeight_mono hω0 hw0 hpath_sub
      rw [← treeDist_eq_treeWeight] at hle_w
      exact (hfap_lo q.1 q.2).trans hle_w
    calc
      (A_set.card : ℝ) * (0.9 * L) = ∑ _a ∈ A_set, (0.9 * L) := by simp
      _ ≤ ∑ a ∈ A_set, treeWeight T ω w_e (desc hT r₀ a ∩ S) := Finset.sum_le_sum hterm_ge
      _ ≤ treeWeight T ω w_e S := hsum_le
  have hcard_eq : (sliceComps.card : ℝ) =
      ∑ a ∈ A_set, ((sliceComps.attach.filter fun q ↦ fa q.1 q.2 = a).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_attach (s := sliceComps)]
    exact Finset.card_eq_sum_card_fiberwise
      (f := fun q : { C // C ∈ sliceComps } ↦ fa q.1 q.2)
      fun q hq ↦ Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have hcard_le : (sliceComps.card : ℝ) ≤ 20 * (A_set.card : ℝ) := by
    rw [hcard_eq]
    calc
      ∑ a ∈ A_set, ((sliceComps.attach.filter fun q ↦ fa q.1 q.2 = a).card : ℝ)
          ≤ ∑ _a ∈ A_set, (20 : ℝ) := Finset.sum_le_sum hfiber_le
      _ = 20 * (A_set.card : ℝ) := by simp [mul_comm]
  rw [le_div_iff₀ hL]
  have hmul : (sliceComps.card : ℝ) * L ≤ (20 * (A_set.card : ℝ)) * L :=
    mul_le_mul_of_nonneg_right hcard_le hL.le
  have hWS0 : 0 ≤ treeWeight T ω w_e S := treeWeight_nonneg hω0 hw0 S
  linarith

/-! ### Phase 1a and Phase 1b Exit-Count Bounds -/

private theorem card_largeComps_sdiff_phase1a [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {L ε : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    {r₀ u : U} {A : Finset U} (huA : u ∈ A)
    (hdeep : ∀ v ∈ A, treeDepth hT r₀ u < treeDepth hT r₀ v →
      treeWeight T ω w_e (downBall hT ω w_e r₀ A v (4 * L)) < 10 * L) :
    let K := treeComp hT A u
    let S := downBall hT ω w_e r₀ A u (4 * L)
    ((largeComps hT ω w_e L (K \ S)).card : ℝ) ≤ 1 + 25 * treeWeight T ω w_e S / L := by
  classical
  intro K S
  have hK : K ∈ treeComps hT A := mem_treeComps.mpr ⟨u, huA, rfl⟩
  have hK_tree : IsTreeSubtree hT K := treeComp_isTreeSubtree hT A u
  have hSK : S ⊆ K := downBall_subset_comp hT ω w_e r₀ A u (4 * L)
  have hS_tree : IsTreeSubtree hT S := downBall_isTreeSubtree hT hω0 hw0 r₀ A u (4 * L)
  have huS : u ∈ S := mem_treeBall.mpr ⟨self_mem_treeComp hT
    (Finset.mem_inter.mpr ⟨huA, self_mem_desc hT r₀ u⟩), by
      rw [treeDist_self]; nlinarith [hωδ u]⟩
  have hu_top : ∀ v ∈ S, IsAnc hT r₀ u v := fun v hv ↦
    mem_desc.mp (Finset.mem_inter.mp (mem_treeComp.mp (treeBall_subset hT ω w_e _ u _ hv)).1).2
  have hdown_strict : ∀ v ∈ K, IsAnc hT r₀ u v → v ≠ u →
      treeWeight T ω w_e (downBall hT ω w_e r₀ A v (4 * L)) < 10 * L :=
    fun v hvK hanc hvne ↦
      hdeep v (treeComp_subset hT A u hvK) (treeDepth_lt_of_isAnc_ne hT hanc hvne.symm)
  let parComps := (treeComps hT (K \ S)).filter fun C ↦
    ∃ c ∈ C, T.Adj c u ∧ IsAnc hT r₀ c u
  let chComps := (largeComps hT ω w_e L (K \ S)).filter fun C ↦
    ∃ c ∈ C, ∃ p ∈ S, T.Adj c p ∧ IsAnc hT r₀ p c ∧
      3 * L ≤ treeDist hT ω w_e u p ∧ treeDist hT ω w_e u p < 5 * L
  have hsub_cov : largeComps hT ω w_e L (K \ S) ⊆ parComps ∪ chComps := by
    intro C hC
    have hC_comp := (mem_largeComps.mp hC).1
    rw [Finset.mem_union]
    rcases exists_parent_or_child_edge hT hK_tree hSK hS_tree ⟨u, huS⟩ huS hu_top hC_comp with
        ⟨c, hcC, hadj, hanc⟩ | ⟨c, hcC, p, hpS, hadj, hanc⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨hC_comp, c, hcC, hadj, hanc⟩)
    · right
      have hp_le : treeDist hT ω w_e u p ≤ 4 * L := (mem_treeBall.mp hpS).2
      have hc_not_S : c ∉ S := (Finset.mem_sdiff.mp (mem_treeComps_subset hT hC_comp hcC)).2
      have hc_in_K : c ∈ K := Finset.sdiff_subset (mem_treeComps_subset hT hC_comp hcC)
      have hc_down : c ∈ downComp hT r₀ A u := by
        have hc_desc : c ∈ desc hT r₀ u := mem_desc.mpr (isAnc_trans hT (hu_top p hpS) hanc)
        exact treeComp_adj_mem hT (treeBall_subset hT ω w_e _ u _ hpS)
          (Finset.mem_inter.mpr ⟨treeComp_subset hT A u hc_in_K, hc_desc⟩) hadj.symm
      have hc_far : 4 * L < treeDist hT ω w_e u c := by
        by_contra hle; push Not at hle
        exact hc_not_S (mem_treeBall.mpr ⟨hc_down, hle⟩)
      have hstep := treeDist_step_le hT hω0 hw0 u hadj.symm
      have hwe := hwδ s(p, c) (T.mem_edgeSet.mpr hadj.symm)
      have hωc := hωδ c
      exact Finset.mem_filter.mpr ⟨hC, c, hcC, p, hpS, hadj, hanc, by nlinarith, by linarith⟩
  have hpar : (parComps.card : ℝ) ≤ 1 := by exact_mod_cast card_parent_comps_le_one hT
  have hch : (chComps.card : ℝ) ≤ 25 * treeWeight T ω w_e S / L :=
    card_child_comps_slice_le hT hL hε0 hε2 hω0 hωδ hw0 hwδ (R_mid := 2 * L) (R_lo := 3 * L)
      (R_hi := 5 * L) (by nlinarith) (by nlinarith) (by linarith) hK hSK hS_tree huS hu_top
      hdown_strict
  have hcard_u : ((largeComps hT ω w_e L (K \ S)).card : ℝ) ≤
      (parComps.card : ℝ) + (chComps.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_cov).trans (Finset.card_union_le _ _)
  linarith

private theorem card_largeComps_sdiff_phase1b [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {L ε : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    {r₀ x : U} {A K : Finset U} (hK : K ∈ treeComps hT A) (hxK : x ∈ K)
    (hdown_all : ∀ v ∈ A, treeWeight T ω w_e (downBall hT ω w_e r₀ A v (4 * L)) < 10 * L) :
    let S := treeBall hT ω w_e K x (4 * L)
    ((largeComps hT ω w_e L (K \ S)).card : ℝ) ≤ 21 + 100 * treeWeight T ω w_e S / L := by
  classical
  intro S
  have hK_tree : IsTreeSubtree hT K := mem_treeComps_isTreeSubtree hT hK
  have hK_sub_A : K ⊆ A := mem_treeComps_subset hT hK
  have hSK : S ⊆ K := treeBall_subset hT ω w_e K x (4 * L)
  have hS_tree : IsTreeSubtree hT S := treeBall_isTreeSubtree hT hω0 hw0 hK_tree x (4 * L)
  have hxS : x ∈ S := mem_treeBall.mpr ⟨hxK, by rw [treeDist_self]; nlinarith [hωδ x]⟩
  obtain ⟨t, htS, ht_top⟩ := exists_topVert hT r₀ hS_tree ⟨x, hxS⟩
  have ht_x : treeDist hT ω w_e t x ≤ 4 * L := by
    rw [treeDist_comm]; exact (mem_treeBall.mp htS).2
  have hdown_K : ∀ v ∈ K, IsAnc hT r₀ t v → v ≠ t →
      treeWeight T ω w_e (downBall hT ω w_e r₀ A v (4 * L)) < 10 * L :=
    fun v hvK _ _ ↦ hdown_all v (hK_sub_A hvK)
  let parComps := (treeComps hT (K \ S)).filter fun C ↦
    ∃ c ∈ C, T.Adj c t ∧ IsAnc hT r₀ c t
  let slice0 := (largeComps hT ω w_e L (K \ S)).filter fun C ↦
    ∃ c ∈ C, ∃ p ∈ S, T.Adj c p ∧ IsAnc hT r₀ p c ∧ treeDist hT ω w_e t p < 2 * L
  let sliceJ : Fin 4 → Finset (Finset U) := fun j ↦
    (largeComps hT ω w_e L (K \ S)).filter fun C ↦
      ∃ c ∈ C, ∃ p ∈ S, T.Adj c p ∧ IsAnc hT r₀ p c ∧
        (2 * ((j.1 + 1 : ℕ) : ℝ)) * L ≤ treeDist hT ω w_e t p ∧
        treeDist hT ω w_e t p < (2 * ((j.1 + 2 : ℕ) : ℝ)) * L
  have hsub_cov : largeComps hT ω w_e L (K \ S) ⊆
      parComps ∪ (slice0 ∪ (Finset.univ.biUnion sliceJ)) := by
    intro C hC
    have hC_comp := (mem_largeComps.mp hC).1
    rcases exists_parent_or_child_edge hT hK_tree hSK hS_tree ⟨x, hxS⟩ htS ht_top hC_comp with
        ⟨c, hcC, hadj, hanc⟩ | ⟨c, hcC, p, hpS, hadj, hanc⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC_comp, c, hcC, hadj, hanc⟩)
    · refine Finset.mem_union_right _ ?_
      have htp_le : treeDist hT ω w_e t p ≤ 8 * L :=
        (treeDist_triangle hT hω0 hw0 t x p).trans (by linarith [(mem_treeBall.mp hpS).2])
      by_cases hlt2 : treeDist hT ω w_e t p < 2 * L
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hC, c, hcC, p, hpS, hadj, hanc, hlt2⟩)
      · push Not at hlt2
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        by_cases hlt4 : treeDist hT ω w_e t p < 4 * L
        · refine ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨hC, c, hcC, p, hpS, hadj, hanc, by norm_num; linarith, by norm_num; linarith⟩⟩
        · push Not at hlt4
          by_cases hlt6 : treeDist hT ω w_e t p < 6 * L
          · refine ⟨⟨1, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨hC, c, hcC, p, hpS, hadj, hanc, by norm_num; linarith, by norm_num; linarith⟩⟩
          · push Not at hlt6
            by_cases hlt8 : treeDist hT ω w_e t p < 8 * L
            · refine ⟨⟨2, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr
                ⟨hC, c, hcC, p, hpS, hadj, hanc, by norm_num; linarith, by norm_num; linarith⟩⟩
            · push Not at hlt8
              refine ⟨⟨3, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr
                ⟨hC, c, hcC, p, hpS, hadj, hanc, by norm_num; linarith, by norm_num; linarith⟩⟩
  have hslice0 : (slice0.card : ℝ) ≤ 20 := by
    have hex0 : ∀ C ∈ slice0, ∃ c z : U,
        0.5 * L ≤ treeDist hT ω w_e c z ∧
        pathVerts hT c z ⊆ C ∩ downBall hT ω w_e r₀ A t (4 * L) := by
      intro C hC0
      obtain ⟨hC_lg, c, hcC, p, hpS, hadj, hanc, htp_lt⟩ := Finset.mem_filter.mp hC0
      have hc_in_K : c ∈ K :=
        Finset.sdiff_subset (mem_treeComps_subset hT (mem_largeComps.mp hC_lg).1 hcC)
      obtain ⟨z, hzC, hcz_lo, hcz_hi⟩ :=
        exists_child_comp_prefix hT hL hε2 hω0 hωδ hw0 hwδ hK hC_lg hcC hpS hadj hanc
          (hdown_all c (hK_sub_A hc_in_K))
      have hC_tree := mem_treeComps_isTreeSubtree hT (mem_largeComps.mp hC_lg).1
      have hC_sub_K : C ⊆ K :=
        (mem_treeComps_subset hT (mem_largeComps.mp hC_lg).1).trans Finset.sdiff_subset
      have hp_not_C : p ∉ C := fun h ↦
        (Finset.mem_sdiff.mp (mem_treeComps_subset hT (mem_largeComps.mp hC_lg).1 h)).2 hpS
      have hC_desc_c : C ⊆ desc hT r₀ c :=
        subset_desc_of_disjoint_parent hT hC_tree hcC hp_not_C hanc hadj.symm
      have hanc_tc : IsAnc hT r₀ t c := isAnc_trans hT (ht_top p hpS) hanc
      refine ⟨c, z, hcz_lo, fun y hy ↦ ?_⟩
      have hyC : y ∈ C := hC_tree c hcC z hzC hy
      have hy_desc_t : y ∈ desc hT r₀ t :=
        mem_desc.mpr (isAnc_trans hT hanc_tc (mem_desc.mp (hC_desc_c hyC)))
      have hy_down_t : y ∈ downComp hT r₀ A t := by
        refine mem_treeComp.mpr ⟨Finset.mem_inter.mpr ⟨hK_sub_A (hC_sub_K hyC), hy_desc_t⟩, ?_⟩
        intro w hw
        exact Finset.mem_inter.mpr
          ⟨hK_sub_A (hK_tree t (hSK htS) y (hC_sub_K hyC) hw),
           desc_isTreeSubtree hT r₀ t t (self_mem_desc hT r₀ t) y hy_desc_t hw⟩
      have hdist_ty : treeDist hT ω w_e t y ≤ 4 * L := by
        have hstep_c := treeDist_step_le hT hω0 hw0 t hadj.symm
        have htri := treeDist_triangle hT hω0 hw0 t c y
        have hcy := treeDist_mono_mem hT hω0 hw0 hy
        have hwe := hwδ s(p, c) (T.mem_edgeSet.mpr hadj.symm)
        have hωc := hωδ c
        nlinarith
      exact Finset.mem_inter.mpr ⟨hyC, mem_treeBall.mpr ⟨hy_down_t, hdist_ty⟩⟩
    choose fc fz hlo hsub using hex0
    have hdisj : (slice0.attach : Set { C // C ∈ slice0 }).PairwiseDisjoint
        (fun q ↦ pathVerts hT (fc q.1 q.2) (fz q.1 q.2)) := by
      intro q₁ _ q₂ _ hne
      have hC₁ := (mem_largeComps.mp (Finset.mem_filter.mp q₁.2).1).1
      have hC₂ := (mem_largeComps.mp (Finset.mem_filter.mp q₂.2).1).1
      exact (treeComps_pairwiseDisjoint hT (K \ S) hC₁ hC₂ fun h ↦ hne (Subtype.ext h)).mono
        ((hsub q₁.1 q₁.2).trans Finset.inter_subset_left)
        ((hsub q₂.1 q₂.2).trans Finset.inter_subset_left)
    have hsum_le := sum_treeWeight_le_of_pairwiseDisjoint hω0 hw0 hdisj
      (fun q _ ↦ (hsub q.1 q.2).trans Finset.inter_subset_right)
    have hsum_ge : (slice0.card : ℝ) * (0.5 * L) ≤
        ∑ q ∈ slice0.attach, treeWeight T ω w_e (pathVerts hT (fc q.1 q.2) (fz q.1 q.2)) := by
      calc
        (slice0.card : ℝ) * (0.5 * L) = ∑ _q ∈ slice0.attach, (0.5 * L) := by
          simp [Finset.card_attach]
        _ ≤ ∑ q ∈ slice0.attach, treeWeight T ω w_e (pathVerts hT (fc q.1 q.2) (fz q.1 q.2)) :=
          Finset.sum_le_sum fun q _ ↦ by
            rw [← treeDist_eq_treeWeight]; exact hlo q.1 q.2
    nlinarith [hdown_all t (hK_sub_A (hSK htS))]
  have hsliceJ : ∀ j : Fin 4, ((sliceJ j).card : ℝ) ≤ 25 * treeWeight T ω w_e S / L := by
    intro j
    let R_mid : ℝ := (2 * ((j.1 + 1 : ℕ) : ℝ) - 1) * L
    let R_lo : ℝ := (2 * ((j.1 + 1 : ℕ) : ℝ)) * L
    let R_hi : ℝ := (2 * ((j.1 + 2 : ℕ) : ℝ)) * L
    have hj1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.1
    have hj_eq : ((j.1 + 2 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h1 : (ε / 50) * L < R_mid := by dsimp [R_mid]; nlinarith
    have h2 : R_mid + 2 * ((ε / 50) * L) + 0.9 * L ≤ R_lo := by dsimp [R_mid, R_lo]; nlinarith
    have h3 : R_hi - R_mid ≤ 3 * L := by dsimp [R_mid, R_hi]; rw [hj_eq]; linarith
    exact card_child_comps_slice_le hT hL hε0 hε2 hω0 hωδ hw0 hwδ h1 h2 h3 hK hSK hS_tree
      htS ht_top hdown_K
  have hpar : (parComps.card : ℝ) ≤ 1 := by exact_mod_cast card_parent_comps_le_one hT
  have hbiu : (((Finset.univ.biUnion sliceJ).card : ℕ) : ℝ) ≤
      100 * treeWeight T ω w_e S / L := by
    have h2 : ((Finset.univ.biUnion sliceJ).card : ℝ) ≤ ∑ j : Fin 4, ((sliceJ j).card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le
    refine h2.trans ?_
    calc
      ∑ j : Fin 4, ((sliceJ j).card : ℝ)
          ≤ ∑ _j : Fin 4, (25 * treeWeight T ω w_e S / L) := Finset.sum_le_sum fun j _ ↦ hsliceJ j
      _ = 100 * treeWeight T ω w_e S / L := by simp [Finset.sum_const]; ring
  have htot : ((largeComps hT ω w_e L (K \ S)).card : ℝ) ≤
      (parComps.card : ℝ) + (slice0.card : ℝ) + (((Finset.univ.biUnion sliceJ).card : ℕ) : ℝ) := by
    have hnat : (largeComps hT ω w_e L (K \ S)).card ≤
        parComps.card + (slice0.card + (Finset.univ.biUnion sliceJ).card) :=
      (Finset.card_le_card hsub_cov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hcast : ((largeComps hT ω w_e L (K \ S)).card : ℝ) ≤
        (parComps.card : ℝ) + ((slice0.card : ℝ) + ((Finset.univ.biUnion sliceJ).card : ℝ)) := by
      exact_mod_cast hnat
    linarith
  linarith

/-! ### Skinny Caterpillar Lemma -/

/-- **Skinny Caterpillar Lemma (hair bound)**: in any skinny subtree `K`, every vertex lies at
distance `< 3.5 L` from its projection onto a diameter path `pathVerts a b`. -/
theorem skinny_caterpillar_hair_lt {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {L ε : ℝ}
    (hL : 0 < L) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    {K : Finset U} (hK : IsTreeSubtree hT K)
    (hskinny : ∀ x ∈ K, treeWeight T ω w_e (treeBall hT ω w_e K x (4 * L)) < 10 * L)
    {a b : U} (haK : a ∈ K) (hbK : b ∈ K)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, treeDist hT ω w_e x y ≤ treeDist hT ω w_e a b)
    {u : U} (huK : u ∈ K) :
    let p := projOntoSubtree hT (isTreeSubtree_pathVerts hT a b) ⟨a, left_mem_pathVerts hT a b⟩ u
    treeDist hT ω w_e u p < 3.5 * L := by
  intro p
  have hpP : p ∈ pathVerts hT a b := projOntoSubtree_mem hT _ _ u
  have hpK : p ∈ K := hK a haK b hbK hpP
  have hp_on_ua : p ∈ pathVerts hT u a :=
    projOntoSubtree_mem_path hT _ _ u (left_mem_pathVerts hT a b)
  have hp_on_ub : p ∈ pathVerts hT u b :=
    projOntoSubtree_mem_path hT _ _ u (right_mem_pathVerts hT a b)
  have hsplit_ab := treeDist_split hT ω w_e hpP
  have hsplit_ua := treeDist_split hT ω w_e hp_on_ua
  have hsplit_ub := treeDist_split hT ω w_e hp_on_ub
  have hpa_ge : treeDist hT ω w_e p u ≤ treeDist hT ω w_e p a := by
    have h1 := hdiam u huK b hbK
    rw [treeDist_comm hT ω w_e p u, treeDist_comm hT ω w_e p a]
    linarith
  have hpb_ge : treeDist hT ω w_e p u ≤ treeDist hT ω w_e p b := by
    have h1 := hdiam u huK a haK
    rw [treeDist_comm hT ω w_e a p] at hsplit_ab
    rw [treeDist_comm hT ω w_e p u]
    linarith
  by_contra hge
  push Not at hge
  have hpu_ge : 3.5 * L ≤ treeDist hT ω w_e p u := by rwa [treeDist_comm]
  have hδR : (ε / 50) * L ≤ 3.5 * L := by nlinarith
  obtain ⟨zu, hzuP, hzu_lo, hzu_hi, _⟩ := exists_first_ge_on_path hT hω0 hωδ hw0 hwδ hδR hpu_ge
  obtain ⟨za, hzaP, hza_lo, hza_hi, _⟩ :=
    exists_first_ge_on_path hT hω0 hωδ hw0 hwδ hδR (hpu_ge.trans hpa_ge)
  obtain ⟨zb, hzbP, hzb_lo, hzb_hi, _⟩ :=
    exists_first_ge_on_path hT hω0 hωδ hw0 hwδ hδR (hpu_ge.trans hpb_ge)
  have hsub_ball : ∀ v ∈ K, ∀ z ∈ pathVerts hT p v, treeDist hT ω w_e p z ≤ 4 * L →
      pathVerts hT p z ⊆ treeBall hT ω w_e K p (4 * L) := fun v hvK z hzP hdz y hy ↦
    mem_treeBall.mpr ⟨hK p hpK v hvK (pathVerts_subset_of_mem hT hzP hy),
      (treeDist_mono_mem hT hω0 hw0 hy).trans hdz⟩
  have h3 := three_paths_weight_le hT hω0 hw0
    (hsub_ball u huK zu hzuP (by nlinarith))
    (hsub_ball a haK za hzaP (by nlinarith))
    (hsub_ball b hbK zb hzbP (by nlinarith))
    (fun z h1 h2 ↦ pathVerts_inter_eq_of_mem hT hp_on_ua z
      (pathVerts_subset_of_mem hT hzuP h1) (pathVerts_subset_of_mem hT hzaP h2))
    (fun z h1 h2 ↦ pathVerts_inter_eq_of_mem hT hp_on_ub z
      (pathVerts_subset_of_mem hT hzuP h1) (pathVerts_subset_of_mem hT hzbP h2))
    (fun z h1 h2 ↦ pathVerts_inter_eq_of_mem hT hpP z
      (pathVerts_subset_of_mem hT hzaP h1) (pathVerts_subset_of_mem hT hzbP h2))
  nlinarith [hskinny p hpK, hωδ p]

/-- **Skinny Caterpillar Lemma (removal bound)**: removing ANY subtree `S ⊆ K` from a skinny
subtree `K` leaves at most `2` large components. -/
theorem skinny_caterpillar_sdiff_le_two [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {L ε : ℝ}
    (hL : 0 < L) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    {K S : Finset U} (hK : IsTreeSubtree hT K) (hKne : K.Nonempty)
    (hS : IsTreeSubtree hT S)
    (hskinny : ∀ x ∈ K, treeWeight T ω w_e (treeBall hT ω w_e K x (4 * L)) < 10 * L) :
    (largeComps hT ω w_e L (K \ S)).card ≤ 2 := by
  classical
  obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ :=
    Finset.exists_max_image (K ×ˢ K) (fun p ↦ treeDist hT ω w_e p.1 p.2) (hKne.product hKne)
  obtain ⟨haK, hbK⟩ := Finset.mem_product.mp hab_mem
  have hdiam : ∀ x ∈ K, ∀ y ∈ K, treeDist hT ω w_e x y ≤ treeDist hT ω w_e a b := fun x hx y hy ↦
    hab_max (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hcontain : ∀ C ∈ largeComps hT ω w_e L (K \ S), a ∈ C ∨ b ∈ C := by
    intro C hC
    by_contra hnot
    push Not at hnot
    obtain ⟨ha_not, hb_not⟩ := hnot
    have hC_comp := (mem_largeComps.mp hC).1
    have hC_sub_KS : C ⊆ K \ S := mem_treeComps_subset hT hC_comp
    have hC_sub_K : C ⊆ K := hC_sub_KS.trans Finset.sdiff_subset
    have hC_tree : IsTreeSubtree hT C := mem_treeComps_isTreeSubtree hT hC_comp
    let P := pathVerts hT a b
    have hP_tree : IsTreeSubtree hT P := isTreeSubtree_pathVerts hT a b
    have hP_ne : P.Nonempty := ⟨a, left_mem_pathVerts hT a b⟩
    have hdisj_CP : Disjoint C P := by
      refine Finset.disjoint_left.mpr fun w hwC hwP ↦ ?_
      have hex_sa : ∃ sa ∈ S, sa ∈ pathVerts hT w a := by
        by_contra hno; push Not at hno
        have hsub_wa : pathVerts hT w a ⊆ K \ S := fun z hz ↦
          Finset.mem_sdiff.mpr ⟨hK w (hC_sub_K hwC) a haK hz, fun hzS ↦ hno z hzS hz⟩
        have ha_in : a ∈ C := by
          rw [mem_treeComps_eq_of_mem hT hC_comp hwC]
          exact mem_treeComp.mpr ⟨hsub_wa (right_mem_pathVerts hT w a), hsub_wa⟩
        exact ha_not ha_in
      have hex_sb : ∃ sb ∈ S, sb ∈ pathVerts hT w b := by
        by_contra hno; push Not at hno
        have hsub_wb : pathVerts hT w b ⊆ K \ S := fun z hz ↦
          Finset.mem_sdiff.mpr ⟨hK w (hC_sub_K hwC) b hbK hz, fun hzS ↦ hno z hzS hz⟩
        have hb_in : b ∈ C := by
          rw [mem_treeComps_eq_of_mem hT hC_comp hwC]
          exact mem_treeComp.mpr ⟨hsub_wb (right_mem_pathVerts hT w b), hsub_wb⟩
        exact hb_not hb_in
      obtain ⟨sa, hsaS, hsa_wa⟩ := hex_sa
      obtain ⟨sb, hsbS, hsb_wb⟩ := hex_sb
      have hdisj_w : ∀ z ∈ (treePath hT sa w).support, z ∈ (treePath hT w sb).support → z = w := by
        intro z hz1 hz2
        have hz1' : z ∈ pathVerts hT w sa := by
          rw [pathVerts_comm]; exact mem_pathVerts.mpr hz1
        exact pathVerts_inter_eq_of_mem hT hwP z
          (pathVerts_subset_of_mem hT hsa_wa hz1')
          (pathVerts_subset_of_mem hT hsb_wb (mem_pathVerts.mpr hz2))
      have hw_on_sasb : w ∈ pathVerts hT sa sb := by
        rw [mem_pathVerts, ← treePath_append_eq hT hdisj_w,
          SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inl (SimpleGraph.Walk.end_mem_support _)
      exact (Finset.mem_sdiff.mp (hC_sub_KS hwC)).2 (hS sa hsaS sb hsbS hw_on_sasb)
    obtain ⟨z₀, hz₀C⟩ := mem_treeComps_nonempty hT hC_comp
    let q := projOntoSubtree hT hP_tree hP_ne z₀
    have hqP : q ∈ P := projOntoSubtree_mem hT hP_tree hP_ne z₀
    have hqK : q ∈ K := hK a haK b hbK hqP
    have hC_sub_ball : C ⊆ treeBall hT ω w_e K q (4 * L) := by
      intro z hzC
      have hproj_eq : q = projOntoSubtree hT hP_tree hP_ne z := by
        refine projOntoSubtree_unique hT hP_tree hP_ne z hqP fun w hwP ↦ ?_
        have hq_z0w : q ∈ pathVerts hT z₀ w := projOntoSubtree_mem_path hT hP_tree hP_ne z₀ hwP
        rcases Finset.mem_union.mp (pathVerts_subset_union hT z₀ z w hq_z0w) with hq_z0z | hq_zw
        · exact (Finset.disjoint_left.mp hdisj_CP (hC_tree z₀ hz₀C z hzC hq_z0z) hqP).elim
        · exact hq_zw
      have hhair := skinny_caterpillar_hair_lt hT hL hε2 hω0 hωδ hw0 hwδ hK hskinny
        haK hbK hdiam (hC_sub_K hzC)
      change treeDist hT ω w_e z (projOntoSubtree hT hP_tree hP_ne z) < 3.5 * L at hhair
      rw [← hproj_eq, treeDist_comm] at hhair
      exact mem_treeBall.mpr ⟨hC_sub_K hzC, by linarith⟩
    linarith [treeWeight_mono hω0 hw0 hC_sub_ball, (mem_largeComps.mp hC).2, hskinny q hqK]
  let La := (largeComps hT ω w_e L (K \ S)).filter fun C ↦ a ∈ C
  let Lb := (largeComps hT ω w_e L (K \ S)).filter fun C ↦ b ∈ C
  have hLa : La.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h1 C₂ h2 ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp
      (treeComps_pairwiseDisjoint hT (K \ S)
        (mem_largeComps.mp (Finset.mem_filter.mp h1).1).1
        (mem_largeComps.mp (Finset.mem_filter.mp h2).1).1 hne)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hLb : Lb.card ≤ 1 := Finset.card_le_one.mpr fun C₁ h1 C₂ h2 ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp
      (treeComps_pairwiseDisjoint hT (K \ S)
        (mem_largeComps.mp (Finset.mem_filter.mp h1).1).1
        (mem_largeComps.mp (Finset.mem_filter.mp h2).1).1 hne)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsub_ab : largeComps hT ω w_e L (K \ S) ⊆ La ∪ Lb := fun C hC ↦ by
    rcases hcontain C hC with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hb⟩)
  exact (Finset.card_le_card hsub_ab).trans ((Finset.card_union_le La Lb).trans (by omega))

/-! ### Phase 1a and Phase 1b Loops -/

/-- **Phase 1a loop**: repeatedly contract deepest downward heavy balls until
`∀ u ∈ A_end, W(downBall A_end u (4L)) < 10L`. -/
theorem run_phase1a [Fintype U] [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {E : Finset (U × U)} {L ε : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    (r₀ : U) :
    ∀ n : ℕ, ∀ A : Finset U, A.card ≤ n →
      ∃ A_end blocks, ContractionRun hT ω w_e E L ε A A_end blocks ∧
        ∀ u ∈ A_end, treeWeight T ω w_e (downBall hT ω w_e r₀ A_end u (4 * L)) < 10 * L := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA
    have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA)
    subst hAe
    exact ⟨∅, [], contractionRun_nil hT ω w_e E L ε ∅, by simp⟩
  | succ n ih =>
    intro A hA
    let heavy := A.filter fun u ↦ 10 * L ≤ treeWeight T ω w_e (downBall hT ω w_e r₀ A u (4 * L))
    by_cases hne : heavy.Nonempty
    · obtain ⟨u, hu_heavy, hu_max⟩ := Finset.exists_max_image heavy (treeDepth hT r₀) hne
      obtain ⟨huA, hu_W⟩ := Finset.mem_filter.mp hu_heavy
      let K := treeComp hT A u
      let S := downBall hT ω w_e r₀ A u (4 * L)
      have hK_comp : K ∈ treeComps hT A := mem_treeComps.mpr ⟨u, huA, rfl⟩
      have hSK : S ⊆ K := downBall_subset_comp hT ω w_e r₀ A u (4 * L)
      have hSA : S ⊆ A := hSK.trans (treeComp_subset hT A u)
      have huS : u ∈ S := mem_treeBall.mpr ⟨self_mem_treeComp hT
        (Finset.mem_inter.mpr ⟨huA, self_mem_desc hT r₀ u⟩), by
          rw [treeDist_self]; nlinarith [hωδ u]⟩
      have hK_lg : K ∈ largeComps hT ω w_e L A :=
        mem_largeComps.mpr ⟨hK_comp, hu_W.trans (treeWeight_mono hω0 hw0 hSK)⟩
      have hdeep : ∀ v ∈ A, treeDepth hT r₀ u < treeDepth hT r₀ v →
          treeWeight T ω w_e (downBall hT ω w_e r₀ A v (4 * L)) < 10 * L := by
        intro v hvA hlt
        by_contra hge; push Not at hge
        have := hu_max v (Finset.mem_filter.mpr ⟨hvA, hge⟩)
        omega
      have hexit := card_largeComps_sdiff_phase1a hT hL hε0 hε2 hω0 hωδ hw0 hwδ huA hdeep
      have hsdiff := card_largeComps_sdiff_le hT hK_lg hSK
      let b : ContractedBlock U := ⟨S, 8 * L⟩
      have hb_valid : ValidBlock hT ω w_e E L ε b := by
        refine ⟨⟨u, huS⟩, by positivity, by linarith,
          Or.inl ⟨downBall_isTreeSubtree hT hω0 hw0 _ _ _ _,
          fun x hx y hy ↦ (treeDist_triangle hT hω0 hw0 x u y).trans ?_⟩⟩
        rw [treeDist_comm hT ω w_e x u]
        linarith [(mem_treeBall.mp hx).2, (mem_treeBall.mp hy).2]
      have hstep : 1 + ((largeComps hT ω w_e L (A \ S)).card : ℝ) ≤
          ((largeComps hT ω w_e L A).card : ℝ) +
            (1000 / (ε * L)) * (treeWeight T ω w_e S - 8 * L) := by
        have hpos : 0 < ε * L := mul_pos hε0 hL
        have hscale : 25 * treeWeight T ω w_e S / L + 1 ≤
            (1000 / (ε * L)) * (treeWeight T ω w_e S - 8 * L) := by
          have h1 : (25 * treeWeight T ω w_e S / L + 1) * (ε * L) =
              25 * ε * treeWeight T ω w_e S + ε * L := by field_simp
          have h2 : ((1000 / (ε * L)) * (treeWeight T ω w_e S - 8 * L)) * (ε * L) =
              1000 * (treeWeight T ω w_e S - 8 * L) := by field_simp
          have h3 : 25 * ε * treeWeight T ω w_e S + ε * L ≤
              1000 * (treeWeight T ω w_e S - 8 * L) := by nlinarith
          nlinarith
        linarith
      have hcard_lt : (A \ S).card ≤ n := by
        have hlt : (A \ S).card < A.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
          intro heq
          exact (Finset.mem_sdiff.mp (heq ▸ huA)).2 huS
        omega
      obtain ⟨A_end, bs, hrun, hdone⟩ := ih (A \ S) hcard_lt
      exact ⟨A_end, b :: bs, contractionRun_cons_step hT hb_valid hSA hstep hrun, hdone⟩
    · refine ⟨A, [], contractionRun_nil hT ω w_e E L ε A, fun u hu ↦ ?_⟩
      by_contra hge; push Not at hge
      exact hne ⟨u, Finset.mem_filter.mpr ⟨hu, hge⟩⟩

/-- **Phase 1b loop**: starting from `A` satisfying `∀ v ∈ A, W(downBall A v (4L)) < 10L`,
repeatedly contract undirected heavy balls `B_K(x, 4L)` until every component `K` of `A_end`
is skinny (`∀ x ∈ K, W(B_K(x, 4L)) < 10L`). -/
theorem run_phase1b [Fintype U] [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {E : Finset (U × U)} {L ε : ℝ}
    (hL : 0 < L) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ (ε / 50) * L)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ (ε / 50) * L)
    (r₀ : U) :
    ∀ n : ℕ, ∀ A : Finset U, A.card ≤ n →
      (∀ v ∈ A, treeWeight T ω w_e (downBall hT ω w_e r₀ A v (4 * L)) < 10 * L) →
      ∃ A_end blocks, ContractionRun hT ω w_e E L ε A A_end blocks ∧
        ∀ K ∈ treeComps hT A_end, ∀ x ∈ K,
          treeWeight T ω w_e (treeBall hT ω w_e K x (4 * L)) < 10 * L := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA _
    have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA)
    subst hAe
    exact ⟨∅, [], contractionRun_nil hT ω w_e E L ε ∅, fun K hK ↦ by
      obtain ⟨x, hx, _⟩ := mem_treeComps.mp hK; simp at hx⟩
  | succ n ih =>
    intro A hA hdown_all
    by_cases hex : ∃ K ∈ treeComps hT A, ∃ x ∈ K,
        10 * L ≤ treeWeight T ω w_e (treeBall hT ω w_e K x (4 * L))
    · obtain ⟨K, hK_comp, x, hxK, hx_W⟩ := hex
      let S := treeBall hT ω w_e K x (4 * L)
      have hK_tree := mem_treeComps_isTreeSubtree hT hK_comp
      have hSK : S ⊆ K := treeBall_subset hT ω w_e K x (4 * L)
      have hSA : S ⊆ A := hSK.trans (mem_treeComps_subset hT hK_comp)
      have hxS : x ∈ S := mem_treeBall.mpr ⟨hxK, by rw [treeDist_self]; nlinarith [hωδ x]⟩
      have hK_lg : K ∈ largeComps hT ω w_e L A :=
        mem_largeComps.mpr ⟨hK_comp, hx_W.trans (treeWeight_mono hω0 hw0 hSK)⟩
      have hexit :=
        card_largeComps_sdiff_phase1b hT hL hε0 hε2 hω0 hωδ hw0 hwδ hK_comp hxK hdown_all
      have hsdiff := card_largeComps_sdiff_le hT hK_lg hSK
      let b : ContractedBlock U := ⟨S, 8 * L⟩
      have hb_valid : ValidBlock hT ω w_e E L ε b := by
        refine ⟨⟨x, hxS⟩, by positivity, by linarith,
          Or.inl ⟨treeBall_isTreeSubtree hT hω0 hw0 hK_tree x (4 * L),
          fun a ha c hc ↦ (treeDist_triangle hT hω0 hw0 a x c).trans ?_⟩⟩
        rw [treeDist_comm hT ω w_e a x]
        linarith [(mem_treeBall.mp ha).2, (mem_treeBall.mp hc).2]
      have hstep : 1 + ((largeComps hT ω w_e L (A \ S)).card : ℝ) ≤
          ((largeComps hT ω w_e L A).card : ℝ) +
            (1000 / (ε * L)) * (treeWeight T ω w_e S - 8 * L) := by
        have hpos : 0 < ε * L := mul_pos hε0 hL
        have h1 : (21 + 100 * treeWeight T ω w_e S / L) * (ε * L) =
            21 * ε * L + 100 * ε * treeWeight T ω w_e S := by field_simp
        have h2 : ((1000 / (ε * L)) * (treeWeight T ω w_e S - 8 * L)) * (ε * L) =
            1000 * (treeWeight T ω w_e S - 8 * L) := by field_simp
        have h3 : 21 * ε * L + 100 * ε * treeWeight T ω w_e S + ε * L ≤
            1000 * (treeWeight T ω w_e S - 8 * L) := by nlinarith
        nlinarith
      have hcard_lt : (A \ S).card ≤ n := by
        have hlt : (A \ S).card < A.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
          intro heq
          exact (Finset.mem_sdiff.mp (heq ▸ (mem_treeComps_subset hT hK_comp hxK))).2 hxS
        omega
      have hdown_next : ∀ v ∈ A \ S,
          treeWeight T ω w_e (downBall hT ω w_e r₀ (A \ S) v (4 * L)) < 10 * L := fun v hv ↦
        (treeWeight_mono hω0 hw0 (downBall_mono hT ω w_e r₀ Finset.sdiff_subset v (4 * L))).trans_lt
          (hdown_all v (Finset.mem_sdiff.mp hv).1)
      obtain ⟨A_end, bs, hrun, hdone⟩ := ih (A \ S) hcard_lt hdown_next
      exact ⟨A_end, b :: bs, contractionRun_cons_step hT hb_valid hSA hstep hrun, hdone⟩
    · push Not at hex
      exact ⟨A, [], contractionRun_nil hT ω w_e E L ε A, hex⟩

end Phases

end Papers.arxiv_2603_23490
