module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29944.RealizeGraph
public import Papers.arxiv_2605_29944.TensorMinor
public import Papers.arxiv_2605_29944.RankDecompBridge
public import PaperLib.Combinatorics.SimpleGraph.CompleteBinaryTree

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Parameter Separation: Rank-Width vs. Linear Rank-Width and Contraction Complexity (Section 5)

This module formalizes Lemma 4 (`lem:blowup-widths`) and Corollary 2 (`cor:separating-family`) of
Section 5 (`subsec:separation-linear-tensor`) of arXiv:2605.29944, building on Lemma 3
(`Papers.arxiv_2605_29944.RealizeGraph`) and Lemma 1 (`Papers.arxiv_2605_29944.TensorMinor`).

## Main definitions

* `blowupBinaryTree h t`: the lexicographic clique blow-up `Γ_{h,t} = B_h[K_t]` of the complete
  binary tree of height `h` by a `t`-clique.
* `separatingCircuit r h t`: the explicit `{H, CZ}` circuit family `C_{h,t}` realizing `Γ_{h,t}`
  (Corollary 2, `cor:separating-family`).

## Main results

* `cutRank_sum_union`: exact cut-rank additivity on a disjoint union `G ⊕g H`.
* `Embedding.linearRankwidth_le`: induced-subgraph monotonicity of linear rank-width.
* `rankwidth_blowupBinaryTree_le_one`, `linearRankwidth_completeBinaryTreeGraph_ge`,
  `linearRankwidth_blowupBinaryTree_ge`, `treewidth_blowupBinaryTree_ge`,
  `blowupBinaryTree_widths` (Lemma 4, `lem:blowup-widths`): `rw(Γ_{h,t}) ≤ 1`,
  `lrw(Γ_{h,t}) ≥ h / 3`, and `tw(Γ_{h,t}) ≥ t - 1` for all `h` and `t ≥ 1`.
* `separatingCircuit_widths` (Corollary 2, `cor:separating-family`): for every `h` and `t ≥ 1`,
  `C_{h,t}` over `{H, CZ}` satisfies `rw(G_{C_{h,t}}) ≤ 1`, `lrw(G_{C_{h,t}}) ≥ h / 3`, and
  `cc(N_{C_{h,t}}) ≥ t - 1`.
-/

public section

namespace Papers.arxiv_2605_29944

open scoped Matrix

/-! ### 1. Cut-Rank Helpers and Induced-Subgraph Monotonicity of Linear Rank-Width -/

section WidthHelpers

/-- If every edge crossing `(X, Xᶜ)` connects `A ⊆ X` completely to `B ⊆ Xᶜ`, then
`G.cutRank X ≤ 1`. -/
private theorem cutRank_le_one_of_rank_one_cut {V : Type*} [Finite V] (G : SimpleGraph V)
    (X A B : Set V) (hcut : ∀ u ∈ X, ∀ w ∉ X, G.Adj u w ↔ u ∈ A ∧ w ∈ B) :
    G.cutRank X ≤ 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank,
    Matrix.rank_eq_finrank_span_cols]
  let r : X → ZMod 2 := fun u ↦ if u.1 ∈ A then 1 else 0
  have hle : Submodule.span (ZMod 2) (Set.range (G.cutMatrix (ZMod 2) X).col) ≤
      Submodule.span (ZMod 2) ({r} : Set (X → ZMod 2)) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hcol : (G.cutMatrix (ZMod 2) X).col w = (if w.1 ∈ B then (1 : ZMod 2) else 0) • r := by
      ext u
      simp only [Matrix.col_apply, SimpleGraph.cutMatrix_apply, Pi.smul_apply, smul_eq_mul, r]
      rw [hcut u.1 u.2 w.1 w.2]
      by_cases hu : u.1 ∈ A <;> by_cases hw : w.1 ∈ B <;> simp [hu, hw]
    rw [hcol]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton r))
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({r} : Set _)).trans (by simp))

/-- Exact cut-rank additivity on a disjoint union `G ⊕g H`:
`(G ⊕g H).cutRank (Sum.inl '' A ∪ Sum.inr '' B) = G.cutRank A + H.cutRank B`. -/
theorem cutRank_sum_union {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (A : Set V) (B : Set W) :
    (G ⊕g H).cutRank (Sum.inl '' A ∪ Sum.inr '' B) = G.cutRank A + H.cutRank B := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  let S : Set (V ⊕ W) := Sum.inl '' A ∪ Sum.inr '' B
  rw [SimpleGraph.cutRank_def, SimpleGraph.cutRank_def, SimpleGraph.cutRank_def,
    SimpleGraph.cutRankOver_eq_matrix_rank, SimpleGraph.cutRankOver_eq_matrix_rank,
    SimpleGraph.cutRankOver_eq_matrix_rank, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  let e : (S → ZMod 2) ≃ₗ[ZMod 2] (A → ZMod 2) × (B → ZMod 2) :=
    { toFun := fun f ↦
        (fun a ↦ f ⟨.inl a.1, Or.inl ⟨a.1, a.2, rfl⟩⟩,
         fun b ↦ f ⟨.inr b.1, Or.inr ⟨b.1, b.2, rfl⟩⟩)
      invFun := fun p s ↦
        match s with
        | ⟨.inl v, hv⟩ =>
          p.1 ⟨v, hv.elim (fun ⟨_, ha, h⟩ ↦ Sum.inl.inj h ▸ ha) (fun ⟨_, _, h⟩ ↦ by cases h)⟩
        | ⟨.inr w, hw⟩ =>
          p.2 ⟨w, hw.elim (fun ⟨_, _, h⟩ ↦ by cases h) (fun ⟨_, hb, h⟩ ↦ Sum.inr.inj h ▸ hb)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun ⟨s, hs⟩ ↦ by cases s <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let M_L := Submodule.span (ZMod 2) (Set.range (G.cutMatrix (ZMod 2) A).col)
  let M_R := Submodule.span (ZMod 2) (Set.range (H.cutMatrix (ZMod 2) B).col)
  let M_S := Submodule.span (ZMod 2) (Set.range ((G ⊕g H).cutMatrix (ZMod 2) S).col)
  have hmap : Submodule.map (e : (S → ZMod 2) →ₗ[ZMod 2] (A → ZMod 2) × (B → ZMod 2)) M_S =
      M_L.prod M_R := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      change (e (((G ⊕g H).cutMatrix (ZMod 2) S).col ⟨y, hy⟩)).1 ∈ M_L ∧
        (e (((G ⊕g H).cutMatrix (ZMod 2) S).col ⟨y, hy⟩)).2 ∈ M_R
      rcases y with v | w
      · have hvA : v ∉ A := fun h ↦ hy (Or.inl ⟨v, h, rfl⟩)
        have h1 : (e (((G ⊕g H).cutMatrix (ZMod 2) S).col ⟨.inl v, hy⟩)).1 =
            (G.cutMatrix (ZMod 2) A).col ⟨v, hvA⟩ := by
          ext a; simp [e, Matrix.col_apply, SimpleGraph.cutMatrix_apply]
        have h2 : (e (((G ⊕g H).cutMatrix (ZMod 2) S).col ⟨.inl v, hy⟩)).2 = 0 := by
          ext b; simp [e, Matrix.col_apply, SimpleGraph.cutMatrix_apply]
        rw [h1, h2]
        exact ⟨Submodule.subset_span ⟨⟨v, hvA⟩, rfl⟩, Submodule.zero_mem _⟩
      · have hwB : w ∉ B := fun h ↦ hy (Or.inr ⟨w, h, rfl⟩)
        have h1 : (e (((G ⊕g H).cutMatrix (ZMod 2) S).col ⟨.inr w, hy⟩)).1 = 0 := by
          ext a; simp [e, Matrix.col_apply, SimpleGraph.cutMatrix_apply]
        have h2 : (e (((G ⊕g H).cutMatrix (ZMod 2) S).col ⟨.inr w, hy⟩)).2 =
            (H.cutMatrix (ZMod 2) B).col ⟨w, hwB⟩ := by
          ext b; simp [e, Matrix.col_apply, SimpleGraph.cutMatrix_apply]
        rw [h1, h2]
        exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨⟨w, hwB⟩, rfl⟩⟩
    · rintro ⟨f₁, f₂⟩ ⟨hf₁, hf₂⟩
      have hdecomp : (f₁, f₂) = (f₁, 0) + (0, f₂) := by ext <;> simp
      rw [hdecomp]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_induction
          (p := fun x _ ↦ (x, (0 : B → ZMod 2)) ∈
            Submodule.map (e : (S → ZMod 2) →ₗ[ZMod 2] _) M_S) ?_ ?_ ?_ ?_ hf₁
        · rintro _ ⟨⟨v, hvA⟩, rfl⟩
          have hvS : Sum.inl v ∉ S := by
            rintro (⟨_, ha, h⟩ | ⟨_, _, h⟩)
            · exact hvA (Sum.inl.inj h ▸ ha)
            · cases h
          refine ⟨((G ⊕g H).cutMatrix (ZMod 2) S).col ⟨.inl v, hvS⟩,
            Submodule.subset_span ⟨⟨.inl v, hvS⟩, rfl⟩, ?_⟩
          ext a
          · simp [e, Matrix.col_apply, SimpleGraph.cutMatrix_apply]
          · simp [e, Matrix.col_apply, SimpleGraph.cutMatrix_apply]
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          have : (x + y, (0 : B → ZMod 2)) = (x, 0) + (y, 0) := by ext <;> simp
          rw [this]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          have : (c • x, (0 : B → ZMod 2)) = c • (x, 0) := by ext <;> simp
          rw [this]; exact Submodule.smul_mem _ c hx
      · refine Submodule.span_induction
          (p := fun y _ ↦ ((0 : A → ZMod 2), y) ∈
            Submodule.map (e : (S → ZMod 2) →ₗ[ZMod 2] _) M_S) ?_ ?_ ?_ ?_ hf₂
        · rintro _ ⟨⟨w, hwB⟩, rfl⟩
          have hwS : Sum.inr w ∉ S := by
            rintro (⟨_, _, h⟩ | ⟨_, hb, h⟩)
            · cases h
            · exact hwB (Sum.inr.inj h ▸ hb)
          refine ⟨((G ⊕g H).cutMatrix (ZMod 2) S).col ⟨.inr w, hwS⟩,
            Submodule.subset_span ⟨⟨.inr w, hwS⟩, rfl⟩, ?_⟩
          ext a
          · simp [e, Matrix.col_apply, SimpleGraph.cutMatrix_apply]
          · simp [e, Matrix.col_apply, SimpleGraph.cutMatrix_apply]
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy
          have : ((0 : A → ZMod 2), x + y) = (0, x) + (0, y) := by ext <;> simp
          rw [this]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx
          have : ((0 : A → ZMod 2), c • x) = c • (0, x) := by ext <;> simp
          rw [this]; exact Submodule.smul_mem _ c hx
  have hfin1 : Module.finrank (ZMod 2) M_S =
      Module.finrank (ZMod 2) (Submodule.map e.toLinearMap M_S) :=
    (e.submoduleMap M_S).finrank_eq
  rw [hfin1, hmap]
  exact (Submodule.prodEquiv M_L M_R).finrank_eq.trans Module.finrank_prod

/-- **Induced-subgraph monotonicity of linear rank-width** (Section 5, Lemma 4 proof):
if `f : H ↪g G` is an induced-subgraph embedding, then `linearRankwidth H ≤ linearRankwidth G`. -/
theorem Embedding.linearRankwidth_le {V W : Type*} [Finite V] [Finite W]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    linearRankwidth H ≤ linearRankwidth G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨n, π, hπ⟩ := hasLinearRankwidthLe_iff.mp (hasLinearRankwidthLe_linearRankwidth G)
  rw [linearRankwidth_le_iff, hasLinearRankwidthLe_iff]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ π i ∈ Set.range f
  let emb : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  have hmem_emb : ∀ j : Fin S.card, π (emb j) ∈ Set.range f := fun j ↦
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2
  let toW : Fin S.card → W := fun j ↦ (hmem_emb j).choose
  have htoW_spec : ∀ j : Fin S.card, f (toW j) = π (emb j) := fun j ↦ (hmem_emb j).choose_spec
  have htoW_inj : Function.Injective toW := fun j₁ j₂ h ↦ by
    apply emb.injective
    apply π.injective
    rw [← htoW_spec j₁, ← htoW_spec j₂, h]
  have htoW_surj : Function.Surjective toW := fun w ↦ by
    have hmem : π.symm (f w) ∈ S := by
      simp [S]
    have hrange : π.symm (f w) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨j, hj⟩ := hrange
    refine ⟨j, f.injective ?_⟩
    rw [htoW_spec j, hj, π.apply_symm_apply]
  let σ : Fin S.card ≃ W := Equiv.ofBijective toW ⟨htoW_inj, htoW_surj⟩
  refine ⟨S.card, σ, linearLayoutWidth_le_iff.mpr fun j ↦ ?_⟩
  by_cases hj : j.val < S.card
  · let idx : Fin (n + 1) := ⟨(emb ⟨j.val, hj⟩).val, Nat.lt_succ_of_lt (emb ⟨j.val, hj⟩).isLt⟩
    have hpre : linearPrefix σ j.val = f ⁻¹' linearPrefix π idx.val := by
      ext w
      simp only [mem_linearPrefix_iff, Set.mem_preimage]
      have hfw : π.symm (f w) = emb (σ.symm w) := by
        apply π.injective
        rw [π.apply_symm_apply, ← htoW_spec (σ.symm w)]
        exact congrArg f (σ.apply_symm_apply w).symm
      rw [hfw]
      change (σ.symm w).val < j.val ↔ (emb (σ.symm w)).val < (emb ⟨j.val, hj⟩).val
      constructor
      · intro hlt
        exact emb.strictMono (show σ.symm w < ⟨j.val, hj⟩ from hlt)
      · intro hlt
        exact emb.strictMono.lt_iff_lt.mp hlt
    rw [hpre]
    exact (f.cutRank_preimage_le (linearPrefix π idx.val)).trans
      ((cutRank_linearPrefix_le_linearLayoutWidth G π idx).trans hπ)
  · have huniv : linearPrefix σ j.val = Set.univ := by
      ext w; simp only [mem_linearPrefix_iff, Set.mem_univ, iff_true]
      have := (σ.symm w).isLt; omega
    rw [huniv, H.cutRank_univ]
    exact Nat.zero_le _

end WidthHelpers

/-! ### 3. Lemma 4 (`lem:blowup-widths`): Width Separation on `Γ_{h,t} = B_h[K_t]` -/

section BlowupBinaryTree

/-- The clique blow-up `Γ_{h,t} = B_h[K_t]` (lexicographic product of the complete binary tree
`B_h` of height `h` with the complete graph `K_t`, Section 5): vertices `(u, i)` and `(v, j)` are
adjacent iff either `u ~ v` in `B_h` or `u = v ∧ i ≠ j`. -/
def blowupBinaryTree (h t : ℕ) : SimpleGraph (SimpleGraph.BinaryTreeVertex h × Fin t) where
  Adj p q := (SimpleGraph.completeBinaryTreeGraph h).Adj p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := ⟨fun _ _ hab ↦
    hab.elim (fun ha ↦ Or.inl ha.symm) (fun ⟨he, hn⟩ ↦ Or.inr ⟨he.symm, hn.symm⟩)⟩
  loopless := ⟨fun p hab ↦
    hab.elim (fun ha ↦ (SimpleGraph.completeBinaryTreeGraph h).loopless.irrefl p.1 ha)
      (fun ⟨_, hn⟩ ↦ hn rfl)⟩

/-- Adjacency characterization for `blowupBinaryTree h t = B_h[K_t]`. -/
theorem blowupBinaryTree_adj {h t : ℕ} {p q : SimpleGraph.BinaryTreeVertex h × Fin t} :
    (blowupBinaryTree h t).Adj p q ↔
      (SimpleGraph.completeBinaryTreeGraph h).Adj p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) :=
  Iff.rfl

/-- Wrapper for `Subtype.val` on `SimpleGraph.BinaryTreeVertex` to keep rewrites transparent. -/
private def btVal {h : ℕ} (v : SimpleGraph.BinaryTreeVertex h) : List Bool := v.val

private def btMk {h : ℕ} (l : List Bool) (hl : l.length ≤ h) : SimpleGraph.BinaryTreeVertex h :=
  ⟨l, hl⟩

private theorem btVal_btMk {h : ℕ} (l : List Bool) (hl : l.length ≤ h) :
    btVal (btMk l hl) = l := rfl

private theorem btExt {h : ℕ} {u v : SimpleGraph.BinaryTreeVertex h} (heq : btVal u = btVal v) :
    u = v := Subtype.ext heq

/-- Caterpillar rooted binary tree over the `t`-clique `{v} × Fin t`. -/
private def cliqueCaterpillar {h : ℕ} (v : SimpleGraph.BinaryTreeVertex h) (t : ℕ) :
    (m : ℕ) → m < t → RootedBinTree (SimpleGraph.BinaryTreeVertex h × Fin t)
  | 0, h0 => .leaf (v, ⟨0, h0⟩)
  | m + 1, hm => .join (cliqueCaterpillar v t m (Nat.lt_of_succ_lt hm)) (.leaf (v, ⟨m + 1, hm⟩))

private theorem cliqueCaterpillar_leafSet {h : ℕ} (v : SimpleGraph.BinaryTreeVertex h) (t : ℕ) :
    ∀ (m : ℕ) (hm : m < t),
      (cliqueCaterpillar v t m hm).leafSet = {p | p.1 = v ∧ p.2.val ≤ m} := by
  intro m
  induction m with
  | zero =>
    intro h0; ext ⟨u, i⟩
    simp only [cliqueCaterpillar, RootedBinTree.leafSet_leaf, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Prod.ext_iff, Fin.ext_iff, Nat.le_zero]
  | succ m ih =>
    intro hm; ext ⟨u, i⟩
    simp only [cliqueCaterpillar, RootedBinTree.leafSet_join, RootedBinTree.leafSet_leaf,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, ih (Nat.lt_of_succ_lt hm),
      Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro (⟨rfl, hle⟩ | ⟨rfl, heq⟩) <;> refine ⟨rfl, by omega⟩
    · rintro ⟨rfl, hle⟩
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, heq⟩

private theorem cliqueCaterpillar_nodup {h : ℕ} (v : SimpleGraph.BinaryTreeVertex h) (t : ℕ) :
    ∀ (m : ℕ) (hm : m < t), (cliqueCaterpillar v t m hm).leafList.Nodup := by
  intro m
  induction m with
  | zero => intro h0; simp [cliqueCaterpillar]
  | succ m ih =>
    intro hm
    rw [cliqueCaterpillar, RootedBinTree.leafList_join, RootedBinTree.leafList_leaf,
      List.nodup_append]
    refine ⟨ih (Nat.lt_of_succ_lt hm), List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    have hy' : y = (v, ⟨m + 1, hm⟩) := by simpa using hy
    subst hxy; subst hy'
    have hmem : (v, ⟨m + 1, hm⟩) ∈ (cliqueCaterpillar v t m (Nat.lt_of_succ_lt hm)).leafSet :=
      (RootedBinTree.mem_leafSet_iff_mem_leafList _ _).mpr hx
    rw [cliqueCaterpillar_leafSet] at hmem
    have hle : m + 1 ≤ m := hmem.2
    omega

/-- Every subset `{v} ×ˢ S` inside a single twin clique of `Γ_{h,t}` is a module, hence has
cut-rank `≤ 1`. -/
private theorem isModule_singleClique_subset (h t : ℕ) (v : SimpleGraph.BinaryTreeVertex h)
    (S : Set (Fin t)) :
    (blowupBinaryTree h t).IsModule {p | p.1 = v ∧ p.2 ∈ S} := by
  rw [SimpleGraph.isModule_iff]
  rintro ⟨x, ix⟩ hx ⟨u, iu⟩ ⟨w, iw⟩ ⟨rfl, hiu⟩ ⟨rfl, hiw⟩
  simp only [Set.mem_ofPred_eq, not_and] at hx
  simp only [blowupBinaryTree_adj]
  by_cases hxw : x = w
  · subst hxw
    have hix : ix ∉ S := hx rfl
    have h1 : ix ≠ iu := fun h ↦ hix (h ▸ hiu)
    have h2 : ix ≠ iw := fun h ↦ hix (h ▸ hiw)
    simp [h1, h2]
  · simp [hxw]

private theorem cliqueCaterpillar_cutWidth_le_one {h : ℕ}
    (v : SimpleGraph.BinaryTreeVertex h) (t : ℕ) :
    ∀ (m : ℕ) (hm : m < t),
      (cliqueCaterpillar v t m hm).cutWidth (blowupBinaryTree h t) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro h0
    rw [cliqueCaterpillar, RootedBinTree.cutWidth_leaf]
    have hmod : (blowupBinaryTree h t).IsModule ({(v, ⟨0, h0⟩)} : Set _) := by
      have heq : ({(v, ⟨0, h0⟩)} : Set (SimpleGraph.BinaryTreeVertex h × Fin t)) =
          {p | p.1 = v ∧ p.2 ∈ ({⟨0, h0⟩} : Set (Fin t))} := by
        ext ⟨u, i⟩; simp [Prod.ext_iff]
      rw [heq]; exact isModule_singleClique_subset h t v _
    exact hmod.cutRank_le_one
  | succ m ih =>
    intro hm
    rw [cliqueCaterpillar, RootedBinTree.cutWidth_join, RootedBinTree.cutWidth_leaf]
    have hset : (cliqueCaterpillar v t m (Nat.lt_of_succ_lt hm)).leafSet ∪
        (RootedBinTree.leaf (v, ⟨m + 1, hm⟩)).leafSet =
        {p | p.1 = v ∧ p.2 ∈ {i : Fin t | i.val ≤ m + 1}} := by
      simpa [cliqueCaterpillar, RootedBinTree.leafSet_join] using
        cliqueCaterpillar_leafSet v t (m + 1) hm
    rw [hset]
    have h1 : (blowupBinaryTree h t).cutRank
        {p | p.1 = v ∧ p.2 ∈ {i : Fin t | i.val ≤ m + 1}} ≤ 1 :=
      (isModule_singleClique_subset h t v _).cutRank_le_one
    have h2 : (blowupBinaryTree h t).cutRank {(v, ⟨m + 1, hm⟩)} ≤ 1 := by
      have heq : ({(v, ⟨m + 1, hm⟩)} : Set (SimpleGraph.BinaryTreeVertex h × Fin t)) =
          {p | p.1 = v ∧ p.2 ∈ ({⟨m + 1, hm⟩} : Set (Fin t))} := by
        ext ⟨u, i⟩; simp [Prod.ext_iff]
      rw [heq]; exact (isModule_singleClique_subset h t v _).cutRank_le_one
    exact max_le h1 (max_le (ih (Nat.lt_of_succ_lt hm)) h2)

/-- Recursive rooted binary tree over the subtree of `B_h` rooted at `v` (of remaining depth `k`).
-/
private def blowupSubtree (h t : ℕ) (ht : 1 ≤ t) :
    (k : ℕ) → (v : SimpleGraph.BinaryTreeVertex h) → (btVal v).length + k = h →
    RootedBinTree (SimpleGraph.BinaryTreeVertex h × Fin t)
  | 0, v, _ => cliqueCaterpillar v t (t - 1) (by omega)
  | k + 1, v, hk =>
    let vL : SimpleGraph.BinaryTreeVertex h := btMk (false :: btVal v) (by simp; omega)
    let vR : SimpleGraph.BinaryTreeVertex h := btMk (true :: btVal v) (by simp; omega)
    .join (cliqueCaterpillar v t (t - 1) (by omega))
      (.join (blowupSubtree h t ht k vL (by simp [vL, btVal_btMk]; omega))
        (blowupSubtree h t ht k vR (by simp [vR, btVal_btMk]; omega)))

private theorem blowupSubtree_leafSet (h t : ℕ) (ht : 1 ≤ t) :
    ∀ (k : ℕ) (v : SimpleGraph.BinaryTreeVertex h) (hk : (btVal v).length + k = h),
      (blowupSubtree h t ht k v hk).leafSet = {p | btVal v <:+ btVal p.1} := by
  intro k
  induction k with
  | zero =>
    intro v hk
    ext ⟨u, i⟩
    simp only [blowupSubtree, cliqueCaterpillar_leafSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, _⟩; exact List.suffix_refl _
    · intro hsuf
      have hle : (btVal u).length ≤ h := u.2
      have hge : (btVal v).length ≤ (btVal u).length := hsuf.length_le
      obtain ⟨pref, hpref⟩ := hsuf
      have hp0 : pref = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hpref; simp at this; omega)
      subst hp0
      exact ⟨btExt (by simpa using hpref.symm), by have := i.isLt; omega⟩
  | succ k ih =>
    intro v hk
    let vL : SimpleGraph.BinaryTreeVertex h := btMk (false :: btVal v) (by simp; omega)
    let vR : SimpleGraph.BinaryTreeVertex h := btMk (true :: btVal v) (by simp; omega)
    have hL_eq : (blowupSubtree h t ht k vL (by simp [vL, btVal_btMk]; omega)).leafSet =
        {p | false :: btVal v <:+ btVal p.1} := by
      simpa [vL, btVal_btMk] using ih vL (by simp [vL, btVal_btMk]; omega)
    have hR_eq : (blowupSubtree h t ht k vR (by simp [vR, btVal_btMk]; omega)).leafSet =
        {p | true :: btVal v <:+ btVal p.1} := by
      simpa [vR, btVal_btMk] using ih vR (by simp [vR, btVal_btMk]; omega)
    ext ⟨u, i⟩
    rw [blowupSubtree, RootedBinTree.leafSet_join, RootedBinTree.leafSet_join,
      cliqueCaterpillar_leafSet, hL_eq, hR_eq]
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨rfl, _⟩ | (hL | hR))
      · exact List.suffix_refl _
      · exact (List.suffix_cons false (btVal v)).trans hL
      · exact (List.suffix_cons true (btVal v)).trans hR
    · intro hsuf
      obtain ⟨pref, hpref⟩ := hsuf
      cases pref with
      | nil =>
        left
        exact ⟨btExt (by simpa using hpref.symm), by have := i.isLt; omega⟩
      | cons a rest =>
        right
        have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
        have hsplit := List.dropLast_append_getLast hne
        let b := (a :: rest).getLast hne
        have hrew : (a :: rest) ++ btVal v = (a :: rest).dropLast ++ (b :: btVal v) := by
          calc (a :: rest) ++ btVal v
              = ((a :: rest).dropLast ++ [b]) ++ btVal v := by rw [hsplit]
            _ = (a :: rest).dropLast ++ ([b] ++ btVal v) := List.append_assoc _ _ _
            _ = (a :: rest).dropLast ++ (b :: btVal v) := rfl
        cases hb : b
        · left; refine ⟨(a :: rest).dropLast, by rw [← hb, ← hrew, hpref]⟩
        · right; refine ⟨(a :: rest).dropLast, by rw [← hb, ← hrew, hpref]⟩

private theorem blowupSubtree_nodup (h t : ℕ) (ht : 1 ≤ t) :
    ∀ (k : ℕ) (v : SimpleGraph.BinaryTreeVertex h) (hk : (btVal v).length + k = h),
      (blowupSubtree h t ht k v hk).leafList.Nodup := by
  intro k
  induction k with
  | zero =>
    intro v hk
    exact cliqueCaterpillar_nodup v t (t - 1) (by omega)
  | succ k ih =>
    intro v hk
    rw [blowupSubtree, RootedBinTree.leafList_join, RootedBinTree.leafList_join,
      List.nodup_append, List.nodup_append]
    refine ⟨cliqueCaterpillar_nodup v t (t - 1) (by omega), ⟨ih _ _, ih _ _, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      subst hxy
      have hx' := (RootedBinTree.mem_leafSet_iff_mem_leafList _ _).mpr hx
      have hy' := (RootedBinTree.mem_leafSet_iff_mem_leafList _ _).mpr hy
      rw [blowupSubtree_leafSet] at hx' hy'
      simp only [Set.mem_ofPred_eq, btVal_btMk] at hx' hy'
      obtain ⟨p₁, hp₁⟩ := hx'
      obtain ⟨p₂, hp₂⟩ := hy'
      have heq : p₁ ++ (false :: btVal v) = p₂ ++ (true :: btVal v) := hp₁.trans hp₂.symm
      have hlen : p₁.length = p₂.length := by
        have := congrArg List.length heq; simp at this; omega
      have hidx := congrArg (fun l ↦ l[p₁.length]?) heq
      simp [hlen] at hidx
    · intro x hx y hy hxy
      subst hxy
      have hx' := (RootedBinTree.mem_leafSet_iff_mem_leafList _ _).mpr hx
      rw [cliqueCaterpillar_leafSet] at hx'
      rcases List.mem_append.mp hy with hyL | hyR
      · have hL := (RootedBinTree.mem_leafSet_iff_mem_leafList _ _).mpr hyL
        rw [blowupSubtree_leafSet] at hL
        simp only [Set.mem_ofPred_eq, btVal_btMk] at hL
        have := hL.length_le; rw [hx'.1] at this; simp at this
      · have hR := (RootedBinTree.mem_leafSet_iff_mem_leafList _ _).mpr hyR
        rw [blowupSubtree_leafSet] at hR
        simp only [Set.mem_ofPred_eq, btVal_btMk] at hR
        have := hR.length_le; rw [hx'.1] at this; simp at this

private theorem cutRank_blowupSubtree_le_one (h t : ℕ)
    (v : SimpleGraph.BinaryTreeVertex h) :
    (blowupBinaryTree h t).cutRank {p | btVal v <:+ btVal p.1} ≤ 1 := by
  rcases hcases : btVal v with _ | ⟨b, tail⟩
  · have huniv : ({p : SimpleGraph.BinaryTreeVertex h × Fin t | [] <:+ btVal p.1}) = Set.univ := by
      ext p; simp
    rw [huniv, (blowupBinaryTree h t).cutRank_univ]
    exact Nat.zero_le 1
  · have htail_len : tail.length ≤ h := by
      have hv2 : (btVal v).length ≤ h := v.2
      rw [hcases] at hv2; simp at hv2; omega
    let parent : SimpleGraph.BinaryTreeVertex h := btMk tail htail_len
    apply cutRank_le_one_of_rank_one_cut (blowupBinaryTree h t)
      {p | b :: tail <:+ btVal p.1} {p | p.1 = v} {p | p.1 = parent}
    rintro ⟨u, iu⟩ hu ⟨w, iw⟩ hw
    simp only [Set.mem_ofPred_eq] at hu hw ⊢
    have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
    simp only [blowupBinaryTree_adj, huw, false_and, or_false,
      SimpleGraph.completeBinaryTreeGraph_adj]
    change ((∃ c, btVal u = c :: btVal w) ∨ (∃ c, btVal w = c :: btVal u)) ↔ _
    constructor
    · rintro (⟨c, huc⟩ | ⟨c, hwc⟩)
      · obtain ⟨pref, hpref⟩ := hu
        cases pref with
        | nil =>
          simp only [List.nil_append] at hpref
          have huv : u = v := btExt (hpref.symm.trans hcases.symm)
          have hwp : w = parent := by
            apply btExt
            rw [← hpref] at huc
            exact (List.cons.inj huc).2.symm
          exact ⟨huv, hwp⟩
        | cons d rest =>
          exfalso
          have hwsuf : b :: tail <:+ btVal w := ⟨rest, by
            rw [List.cons_append] at hpref
            rw [← hpref] at huc
            exact (List.cons.inj huc).2⟩
          exact hw hwsuf
      · exfalso
        exact hw (hu.trans ⟨[c], by simpa using hwc.symm⟩)
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨b, hcases⟩

private theorem blowupSubtree_cutWidth_le_one (h t : ℕ) (ht : 1 ≤ t) :
    ∀ (k : ℕ) (v : SimpleGraph.BinaryTreeVertex h) (hk : (btVal v).length + k = h),
      (blowupSubtree h t ht k v hk).cutWidth (blowupBinaryTree h t) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro v hk
    exact cliqueCaterpillar_cutWidth_le_one v t (t - 1) (by omega)
  | succ k ih =>
    intro v hk
    let vL : SimpleGraph.BinaryTreeVertex h := btMk (false :: btVal v) (by simp; omega)
    let vR : SimpleGraph.BinaryTreeVertex h := btMk (true :: btVal v) (by simp; omega)
    rw [blowupSubtree, RootedBinTree.cutWidth_join, RootedBinTree.cutWidth_join]
    have hset_all :
        (cliqueCaterpillar v t (t - 1) (by omega)).leafSet ∪
          ((blowupSubtree h t ht k vL (by simp [vL, btVal_btMk]; omega)).join
            (blowupSubtree h t ht k vR (by simp [vR, btVal_btMk]; omega))).leafSet =
        {p | btVal v <:+ btVal p.1} := by
      simpa [blowupSubtree, RootedBinTree.leafSet_join] using
        blowupSubtree_leafSet h t ht (k + 1) v hk
    rw [hset_all]
    have hset_mid :
        (blowupSubtree h t ht k vL (by simp [vL, btVal_btMk]; omega)).leafSet ∪
          (blowupSubtree h t ht k vR (by simp [vR, btVal_btMk]; omega)).leafSet =
        {p | btVal vL <:+ btVal p.1 ∨ btVal vR <:+ btVal p.1} := by
      rw [blowupSubtree_leafSet, blowupSubtree_leafSet]; rfl
    rw [hset_mid]
    have hmid_le : (blowupBinaryTree h t).cutRank
        {p | btVal vL <:+ btVal p.1 ∨ btVal vR <:+ btVal p.1} ≤ 1 := by
      apply cutRank_le_one_of_rank_one_cut (blowupBinaryTree h t)
        {p | btVal vL <:+ btVal p.1 ∨ btVal vR <:+ btVal p.1}
        {p | p.1 = vL ∨ p.1 = vR} {p | p.1 = v}
      rintro ⟨u, iu⟩ hu ⟨w, iw⟩ hw
      simp only [Set.mem_ofPred_eq] at hu hw ⊢
      have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
      simp only [blowupBinaryTree_adj, huw, false_and, or_false,
        SimpleGraph.completeBinaryTreeGraph_adj]
      change ((∃ c, btVal u = c :: btVal w) ∨ (∃ c, btVal w = c :: btVal u)) ↔ _
      constructor
      · rintro (⟨c, huc⟩ | ⟨c, hwc⟩)
        · rcases hu with ⟨pref, hpref⟩ | ⟨pref, hpref⟩
          · cases pref with
            | nil =>
              simp only [List.nil_append] at hpref
              have huL : u = vL := btExt hpref.symm
              have hwv : w = v := by
                apply btExt; rw [← hpref] at huc; exact (List.cons.inj huc).2.symm
              exact ⟨Or.inl huL, hwv⟩
            | cons d rest =>
              exfalso
              exact hw (Or.inl ⟨rest, by
                rw [List.cons_append] at hpref; rw [← hpref] at huc
                exact (List.cons.inj huc).2⟩)
          · cases pref with
            | nil =>
              simp only [List.nil_append] at hpref
              have huR : u = vR := btExt hpref.symm
              have hwv : w = v := by
                apply btExt; rw [← hpref] at huc; exact (List.cons.inj huc).2.symm
              exact ⟨Or.inr huR, hwv⟩
            | cons d rest =>
              exfalso
              exact hw (Or.inr ⟨rest, by
                rw [List.cons_append] at hpref; rw [← hpref] at huc
                exact (List.cons.inj huc).2⟩)
        · exfalso
          rcases hu with hL | hR
          · exact hw (Or.inl (hL.trans ⟨[c], by simpa using hwc.symm⟩))
          · exact hw (Or.inr (hR.trans ⟨[c], by simpa using hwc.symm⟩))
      · rintro ⟨rfl | rfl, rfl⟩
        · exact Or.inl ⟨false, rfl⟩
        · exact Or.inl ⟨true, rfl⟩
    exact max_le (cutRank_blowupSubtree_le_one h t v)
      (max_le (cliqueCaterpillar_cutWidth_le_one v t (t - 1) (by omega))
        (max_le hmid_le
          (max_le (ih vL (by simp [vL, btVal_btMk]; omega))
            (ih vR (by simp [vR, btVal_btMk]; omega)))))

/-- **Lemma 4, Part 1**: the clique blow-up `Γ_{h,t} = B_h[K_t]` has rank-width at most `1` for
all `h` and `t`. -/
theorem rankwidth_blowupBinaryTree_le_one (h t : ℕ) :
    (blowupBinaryTree h t).rankwidth ≤ 1 := by
  by_cases ht : 1 ≤ t
  · let root := SimpleGraph.completeBinaryTreeRoot h
    have hrt_len : (btVal root).length + h = h := by
      simp [root, btVal, SimpleGraph.completeBinaryTreeRoot_val]
    let D : RootedRankDecomp (blowupBinaryTree h t) :=
      { tree := blowupSubtree h t ht h root hrt_len
        nodup := blowupSubtree_nodup h t ht h root hrt_len
        complete := fun p ↦ by
          rw [← RootedBinTree.mem_leafSet_iff_mem_leafList, blowupSubtree_leafSet]
          simp [root, btVal, SimpleGraph.completeBinaryTreeRoot_val] }
    exact (rankwidth_le_rootedRankDecomp_width D).trans (by
      rw [RootedRankDecomp.width_eq]
      exact blowupSubtree_cutWidth_le_one h t ht h root hrt_len)
  · have ht0 : t = 0 := by omega
    subst ht0
    have : Subsingleton (SimpleGraph.BinaryTreeVertex h × Fin 0) :=
      ⟨fun a _ ↦ Fin.elim0 a.2⟩
    have h0 : (blowupBinaryTree h 0).rankwidth = 0 :=
      Nat.le_zero.mp (SimpleGraph.rankwidth_le_iff.mpr (Or.inl inferInstance))
    omega

/-- Embed `B_h` as the subtree of `B_{h+3}` rooted at a 3-bit suffix `s`. -/
private def subtreeEmbed (h : ℕ) (s : List Bool) (hs : s.length = 3) :
    SimpleGraph.completeBinaryTreeGraph h ↪g SimpleGraph.completeBinaryTreeGraph (h + 3) where
  toFun v := ⟨v.val ++ s, by simp [hs]; have := v.2; omega⟩
  inj' u v heq := Subtype.ext (List.append_cancel_right (congrArg Subtype.val heq))
  map_rel_iff' {u v} := by
    rw [SimpleGraph.completeBinaryTreeGraph_adj, SimpleGraph.completeBinaryTreeGraph_adj]
    change ((∃ b, u.val ++ s = b :: (v.val ++ s)) ∨ (∃ b, v.val ++ s = b :: (u.val ++ s))) ↔ _
    simp only [← List.cons_append, List.append_cancel_right_eq]

private theorem subtreeEmbed_val (h : ℕ) (s : List Bool) (hs : s.length = 3)
    (v : SimpleGraph.BinaryTreeVertex h) :
    (subtreeEmbed h s hs v).val = v.val ++ s := rfl

/-- For `h ≥ 1`, `B_h` has at least one edge, so `1 ≤ linearRankwidth (B_h)`. -/
private theorem one_le_linearRankwidth_completeBinaryTreeGraph {h : ℕ} (hh : 1 ≤ h) :
    1 ≤ linearRankwidth (SimpleGraph.completeBinaryTreeGraph h) := by
  obtain ⟨n, π, hπ⟩ := hasLinearRankwidthLe_iff.mp
    (hasLinearRankwidthLe_linearRankwidth (SimpleGraph.completeBinaryTreeGraph h))
  let r0 : SimpleGraph.BinaryTreeVertex h := SimpleGraph.completeBinaryTreeRoot h
  let r1 : SimpleGraph.BinaryTreeVertex h := ⟨[false], by simp; omega⟩
  have hadj : (SimpleGraph.completeBinaryTreeGraph h).Adj r0 r1 := by
    rw [SimpleGraph.completeBinaryTreeGraph_adj]
    exact Or.inr ⟨false, by simp [r0, r1]⟩
  have hne : (π.symm r0).val ≠ (π.symm r1).val := fun h ↦
    hadj.ne (π.symm.injective (Fin.ext h))
  have h1 : 1 ≤ linearLayoutWidth (SimpleGraph.completeBinaryTreeGraph h) π := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let idx : Fin (n + 1) := ⟨(π.symm r0).val + 1, Nat.succ_lt_succ (π.symm r0).isLt⟩
      have hpos : 0 < (SimpleGraph.completeBinaryTreeGraph h).cutRank (linearPrefix π idx.val) := by
        by_contra h0
        have hz : (SimpleGraph.completeBinaryTreeGraph h).cutRank (linearPrefix π idx.val) = 0 := by
          omega
        exact SimpleGraph.cutRank_eq_zero_iff.mp hz r0 (by simp [idx]) r1
          (by simp [idx]; omega) hadj
      exact lt_of_lt_of_le hpos (cutRank_linearPrefix_le_linearLayoutWidth _ π idx)
    · let idx : Fin (n + 1) := ⟨(π.symm r1).val + 1, Nat.succ_lt_succ (π.symm r1).isLt⟩
      have hpos : 0 < (SimpleGraph.completeBinaryTreeGraph h).cutRank (linearPrefix π idx.val) := by
        by_contra h0
        have hz : (SimpleGraph.completeBinaryTreeGraph h).cutRank (linearPrefix π idx.val) = 0 := by
          omega
        exact SimpleGraph.cutRank_eq_zero_iff.mp hz r1 (by simp [idx]) r0
          (by simp [idx]; omega) hadj.symm
      exact lt_of_lt_of_le hpos (cutRank_linearPrefix_le_linearLayoutWidth _ π idx)
  exact h1.trans hπ

/-- On a connected induced subgraph `G.induce C` intersecting both `P` and `Pᶜ`, there exists an
edge inside `C` crossing from `P` to `Pᶜ`. -/
private theorem exists_crossing_edge_of_reachable {V : Type*} {G : SimpleGraph V}
    {C P : Set V} {x y : V} (hxC : x ∈ C) (hyC : y ∈ C)
    (hreach : (G.induce C).Reachable ⟨x, hxC⟩ ⟨y, hyC⟩) (hxP : x ∈ P) (hyP : y ∉ P) :
    ∃ u ∈ C, ∃ v ∈ C, G.Adj u v ∧ u ∈ P ∧ v ∉ P := by
  obtain ⟨w⟩ := hreach
  suffices h : ∀ {a b : C} (p : (G.induce C).Walk a b), a.1 ∈ P → b.1 ∉ P →
      ∃ u ∈ C, ∃ v ∈ C, G.Adj u v ∧ u ∈ P ∧ v ∉ P from h w hxP hyP
  intro a b p
  induction p with
  | nil => intro h1 h2; exact (h2 h1).elim
  | @cons a₁ a₂ _ hadj _ ih =>
    intro h1 h3
    by_cases h2 : a₂.1 ∈ P
    · exact ih h2 h3
    · exact ⟨a₁.1, a₁.2, a₂.1, a₂.2, hadj, h1, h2⟩

/-- 3-level induction step for linear rank-width of complete binary trees:
for every `h ≥ 1`, `lrw(B_h) + 1 ≤ lrw(B_{h+3})`. -/
private theorem linearRankwidth_completeBinaryTreeGraph_add_three {h : ℕ} (hh : 1 ≤ h) :
    linearRankwidth (SimpleGraph.completeBinaryTreeGraph h) + 1 ≤
      linearRankwidth (SimpleGraph.completeBinaryTreeGraph (h + 3)) := by
  classical
  let G := SimpleGraph.completeBinaryTreeGraph (h + 3)
  let B := SimpleGraph.completeBinaryTreeGraph h
  let W := linearRankwidth B
  have hW_pos : 1 ≤ W := one_le_linearRankwidth_completeBinaryTreeGraph hh
  obtain ⟨N, π, hπ⟩ := hasLinearRankwidthLe_iff.mp (hasLinearRankwidthLe_linearRankwidth G)
  -- Three pairwise disjoint copies of `B_h` at depth 3 with suffixes `s 0, s 1, s 2`.
  let suf : Fin 3 → List Bool
    | 0 => [false, false, false]
    | 1 => [false, true, false]
    | 2 => [false, false, true]
  have hsuf_len : ∀ i : Fin 3, (suf i).length = 3 := by intro i; fin_cases i <;> rfl
  let emb : (i : Fin 3) → B ↪g G := fun i ↦ subtreeEmbed h (suf i) (hsuf_len i)
  let T : Fin 3 → Set (SimpleGraph.BinaryTreeVertex (h + 3)) := fun i ↦ Set.range (emb i)
  -- Helper: vertices in `T i` have `suf i` as a suffix; their only external neighbor is the parent
  -- `(suf i).tail` of depth 2!
  have hparent_only : ∀ (i : Fin 3) (x : SimpleGraph.BinaryTreeVertex h)
      (y : SimpleGraph.BinaryTreeVertex (h + 3)),
      G.Adj (emb i x) y → y ∉ T i → y.val = (suf i).tail := by
    intro i x y hadj hyNot
    rw [SimpleGraph.completeBinaryTreeGraph_adj] at hadj
    rcases hadj with ⟨c, hxc⟩ | ⟨c, hyc⟩
    · rw [show (emb i x).val = x.val ++ suf i from subtreeEmbed_val h (suf i) (hsuf_len i) x] at hxc
      cases hx : x.val with
      | nil =>
        have : c :: y.val = suf i := by simpa [hx] using hxc.symm
        cases hs : suf i with
        | nil => have := hsuf_len i; rw [hs] at this; simp at this
        | cons b tl =>
          rw [hs] at this
          exact (List.cons.inj this).2
      | cons d rest =>
        exfalso
        have hlen : rest.length ≤ h := by have := x.2; rw [hx] at this; simp at this; omega
        have hy_eq : y.val = rest ++ suf i := by
          have : d :: (rest ++ suf i) = c :: y.val := by simpa [hx] using hxc
          exact (List.cons.inj this).2.symm
        exact hyNot ⟨⟨rest, hlen⟩, Subtype.ext (by
          rw [show (emb i ⟨rest, hlen⟩).val = rest ++ suf i from
            subtreeEmbed_val h (suf i) (hsuf_len i) _]
          exact hy_eq.symm)⟩
    · exfalso
      rw [show (emb i x).val = x.val ++ suf i from subtreeEmbed_val h (suf i) (hsuf_len i) x] at hyc
      have hxlen : (c :: x.val).length ≤ h := by
        have hy2 := y.2
        have h1 := congrArg List.length hyc
        simp only [List.length_cons, List.length_append, hsuf_len i] at h1 ⊢
        omega
      exact hyNot ⟨⟨c :: x.val, hxlen⟩, Subtype.ext (by
        rw [show (emb i ⟨c :: x.val, hxlen⟩).val = (c :: x.val) ++ suf i from
          subtreeEmbed_val h (suf i) (hsuf_len i) _]
        exact hyc.symm)⟩
  -- For each `i : Fin 3`, define the complementary region `C i` avoiding `T i` and `(suf i).tail`.
  let C : Fin 3 → Set (SimpleGraph.BinaryTreeVertex (h + 3)) :=
    fun i ↦ {y | y ∉ T i ∧ y.val ≠ (suf i).tail}
  -- No edge connects `T i` to `C i`.
  have hno_edge : ∀ (i : Fin 3) (x : SimpleGraph.BinaryTreeVertex h)
      (y : SimpleGraph.BinaryTreeVertex (h + 3)), y ∈ C i → ¬ G.Adj (emb i x) y := by
    intro i x y hy hadj
    exact hy.2 (hparent_only i x y hadj hy.1)
  -- For `j ≠ i`, `T j ⊆ C i` and every vertex of `T j` reaches the root inside `G.induce (C i)`.
  have hTj_sub_Ci : ∀ {i j : Fin 3}, j ≠ i → T j ⊆ C i := by
    rintro i j hji y ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨x', hx'⟩
      have heq : x'.val ++ suf i = x.val ++ suf j := by
        have hval := congrArg Subtype.val hx'
        rw [show (emb i x').val = x'.val ++ suf i from subtreeEmbed_val h (suf i) (hsuf_len i) x',
          show (emb j x).val = x.val ++ suf j from subtreeEmbed_val h (suf j) (hsuf_len j) x]
            at hval
        exact hval
      have hlen : x'.val.length = x.val.length := by
        have := congrArg List.length heq
        simp [hsuf_len i, hsuf_len j] at this; omega
      have hsuf_eq : suf i = suf j := by
        simpa [hlen] using congrArg (List.drop x'.val.length) heq
      fin_cases i <;> fin_cases j <;> simp_all [suf]
    · intro htail
      rw [show (emb j x).val = x.val ++ suf j from
        subtreeEmbed_val h (suf j) (hsuf_len j) x] at htail
      have h1 := congrArg List.length htail
      have h2 : (suf i).tail.length = 2 := by fin_cases i <;> rfl
      rw [List.length_append, hsuf_len j, h2] at h1
      omega
  have hroot_mem_C : ∀ i : Fin 3, SimpleGraph.completeBinaryTreeRoot (h + 3) ∈ C i := by
    intro i
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      have h1 := congrArg Subtype.val hx
      rw [show (emb i x).val = x.val ++ suf i from subtreeEmbed_val h (suf i) (hsuf_len i) x,
        SimpleGraph.completeBinaryTreeRoot_val] at h1
      have hlen := congrArg List.length h1
      simp [hsuf_len i] at hlen
    · have h2 : (suf i).tail.length = 2 := by fin_cases i <;> rfl
      intro h; rw [SimpleGraph.completeBinaryTreeRoot_val] at h; rw [← h] at h2; simp at h2
  -- Every vertex `y ∈ T j` (`j ≠ i`) is reachable from `root` inside `G.induce (C i)`.
  have hreach_root : ∀ {i j : Fin 3} (hji : j ≠ i), ∀ y, (hy : y ∈ T j) →
      (G.induce (C i)).Reachable ⟨y, hTj_sub_Ci hji hy⟩
        ⟨SimpleGraph.completeBinaryTreeRoot (h + 3), hroot_mem_C i⟩ := by
    intro i j hji
    -- Walk up by stripping heads of `y.val`: every ancestor of `y ∈ T j` stays in `C i`!
    have hstep_up : ∀ (l : List Bool) (hl : l.length ≤ h + 3)
        (hC : (⟨l, hl⟩ : SimpleGraph.BinaryTreeVertex (h + 3)) ∈ C i),
        (∀ d, d <:+ l → d ≠ (suf i).tail) →
        (G.induce (C i)).Reachable ⟨⟨l, hl⟩, hC⟩
          ⟨SimpleGraph.completeBinaryTreeRoot (h + 3), hroot_mem_C i⟩ := by
      intro l
      induction l with
      | nil =>
        intro hl hC _
        have heq : (⟨⟨[], hl⟩, hC⟩ : C i) =
            ⟨SimpleGraph.completeBinaryTreeRoot (h + 3), hroot_mem_C i⟩ :=
          Subtype.ext (Subtype.ext (by simp [SimpleGraph.completeBinaryTreeRoot_val]))
        rw [heq]
      | cons b rest ih =>
        intro hl hC hno_tail
        have hrest_le : rest.length ≤ h + 3 := by simp at hl; omega
        have hrest_not_tail : rest ≠ (suf i).tail :=
          hno_tail rest (List.suffix_cons b rest)
        have hrest_not_Ti : (⟨rest, hrest_le⟩ : SimpleGraph.BinaryTreeVertex (h + 3)) ∉ T i := by
          rintro ⟨x, hx⟩
          have hxe : x.val ++ suf i = rest := by
            have hval := congrArg Subtype.val hx
            rw [show (emb i x).val = x.val ++ suf i from
              subtreeEmbed_val h (suf i) (hsuf_len i) x] at hval
            exact hval
          exact hno_tail (suf i).tail (by
            have h1 : (suf i).tail <:+ suf i := List.tail_suffix (suf i)
            have h2 : suf i <:+ rest := ⟨x.val, hxe⟩
            exact (h1.trans h2).trans (List.suffix_cons b rest)) rfl
        have hrest_C : (⟨rest, hrest_le⟩ : SimpleGraph.BinaryTreeVertex (h + 3)) ∈ C i :=
          ⟨hrest_not_Ti, hrest_not_tail⟩
        have hadj : (G.induce (C i)).Adj ⟨⟨b :: rest, hl⟩, hC⟩ ⟨⟨rest, hrest_le⟩, hrest_C⟩ := by
          rw [SimpleGraph.induce_adj, SimpleGraph.completeBinaryTreeGraph_adj]
          exact Or.inl ⟨b, rfl⟩
        exact hadj.reachable.trans (ih hrest_le hrest_C fun d hd ↦
          hno_tail d (hd.trans (List.suffix_cons b rest)))
    rintro y ⟨x, rfl⟩
    have heq_y : emb j x = ⟨x.val ++ suf j, by simp [hsuf_len j]; have := x.2; omega⟩ :=
      Subtype.ext (subtreeEmbed_val h (suf j) (hsuf_len j) x)
    have hreach_mk : (G.induce (C i)).Reachable
        ⟨⟨x.val ++ suf j, by simp [hsuf_len j]; have := x.2; omega⟩,
          heq_y ▸ hTj_sub_Ci hji ⟨x, rfl⟩⟩
        ⟨SimpleGraph.completeBinaryTreeRoot (h + 3), hroot_mem_C i⟩ := by
      refine hstep_up (x.val ++ suf j) (by simp [hsuf_len j]; have := x.2; omega)
        (heq_y ▸ hTj_sub_Ci hji ⟨x, rfl⟩) fun d hd hdtail ↦ ?_
      subst hdtail
      obtain ⟨p, hp⟩ := hd
      have hlen_tail : (suf i).tail.length = 2 := by fin_cases i <;> rfl
      have hlen_j : (suf j).length = 3 := hsuf_len j
      have hlen_p : (btVal x).length + 1 = p.length := by
        have := congrArg List.length hp
        change (p ++ (suf i).tail).length = (btVal x ++ suf j).length at this
        simp [hlen_tail, hlen_j] at this; omega
      have hdrop := congrArg (List.drop p.length) hp
      change List.drop p.length (p ++ (suf i).tail) = List.drop p.length (btVal x ++ suf j) at hdrop
      have hsub : List.drop p.length (btVal x ++ suf j) = List.drop 1 (suf j) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        have h1 : p.length - (btVal x).length = 1 := by omega
        rw [h1]
      rw [List.drop_left] at hdrop
      rw [hsub] at hdrop
      fin_cases i <;> fin_cases j <;> simp_all [suf]
    have hpt : (⟨emb j x, hTj_sub_Ci hji ⟨x, rfl⟩⟩ : C i) =
        ⟨⟨x.val ++ suf j, by simp [hsuf_len j]; have := x.2; omega⟩,
          heq_y ▸ hTj_sub_Ci hji ⟨x, rfl⟩⟩ := Subtype.ext heq_y
    rw [hpt]
    exact hreach_mk
  -- Pick `a` minimizing the earliest position in `T i`, `b` maximizing the latest position,
  -- and `mid ∈ Fin 3 \ {a, b}`.
  let posFin : Fin 3 → Finset (Fin N) := fun i ↦
    Finset.univ.image fun x : SimpleGraph.BinaryTreeVertex h ↦ π.symm (emb i x)
  have hpos_ne : ∀ i : Fin 3, (posFin i).Nonempty := fun i ↦
    ⟨π.symm (emb i (SimpleGraph.completeBinaryTreeRoot h)),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let firstPos : Fin 3 → ℕ := fun i ↦ ((posFin i).min' (hpos_ne i)).val
  let lastPos : Fin 3 → ℕ := fun i ↦ ((posFin i).max' (hpos_ne i)).val
  obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) firstPos
    ⟨0, Finset.mem_univ 0⟩
  obtain ⟨b, _, hb_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) lastPos
    ⟨0, Finset.mem_univ 0⟩
  have hex_mid : ∃ mid : Fin 3, mid ≠ a ∧ mid ≠ b := by
    fin_cases a <;> fin_cases b <;>
      (first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
        exact ⟨2, by decide, by decide⟩)
  obtain ⟨mid, hmid_a, hmid_b⟩ := hex_mid
  -- Find a prefix `m : Fin (N + 1)` where `B` (at `T mid`) already achieves cut-rank `≥ W`.
  have hex_m : ∃ m : Fin (N + 1), W ≤ B.cutRank (emb mid ⁻¹' linearPrefix π m.val) := by
    by_contra hno
    push Not at hno
    -- If every prefix had cut-rank `< W`, restricting `π` to `T mid` would give `lrw(B) ≤ W - 1`!
    let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ π j ∈ Set.range (emb mid)
    let ord : Fin S.card ↪o Fin N := S.orderEmbOfFin rfl
    have hmem_ord : ∀ j : Fin S.card, π (ord j) ∈ Set.range (emb mid) := fun j ↦
      (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2
    let toB : Fin S.card → SimpleGraph.BinaryTreeVertex h := fun j ↦ (hmem_ord j).choose
    have htoB_spec : ∀ j, emb mid (toB j) = π (ord j) := fun j ↦ (hmem_ord j).choose_spec
    let σ : Fin S.card ≃ SimpleGraph.BinaryTreeVertex h := Equiv.ofBijective toB
      ⟨fun j₁ j₂ h ↦ ord.injective (π.injective (by rw [← htoB_spec j₁, ← htoB_spec j₂, h])),
       fun w ↦ by
         have hmem : π.symm (emb mid w) ∈ Set.range ord := by
           rw [Finset.range_orderEmbOfFin]; simp [S]
         obtain ⟨j, hj⟩ := hmem
         exact ⟨j, (emb mid).injective (by rw [htoB_spec j, hj, π.apply_symm_apply])⟩⟩
    have hltW : linearRankwidth B ≤ W - 1 := by
      rw [linearRankwidth_le_iff, hasLinearRankwidthLe_iff]
      refine ⟨S.card, σ, linearLayoutWidth_le_iff.mpr fun j ↦ ?_⟩
      by_cases hj : j.val < S.card
      · let idx : Fin (N + 1) := ⟨(ord ⟨j.val, hj⟩).val, Nat.lt_succ_of_lt (ord ⟨j.val, hj⟩).isLt⟩
        have hpre : linearPrefix σ j.val = emb mid ⁻¹' linearPrefix π idx.val := by
          ext w
          simp only [mem_linearPrefix_iff, Set.mem_preimage]
          have hfw : π.symm (emb mid w) = ord (σ.symm w) := by
            apply π.injective
            rw [π.apply_symm_apply, ← htoB_spec (σ.symm w)]
            exact congrArg (emb mid) (σ.apply_symm_apply w).symm
          rw [hfw]
          change (σ.symm w).val < j.val ↔ (ord (σ.symm w)).val < (ord ⟨j.val, hj⟩).val
          exact (ord.strictMono.lt_iff_lt (a := σ.symm w) (b := ⟨j.val, hj⟩)).symm
        rw [hpre]
        have := hno idx; omega
      · have huniv : linearPrefix σ j.val = Set.univ := by
          ext w; simp only [mem_linearPrefix_iff, Set.mem_univ, iff_true]
          have := (σ.symm w).isLt; omega
        rw [huniv, B.cutRank_univ]; omega
    omega
  obtain ⟨m, hmW⟩ := hex_m
  let P := linearPrefix π m.val
  -- Since `1 ≤ W ≤ B.cutRank (emb mid ⁻¹' P)`, both `P ∩ T mid` and `Pᶜ ∩ T mid` are nonempty!
  have hmid_in : ∃ x₁, emb mid x₁ ∈ P := by
    by_contra hemp
    push Not at hemp
    have h0 : emb mid ⁻¹' P = ∅ := Set.eq_empty_iff_forall_notMem.mpr hemp
    rw [h0, B.cutRank_empty] at hmW; omega
  have hmid_out : ∃ x₂, emb mid x₂ ∉ P := by
    by_contra hall
    push Not at hall
    have huniv : emb mid ⁻¹' P = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, B.cutRank_univ] at hmW; omega
  obtain ⟨x₁, hx₁P⟩ := hmid_in
  obtain ⟨x₂, hx₂P⟩ := hmid_out
  -- Consequently, the minimum vertex `ya ∈ T a` lies in `P`, and the maximum vertex `yb ∈ T b`
  -- lies in `Pᶜ`.
  have hxa_mem := Finset.min'_mem (posFin a) (hpos_ne a)
  rcases Finset.mem_image.mp hxa_mem with ⟨xa, _, hxa_eq⟩
  have hxb_mem := Finset.max'_mem (posFin b) (hpos_ne b)
  rcases Finset.mem_image.mp hxb_mem with ⟨xb, _, hxb_eq⟩
  have hyaP : emb a xa ∈ P := by
    rw [mem_linearPrefix_iff]
    have h1 : firstPos a ≤ firstPos mid := ha_min mid (Finset.mem_univ mid)
    have h2 : firstPos mid ≤ (π.symm (emb mid x₁)).val :=
      Finset.min'_le (posFin mid) (π.symm (emb mid x₁))
        (Finset.mem_image_of_mem _ (Finset.mem_univ x₁))
    have h3 : (π.symm (emb mid x₁)).val < m.val := (mem_linearPrefix_iff π m.val _).mp hx₁P
    have h4 : (π.symm (emb a xa)).val = firstPos a := congrArg Fin.val hxa_eq
    omega
  have hybP : emb b xb ∉ P := by
    rw [mem_linearPrefix_iff]
    have h1 : lastPos mid ≤ lastPos b := hb_max mid (Finset.mem_univ mid)
    have h2 : (π.symm (emb mid x₂)).val ≤ lastPos mid :=
      Finset.le_max' (posFin mid) (π.symm (emb mid x₂))
        (Finset.mem_image_of_mem _ (Finset.mem_univ x₂))
    have h3 : ¬ (π.symm (emb mid x₂)).val < m.val :=
      mt (mem_linearPrefix_iff π m.val _).mpr hx₂P
    have h4 : (π.symm (emb b xb)).val = lastPos b := congrArg Fin.val hxb_eq
    omega
  -- Since `emb a xa` and `emb b xb` both reach `root` inside `C mid`, there is a crossing edge
  -- `u ~ v` inside `C mid` with `u ∈ P` and `v ∉ P`.
  have hreach_ab : (G.induce (C mid)).Reachable
      ⟨emb a xa, hTj_sub_Ci hmid_a.symm ⟨xa, rfl⟩⟩
      ⟨emb b xb, hTj_sub_Ci hmid_b.symm ⟨xb, rfl⟩⟩ :=
    (hreach_root hmid_a.symm (emb a xa) ⟨xa, rfl⟩).trans
      (hreach_root hmid_b.symm (emb b xb) ⟨xb, rfl⟩).symm
  obtain ⟨u, huC, v, hvC, huv_adj, huP, hvP⟩ :=
    exists_crossing_edge_of_reachable (hTj_sub_Ci hmid_a.symm ⟨xa, rfl⟩)
      (hTj_sub_Ci hmid_b.symm ⟨xb, rfl⟩) hreach_ab hyaP hybP
  -- Embed `B ⊕g K_2` into `G` via `inl x ↦ emb mid x`, `inr 0 ↦ u`, `inr 1 ↦ v`.
  let K2 : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
  let fSum : (B ⊕g K2) ↪g G :=
    { toFun := Sum.elim (emb mid) (fun i : Fin 2 ↦ if i = 0 then u else v)
      inj' := fun s₁ s₂ h ↦ by
        rcases s₁ with x₁ | i₁ <;> rcases s₂ with x₂ | i₂
        · exact congrArg Sum.inl ((emb mid).injective h)
        · exfalso; fin_cases i₂
          · exact huC.1 ⟨x₁, h⟩
          · exact hvC.1 ⟨x₁, h⟩
        · exfalso; fin_cases i₁
          · exact huC.1 ⟨x₂, h.symm⟩
          · exact hvC.1 ⟨x₂, h.symm⟩
        · fin_cases i₁ <;> fin_cases i₂
          · rfl
          · exact (huv_adj.ne h).elim
          · exact (huv_adj.ne h.symm).elim
          · rfl
      map_rel_iff' := fun {s₁ s₂} ↦ by
        change G.Adj (Sum.elim (emb mid) (fun i : Fin 2 ↦ if i = 0 then u else v) s₁)
          (Sum.elim (emb mid) (fun i : Fin 2 ↦ if i = 0 then u else v) s₂) ↔ (B ⊕g K2).Adj s₁ s₂
        rcases s₁ with x₁ | i₁ <;> rcases s₂ with x₂ | i₂
        · simp
        · fin_cases i₂
          · simpa using hno_edge mid x₁ u huC
          · simpa using hno_edge mid x₁ v hvC
        · fin_cases i₁
          · simpa [SimpleGraph.adj_comm] using hno_edge mid x₂ u huC
          · simpa [SimpleGraph.adj_comm] using hno_edge mid x₂ v hvC
        · fin_cases i₁ <;> fin_cases i₂
          · simp [K2]
          · simp [K2, huv_adj]
          · simp [K2, huv_adj.symm]
          · simp [K2] }
  have hpre_sum : fSum ⁻¹' P =
      Sum.inl '' (emb mid ⁻¹' P) ∪ Sum.inr '' ({(0 : Fin 2)} : Set (Fin 2)) := by
    ext s
    change Sum.elim (emb mid) (fun i : Fin 2 ↦ if i = 0 then u else v) s ∈ P ↔ _
    rcases s with x | i
    · simp
    · fin_cases i
      · simp [huP]
      · simp [hvP]
  have hK2_rank : K2.cutRank ({(0 : Fin 2)} : Set (Fin 2)) = 1 := by
    rw [SimpleGraph.cutRank_def]
    exact SimpleGraph.cutRankOver_top_of_nonempty_of_ne_univ (ZMod 2)
      ⟨0, Set.mem_singleton 0⟩ (fun heq ↦ by
        have h1 : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) := by
          rw [heq]; exact Set.mem_univ 1
        simp at h1)
  have hcut_lb : W + 1 ≤ G.cutRank P := by
    have hmW' : W ≤ B.cutRank (emb mid ⁻¹' P) := hmW
    calc W + 1
        ≤ B.cutRank (emb mid ⁻¹' P) + K2.cutRank ({0} : Set (Fin 2)) := by
          rw [hK2_rank]; omega
      _ = (B ⊕g K2).cutRank (fSum ⁻¹' P) := by
          rw [hpre_sum, cutRank_sum_union]
      _ ≤ G.cutRank P := fSum.cutRank_preimage_le P
  exact hcut_lb.trans ((cutRank_linearPrefix_le_linearLayoutWidth G π m).trans hπ)

/-- **Linear rank-width of complete binary trees**: `h / 3 ≤ lrw(B_h)` for all `h : ℕ`. -/
theorem linearRankwidth_completeBinaryTreeGraph_ge (h : ℕ) :
    h / 3 ≤ linearRankwidth (SimpleGraph.completeBinaryTreeGraph h) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases hlt : h < 3
    · have h0 : h / 3 = 0 := Nat.div_eq_of_lt hlt
      omega
    · by_cases h3 : h = 3
      · subst h3
        exact one_le_linearRankwidth_completeBinaryTreeGraph (by omega)
      · have hge4 : 4 ≤ h := by omega
        have hstep := linearRankwidth_completeBinaryTreeGraph_add_three (h := h - 3) (by omega)
        have hsub : h - 3 + 3 = h := by omega
        rw [hsub] at hstep
        have hind := ih (h - 3) (by omega)
        omega

/-- **Lemma 4, Part 2**: `h / 3 ≤ lrw(Γ_{h,t})` for all `h` and `t ≥ 1`. -/
theorem linearRankwidth_blowupBinaryTree_ge (h t : ℕ) (ht : 1 ≤ t) :
    h / 3 ≤ linearRankwidth (blowupBinaryTree h t) := by
  let f : SimpleGraph.completeBinaryTreeGraph h ↪g blowupBinaryTree h t :=
    { toFun := fun v ↦ (v, ⟨0, ht⟩)
      inj' := fun _ _ h ↦ congrArg Prod.fst h
      map_rel_iff' := fun {u v} ↦ by
        change (blowupBinaryTree h t).Adj (u, ⟨0, ht⟩) (v, ⟨0, ht⟩) ↔ _
        simp [blowupBinaryTree_adj] }
  exact (linearRankwidth_completeBinaryTreeGraph_ge h).trans (Embedding.linearRankwidth_le f)

/-- **Lemma 4, Part 3**: `t - 1 ≤ tw(Γ_{h,t})` for all `h` and `t`. -/
theorem treewidth_blowupBinaryTree_ge (h t : ℕ) :
    t - 1 ≤ (blowupBinaryTree h t).treewidth := by
  let root := SimpleGraph.completeBinaryTreeRoot h
  let s : Finset (SimpleGraph.BinaryTreeVertex h × Fin t) :=
    Finset.univ.image fun i : Fin t ↦ (root, i)
  have hs_card : s.card = t := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_univ,
      Fintype.card_fin]
  have hs_clique : (blowupBinaryTree h t).IsClique (s : Set _) := by
    rintro x hx y hy hxy
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    exact blowupBinaryTree_adj.mpr (Or.inr ⟨rfl, hij⟩)
  have hle := (SimpleGraph.hasTreewidthLe_treewidth (blowupBinaryTree h t)).card_le_of_isClique
    hs_clique
  rw [hs_card] at hle
  omega

/-- **Lemma 4 (`lem:blowup-widths`)**: for all `h` and `t ≥ 1`, the clique blow-up
`Γ_{h,t} = B_h[K_t]` simultaneously satisfies:
* `rw(Γ_{h,t}) ≤ 1` (`O(1)`),
* `h / 3 ≤ lrw(Γ_{h,t})` (`Ω(h)`), and
* `t - 1 ≤ tw(Γ_{h,t})`. -/
theorem blowupBinaryTree_widths (h t : ℕ) (ht : 1 ≤ t) :
    (blowupBinaryTree h t).rankwidth ≤ 1 ∧
    h / 3 ≤ linearRankwidth (blowupBinaryTree h t) ∧
    t - 1 ≤ (blowupBinaryTree h t).treewidth :=
  ⟨rankwidth_blowupBinaryTree_le_one h t,
    linearRankwidth_blowupBinaryTree_ge h t ht,
    treewidth_blowupBinaryTree_ge h t⟩

end BlowupBinaryTree

/-! ### 4. Corollary 2 (`cor:separating-family`): Separating Circuit Family `C_{h,t}` -/

section SeparatingFamily

/-- Explicit `{H, CZ}` circuit family `C_{h,t}` realizing `Γ_{h,t} = B_h[K_t]` as its SOP
variable graph (Corollary 2, `cor:separating-family`). -/
noncomputable def separatingCircuit (r h t : ℕ) :
    HDiagCZCircuit r (Fintype.card (SimpleGraph.BinaryTreeVertex h × Fin t)) :=
  realizeCircuit r (blowupBinaryTree h t)

/-- **Corollary 2 (`cor:separating-family`)**: for every `h` and `t ≥ 1` (and every modulus `r`),
the explicit `{H, CZ}` circuit `C_{h,t} = separatingCircuit r h t` satisfies:
* `C_{h,t}` is over `{H, CZ}`,
* `G_{C_{h,t}} ≃g Γ_{h,t}`,
* `rw(G_{C_{h,t}}) ≤ 1` (`O(1)`),
* `h / 3 ≤ lrw(G_{C_{h,t}})` (`Ω(h)`), and
* `t - 1 ≤ cc(N_{C_{h,t}})` (`Ω(t)`), via Lemma 1 (`tw(G_C) ≤ cc(N_C)`). -/
theorem separatingCircuit_widths (r h t : ℕ) (ht : 1 ≤ t) :
    (separatingCircuit r h t).IsHCZ ∧
    Nonempty (sopVariableGraph (separatingCircuit r h t) ≃g blowupBinaryTree h t) ∧
    (sopVariableGraph (separatingCircuit r h t)).rankwidth ≤ 1 ∧
    h / 3 ≤ linearRankwidth (sopVariableGraph (separatingCircuit r h t)) ∧
    t - 1 ≤ contractionComplexity (separatingCircuit r h t) := by
  let e := realizeCircuit_sopVariableGraph_iso r (blowupBinaryTree h t)
  obtain ⟨hrw, hlrw, htw⟩ := blowupBinaryTree_widths h t ht
  refine ⟨realizeCircuit_isHCZ r (blowupBinaryTree h t), ⟨e⟩, ?_, ?_, ?_⟩
  · dsimp only [separatingCircuit]; rwa [e.rankwidth_eq]
  · dsimp only [separatingCircuit]; rwa [iso_linearRankwidth_eq e]
  · calc t - 1
        ≤ (blowupBinaryTree h t).treewidth := htw
      _ = (sopVariableGraph (separatingCircuit r h t)).treewidth := e.treewidth_eq.symm
      _ ≤ contractionComplexity (separatingCircuit r h t) :=
          treewidth_sopVariableGraph_le_contractionComplexity (separatingCircuit r h t)

end SeparatingFamily

end Papers.arxiv_2605_29944

end
