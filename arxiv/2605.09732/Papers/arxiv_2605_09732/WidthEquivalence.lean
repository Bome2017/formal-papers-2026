module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateus de Oliveira Oliveira, Sam Urmian,
   "TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving",
   arXiv:2605.09732 (v1), https://arxiv.org/abs/2605.09732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2605_09732.ITDSemantics

import PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp
import PaperLib.Combinatorics.GraphMinor.TreeAttachment

/-!
# Equivalence of ITD/IPD Width with Treewidth and Pathwidth

This file proves the equivalence between $k$-instructive tree/path decompositions
($\mathrm{ITD}_k$ / $\mathrm{IPD}_k$) and standard treewidth/pathwidth bounds $\le k$ on finite
simple graphs, together with concrete width computations and PACE tree decompositions for the
diamond graph and the $5$-vertex path graph $P_5$ from `arXiv:2605.09732v1`.

## Main declarations

* `Papers.«arxiv-2605.09732».activeVertSet`: the active vertex bag
  $\ell_\tau(B(\tau)) \subseteq V_{\mathrm{curr}}(\tau)$ at the root of an ITD term $\tau$.
* `Papers.«arxiv-2605.09732».IsValidITD.hasTreewidthLe_itdGraph`,
  `Papers.«arxiv-2605.09732».IsValidITD.treewidth_itdGraph_le`,
  `Papers.«arxiv-2605.09732».IsValidIPD.hasPathwidthLe_itdGraph`,
  `Papers.«arxiv-2605.09732».IsValidIPD.pathwidth_itdGraph_le`: forward direction from valid
  $\mathrm{ITD}_k$ and $\mathrm{IPD}_k$ terms to treewidth and pathwidth bounds $\le k$.
* `Papers.«arxiv-2605.09732».ConstructibleITD`,
  `Papers.«arxiv-2605.09732».constructibleITD_empty`,
  `Papers.«arxiv-2605.09732».constructibleITD_forget`,
  `Papers.«arxiv-2605.09732».constructibleITD_introduce`,
  `Papers.«arxiv-2605.09732».constructibleITD_join`: modular inductive constructibility relation
  for bottom-up synthesis of valid $\mathrm{ITD}_k$ and $\mathrm{IPD}_k$ terms from tree and path
  decompositions.
* `Papers.«arxiv-2605.09732».hasTreewidthLe_iff_exists_isValidITD`,
  `Papers.«arxiv-2605.09732».treewidth_le_iff_exists_isValidITD`,
  `Papers.«arxiv-2605.09732».hasPathwidthLe_iff_exists_isValidIPD`,
  `Papers.«arxiv-2605.09732».pathwidth_le_iff_exists_isValidIPD`: equivalence between
  $\mathrm{tw}(G) \le k$ (resp. $\mathrm{pw}(G) \le k$) and the existence of a valid
  $\tau \in \mathrm{ITD}_k$ (resp. $\tau \in \mathrm{IPD}_k$) with $G(\tau) \cong G$.
* `Papers.«arxiv-2605.09732».diamondTD`,
  `Papers.«arxiv-2605.09732».isTreeDecompositionOfWidthLe_diamondTD`,
  `Papers.«arxiv-2605.09732».isPathDecompositionOfWidthLe_diamondTD`,
  `Papers.«arxiv-2605.09732».treewidth_diamondGraph`,
  `Papers.«arxiv-2605.09732».pathwidth_diamondGraph`: the 2-bag PACE decomposition and exact
  treewidth and pathwidth ($\mathrm{tw} = \mathrm{pw} = 2$) of `SimpleGraph.diamondGraph`.
* `Papers.«arxiv-2605.09732».path5TD`,
  `Papers.«arxiv-2605.09732».isTreeDecompositionOfWidthLe_path5TD`: the 4-bag width-2 PACE tree
  decomposition of $P_5$ over `SimpleGraph.starGraph (1 : Fin 4)`.

## Source correspondence

* Section 2, Theorem 2.2 (`\label{thm:itd-ipd-width}`):
  `hasTreewidthLe_iff_exists_isValidITD`, `treewidth_le_iff_exists_isValidITD`,
  `hasPathwidthLe_iff_exists_isValidIPD`, `pathwidth_le_iff_exists_isValidIPD`.
* Section 3.2.1 (`\label{usage:model checking option one}`, `diamond.td`):
  `diamondTD`, `isTreeDecompositionOfWidthLe_diamondTD`, `isPathDecompositionOfWidthLe_diamondTD`,
  `treewidth_diamondGraph`, `pathwidth_diamondGraph`.
* Appendix A.1–A.2 (`\label{appendix:graph_file}`, `\label{appendix:decomposition_file}`):
  `path5TD`, `isTreeDecompositionOfWidthLe_path5TD`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09732

/-! ### 1. Active Vertex Bag and Forward Width Bounds -/

/-- The set of currently active vertices $\ell_\tau(B(\tau)) \subseteq V_{\mathrm{curr}}(\tau)$ at
the root of an instruction term $\tau$. -/
def activeVertSet {k : ℕ} (τ : ITDTerm k) : Set (ITDVert τ) :=
  { x | ∃ u : Fin (k + 1), labelMap τ u = some x }

/-- Definitional unfolding of `activeVertSet`. -/
theorem activeVertSet_def {k : ℕ} (τ : ITDTerm k) :
    activeVertSet τ = { x | ∃ u : Fin (k + 1), labelMap τ u = some x } := rfl

/-- Membership characterization for `activeVertSet`. -/
@[simp, grind =]
theorem mem_activeVertSet_iff {k : ℕ} (τ : ITDTerm k) (x : ITDVert τ) :
    x ∈ activeVertSet τ ↔ ∃ u : Fin (k + 1), labelMap τ u = some x := Iff.rfl

/-- The active vertex bag `activeVertSet τ` is always finite. -/
theorem finite_activeVertSet {k : ℕ} (τ : ITDTerm k) :
    (activeVertSet τ).Finite := Set.toFinite _

/-- At every node of an instruction tree over $\Sigma_k$, the active vertex bag has size at most
$k + 1$. -/
theorem ncard_activeVertSet_le {k : ℕ} (τ : ITDTerm k) :
    (activeVertSet τ).ncard ≤ k + 1 := by
  classical
  let f : ITDVert τ → Fin (k + 1) := fun x =>
    if h : ∃ u : Fin (k + 1), labelMap τ u = some x then Classical.choose h else 0
  have hinj : Set.InjOn f (activeVertSet τ) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    have h₁ : labelMap τ (f x₁) = some x₁ := by
      dsimp only [f]; split_ifs with h
      · exact Classical.choose_spec h
      · exact False.elim (h hx₁)
    have h₂ : labelMap τ (f x₂) = some x₂ := by
      dsimp only [f]; split_ifs with h
      · exact Classical.choose_spec h
      · exact False.elim (h hx₂)
    rw [hfeq, h₂] at h₁
    exact Option.some.inj h₁.symm
  simpa using Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hinj Set.finite_univ

@[simp]
theorem activeVertSet_leaf {k : ℕ} :
    activeVertSet (.leaf : ITDTerm k) = ∅ := by
  ext x; exact Empty.elim x

@[simp]
theorem activeVertSet_introEdge {k : ℕ} (u v : Fin (k + 1)) (t : ITDTerm k) :
    activeVertSet (.introEdge u v t) = activeVertSet t := rfl

theorem activeVertSet_forgetVertex_subset {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    activeVertSet (.forgetVertex u t) ⊆ activeVertSet t := by
  rintro x ⟨w, hw⟩
  have h1 : labelMap (.forgetVertex u t) w = if w = u then none else labelMap t w :=
    labelMap_forgetVertex u t w
  rw [h1] at hw
  by_cases hwu : w = u
  · simp [hwu] at hw
  · simp only [hwu, ↓reduceIte] at hw; exact ⟨w, hw⟩

theorem none_mem_activeVertSet_introVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k) :
    (none : ITDVert (.introVertex u t)) ∈ activeVertSet (.introVertex u t) :=
  ⟨u, by simp; rfl⟩

theorem mem_activeVertSet_of_some_mem_introVertex {k : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    {x : ITDVert t}
    (hx : (some x : ITDVert (.introVertex u t)) ∈ activeVertSet (.introVertex u t)) :
    x ∈ activeVertSet t := by
  rcases hx with ⟨w, hw⟩
  have h1 : labelMap (.introVertex u t) w =
      if w = u then some none else (labelMap t w).map Option.some :=
    labelMap_introVertex u t w
  rw [h1] at hw
  split_ifs at hw with hwu
  · cases hw
  · rcases Option.map_eq_some_iff.mp hw with ⟨y, hy, hsome⟩
    cases hsome; exact ⟨w, hy⟩

theorem activeVertSet_join_eq_image_inlJoin {k : ℕ} (t₁ t₂ : ITDTerm k) :
    activeVertSet (.join t₁ t₂) = inlJoin t₁ t₂ '' activeVertSet t₁ := by
  ext z
  simp only [mem_activeVertSet_iff, labelMap_join_inl, Option.map_eq_some_iff, Set.mem_image]
  exact ⟨fun ⟨u, x, hu, hxz⟩ => ⟨x, ⟨u, hu⟩, hxz⟩,
    fun ⟨x, ⟨u, hu⟩, hxz⟩ => ⟨u, x, hu, hxz⟩⟩

theorem activeVertSet_join_eq_image_inrJoin {k : ℕ} (t₁ t₂ : ITDTerm k)
    (hbag : activeBag t₁ = activeBag t₂) :
    activeVertSet (.join t₁ t₂) = inrJoin t₁ t₂ '' activeVertSet t₂ := by
  ext z
  simp only [mem_activeVertSet_iff, labelMap_join_inr t₁ t₂ hbag, Option.map_eq_some_iff,
    Set.mem_image]
  exact ⟨fun ⟨u, y, hu, hyz⟩ => ⟨y, ⟨u, hu⟩, hyz⟩,
    fun ⟨y, ⟨u, hu⟩, hyz⟩ => ⟨u, y, hu, hyz⟩⟩

private theorem isTreeDecompositionOfWidthLe_liftAppendRoot {V₀ V I : Type*}
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V₀} {r : I} {k : ℕ}
    (hTD : G₀.IsTreeDecompositionOfWidthLe T X k)
    (ι : V₀ → V) (hι : Function.Injective ι) (B : Set V)
    (hBfin : B.Finite) (hBcard : B.ncard ≤ k + 1)
    (hcov : ∀ v : V, v ∈ Set.range ι ∨ v ∈ B)
    (hadj : ∀ ⦃a b : V⦄, G.Adj a b →
      (∃ x y : V₀, ι x = a ∧ ι y = b ∧ G₀.Adj x y) ∨ (a ∈ B ∧ b ∈ B))
    (hinter : ∀ x : V₀, ι x ∈ B → x ∈ X r) :
    G.IsTreeDecompositionOfWidthLe
      (SimpleGraph.attachTree T (⊥ : SimpleGraph Unit) r ())
      (Sum.elim (fun i => ι '' X i) (fun _ => B)) k := by
  let Y : I ⊕ Unit → Set V := Sum.elim (fun i => ι '' X i) (fun _ => B)
  refine ⟨⟨SimpleGraph.isTree_attachTree hTD.1.isTree SimpleGraph.IsTree.of_subsingleton r (),
    ?_, ?_, ?_⟩, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hcov v with ⟨x, rfl⟩ | hvB
    · rcases hTD.1.exists_mem_of_vertex x with ⟨i, hi⟩; exact ⟨.inl i, x, hi, rfl⟩
    · exact ⟨.inr (), hvB⟩
  · intro a b hab
    rcases hadj hab with ⟨x, y, rfl, rfl, hxy⟩ | ⟨ha, hb⟩
    · rcases hTD.1.exists_bag_of_adj hxy with ⟨i, hx, hy⟩
      exact ⟨.inl i, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    · exact ⟨.inr (), ha, hb⟩
  · intro v
    rw [SimpleGraph.preconnected_induce_attachTree_iff]
    refine ⟨?_, SimpleGraph.Preconnected.of_subsingleton, ?_⟩
    · by_cases hv : ∃ x : V₀, ι x = v
      · rcases hv with ⟨x, rfl⟩
        have hset : Sum.inl ⁻¹' {s : I ⊕ Unit | ι x ∈ Y s} = {i : I | x ∈ X i} := by
          ext i; simp [Y, hι.eq_iff]
        rw [hset]; exact hTD.1.preconnected_fiber x
      · have hset : Sum.inl ⁻¹' {s : I ⊕ Unit | v ∈ Y s} = ∅ := by
          ext i
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, Sum.elim_inl, Set.mem_image,
            Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          exact fun x _ hxv => hv ⟨x, hxv⟩
        rw [hset]; exact SimpleGraph.Preconnected.of_subsingleton
    · rintro ⟨_, x, _, rfl⟩ ⟨⟨⟩, hvB⟩
      exact ⟨⟨x, hinter x hvB, rfl⟩, hvB⟩
  · rintro (i | ⟨⟩)
    · exact ⟨(hTD.2 i).1.image ι, (Set.ncard_image_of_injective _ hι).symm ▸ (hTD.2 i).2⟩
    · exact ⟨hBfin, hBcard⟩

private theorem isPathDecompositionOfWidthLe_liftAppendBag {V₀ V : Type*}
    {G₀ : SimpleGraph V₀} {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V₀} {k : ℕ}
    (hm : 1 ≤ m) (hPD : G₀.IsPathDecompositionOfWidthLe X k)
    (ι : V₀ → V) (hι : Function.Injective ι) (B : Set V)
    (hBfin : B.Finite) (hBcard : B.ncard ≤ k + 1)
    (hcov : ∀ v : V, v ∈ Set.range ι ∨ v ∈ B)
    (hadj : ∀ ⦃a b : V⦄, G.Adj a b →
      (∃ x y : V₀, ι x = a ∧ ι y = b ∧ G₀.Adj x y) ∨ (a ∈ B ∧ b ∈ B))
    (hinter : ∀ x : V₀, ι x ∈ B →
      x ∈ X ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩) :
    G.IsPathDecompositionOfWidthLe (Fin.snoc (fun i => ι '' X i) B) k := by
  let r : Fin m := ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  let X_lift : Fin m → Set V := fun i => ι '' X i
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases hcov v with ⟨x, rfl⟩ | hvB
    · rcases hPD.1.exists_mem_of_vertex x with ⟨i, hi⟩
      exact ⟨i.castSucc, by simpa [Fin.snoc_castSucc, X_lift] using ⟨x, hi, rfl⟩⟩
    · exact ⟨Fin.last m, by simpa [Fin.snoc_last] using hvB⟩
  · intro a b hab
    rcases hadj hab with ⟨x, y, rfl, rfl, hxy⟩ | ⟨ha, hb⟩
    · rcases hPD.1.exists_bag_of_adj hxy with ⟨i, hx, hy⟩
      exact ⟨i.castSucc,
        by simpa [Fin.snoc_castSucc, X_lift] using ⟨x, hx, rfl⟩,
        by simpa [Fin.snoc_castSucc, X_lift] using ⟨y, hy, rfl⟩⟩
    · exact ⟨Fin.last m, by simpa [Fin.snoc_last] using ha, by simpa [Fin.snoc_last] using hb⟩
  · intro i j l hij hjl v ⟨hvi, hvl⟩
    induction l using Fin.lastCases with
    | last =>
        induction j using Fin.lastCases with
        | last => exact hvl
        | cast j₀ =>
            induction i using Fin.lastCases with
            | last =>
                have hval := Fin.le_def.mp hij
                simp only [Fin.val_last, Fin.val_castSucc] at hval; omega
            | cast i₀ =>
                simp only [Fin.snoc_castSucc, Fin.snoc_last] at hvi hvl ⊢
                rcases hvi with ⟨x, hxi, rfl⟩
                have hij₀ : i₀ ≤ j₀ := Fin.le_def.mpr (by
                  simpa [Fin.val_castSucc] using Fin.le_def.mp hij)
                have hj₀r : j₀ ≤ r := Fin.le_def.mpr (by have := j₀.isLt; dsimp [r]; omega)
                exact ⟨x, hPD.1.inter_subset_of_le hij₀ hj₀r ⟨hxi, hinter x hvl⟩, rfl⟩
    | cast l₀ =>
        induction j using Fin.lastCases with
        | last =>
            have hval := Fin.le_def.mp hjl
            simp only [Fin.val_last, Fin.val_castSucc] at hval; omega
        | cast j₀ =>
            induction i using Fin.lastCases with
            | last =>
                have hval := Fin.le_def.mp hij
                simp only [Fin.val_last, Fin.val_castSucc] at hval; omega
            | cast i₀ =>
                simp only [Fin.snoc_castSucc] at hvi hvl ⊢
                rcases hvi with ⟨x₁, hxi, rfl⟩
                rcases hvl with ⟨x₂, hxl, heq⟩
                have hx12 : x₁ = x₂ := hι heq.symm; subst hx12
                have hij₀ : i₀ ≤ j₀ := Fin.le_def.mpr (by
                  simpa [Fin.val_castSucc] using Fin.le_def.mp hij)
                have hjl₀ : j₀ ≤ l₀ := Fin.le_def.mpr (by
                  simpa [Fin.val_castSucc] using Fin.le_def.mp hjl)
                exact ⟨x₁, hPD.1.inter_subset_of_le hij₀ hjl₀ ⟨hxi, hxl⟩, rfl⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using ⟨hBfin, hBcard⟩
    | cast i₀ =>
        simpa [Fin.snoc_castSucc, X_lift] using
          ⟨(hPD.2 i₀).1.image ι, (Set.ncard_image_of_injective _ hι).symm ▸ (hPD.2 i₀).2⟩

private theorem exists_treeDecomposition_itdGraph {k : ℕ} :
    ∀ (τ : ITDTerm k), IsValidITD τ →
      ∃ (I : Type) (_ : Finite I) (T : SimpleGraph I) (X : I → Set (ITDVert τ)) (r : I),
        (itdGraph τ).IsTreeDecompositionOfWidthLe T X k ∧ X r = activeVertSet τ
  | .leaf, _ =>
      ⟨Unit, inferInstance, ⊥, fun _ => ∅, (),
        ⟨⟨SimpleGraph.IsTree.of_subsingleton, by ext x; exact Empty.elim x,
          fun u => Empty.elim u, fun v => Empty.elim v⟩,
          fun _ => ⟨Set.finite_empty, by simp⟩⟩,
        activeVertSet_leaf.symm⟩
  | .introVertex u t, ⟨_, hvalid⟩ => by
      rcases exists_treeDecomposition_itdGraph t hvalid with ⟨I, _, T, X, r, hTD, hXr⟩
      let ι : ITDVert t → ITDVert (.introVertex u t) := Option.some
      have hTD' := isTreeDecompositionOfWidthLe_liftAppendRoot
        (G := itdGraph (.introVertex u t)) hTD ι (Option.some_injective _)
        (activeVertSet (.introVertex u t)) (finite_activeVertSet _) (ncard_activeVertSet_le _)
        (fun z => by
          rcases z with _ | x
          · exact Or.inr (none_mem_activeVertSet_introVertex u t)
          · exact Or.inl ⟨x, rfl⟩)
        (fun a b hab => by
          rcases (itdGraph_introVertex_adj u t a b).mp hab with ⟨x, y, rfl, rfl, hxy⟩
          exact Or.inl ⟨x, y, rfl, rfl, hxy⟩)
        (fun x hx => hXr.symm ▸ mem_activeVertSet_of_some_mem_introVertex u t hx)
      exact ⟨I ⊕ Unit, inferInstance, SimpleGraph.attachTree T (⊥ : SimpleGraph Unit) r (),
        Sum.elim (fun i => ι '' X i) (fun _ => activeVertSet (.introVertex u t)),
        .inr (), hTD', rfl⟩
  | .forgetVertex u t, ⟨_, hvalid⟩ => by
      rcases exists_treeDecomposition_itdGraph t hvalid with ⟨I, _, T, X, r, hTD, hXr⟩
      let ι : ITDVert t → ITDVert (.forgetVertex u t) := id
      have hTD' := isTreeDecompositionOfWidthLe_liftAppendRoot
        (G := itdGraph (.forgetVertex u t)) hTD ι Function.injective_id
        (activeVertSet (.forgetVertex u t)) (finite_activeVertSet _) (ncard_activeVertSet_le _)
        (fun z => Or.inl ⟨z, rfl⟩)
        (fun a b hab => Or.inl ⟨a, b, rfl, rfl, hab⟩)
        (fun x hx => hXr.symm ▸ activeVertSet_forgetVertex_subset u t hx)
      exact ⟨I ⊕ Unit, inferInstance, SimpleGraph.attachTree T (⊥ : SimpleGraph Unit) r (),
        Sum.elim (fun i => ι '' X i) (fun _ => activeVertSet (.forgetVertex u t)),
        .inr (), hTD', rfl⟩
  | .introEdge u v t, ⟨_, _, _, hvalid⟩ => by
      rcases exists_treeDecomposition_itdGraph t hvalid with ⟨I, hfinI, T, X, r, hTD, hXr⟩
      refine ⟨I, hfinI, T, X, r, ⟨⟨hTD.1.isTree, hTD.1.iUnion_eq_univ, ?_,
        hTD.1.preconnected_fiber⟩, hTD.2⟩, hXr⟩
      intro a b hab
      rcases (itdGraph_introEdge_adj u v t a b).mp hab with hadj | ⟨x, y, hxu, hyv, _, hxy⟩
      · exact hTD.1.exists_bag_of_adj hadj
      · have hx : x ∈ X r := hXr.symm ▸ ⟨u, hxu⟩
        have hy : y ∈ X r := hXr.symm ▸ ⟨v, hyv⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨r, hx, hy⟩
        · exact ⟨r, hy, hx⟩
  | .join t₁ t₂, ⟨_, hvalid₁, hvalid₂⟩ => by
      rcases exists_treeDecomposition_itdGraph t₁ hvalid₁ with ⟨I₁, _, T₁, X₁, r₁, hTD₁, hXr₁⟩
      rcases exists_treeDecomposition_itdGraph t₂ hvalid₂ with ⟨I₂, _, T₂, X₂, r₂, hTD₂, hXr₂⟩
      let X : I₁ ⊕ I₂ → Set (ITDVert (.join t₁ t₂)) :=
        Sum.elim (fun i => inlJoin t₁ t₂ '' X₁ i) (fun j => inrJoin t₁ t₂ '' X₂ j)
      refine ⟨I₁ ⊕ I₂, inferInstance, SimpleGraph.attachTree T₁ T₂ r₁ r₂, X, .inl r₁,
        ⟨⟨SimpleGraph.isTree_attachTree hTD₁.1.isTree hTD₂.1.isTree r₁ r₂, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hz : z ∈ Set.range (inlJoin t₁ t₂) ∪ Set.range (inrJoin t₁ t₂) := by
          rw [range_inlJoin_union_range_inrJoin]; exact Set.mem_univ z
        rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · rcases hTD₁.1.exists_mem_of_vertex x with ⟨i, hi⟩; exact ⟨.inl i, x, hi, rfl⟩
        · rcases hTD₂.1.exists_mem_of_vertex y with ⟨j, hj⟩; exact ⟨.inr j, y, hj, rfl⟩
      · intro a b hab
        rcases (itdGraph_join_adj t₁ t₂ a b).mp hab with
          ⟨x₁, y₁, rfl, rfl, h₁⟩ | ⟨x₂, y₂, rfl, rfl, h₂⟩
        · rcases hTD₁.1.exists_bag_of_adj h₁ with ⟨i, hx, hy⟩
          exact ⟨.inl i, ⟨x₁, hx, rfl⟩, ⟨y₁, hy, rfl⟩⟩
        · rcases hTD₂.1.exists_bag_of_adj h₂ with ⟨j, hx, hy⟩
          exact ⟨.inr j, ⟨x₂, hx, rfl⟩, ⟨y₂, hy, rfl⟩⟩
      · intro z
        rw [SimpleGraph.preconnected_induce_attachTree_iff]
        refine ⟨?_, ?_, ?_⟩
        · by_cases hz₁ : ∃ x : ITDVert t₁, inlJoin t₁ t₂ x = z
          · rcases hz₁ with ⟨x, rfl⟩
            have hset : Sum.inl ⁻¹' {s : I₁ ⊕ I₂ | inlJoin t₁ t₂ x ∈ X s} =
                {i : I₁ | x ∈ X₁ i} := by
              ext i; simp [X, (inlJoin_injective t₁ t₂).eq_iff]
            rw [hset]; exact hTD₁.1.preconnected_fiber x
          · have hset : Sum.inl ⁻¹' {s : I₁ ⊕ I₂ | z ∈ X s} = ∅ := by
              ext i
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, X, Sum.elim_inl, Set.mem_image,
                Set.mem_empty_iff_false, iff_false, not_exists, not_and]
              exact fun x _ hxz => hz₁ ⟨x, hxz⟩
            rw [hset]; exact SimpleGraph.Preconnected.of_subsingleton
        · by_cases hz₂ : ∃ y : ITDVert t₂, inrJoin t₁ t₂ y = z
          · rcases hz₂ with ⟨y, rfl⟩
            have hset : Sum.inr ⁻¹' {s : I₁ ⊕ I₂ | inrJoin t₁ t₂ y ∈ X s} =
                {j : I₂ | y ∈ X₂ j} := by
              ext j; simp [X, (inrJoin_injective t₁ t₂).eq_iff]
            rw [hset]; exact hTD₂.1.preconnected_fiber y
          · have hset : Sum.inr ⁻¹' {s : I₁ ⊕ I₂ | z ∈ X s} = ∅ := by
              ext j
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, X, Sum.elim_inr, Set.mem_image,
                Set.mem_empty_iff_false, iff_false, not_exists, not_and]
              exact fun y _ hyz => hz₂ ⟨y, hyz⟩
            rw [hset]; exact SimpleGraph.Preconnected.of_subsingleton
        · rintro ⟨_, x, _, rfl⟩ ⟨_, y, _, hyx⟩
          rcases (inlJoin_eq_inrJoin_iff t₁ t₂ x y).mp hyx.symm with ⟨u, hxu, hyu⟩
          exact ⟨⟨x, hXr₁.symm ▸ ⟨u, hxu⟩, rfl⟩, ⟨y, hXr₂.symm ▸ ⟨u, hyu⟩, hyx⟩⟩
      · rintro (i | j)
        · exact ⟨(hTD₁.2 i).1.image (inlJoin t₁ t₂),
            (Set.ncard_image_of_injective _ (inlJoin_injective t₁ t₂)).symm ▸ (hTD₁.2 i).2⟩
        · exact ⟨(hTD₂.2 j).1.image (inrJoin t₁ t₂),
            (Set.ncard_image_of_injective _ (inrJoin_injective t₁ t₂)).symm ▸ (hTD₂.2 j).2⟩
      · dsimp [X]; rw [hXr₁, activeVertSet_join_eq_image_inlJoin]

private theorem exists_pathDecomposition_itdGraph {k : ℕ} (τ : ITDTerm k) (h : IsValidIPD τ) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (X : Fin m → Set (ITDVert τ)),
      (itdGraph τ).IsPathDecompositionOfWidthLe X k ∧
        X ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = activeVertSet τ := by
  induction τ with
  | leaf =>
      exact ⟨1, le_rfl, fun _ => ∅,
        ⟨⟨le_rfl, by ext x; exact Empty.elim x, fun u => Empty.elim u,
          fun _ _ _ _ _ x => Empty.elim x⟩,
          fun _ => ⟨Set.finite_empty, by simp⟩⟩,
        activeVertSet_leaf.symm⟩
  | introVertex u t ih =>
      obtain ⟨_, hvalid⟩ := (isValidIPD_introVertex_iff u t).mp h
      rcases ih hvalid with ⟨m, hm, X, hPD, hXr⟩
      let ι : ITDVert t → ITDVert (.introVertex u t) := Option.some
      have hPD' := isPathDecompositionOfWidthLe_liftAppendBag
        (G := itdGraph (.introVertex u t)) hm hPD ι (Option.some_injective _)
        (activeVertSet (.introVertex u t)) (finite_activeVertSet _) (ncard_activeVertSet_le _)
        (fun z => by
          rcases z with _ | x
          · exact Or.inr (none_mem_activeVertSet_introVertex u t)
          · exact Or.inl ⟨x, rfl⟩)
        (fun a b hab => by
          rcases (itdGraph_introVertex_adj u t a b).mp hab with ⟨x, y, rfl, rfl, hxy⟩
          exact Or.inl ⟨x, y, rfl, rfl, hxy⟩)
        (fun x hx => hXr.symm ▸ mem_activeVertSet_of_some_mem_introVertex u t hx)
      refine ⟨m + 1, by omega,
        Fin.snoc (fun i => ι '' X i) (activeVertSet (.introVertex u t)), hPD', ?_⟩
      have hlast : (⟨m + 1 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin (m + 1)) =
          Fin.last m := by ext; simp
      rw [hlast, Fin.snoc_last]
  | forgetVertex u t ih =>
      obtain ⟨_, hvalid⟩ := (isValidIPD_forgetVertex_iff u t).mp h
      rcases ih hvalid with ⟨m, hm, X, hPD, hXr⟩
      let ι : ITDVert t → ITDVert (.forgetVertex u t) := id
      have hPD' := isPathDecompositionOfWidthLe_liftAppendBag
        (G := itdGraph (.forgetVertex u t)) hm hPD ι Function.injective_id
        (activeVertSet (.forgetVertex u t)) (finite_activeVertSet _) (ncard_activeVertSet_le _)
        (fun z => Or.inl ⟨z, rfl⟩)
        (fun a b hab => Or.inl ⟨a, b, rfl, rfl, hab⟩)
        (fun x hx => hXr.symm ▸ activeVertSet_forgetVertex_subset u t hx)
      refine ⟨m + 1, by omega,
        Fin.snoc (fun i => ι '' X i) (activeVertSet (.forgetVertex u t)), hPD', ?_⟩
      have hlast : (⟨m + 1 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ : Fin (m + 1)) =
          Fin.last m := by ext; simp
      rw [hlast, Fin.snoc_last]
  | introEdge u v t ih =>
      obtain ⟨_, _, _, hvalid⟩ := (isValidIPD_introEdge_iff u v t).mp h
      rcases ih hvalid with ⟨m, hm, X, hPD, hXr⟩
      let r : Fin m := ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩
      refine ⟨m, hm, X, ⟨⟨hPD.1.one_le, hPD.1.iUnion_eq_univ, ?_,
        fun _ _ _ hij hjl => hPD.1.inter_subset_of_le hij hjl⟩, hPD.2⟩, hXr⟩
      intro a b hab
      rcases (itdGraph_introEdge_adj u v t a b).mp hab with hadj | ⟨x, y, hxu, hyv, _, hxy⟩
      · exact hPD.1.exists_bag_of_adj hadj
      · have hx : x ∈ X r := hXr.symm ▸ ⟨u, hxu⟩
        have hy : y ∈ X r := hXr.symm ▸ ⟨v, hyv⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨r, hx, hy⟩
        · exact ⟨r, hy, hx⟩
  | join t₁ t₂ _ _ => exact False.elim (not_isValidIPD_join t₁ t₂ h)

/-- Every valid $k$-instructive tree decomposition $\tau \in \mathrm{ITD}_k$ evaluates to a simple
graph $G(\tau)$ of treewidth at most $k$. -/
theorem IsValidITD.hasTreewidthLe_itdGraph {k : ℕ} {τ : ITDTerm k} (h : IsValidITD τ) :
    (itdGraph τ).HasTreewidthLe k := by
  rcases exists_treeDecomposition_itdGraph τ h with ⟨I, _, T, X, _, hTD, _⟩
  exact SimpleGraph.HasTreewidthLe.of_finite hTD

/-- For every valid $k$-instructive tree decomposition $\tau \in \mathrm{ITD}_k$,
$\mathrm{tw}(G(\tau)) \le k$. -/
theorem IsValidITD.treewidth_itdGraph_le {k : ℕ} {τ : ITDTerm k} (h : IsValidITD τ) :
    (itdGraph τ).treewidth ≤ k :=
  SimpleGraph.treewidth_le_iff.mpr h.hasTreewidthLe_itdGraph

/-- Every valid $k$-instructive path decomposition $\tau \in \mathrm{IPD}_k$ evaluates to a simple
graph $G(\tau)$ of pathwidth at most $k$. -/
theorem IsValidIPD.hasPathwidthLe_itdGraph {k : ℕ} {τ : ITDTerm k} (h : IsValidIPD τ) :
    (itdGraph τ).HasPathwidthLe k := by
  rcases exists_pathDecomposition_itdGraph τ h with ⟨m, _, X, hPD, _⟩
  exact ⟨m, X, hPD⟩

/-- For every valid $k$-instructive path decomposition $\tau \in \mathrm{IPD}_k$,
$\mathrm{pw}(G(\tau)) \le k$. -/
theorem IsValidIPD.pathwidth_itdGraph_le {k : ℕ} {τ : ITDTerm k} (h : IsValidIPD τ) :
    (itdGraph τ).pathwidth ≤ k :=
  SimpleGraph.pathwidth_le_iff.mpr h.hasPathwidthLe_itdGraph

/-! ### 2. Inductive ITD/IPD Synthesis and Equivalence with Treewidth and Pathwidth -/

/-- Inductive constructibility relation for bottom-up ITD/IPD synthesis:
`ConstructibleITD G k joinFree B U` asserts that for every partial injection
`π : Fin (k + 1) → Option V` whose active range `{v : V | ∃ u, π u = some v}` equals `B`,
there exists a valid instruction term `τ : ITDTerm k` (which is join-free whenever
`joinFree = true`) with active-label bag `{u | (π u).isSome}` and a graph isomorphism
`e : itdGraph τ ≃g G.induce U` compatible with `π`. -/
def ConstructibleITD {V : Type*} (G : SimpleGraph V) (k : ℕ) (joinFree : Bool)
    (B U : Set V) : Prop :=
  ∀ (π : Fin (k + 1) → Option V),
    (∀ ⦃u₁ u₂ : Fin (k + 1)⦄ ⦃v : V⦄, π u₁ = some v → π u₂ = some v → u₁ = u₂) →
    {v : V | ∃ u : Fin (k + 1), π u = some v} = B →
    ∃ (τ : ITDTerm k) (e : itdGraph τ ≃g G.induce U),
      IsValidITD τ ∧
      (joinFree = true → IsJoinFree τ) ∧
      (activeBag τ : Set (Fin (k + 1))) = {u : Fin (k + 1) | (π u).isSome} ∧
      ∀ u : Fin (k + 1), (labelMap τ u).map (Subtype.val ∘ e) = π u

private theorem activeBag_eq_of_map_labelMap_eq {V : Type*} {U : Set V} {k : ℕ}
    {τ : ITDTerm k} {π : Fin (k + 1) → Option V} (f : ITDVert τ → U)
    (h : ∀ u : Fin (k + 1), (labelMap τ u).map (Subtype.val ∘ f) = π u) :
    (activeBag τ : Set (Fin (k + 1))) = {u : Fin (k + 1) | (π u).isSome} := by
  ext u; simp [← isSome_labelMap_iff, ← h u]

private theorem subset_of_map_labelMap_eq {V : Type*} {B U : Set V} {k : ℕ}
    {τ : ITDTerm k} {π : Fin (k + 1) → Option V}
    (hπ_range : {v : V | ∃ u : Fin (k + 1), π u = some v} = B)
    (f : ITDVert τ → U)
    (h : ∀ u : Fin (k + 1), (labelMap τ u).map (Subtype.val ∘ f) = π u) :
    B ⊆ U := by
  intro v hv
  have hv_in : v ∈ {v : V | ∃ u : Fin (k + 1), π u = some v} := hπ_range.symm ▸ hv
  rcases hv_in with ⟨u, hu⟩
  have hmu := h u; rw [hu] at hmu
  rcases Option.map_eq_some_iff.mp hmu with ⟨x, _, hfx⟩
  exact hfx ▸ (f x).2

private theorem constructibleITD_congr_set {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {joinFree : Bool} {B₁ B₂ U₁ U₂ : Set V}
    (hB : B₁ = B₂) (hU : U₁ = U₂) (h : ConstructibleITD G k joinFree B₁ U₁) :
    ConstructibleITD G k joinFree B₂ U₂ := by
  subst hB hU; exact h

private theorem exists_free_label {V : Type*} {k : ℕ} {B : Set V}
    (π : Fin (k + 1) → Option V)
    (hπ_inj : ∀ ⦃u₁ u₂ : Fin (k + 1)⦄ ⦃v : V⦄, π u₁ = some v → π u₂ = some v → u₁ = u₂)
    (hπ_range : {v : V | ∃ u : Fin (k + 1), π u = some v} = B)
    (hBfin : B.Finite) (hBcard : B.ncard < k + 1) :
    ∃ u₀ : Fin (k + 1), π u₀ = none := by
  by_contra hno; push Not at hno
  let g : Fin (k + 1) → V := fun u => (π u).get (Option.isSome_iff_ne_none.mpr (hno u))
  have hg (u : Fin (k + 1)) : π u = some (g u) := Option.eq_some_of_isSome _
  have hmaps : ∀ u ∈ (Set.univ : Set (Fin (k + 1))), g u ∈ B := fun u _ =>
    hπ_range ▸ ⟨u, hg u⟩
  have hinj : Set.InjOn g Set.univ := fun u₁ _ u₂ _ heq =>
    hπ_inj (hg u₁) (heq ▸ hg u₂)
  have hle := Set.ncard_le_ncard_of_injOn g hmaps hinj hBfin
  have huniv : (Set.univ : Set (Fin (k + 1))).ncard = k + 1 := by simp
  omega

/-- The empty subgraph `G.induce ∅` with empty active bag `∅` is constructible by `.leaf`. -/
theorem constructibleITD_empty {V : Type*} (G : SimpleGraph V) (k : ℕ) (joinFree : Bool) :
    ConstructibleITD G k joinFree ∅ ∅ := by
  intro π _ hπ_range
  have hnone (u : Fin (k + 1)) : π u = none := by
    cases h : π u with
    | none => rfl
    | some v => exact False.elim (show v ∈ (∅ : Set V) from hπ_range ▸ ⟨u, h⟩)
  let e : itdGraph (.leaf : ITDTerm k) ≃g G.induce (∅ : Set V) :=
    { toFun := Empty.elim
      invFun := fun x => False.elim x.2
      left_inv := fun x => Empty.elim x
      right_inv := fun x => False.elim x.2
      map_rel_iff' := fun {a} => Empty.elim a }
  have hmap (u : Fin (k + 1)) : (labelMap (.leaf : ITDTerm k) u).map (Subtype.val ∘ e) = π u := by
    simp [hnone u]
  exact ⟨.leaf, e, trivial, fun _ => trivial, activeBag_eq_of_map_labelMap_eq e hmap, hmap⟩

private theorem constructibleITD_forget_insert {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {joinFree : Bool} {v₀ : V} {B U : Set V}
    (hv₀ : v₀ ∉ B) (h : ConstructibleITD G k joinFree (insert v₀ B) U)
    (hBfin : B.Finite) (hcard : (insert v₀ B).ncard ≤ k + 1) :
    ConstructibleITD G k joinFree B U := by
  intro π hπ_inj hπ_range
  have hBlt : B.ncard < k + 1 := by
    rw [Set.ncard_insert_of_notMem hv₀ hBfin] at hcard; omega
  rcases exists_free_label π hπ_inj hπ_range hBfin hBlt with ⟨u₀, hu₀⟩
  let π' : Fin (k + 1) → Option V := fun u => if u = u₀ then some v₀ else π u
  have hπ'_inj : ∀ ⦃u₁ u₂ : Fin (k + 1)⦄ ⦃v : V⦄,
      π' u₁ = some v → π' u₂ = some v → u₁ = u₂ := by
    intro u₁ u₂ v h₁ h₂
    dsimp only [π'] at h₁ h₂
    split_ifs at h₁ h₂ with hu₁ hu₂ hu₂
    · exact hu₁.trans hu₂.symm
    · cases h₁; exact False.elim (hv₀ (hπ_range ▸ ⟨u₂, h₂⟩))
    · cases h₂; exact False.elim (hv₀ (hπ_range ▸ ⟨u₁, h₁⟩))
    · exact hπ_inj h₁ h₂
  have hπ'_range : {v : V | ∃ u : Fin (k + 1), π' u = some v} = insert v₀ B := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, ← hπ_range]
    constructor
    · rintro ⟨u, hu⟩
      dsimp only [π'] at hu; split_ifs at hu with huu₀
      · cases hu; exact Or.inl rfl
      · exact Or.inr ⟨u, hu⟩
    · rintro (rfl | ⟨u, hu⟩)
      · exact ⟨u₀, by simp [π']⟩
      · have hne : u ≠ u₀ := by rintro rfl; rw [hu₀] at hu; cases hu
        exact ⟨u, by simp [π', hne, hu]⟩
  rcases h π' hπ'_inj hπ'_range with ⟨τ₀, e₀, hvalid₀, hjf₀, hbag₀, hmap₀⟩
  have hu₀_mem : u₀ ∈ activeBag τ₀ := by
    have hmem : u₀ ∈ (activeBag τ₀ : Set (Fin (k + 1))) := by rw [hbag₀]; simp [π']
    exact hmem
  let τ : ITDTerm k := .forgetVertex u₀ τ₀
  have hmap (u : Fin (k + 1)) : (labelMap τ u).map (Subtype.val ∘ e₀) = π u := by
    dsimp only [τ]; rw [labelMap_forgetVertex]; split_ifs with huu₀
    · subst huu₀; exact hu₀.symm
    · simpa [π', huu₀] using hmap₀ u
  exact ⟨τ, e₀, ⟨hu₀_mem, hvalid₀⟩, fun hjf => hjf₀ hjf,
    activeBag_eq_of_map_labelMap_eq e₀ hmap, hmap⟩

/-- Forgetting active vertices from `B₀` down to `B ⊆ B₀` preserves `ConstructibleITD`. -/
theorem constructibleITD_forget {V : Type*} {G : SimpleGraph V} {k : ℕ} {joinFree : Bool}
    {B₀ B U : Set V} (h : ConstructibleITD G k joinFree B₀ U)
    (hsub : B ⊆ B₀) (hB₀fin : B₀.Finite) (hB₀card : B₀.ncard ≤ k + 1) :
    ConstructibleITD G k joinFree B U := by
  have hgen : ∀ (n : ℕ) (B₀ : Set V),
      ConstructibleITD G k joinFree B₀ U → B ⊆ B₀ → B₀.Finite → B₀.ncard ≤ k + 1 →
      (B₀ \ B).ncard = n → ConstructibleITD G k joinFree B U := by
    intro n; induction n with
    | zero =>
        intro B₀ h₀ hsub₀ hfin₀ _ hcard
        have heq : B = B₀ := Set.Subset.antisymm hsub₀
          (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero hfin₀.sdiff).mp hcard))
        exact heq ▸ h₀
    | succ m ih =>
        intro B₀ h₀ hsub₀ hfin₀ hle₀ hcard
        obtain ⟨v₀, hv₀B₀, hv₀B⟩ := Set.nonempty_of_ncard_ne_zero (s := B₀ \ B) (by omega)
        let B₁ : Set V := B₀ \ {v₀}
        have hinsert : insert v₀ B₁ = B₀ := by
          rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hv₀B₀]
        have h₁ : ConstructibleITD G k joinFree B₁ U :=
          constructibleITD_forget_insert (by simp [B₁]) (hinsert.symm ▸ h₀)
            hfin₀.sdiff (hinsert.symm ▸ hle₀)
        have hcard₁ : (B₁ \ B).ncard = m := by
          have hdiff : B₁ \ B = (B₀ \ B) \ {v₀} := by
            ext x; simp only [B₁, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
          rw [hdiff, Set.ncard_sdiff_singleton_of_mem (⟨hv₀B₀, hv₀B⟩ : v₀ ∈ B₀ \ B), hcard]; omega
        exact ih B₁ h₁ (fun x hx => ⟨hsub₀ hx, fun hxv => hv₀B (hxv ▸ hx)⟩) hfin₀.sdiff
          ((Set.ncard_le_ncard Set.sdiff_subset hfin₀).trans hle₀) hcard₁
  exact hgen (B₀ \ B).ncard B₀ h hsub hB₀fin hB₀card rfl

private theorem exists_introEdgesFrom {k : ℕ} (u₀ : Fin (k + 1))
    (t : ITDTerm k) (ht : IsValidITD t) (hu₀ : u₀ ∈ activeBag t)
    (L : List (Fin (k + 1))) (hL : ∀ w ∈ L, w ∈ activeBag t ∧ u₀ ≠ w) :
    ∃ (τ : ITDTerm k) (e : ITDVert τ ≃ ITDVert t),
      IsValidITD τ ∧
      (IsJoinFree t → IsJoinFree τ) ∧
      (∀ u : Fin (k + 1), (labelMap τ u).map e = labelMap t u) ∧
      (∀ a b : ITDVert τ, (itdGraph τ).Adj a b ↔
        (itdGraph t).Adj (e a) (e b) ∨
        ∃ w ∈ L, ∃ x y : ITDVert t,
          labelMap t u₀ = some x ∧ labelMap t w = some y ∧ x ≠ y ∧
            ((e a = x ∧ e b = y) ∨ (e a = y ∧ e b = x))) := by
  induction L with
  | nil =>
      exact ⟨t, Equiv.refl (ITDVert t), ht, id, fun _ => by simp, fun _ _ => by simp⟩
  | cons w L ih =>
      have hw := hL w List.mem_cons_self
      rcases ih (fun w' hw' => hL w' (List.mem_cons_of_mem w hw')) with
        ⟨τ', e', hvalid', hjf', hlbl', hadj'⟩
      have hbag_eq (u : Fin (k + 1)) : u ∈ activeBag τ' ↔ u ∈ activeBag t := by
        rw [← isSome_labelMap_iff, ← isSome_labelMap_iff, ← hlbl' u, Option.isSome_map]
      have hlbl_iff (u : Fin (k + 1)) (z : ITDVert τ') :
          labelMap τ' u = some z ↔ labelMap t u = some (e' z) := by
        rw [← hlbl' u, Option.map_eq_some_iff]
        exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨z', hz', hzz'⟩ => e'.injective hzz' ▸ hz'⟩
      refine ⟨.introEdge u₀ w τ', e',
        ⟨(hbag_eq u₀).mpr hu₀, (hbag_eq w).mpr hw.1, hw.2, hvalid'⟩, hjf', hlbl', ?_⟩
      intro a b
      rw [itdGraph_introEdge_adj, hadj' a b]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (hrest | ⟨x, y, hxu₀, hwy, hne, hxy⟩)
        · exact Or.inr hrest
        · refine Or.inl ⟨e' x, e' y, (hlbl_iff u₀ x).mp hxu₀, (hlbl_iff w y).mp hwy,
            e'.injective.ne hne, ?_⟩
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨x, y, hxu₀, hwy, hne, hxy⟩ | hrest)
        · refine Or.inr ⟨e'.symm x, e'.symm y,
            (hlbl_iff u₀ (e'.symm x)).mpr (by simpa using hxu₀),
            (hlbl_iff w (e'.symm y)).mpr (by simpa using hwy),
            e'.symm.injective.ne hne, ?_⟩
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨(e'.symm_apply_apply a).symm, (e'.symm_apply_apply b).symm⟩
          · exact Or.inr ⟨(e'.symm_apply_apply a).symm, (e'.symm_apply_apply b).symm⟩
        · exact Or.inl hrest

private theorem constructibleITD_introduce_insert {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {joinFree : Bool} {v₀ : V} {B₀ U : Set V}
    (hv₀B₀ : v₀ ∉ B₀) (hv₀U : v₀ ∉ U)
    (hadj : ∀ y ∈ U \ B₀, ¬ G.Adj v₀ y)
    (h : ConstructibleITD G k joinFree B₀ U) :
    ConstructibleITD G k joinFree (insert v₀ B₀) (insert v₀ U) := by
  classical
  intro π hπ_inj hπ_range
  have hv₀_mem : v₀ ∈ {v : V | ∃ u : Fin (k + 1), π u = some v} :=
    hπ_range.symm ▸ Set.mem_insert v₀ B₀
  rcases hv₀_mem with ⟨u₀, hu₀⟩
  let π₀ : Fin (k + 1) → Option V := fun u => if u = u₀ then none else π u
  have hπ₀_inj : ∀ ⦃u₁ u₂ : Fin (k + 1)⦄ ⦃v : V⦄,
      π₀ u₁ = some v → π₀ u₂ = some v → u₁ = u₂ := by
    intro u₁ u₂ v h₁ h₂
    dsimp only [π₀] at h₁ h₂; split_ifs at h₁ h₂
    exact hπ_inj h₁ h₂
  have hπ₀_range : {v : V | ∃ u : Fin (k + 1), π₀ u = some v} = B₀ := by
    ext v; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu⟩
      dsimp only [π₀] at hu; split_ifs at hu with huu₀
      rcases (hπ_range ▸ ⟨u, hu⟩ : v ∈ insert v₀ B₀) with rfl | hvB₀
      · exact False.elim (huu₀ (hπ_inj hu hu₀))
      · exact hvB₀
    · intro hvB₀
      rcases (hπ_range.symm ▸ Set.mem_insert_of_mem v₀ hvB₀ :
          v ∈ {v : V | ∃ u : Fin (k + 1), π u = some v}) with ⟨u, hu⟩
      have hne : u ≠ u₀ := by rintro rfl; rw [hu₀] at hu; cases hu; exact hv₀B₀ hvB₀
      exact ⟨u, by simp [π₀, hne, hu]⟩
  rcases h π₀ hπ₀_inj hπ₀_range with ⟨τ₀, e₀, hvalid₀, hjf₀, hbag₀, hmap₀⟩
  have hu₀_notMem : u₀ ∉ activeBag τ₀ := by
    intro hmem
    have hmem' : u₀ ∈ (activeBag τ₀ : Set (Fin (k + 1))) := hmem
    rw [hbag₀] at hmem'; simp [π₀] at hmem'
  let τ₁ : ITDTerm k := .introVertex u₀ τ₀
  have hvalid₁ : IsValidITD τ₁ := ⟨hu₀_notMem, hvalid₀⟩
  let f₁ : ITDVert τ₁ → (insert v₀ U : Set V) := fun
    | none => ⟨v₀, Set.mem_insert v₀ U⟩
    | some x => ⟨(e₀ x).1, Set.mem_insert_of_mem v₀ (e₀ x).2⟩
  have hf₁_bij : Function.Bijective f₁ := by
    refine ⟨?_, ?_⟩
    · rintro (_ | x₁) (_ | x₂) heq
      · rfl
      · have hval : v₀ = (e₀ x₂).1 := congrArg Subtype.val heq
        exact False.elim (hv₀U (hval.symm ▸ (e₀ x₂).2))
      · have hval : (e₀ x₁).1 = v₀ := congrArg Subtype.val heq
        exact False.elim (hv₀U (hval ▸ (e₀ x₁).2))
      · have hval : (f₁ (some x₁)).1 = (f₁ (some x₂)).1 := congrArg Subtype.val heq
        exact congrArg some (e₀.injective (Subtype.ext hval))
    · rintro ⟨v, rfl | hvU⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (e₀.symm ⟨v, hvU⟩), Subtype.ext (by
          change (e₀ (e₀.symm ⟨v, hvU⟩)).1 = v; rw [e₀.apply_symm_apply])⟩
  have hmap₁ (u : Fin (k + 1)) : (labelMap τ₁ u).map (Subtype.val ∘ f₁) = π u := by
    dsimp only [τ₁]; rw [labelMap_introVertex]; split_ifs with huu₀
    · subst huu₀; exact hu₀.symm
    · have h0 := hmap₀ u
      simp only [π₀, huu₀, ↓reduceIte] at h0
      rw [← h0]; cases h : labelMap τ₀ u <;> rfl
  let L : List (Fin (k + 1)) :=
    (List.finRange (k + 1)).filter fun w =>
      w ∈ activeBag τ₀ ∧ ∃ y : V, π w = some y ∧ G.Adj v₀ y
  have hL_valid : ∀ w ∈ L, w ∈ activeBag τ₁ ∧ u₀ ≠ w := by
    intro w hw
    simp only [L, List.mem_filter, decide_eq_true_eq] at hw
    exact ⟨Finset.mem_insert_of_mem hw.2.1, fun h => hu₀_notMem (h ▸ hw.2.1)⟩
  rcases exists_introEdgesFrom u₀ τ₁ hvalid₁ (Finset.mem_insert_self u₀ _) L hL_valid with
    ⟨τ, e_cast, hvalid, hjf_step, hlbl_cast, hadj_cast⟩
  let e : itdGraph τ ≃g G.induce (insert v₀ U) :=
    { toEquiv := e_cast.trans (Equiv.ofBijective f₁ hf₁_bij)
      map_rel_iff' := by
        intro a b
        rw [hadj_cast a b]
        let a₁ : Option (ITDVert τ₀) := e_cast a
        let b₁ : Option (ITDVert τ₀) := e_cast b
        change G.Adj (f₁ a₁).1 (f₁ b₁).1 ↔
          (itdGraph τ₁).Adj a₁ b₁ ∨
          ∃ w ∈ L, ∃ x y : ITDVert τ₁,
            labelMap τ₁ u₀ = some x ∧ labelMap τ₁ w = some y ∧ x ≠ y ∧
              ((a₁ = x ∧ b₁ = y) ∨ (a₁ = y ∧ b₁ = x))
        have hlbl_u₀ : labelMap τ₁ u₀ = some (none : ITDVert τ₁) := by simp [τ₁]; rfl
        have hlbl_w {w : Fin (k + 1)} (hw : w ∈ activeBag τ₀) :
            labelMap τ₁ w = (labelMap τ₀ w).map Option.some := by
          have hne : w ≠ u₀ := fun h => hu₀_notMem (h ▸ hw)
          simp [τ₁, hne]; rfl
        have hmem_L_iff (z : ITDVert τ₀) :
            (∃ w ∈ L, labelMap τ₀ w = some z) ↔ G.Adj v₀ (e₀ z).1 := by
          constructor
          · rintro ⟨w, hwL, hwz⟩
            simp only [L, List.mem_filter, decide_eq_true_eq] at hwL
            rcases hwL.2.2 with ⟨y, hπw, hadj_vy⟩
            have hne : w ≠ u₀ := fun h => hu₀_notMem (h ▸ hwL.2.1)
            have hmap_w := hmap₀ w
            simp only [π₀, hne, ↓reduceIte, hwz, Option.map_some, Function.comp_apply,
              hπw, Option.some.injEq] at hmap_w
            rwa [hmap_w]
          · intro hadj_vz
            have hzB₀ : (e₀ z).1 ∈ B₀ := by
              by_contra hnot; exact hadj (e₀ z).1 ⟨(e₀ z).2, hnot⟩ hadj_vz
            rcases (hπ₀_range.symm ▸ hzB₀ :
                (e₀ z).1 ∈ {v : V | ∃ u : Fin (k + 1), π₀ u = some v}) with ⟨w, hw⟩
            have hmap_w := hmap₀ w; rw [hw] at hmap_w
            rcases Option.map_eq_some_iff.mp hmap_w with ⟨z', hz', hzz'⟩
            have hzeq : z' = z := e₀.injective (Subtype.ext hzz')
            rw [hzeq] at hz'
            have hw_bag : w ∈ activeBag τ₀ := (isSome_labelMap_iff τ₀ w).mp (by rw [hz']; rfl)
            have hne : w ≠ u₀ := fun h => hu₀_notMem (h ▸ hw_bag)
            have hπw : π w = some (e₀ z).1 := by simpa [π₀, hne] using hw
            refine ⟨w, ?_, hz'⟩
            simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨hw_bag, (e₀ z).1, hπw, hadj_vz⟩
        rcases a₁ with _ | z₁ <;> rcases b₁ with _ | z₂
        · refine ⟨fun h => False.elim (G.loopless.irrefl v₀ h), ?_⟩
          rintro (⟨_, _, ⟨⟩, _, _⟩ | ⟨w, _, x, y, _, _, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;>
            exact False.elim (hne rfl)
        · change G.Adj v₀ (e₀ z₂).1 ↔ _
          rw [← hmem_L_iff z₂]
          constructor
          · rintro ⟨w, hwL, hwz₂⟩
            have hw_bag : w ∈ activeBag τ₀ := by
              simp only [L, List.mem_filter, decide_eq_true_eq] at hwL; exact hwL.2.1
            refine Or.inr ⟨w, hwL, none, some z₂, hlbl_u₀, ?_,
              (fun (h : (none : Option (ITDVert τ₀)) = some z₂) => by cases h),
              Or.inl ⟨rfl, rfl⟩⟩
            rw [hlbl_w hw_bag, hwz₂]; rfl
          · rintro (⟨_, _, ⟨⟩, _, _⟩ | ⟨w, hwL, x, y, hxu₀, hwy, _, hxy⟩)
            have hw_bag : w ∈ activeBag τ₀ := by
              simp only [L, List.mem_filter, decide_eq_true_eq] at hwL; exact hwL.2.1
            rw [hlbl_u₀] at hxu₀; cases hxu₀
            rw [hlbl_w hw_bag] at hwy
            rcases hxy with ⟨_, rfl⟩ | ⟨_, h2⟩
            · rcases Option.map_eq_some_iff.mp hwy with ⟨z', hz', hsome⟩
              cases hsome; exact ⟨w, hwL, hz'⟩
            · cases h2
        · change G.Adj (e₀ z₁).1 v₀ ↔ _
          rw [G.adj_comm, ← hmem_L_iff z₁]
          constructor
          · rintro ⟨w, hwL, hwz₁⟩
            have hw_bag : w ∈ activeBag τ₀ := by
              simp only [L, List.mem_filter, decide_eq_true_eq] at hwL; exact hwL.2.1
            refine Or.inr ⟨w, hwL, none, some z₁, hlbl_u₀, ?_,
              (fun (h : (none : Option (ITDVert τ₀)) = some z₁) => by cases h),
              Or.inr ⟨rfl, rfl⟩⟩
            rw [hlbl_w hw_bag, hwz₁]; rfl
          · rintro (⟨_, _, _, ⟨⟩, _⟩ | ⟨w, hwL, x, y, hxu₀, hwy, _, hxy⟩)
            have hw_bag : w ∈ activeBag τ₀ := by
              simp only [L, List.mem_filter, decide_eq_true_eq] at hwL; exact hwL.2.1
            rw [hlbl_u₀] at hxu₀; cases hxu₀
            rw [hlbl_w hw_bag] at hwy
            rcases hxy with ⟨h1, _⟩ | ⟨rfl, _⟩
            · cases h1
            · rcases Option.map_eq_some_iff.mp hwy with ⟨z', hz', hsome⟩
              cases hsome; exact ⟨w, hwL, hz'⟩
        · change (G.induce U).Adj (e₀ z₁) (e₀ z₂) ↔ _
          constructor
          · intro hadj_z
            exact Or.inl ⟨z₁, z₂, rfl, rfl, e₀.map_rel_iff.mp hadj_z⟩
          · rintro (⟨x₁, y₁, h1, h2, hadj₀⟩ | ⟨w, _, x, y, hxu₀, _, _, hxy⟩)
            · cases h1; cases h2; exact e₀.map_rel_iff.mpr hadj₀
            · rw [hlbl_u₀] at hxu₀; cases hxu₀
              rcases hxy with ⟨⟨⟩, _⟩ | ⟨_, ⟨⟩⟩ }
  have hmap (u : Fin (k + 1)) : (labelMap τ u).map (Subtype.val ∘ e) = π u := by
    have hcomp : Subtype.val ∘ (e : ITDVert τ → (insert v₀ U : Set V)) =
        (Subtype.val ∘ f₁) ∘ e_cast := rfl
    rw [hcomp, ← Option.map_map, hlbl_cast u]; exact hmap₁ u
  exact ⟨τ, e, hvalid, fun hjf => hjf_step (hjf₀ hjf),
    activeBag_eq_of_map_labelMap_eq e hmap, hmap⟩

/-- Introducing new vertices from `B₀` up to `B` along with their incident edges into `B`
preserves `ConstructibleITD`. -/
theorem constructibleITD_introduce {V : Type*} {G : SimpleGraph V} {k : ℕ} {joinFree : Bool}
    {B₀ B U : Set V} (h : ConstructibleITD G k joinFree B₀ U)
    (hsub : B₀ ⊆ B) (hBfin : B.Finite)
    (hdisj : Disjoint (B \ B₀) U)
    (hadj : ∀ x ∈ B \ B₀, ∀ y ∈ U \ B₀, ¬ G.Adj x y) :
    ConstructibleITD G k joinFree B (B ∪ U) := by
  have hgen : ∀ (n : ℕ) (B₀ U : Set V),
      ConstructibleITD G k joinFree B₀ U → B₀ ⊆ B →
      Disjoint (B \ B₀) U →
      (∀ x ∈ B \ B₀, ∀ y ∈ U \ B₀, ¬ G.Adj x y) →
      (B \ B₀).ncard = n →
      ConstructibleITD G k joinFree B (B ∪ U) := by
    intro n; induction n with
    | zero =>
        intro B₀ U h₀ hsub₀ _ _ hcard π hπ_inj hπ_range
        have heq : B₀ = B := Set.Subset.antisymm hsub₀
          (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero hBfin.sdiff).mp hcard))
        subst heq
        rcases h₀ π hπ_inj hπ_range with ⟨τ, e, hvalid, hjf, hbag, hmap⟩
        have hBU : B₀ ∪ U = U := Set.union_eq_right.mpr
          (subset_of_map_labelMap_eq hπ_range e hmap)
        rw [hBU]; exact ⟨τ, e, hvalid, hjf, hbag, hmap⟩
    | succ m ih =>
        intro B₀ U h₀ hsub₀ hdisj₀ hadj₀ hcard
        obtain ⟨v₀, hv₀B, hv₀B₀⟩ := Set.nonempty_of_ncard_ne_zero (s := B \ B₀) (by omega)
        have hv₀U : v₀ ∉ U := Set.disjoint_left.mp hdisj₀ ⟨hv₀B, hv₀B₀⟩
        have hstep : ConstructibleITD G k joinFree (insert v₀ B₀) (insert v₀ U) :=
          constructibleITD_introduce_insert hv₀B₀ hv₀U
            (fun y hy => hadj₀ v₀ ⟨hv₀B, hv₀B₀⟩ y hy) h₀
        let B₁ : Set V := insert v₀ B₀
        let U₁ : Set V := insert v₀ U
        have hsub₁ : B₁ ⊆ B := Set.insert_subset hv₀B hsub₀
        have hdisj₁ : Disjoint (B \ B₁) U₁ := by
          rw [Set.disjoint_left]
          intro x ⟨hxB, hxB₁⟩ hxU₁
          simp only [B₁, U₁, Set.mem_insert_iff, not_or] at hxB₁ hxU₁
          rcases hxU₁ with rfl | hxU
          · exact hxB₁.1 rfl
          · exact Set.disjoint_left.mp hdisj₀ ⟨hxB, hxB₁.2⟩ hxU
        have hadj₁ : ∀ x ∈ B \ B₁, ∀ y ∈ U₁ \ B₁, ¬ G.Adj x y := by
          intro x ⟨hxB, hxB₁⟩ y ⟨hyU₁, hyB₁⟩
          simp only [B₁, U₁, Set.mem_insert_iff, not_or] at hxB₁ hyU₁ hyB₁
          rcases hyU₁ with rfl | hyU
          · exact False.elim (hyB₁.1 rfl)
          · exact hadj₀ x ⟨hxB, hxB₁.2⟩ y ⟨hyU, hyB₁.2⟩
        have hcard₁ : (B \ B₁).ncard = m := by
          have hdiff : B \ B₁ = (B \ B₀) \ {v₀} := by
            ext x; simp only [B₁, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hdiff, Set.ncard_sdiff_singleton_of_mem (⟨hv₀B, hv₀B₀⟩ : v₀ ∈ B \ B₀), hcard]; omega
        have hBU : B ∪ U₁ = B ∪ U := by
          ext x; simp only [U₁, Set.mem_union, Set.mem_insert_iff]
          exact ⟨fun h => h.elim Or.inl fun h2 => h2.elim (fun hxv => Or.inl (hxv ▸ hv₀B)) Or.inr,
            fun h => h.elim Or.inl (fun hxU => Or.inr (Or.inr hxU))⟩
        exact constructibleITD_congr_set rfl hBU (ih B₁ U₁ hstep hsub₁ hdisj₁ hadj₁ hcard₁)
  exact hgen (B \ B₀).ncard B₀ U h hsub hdisj hadj rfl

/-- Joining two subgraphs `G.induce U₁` and `G.induce U₂` that intersect inside the shared active
bag `B` and have no edges between `U₁ \ B` and `U₂ \ B`. -/
theorem constructibleITD_join {V : Type*} {G : SimpleGraph V} {k : ℕ} {B U₁ U₂ : Set V}
    (h₁ : ConstructibleITD G k false B U₁)
    (h₂ : ConstructibleITD G k false B U₂)
    (hinter : U₁ ∩ U₂ ⊆ B)
    (hadj : ∀ x ∈ U₁ \ B, ∀ y ∈ U₂ \ B, ¬ G.Adj x y) :
    ConstructibleITD G k false B (U₁ ∪ U₂) := by
  classical
  intro π hπ_inj hπ_range
  rcases h₁ π hπ_inj hπ_range with ⟨τ₁, e₁, hvalid₁, _, hbag₁, hmap₁⟩
  rcases h₂ π hπ_inj hπ_range with ⟨τ₂, e₂, hvalid₂, _, hbag₂, hmap₂⟩
  have hbag : activeBag τ₁ = activeBag τ₂ := Finset.coe_inj.mp (hbag₁.trans hbag₂.symm)
  have hBU₁ : B ⊆ U₁ := subset_of_map_labelMap_eq hπ_range e₁ hmap₁
  have hBU₂ : B ⊆ U₂ := subset_of_map_labelMap_eq hπ_range e₂ hmap₂
  have hmerge_iff (x : ITDVert τ₁) (y : ITDVert τ₂) :
      inlJoin τ₁ τ₂ x = inrJoin τ₁ τ₂ y ↔ (e₁ x).1 = (e₂ y).1 := by
    constructor
    · intro hxy
      rcases (inlJoin_eq_inrJoin_iff τ₁ τ₂ x y).mp hxy with ⟨u, hxu, hyu⟩
      have hm₁ := hmap₁ u; rw [hxu, Option.map_some, Function.comp_apply] at hm₁
      have hm₂ := hmap₂ u; rw [hyu, Option.map_some, Function.comp_apply] at hm₂
      exact Option.some.inj (hm₁.trans hm₂.symm)
    · intro hval
      have hvB : (e₁ x).1 ∈ B := hinter ⟨(e₁ x).2, hval.symm ▸ (e₂ y).2⟩
      rcases (hπ_range.symm ▸ hvB :
          (e₁ x).1 ∈ {v : V | ∃ u : Fin (k + 1), π u = some v}) with ⟨u, hu⟩
      have hm₁ := hmap₁ u; rw [hu] at hm₁
      rcases Option.map_eq_some_iff.mp hm₁ with ⟨x', hx', hxx'⟩
      have hxeq : x' = x := e₁.injective (Subtype.ext hxx')
      rw [hxeq] at hx'
      have hm₂ := hmap₂ u; rw [hu, hval] at hm₂
      rcases Option.map_eq_some_iff.mp hm₂ with ⟨y', hy', hyy'⟩
      have hyeq : y' = y := e₂.injective (Subtype.ext hyy')
      rw [hyeq] at hy'
      exact (inlJoin_eq_inrJoin_iff τ₁ τ₂ x y).mpr ⟨u, hx', hy'⟩
  let f : ITDVert (.join τ₁ τ₂) → (U₁ ∪ U₂ : Set V) := fun
    | .inl z => ⟨(e₁ z.1).1, Or.inl (e₁ z.1).2⟩
    | .inr y => ⟨(e₂ y).1, Or.inr (e₂ y).2⟩
  have hf_inl (x : ITDVert τ₁) : (f (inlJoin τ₁ τ₂ x)).1 = (e₁ x).1 := by
    cases h : inlJoin τ₁ τ₂ x with
    | inl z =>
        have hxz : x = z.1 := (inlJoin_eq_inl_iff τ₁ τ₂ x z).mp h
        simp [f, hxz]
    | inr y =>
        change (e₂ y).1 = (e₁ x).1
        exact ((hmerge_iff x y).mp h).symm
  have hf_inr (y : ITDVert τ₂) : (f (inrJoin τ₁ τ₂ y)).1 = (e₂ y).1 := rfl
  have hcases (w : ITDVert (.join τ₁ τ₂)) :
      (∃ x : ITDVert τ₁, inlJoin τ₁ τ₂ x = w) ∨ (∃ y : ITDVert τ₂, inrJoin τ₁ τ₂ y = w) := by
    have hw : w ∈ Set.range (inlJoin τ₁ τ₂) ∪ Set.range (inrJoin τ₁ τ₂) := by
      rw [range_inlJoin_union_range_inrJoin]; exact Set.mem_univ w
    exact hw
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ hfw
      have hval : (f w₁).1 = (f w₂).1 := congrArg Subtype.val hfw
      rcases hcases w₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
        rcases hcases w₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
      · rw [hf_inl, hf_inl] at hval
        exact congrArg (inlJoin τ₁ τ₂) (e₁.injective (Subtype.ext hval))
      · rw [hf_inl, hf_inr] at hval; exact (hmerge_iff x₁ y₂).mpr hval
      · rw [hf_inr, hf_inl] at hval; exact ((hmerge_iff x₂ y₁).mpr hval.symm).symm
      · rw [hf_inr, hf_inr] at hval
        exact congrArg (inrJoin τ₁ τ₂) (e₂.injective (Subtype.ext hval))
    · rintro ⟨v, hv₁ | hv₂⟩
      · refine ⟨inlJoin τ₁ τ₂ (e₁.symm ⟨v, hv₁⟩), Subtype.ext ?_⟩
        rw [hf_inl]; exact congrArg Subtype.val (e₁.apply_symm_apply ⟨v, hv₁⟩)
      · refine ⟨inrJoin τ₁ τ₂ (e₂.symm ⟨v, hv₂⟩), Subtype.ext ?_⟩
        rw [hf_inr]; exact congrArg Subtype.val (e₂.apply_symm_apply ⟨v, hv₂⟩)
  let e : itdGraph (.join τ₁ τ₂) ≃g G.induce (U₁ ∪ U₂) :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := by
        intro a b
        change G.Adj (f a).1 (f b).1 ↔ (itdGraph (.join τ₁ τ₂)).Adj a b
        rw [itdGraph_join_adj]
        have hleft (ha₁ : (f a).1 ∈ U₁) (hb₁ : (f b).1 ∈ U₁) (hadj_ab : G.Adj (f a).1 (f b).1) :
            ∃ x₁ y₁ : ITDVert τ₁,
              inlJoin τ₁ τ₂ x₁ = a ∧ inlJoin τ₁ τ₂ y₁ = b ∧ (itdGraph τ₁).Adj x₁ y₁ := by
          let x₁ : ITDVert τ₁ := e₁.symm ⟨(f a).1, ha₁⟩
          let y₁ : ITDVert τ₁ := e₁.symm ⟨(f b).1, hb₁⟩
          have hx₁ : (e₁ x₁).1 = (f a).1 :=
            congrArg Subtype.val (e₁.apply_symm_apply ⟨(f a).1, ha₁⟩)
          have hy₁ : (e₁ y₁).1 = (f b).1 :=
            congrArg Subtype.val (e₁.apply_symm_apply ⟨(f b).1, hb₁⟩)
          refine ⟨x₁, y₁, hf_bij.1 (Subtype.ext ((hf_inl x₁).trans hx₁)),
            hf_bij.1 (Subtype.ext ((hf_inl y₁).trans hy₁)),
            e₁.map_rel_iff.mp (by change G.Adj (e₁ x₁).1 (e₁ y₁).1; rwa [hx₁, hy₁])⟩
        have hright (ha₂ : (f a).1 ∈ U₂) (hb₂ : (f b).1 ∈ U₂) (hadj_ab : G.Adj (f a).1 (f b).1) :
            ∃ x₂ y₂ : ITDVert τ₂,
              inrJoin τ₁ τ₂ x₂ = a ∧ inrJoin τ₁ τ₂ y₂ = b ∧ (itdGraph τ₂).Adj x₂ y₂ := by
          let x₂ : ITDVert τ₂ := e₂.symm ⟨(f a).1, ha₂⟩
          let y₂ : ITDVert τ₂ := e₂.symm ⟨(f b).1, hb₂⟩
          have hx₂ : (e₂ x₂).1 = (f a).1 :=
            congrArg Subtype.val (e₂.apply_symm_apply ⟨(f a).1, ha₂⟩)
          have hy₂ : (e₂ y₂).1 = (f b).1 :=
            congrArg Subtype.val (e₂.apply_symm_apply ⟨(f b).1, hb₂⟩)
          refine ⟨x₂, y₂, hf_bij.1 (Subtype.ext ((hf_inr x₂).trans hx₂)),
            hf_bij.1 (Subtype.ext ((hf_inr y₂).trans hy₂)),
            e₂.map_rel_iff.mp (by change G.Adj (e₂ x₂).1 (e₂ y₂).1; rwa [hx₂, hy₂])⟩
        constructor
        · intro hadj_ab
          by_cases ha₁ : (f a).1 ∈ U₁
          · by_cases hb₁ : (f b).1 ∈ U₁
            · exact Or.inl (hleft ha₁ hb₁ hadj_ab)
            · have hb₂ : (f b).1 ∈ U₂ := ((f b).2).resolve_left hb₁
              have hbB : (f b).1 ∉ B := fun h => hb₁ (hBU₁ h)
              have haB : (f a).1 ∈ B := by
                by_contra ha_notB
                exact hadj (f a).1 ⟨ha₁, ha_notB⟩ (f b).1 ⟨hb₂, hbB⟩ hadj_ab
              exact Or.inr (hright (hBU₂ haB) hb₂ hadj_ab)
          · have ha₂ : (f a).1 ∈ U₂ := ((f a).2).resolve_left ha₁
            have haB : (f a).1 ∉ B := fun h => ha₁ (hBU₁ h)
            have hb₂ : (f b).1 ∈ U₂ := by
              rcases (f b).2 with hb₁ | hb₂
              · have hbB : (f b).1 ∈ B := by
                  by_contra hb_notB
                  exact hadj (f b).1 ⟨hb₁, hb_notB⟩ (f a).1 ⟨ha₂, haB⟩ hadj_ab.symm
                exact hBU₂ hbB
              · exact hb₂
            exact Or.inr (hright ha₂ hb₂ hadj_ab)
        · rintro (⟨x₁, y₁, rfl, rfl, h₁⟩ | ⟨x₂, y₂, rfl, rfl, h₂⟩)
          · rw [hf_inl, hf_inl]; exact e₁.map_rel_iff.mpr h₁
          · rw [hf_inr, hf_inr]; exact e₂.map_rel_iff.mpr h₂ }
  have hmap (u : Fin (k + 1)) :
      (labelMap (.join τ₁ τ₂) u).map (Subtype.val ∘ e) = π u := by
    rw [labelMap_join_inl, Option.map_map]
    have hcomp : (Subtype.val ∘ e) ∘ inlJoin τ₁ τ₂ = Subtype.val ∘ e₁ := by
      funext x; exact hf_inl x
    rw [hcomp]; exact hmap₁ u
  exact ⟨.join τ₁ τ₂, e, ⟨hbag, hvalid₁, hvalid₂⟩, fun h => Bool.noConfusion h,
    activeBag_eq_of_map_labelMap_eq e hmap, hmap⟩

private theorem constructibleITD_of_bag {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (joinFree : Bool) {B : Set V} (hBfin : B.Finite) :
    ConstructibleITD G k joinFree B B := by
  have h0 := constructibleITD_introduce (constructibleITD_empty G k joinFree)
    (Set.empty_subset B) hBfin (Set.disjoint_empty (B \ ∅))
    (fun _ _ _ hy => False.elim hy.1)
  exact constructibleITD_congr_set rfl (Set.union_empty B) h0

private theorem exists_isValidITD_of_constructibleITD_univ {V : Type*}
    {G : SimpleGraph V} {k : ℕ} {joinFree : Bool} {B : Set V}
    (h : ConstructibleITD G k joinFree B Set.univ)
    (hBfin : B.Finite) (hBcard : B.ncard ≤ k + 1) :
    ∃ (τ : ITDTerm k) (_ : itdGraph τ ≃g G),
      IsValidITD τ ∧ (joinFree = true → IsJoinFree τ) := by
  have hempty : ConstructibleITD G k joinFree ∅ Set.univ :=
    constructibleITD_forget h (Set.empty_subset B) hBfin hBcard
  rcases hempty (fun _ => none) (fun _ _ _ h1 => by cases h1) (by simp) with
    ⟨τ, e, hvalid, hjf, _, _⟩
  let e_univ : G.induce Set.univ ≃g G :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := Iff.rfl }
  exact ⟨τ, e.trans e_univ, hvalid, hjf⟩

private theorem exists_isValidIPD_of_hasPathwidthLe {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (hG : G.HasPathwidthLe k) :
    ∃ τ : ITDTerm k, IsValidIPD τ ∧ Nonempty (itdGraph τ ≃g G) := by
  rcases hG with ⟨m, X, hPD⟩
  have hm : 1 ≤ m := hPD.1.one_le
  let U (r : ℕ) : Set V := ⋃ (i : Fin m) (_ : i.val ≤ r), X i
  have hprefix : ∀ (r : ℕ) (hr : r < m),
      ConstructibleITD G k true (X ⟨r, hr⟩) (U r) := by
    intro r; induction r with
    | zero =>
        intro h0
        have hU0 : U 0 = X ⟨0, h0⟩ := by
          ext v; simp only [U, Set.mem_iUnion, Nat.le_zero, exists_prop]
          refine ⟨fun ⟨i, hi, hvi⟩ => ?_, fun hv => ⟨⟨0, h0⟩, rfl, hv⟩⟩
          have hi0 : i = ⟨0, h0⟩ := Fin.ext hi
          exact hi0 ▸ hvi
        rw [hU0]; exact constructibleITD_of_bag G k true (hPD.2 ⟨0, h0⟩).1
    | succ r ih =>
        intro hr1
        have hr : r < m := by omega
        let ir : Fin m := ⟨r, hr⟩
        let ir1 : Fin m := ⟨r + 1, hr1⟩
        have hforget : ConstructibleITD G k true (X ir ∩ X ir1) (U r) :=
          constructibleITD_forget (ih hr) Set.inter_subset_left (hPD.2 ir).1 (hPD.2 ir).2
        have hdisj : Disjoint (X ir1 \ (X ir ∩ X ir1)) (U r) := by
          rw [Set.disjoint_left]
          intro v ⟨hvr1, hvnot⟩ hvU
          simp only [U, Set.mem_iUnion, exists_prop] at hvU
          rcases hvU with ⟨i, hi, hvi⟩
          have hvr : v ∈ X ir := hPD.1.inter_subset_of_le
            (Fin.le_def.mpr hi) (Fin.le_def.mpr (by dsimp [ir, ir1]; omega)) ⟨hvi, hvr1⟩
          exact hvnot ⟨hvr, hvr1⟩
        have hadj : ∀ x ∈ X ir1 \ (X ir ∩ X ir1), ∀ y ∈ U r \ (X ir ∩ X ir1), ¬ G.Adj x y := by
          intro x ⟨hxr1, hxnot⟩ y ⟨hyU, hynot⟩ hxy
          have hxr : x ∉ X ir := fun h => hxnot ⟨h, hxr1⟩
          simp only [U, Set.mem_iUnion, exists_prop] at hyU
          rcases hyU with ⟨i, hi, hyi⟩
          rcases hPD.1.exists_bag_of_adj hxy with ⟨l, hxl, hyl⟩
          by_cases hlr : l.val ≤ r
          · exact hxr (hPD.1.inter_subset_of_le
              (Fin.le_def.mpr hlr) (Fin.le_def.mpr (by dsimp [ir, ir1]; omega)) ⟨hxl, hxr1⟩)
          · have hy_r : y ∈ X ir := hPD.1.inter_subset_of_le
              (Fin.le_def.mpr hi) (Fin.le_def.mpr (by dsimp [ir]; omega)) ⟨hyi, hyl⟩
            have hy_r1 : y ∈ X ir1 := hPD.1.inter_subset_of_le
              (Fin.le_def.mpr (by dsimp [ir1]; omega))
              (Fin.le_def.mpr (by dsimp [ir1]; omega)) ⟨hyi, hyl⟩
            exact hynot ⟨hy_r, hy_r1⟩
        have hintro := constructibleITD_introduce hforget Set.inter_subset_right
          (hPD.2 ir1).1 hdisj hadj
        have hU_eq : X ir1 ∪ U r = U (r + 1) := by
          ext v; simp only [U, Set.mem_union, Set.mem_iUnion, exists_prop]
          constructor
          · rintro (hvr1 | ⟨i, hi, hvi⟩)
            · exact ⟨ir1, le_rfl, hvr1⟩
            · exact ⟨i, by omega, hvi⟩
          · rintro ⟨i, hi, hvi⟩
            by_cases hir : i.val ≤ r
            · exact Or.inr ⟨i, hir, hvi⟩
            · have hi_eq : i = ir1 := Fin.ext (by dsimp [ir1]; omega)
              exact Or.inl (hi_eq ▸ hvi)
        exact constructibleITD_congr_set rfl hU_eq hintro
  have hm1 : m - 1 < m := Nat.sub_lt (by omega) zero_lt_one
  have hU_univ : U (m - 1) = Set.univ := by
    rw [← hPD.1.iUnion_eq_univ]; ext v
    simp only [U, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, _, hvi⟩ => ⟨i, hvi⟩, fun ⟨i, hvi⟩ => ⟨i, by omega, hvi⟩⟩
  have huniv : ConstructibleITD G k true (X ⟨m - 1, hm1⟩) Set.univ :=
    constructibleITD_congr_set rfl hU_univ (hprefix (m - 1) hm1)
  rcases exists_isValidITD_of_constructibleITD_univ huniv
      (hPD.2 ⟨m - 1, hm1⟩).1 (hPD.2 ⟨m - 1, hm1⟩).2 with
    ⟨τ, e, hvalid, hjf⟩
  exact ⟨τ, ⟨hvalid, hjf rfl⟩, ⟨e⟩⟩

private theorem mem_uniquePath_child_and_parent {I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {r t c s₁ s₂ : I} (hc : hT.IsChild r t c)
    (h₁ : s₁ ∈ hT.sector r c) (h₂ : s₂ ∉ hT.sector r c) :
    c ∈ (hT.uniquePath s₁ s₂).support ∧ t ∈ (hT.uniquePath s₁ s₂).support := by
  rw [hT.sector_eq_bridgeReachSet_of_isChild hc] at h₁ h₂
  have hcut : T.IsTreeCut (T.bridgeReachSet c t) c t := hT.isTreeCut_bridgeReachSet hc.adj.symm
  have hwalk : ∀ {a b : I} (p : T.Walk a b),
      a ∈ T.bridgeReachSet c t → b ∉ T.bridgeReachSet c t →
        c ∈ p.support ∧ t ∈ p.support := by
    intro a b p ha hb
    induction p with
    | nil => exact False.elim (hb ha)
    | @cons _ y _ hadj q ih =>
        by_cases hy : y ∈ T.bridgeReachSet c t
        · obtain ⟨hc_mem, ht_mem⟩ := ih hy hb
          exact ⟨List.mem_cons_of_mem _ hc_mem, List.mem_cons_of_mem _ ht_mem⟩
        · obtain ⟨rfl, rfl⟩ := hcut.unique_crossing hadj ha hy
          exact ⟨SimpleGraph.Walk.start_mem_support _,
            List.mem_cons_of_mem _ q.start_mem_support⟩
  exact hwalk (hT.uniquePath s₁ s₂) h₁ h₂

private theorem exists_constructibleITD_sector {V I₀ : Type*} [Finite I₀]
    {G : SimpleGraph V} {T₀ : SimpleGraph I₀} {X₀ : I₀ → Set V} {k : ℕ}
    (hTD₀ : G.IsTreeDecompositionOfWidthLe T₀ X₀ k) (r₀ t : I₀) :
    ConstructibleITD G k false (X₀ t) (⋃ s ∈ hTD₀.1.isTree.sector r₀ t, X₀ s) := by
  classical
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  let hT₀ := hTD₀.1.isTree
  suffices hstrong : ∀ (n : ℕ) (t : I₀), (hT₀.sector r₀ t).ncard = n →
      ConstructibleITD G k false (X₀ t) (⋃ s ∈ hT₀.sector r₀ t, X₀ s) from
    hstrong (hT₀.sector r₀ t).ncard t rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro t hcard
      have child_step : ∀ c ∈ hT₀.children r₀ t,
          ConstructibleITD G k false (X₀ t)
            (X₀ t ∪ ⋃ s ∈ hT₀.sector r₀ c, X₀ s) := by
        intro c hc
        have hss : hT₀.sector r₀ c ⊂ hT₀.sector r₀ t :=
          Set.ssubset_iff_subset_ne.mpr
            ⟨fun _ hx => hT₀.isAncestor_trans hc.isAncestor hx,
              fun heq => hT₀.notMem_sector_of_isChild hc
                (heq.symm ▸ hT₀.self_mem_sector r₀ t)⟩
        have hih_c := ih _ (hcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) c rfl
        have hforget := constructibleITD_forget hih_c
          (B := X₀ c ∩ X₀ t) Set.inter_subset_left (hTD₀.2 c).1 (hTD₀.2 c).2
        refine constructibleITD_introduce hforget Set.inter_subset_right (hTD₀.2 t).1 ?_ ?_
        · rw [Set.disjoint_left]
          intro v ⟨hvt, hvnot⟩ hvU
          obtain ⟨s, hs, hvs⟩ := Set.mem_iUnion₂.mp hvU
          have hvc : v ∈ X₀ c :=
            (hT₀.preconnected_induce_iff_forall_isPath_subset.mp
              (hTD₀.1.preconnected_fiber v)) hvs hvt (hT₀.uniquePath_isPath s t)
              (mem_uniquePath_child_and_parent hT₀ hc hs
                (hT₀.notMem_sector_of_isChild hc)).1
          exact hvnot ⟨hvc, hvt⟩
        · intro x ⟨hxt, hxnot⟩ y ⟨hyU, hynot⟩ hxy
          have hxc : x ∉ X₀ c := fun h => hxnot ⟨h, hxt⟩
          obtain ⟨s₁, hs₁, hys₁⟩ := Set.mem_iUnion₂.mp hyU
          obtain ⟨s₂, hxs₂, hys₂⟩ := hTD₀.1.exists_bag_of_adj hxy
          by_cases hs₂ : s₂ ∈ hT₀.sector r₀ c
          · have hxc' : x ∈ X₀ c :=
              (hT₀.preconnected_induce_iff_forall_isPath_subset.mp
                (hTD₀.1.preconnected_fiber x)) hxs₂ hxt (hT₀.uniquePath_isPath s₂ t)
                (mem_uniquePath_child_and_parent hT₀ hc hs₂
                  (hT₀.notMem_sector_of_isChild hc)).1
            exact hxc hxc'
          · obtain ⟨hc_mem, ht_mem⟩ := mem_uniquePath_child_and_parent hT₀ hc hs₁ hs₂
            have hyc : y ∈ X₀ c :=
              (hT₀.preconnected_induce_iff_forall_isPath_subset.mp
                (hTD₀.1.preconnected_fiber y)) hys₁ hys₂ (hT₀.uniquePath_isPath s₁ s₂) hc_mem
            have hyt : y ∈ X₀ t :=
              (hT₀.preconnected_induce_iff_forall_isPath_subset.mp
                (hTD₀.1.preconnected_fiber y)) hys₁ hys₂ (hT₀.uniquePath_isPath s₁ s₂) ht_mem
            exact hynot ⟨hyc, hyt⟩
      let seg (L : List I₀) : Set I₀ := insert t (⋃ c ∈ L, hT₀.sector r₀ c)
      have hfold : ∀ (L : List I₀), L.Nodup → (∀ c ∈ L, hT₀.IsChild r₀ t c) →
          ConstructibleITD G k false (X₀ t) (⋃ s ∈ seg L, X₀ s) := by
        intro L; induction L with
        | nil =>
            intro _ _
            have hseg : seg [] = {t} := by simp [seg]
            rw [hseg, Set.biUnion_singleton]
            exact constructibleITD_of_bag G k false (hTD₀.2 t).1
        | cons c rest ihL =>
            intro hnd hall
            obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
            have hchc : hT₀.IsChild r₀ t c := hall c List.mem_cons_self
            have hseg : seg (c :: rest) = seg rest ∪ hT₀.sector r₀ c := by
              ext s
              simp only [seg, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion, List.mem_cons,
                exists_prop]
              exact ⟨fun h => h.elim (fun h => .inl (.inl h)) fun ⟨c', hc', hs⟩ =>
                  hc'.elim (fun hc' => .inr (hc' ▸ hs))
                    fun hc' => .inl (.inr ⟨c', hc', hs⟩),
                fun h => h.elim
                  (fun h => h.elim .inl fun ⟨c', hc', hs⟩ => .inr ⟨c', .inr hc', hs⟩)
                  fun hs => .inr ⟨c, .inl rfl, hs⟩⟩
            have hcross : (⋃ s ∈ seg rest, X₀ s) ∩
                (X₀ t ∪ ⋃ s ∈ hT₀.sector r₀ c, X₀ s) ⊆ X₀ t := by
              rintro v ⟨hva, hvb⟩
              by_cases hvt : v ∈ X₀ t
              · exact hvt
              · obtain ⟨s₁, hs₁, hvs₁⟩ := Set.mem_iUnion₂.mp hva
                obtain ⟨c', hc'L, hs₁c⟩ : ∃ c' ∈ rest, s₁ ∈ hT₀.sector r₀ c' :=
                  hs₁.elim (fun h => (hvt (h ▸ hvs₁)).elim)
                    (by simp [Set.mem_iUnion, exists_prop])
                obtain ⟨s₂, hs₂, hvs₂⟩ := Set.mem_iUnion₂.mp (hvb.resolve_left hvt)
                exact (hT₀.preconnected_induce_iff_forall_isPath_subset.mp
                  (hTD₀.1.preconnected_fiber v)) hvs₁ hvs₂ (hT₀.uniquePath_isPath s₁ s₂)
                  (hT₀.mem_uniquePath_of_isChild_ne
                    (hall c' (List.mem_cons_of_mem c hc'L)) hchc
                    (fun h => hnot (h ▸ hc'L)) hs₁c hs₂)
            have hadj_cross : ∀ x ∈ (⋃ s ∈ seg rest, X₀ s) \ X₀ t,
                ∀ y ∈ (X₀ t ∪ ⋃ s ∈ hT₀.sector r₀ c, X₀ s) \ X₀ t, ¬ G.Adj x y := by
              intro x ⟨hxU₁, hxt⟩ y ⟨hyU₂, hyt⟩ hxy
              obtain ⟨s₂, hs₂, hys₂⟩ := Set.mem_iUnion₂.mp (hyU₂.resolve_left hyt)
              obtain ⟨s₃, hxs₃, hys₃⟩ := hTD₀.1.exists_bag_of_adj hxy
              by_cases hs₃ : s₃ ∈ hT₀.sector r₀ c
              · exact hxt (hcross ⟨hxU₁, Or.inr (Set.mem_iUnion₂.mpr ⟨s₃, hs₃, hxs₃⟩)⟩)
              · have hyt' : y ∈ X₀ t :=
                  (hT₀.preconnected_induce_iff_forall_isPath_subset.mp
                    (hTD₀.1.preconnected_fiber y)) hys₂ hys₃ (hT₀.uniquePath_isPath s₂ s₃)
                    (mem_uniquePath_child_and_parent hT₀ hchc hs₂ hs₃).2
                exact hyt hyt'
            have hj := constructibleITD_join
              (ihL hnd' fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
              (child_step c hchc) hcross hadj_cross
            have hU : (⋃ s ∈ seg rest, X₀ s) ∪ (X₀ t ∪ ⋃ s ∈ hT₀.sector r₀ c, X₀ s) =
                ⋃ s ∈ seg (c :: rest), X₀ s := by
              rw [hseg, Set.biUnion_union]; ext v; simp only [Set.mem_union]
              exact ⟨fun h => h.elim .inl fun h2 => h2.elim
                (fun ht => .inl (Set.mem_biUnion (Set.mem_insert _ _) ht)) .inr,
                fun h => h.elim .inl fun h2 => .inr (.inr h2)⟩
            exact constructibleITD_congr_set rfl hU hj
      have hL := hfold (hT₀.childrenFinset r₀ t).toList (Finset.nodup_toList _) fun c hc =>
        hT₀.mem_childrenFinset_iff.mp (Finset.mem_toList.mp hc)
      have hseg_eq : seg (hT₀.childrenFinset r₀ t).toList = hT₀.sector r₀ t := by
        rw [hT₀.sector_eq_insert_biUnion_children r₀ t]
        ext s; simp [seg, hT₀.mem_childrenFinset_iff]
      exact constructibleITD_congr_set rfl (by rw [hseg_eq]) hL

private theorem exists_isValidITD_of_hasTreewidthLe {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (hG : G.HasTreewidthLe k) :
    ∃ τ : ITDTerm k, IsValidITD τ ∧ Nonempty (itdGraph τ ≃g G) := by
  rcases hG with ⟨n, T₀, X₀, hTD₀⟩
  obtain ⟨r₀⟩ := hTD₀.1.isTree.connected.nonempty
  have hsec := exists_constructibleITD_sector hTD₀ r₀ r₀
  have hU_univ : (⋃ s ∈ hTD₀.1.isTree.sector r₀ r₀, X₀ s) = Set.univ := by
    rw [SimpleGraph.IsTree.sector_root, Set.biUnion_univ, hTD₀.1.iUnion_eq_univ]
  have huniv : ConstructibleITD G k false (X₀ r₀) Set.univ :=
    constructibleITD_congr_set rfl hU_univ hsec
  rcases exists_isValidITD_of_constructibleITD_univ huniv (hTD₀.2 r₀).1 (hTD₀.2 r₀).2 with
    ⟨τ, e, hvalid, _⟩
  exact ⟨τ, hvalid, ⟨e⟩⟩

/-- **Equivalence of ITD width and treewidth** (predicate form): a simple graph `G` has treewidth
at most `k` if and only if there exists a valid $k$-instructive tree decomposition
$\tau \in \mathrm{ITD}_k$ such that $G(\tau) \cong G$. -/
theorem hasTreewidthLe_iff_exists_isValidITD {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.HasTreewidthLe k ↔ ∃ τ : ITDTerm k, IsValidITD τ ∧ Nonempty (itdGraph τ ≃g G) := by
  refine ⟨exists_isValidITD_of_hasTreewidthLe, ?_⟩
  rintro ⟨τ, hvalid, ⟨e⟩⟩
  exact e.hasTreewidthLe_iff.mp hvalid.hasTreewidthLe_itdGraph

/-- **Equivalence of ITD width and treewidth** (numeric form): on a finite vertex type `V`,
$\mathrm{tw}(G) \le k$ if and only if there exists a valid $k$-instructive tree decomposition
$\tau \in \mathrm{ITD}_k$ such that $G(\tau) \cong G$. -/
theorem treewidth_le_iff_exists_isValidITD {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} :
    G.treewidth ≤ k ↔ ∃ τ : ITDTerm k, IsValidITD τ ∧ Nonempty (itdGraph τ ≃g G) := by
  rw [SimpleGraph.treewidth_le_iff, hasTreewidthLe_iff_exists_isValidITD]

/-- **Equivalence of IPD width and pathwidth** (predicate form): a simple graph `G` has pathwidth
at most `k` if and only if there exists a valid $k$-instructive path decomposition
$\tau \in \mathrm{IPD}_k$ such that $G(\tau) \cong G$. -/
theorem hasPathwidthLe_iff_exists_isValidIPD {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.HasPathwidthLe k ↔ ∃ τ : ITDTerm k, IsValidIPD τ ∧ Nonempty (itdGraph τ ≃g G) := by
  refine ⟨exists_isValidIPD_of_hasPathwidthLe, ?_⟩
  rintro ⟨τ, hvalid, ⟨e⟩⟩
  exact e.hasPathwidthLe_iff.mp hvalid.hasPathwidthLe_itdGraph

/-- **Equivalence of IPD width and pathwidth** (numeric form): on a finite vertex type `V`,
$\mathrm{pw}(G) \le k$ if and only if there exists a valid $k$-instructive path decomposition
$\tau \in \mathrm{IPD}_k$ such that $G(\tau) \cong G$. -/
theorem pathwidth_le_iff_exists_isValidIPD {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} :
    G.pathwidth ≤ k ↔ ∃ τ : ITDTerm k, IsValidIPD τ ∧ Nonempty (itdGraph τ ≃g G) := by
  rw [SimpleGraph.pathwidth_le_iff, hasPathwidthLe_iff_exists_isValidIPD]

/-! ### 3. Concrete PACE Tree Decompositions and Exact Width Computations -/

/-- The 2-bag PACE tree decomposition (`diamond.td`) of `diamondGraph` over
`SimpleGraph.pathGraph 2`, with bags `{0, 1, 2}` and `{1, 2, 3}` (corresponding to 1-indexed bags
`b 1 1 2 3` and `b 2 2 3 4`). -/
def diamondTD : Fin 2 → Set (Fin 4) :=
  ![({0, 1, 2} : Set (Fin 4)), ({1, 2, 3} : Set (Fin 4))]

@[simp]
theorem diamondTD_zero : diamondTD 0 = ({0, 1, 2} : Set (Fin 4)) := rfl

@[simp]
theorem diamondTD_one : diamondTD 1 = ({1, 2, 3} : Set (Fin 4)) := rfl

private theorem ncard_triple_le_three {α : Type*} (a b c : α) :
    ({a, b, c} : Set α).ncard ≤ 2 + 1 :=
  (Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1)

/-- The 2-bag decomposition `diamondTD` is a valid path decomposition of `SimpleGraph.diamondGraph`
of width at most `2`. -/
theorem isPathDecompositionOfWidthLe_diamondTD :
    SimpleGraph.diamondGraph.IsPathDecompositionOfWidthLe diamondTD 2 := by
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases v
    · exact ⟨0, by simp [diamondTD]⟩
    · exact ⟨0, by simp [diamondTD]⟩
    · exact ⟨0, by simp [diamondTD]⟩
    · exact ⟨1, by simp [diamondTD]⟩
  · intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.diamondGraph_adj]
  · intro i j l hij hjl v ⟨hvi, hvl⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
  · intro i
    fin_cases i <;> exact ⟨Set.toFinite _, ncard_triple_le_three _ _ _⟩

/-- The 2-bag PACE decomposition `diamondTD` over `SimpleGraph.pathGraph 2` is a valid tree
decomposition of `SimpleGraph.diamondGraph` of width at most `2`. -/
theorem isTreeDecompositionOfWidthLe_diamondTD :
    SimpleGraph.diamondGraph.IsTreeDecompositionOfWidthLe (SimpleGraph.pathGraph 2) diamondTD 2 :=
  SimpleGraph.isPathDecompositionOfWidthLe_iff_isTreeDecompositionOfWidthLe_pathGraph.mp
    isPathDecompositionOfWidthLe_diamondTD

private theorem two_le_treewidth_diamondGraph : 2 ≤ SimpleGraph.diamondGraph.treewidth := by
  let K : Finset (Fin 4) := {0, 1, 2}
  have hcl : SimpleGraph.diamondGraph.IsClique (K : Set (Fin 4)) := by decide
  have hcard : K.card = 3 := by decide
  have hle := SimpleGraph.diamondGraph.hasTreewidthLe_treewidth.card_le_of_isClique hcl
  omega

/-- The treewidth of the 4-vertex diamond graph `SimpleGraph.diamondGraph` is `2`. -/
theorem treewidth_diamondGraph : SimpleGraph.diamondGraph.treewidth = 2 := by
  apply le_antisymm
  · rw [treewidth_le_iff_exists_isValidITD]
    exact ⟨diamondJoinITD, isValidITD_diamondJoinITD, ⟨diamondJoinITDGraphIso⟩⟩
  · exact two_le_treewidth_diamondGraph

/-- The pathwidth of the 4-vertex diamond graph `SimpleGraph.diamondGraph` is `2`. -/
theorem pathwidth_diamondGraph : SimpleGraph.diamondGraph.pathwidth = 2 := by
  apply le_antisymm
  · rw [pathwidth_le_iff_exists_isValidIPD]
    exact ⟨diamondIPD, isValidIPD_diamondIPD, ⟨diamondIPDGraphIso⟩⟩
  · exact two_le_treewidth_diamondGraph.trans SimpleGraph.diamondGraph.treewidth_le_pathwidth

/-- The 4-bag PACE tree decomposition (`s td 4 3 5`) of $P_5$ (`SimpleGraph.pathGraph 5`), with
bags `B₀ = {0, 1, 2}`, `B₁ = {1, 2, 3}`, `B₂ = {2, 3, 4}`, and `B₃ = ∅` (corresponding to
1-indexed bags `b 1 1 2 3`, `b 2 2 3 4`, `b 3 3 4 5`, and `b 4`). -/
def path5TD : Fin 4 → Set (Fin 5) :=
  ![({0, 1, 2} : Set (Fin 5)), ({1, 2, 3} : Set (Fin 5)), ({2, 3, 4} : Set (Fin 5)), ∅]

@[simp]
theorem path5TD_zero : path5TD 0 = ({0, 1, 2} : Set (Fin 5)) := rfl

@[simp]
theorem path5TD_one : path5TD 1 = ({1, 2, 3} : Set (Fin 5)) := rfl

@[simp]
theorem path5TD_two : path5TD 2 = ({2, 3, 4} : Set (Fin 5)) := rfl

@[simp]
theorem path5TD_three : path5TD 3 = (∅ : Set (Fin 5)) := rfl

/-- The 4-bag PACE decomposition `(SimpleGraph.starGraph (1 : Fin 4), path5TD)` is a valid tree
decomposition of $P_5$ (`SimpleGraph.pathGraph 5`) of width at most `2`. -/
theorem isTreeDecompositionOfWidthLe_path5TD :
    (SimpleGraph.pathGraph 5).IsTreeDecompositionOfWidthLe
      (SimpleGraph.starGraph (1 : Fin 4)) path5TD 2 := by
  refine ⟨⟨SimpleGraph.isTree_starGraph (1 : Fin 4), ?_, ?_, ?_⟩, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases v
    · exact ⟨0, by simp [path5TD]⟩
    · exact ⟨0, by simp [path5TD]⟩
    · exact ⟨0, by simp [path5TD]⟩
    · exact ⟨2, by simp [path5TD]⟩
    · exact ⟨2, by simp [path5TD]⟩
  · intro u v hadj
    rw [SimpleGraph.pathGraph_adj] at hadj
    refine ⟨if u.val ≤ 2 ∧ v.val ≤ 2 then 0 else 2, ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [path5TD]
  · intro v ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · by_cases hadj : (SimpleGraph.starGraph (1 : Fin 4)).Adj a b
      · exact SimpleGraph.Adj.reachable hadj
      · have h1 : (1 : Fin 4) ∈ {t : Fin 4 | v ∈ path5TD t} := by
          revert ha hb hab hadj
          fin_cases v <;> fin_cases a <;> fin_cases b <;> simp [path5TD, SimpleGraph.starGraph_adj]
        have ha1 : a ≠ 1 := fun h => hadj (SimpleGraph.starGraph_adj.mpr ⟨hab, Or.inl h⟩)
        have hb1 : b ≠ 1 := fun h => hadj (SimpleGraph.starGraph_adj.mpr ⟨hab, Or.inr h⟩)
        have hadj1 :
            ((SimpleGraph.starGraph (1 : Fin 4)).induce {t : Fin 4 | v ∈ path5TD t}).Adj
              ⟨a, ha⟩ ⟨1, h1⟩ :=
          SimpleGraph.starGraph_adj.mpr ⟨ha1, Or.inr rfl⟩
        have hadj2 :
            ((SimpleGraph.starGraph (1 : Fin 4)).induce {t : Fin 4 | v ∈ path5TD t}).Adj
              ⟨1, h1⟩ ⟨b, hb⟩ :=
          SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hb1, Or.inl rfl⟩
        exact (SimpleGraph.Adj.reachable hadj1).trans (SimpleGraph.Adj.reachable hadj2)
  · intro t
    fin_cases t
    · exact ⟨Set.toFinite _, ncard_triple_le_three _ _ _⟩
    · exact ⟨Set.toFinite _, ncard_triple_le_three _ _ _⟩
    · exact ⟨Set.toFinite _, ncard_triple_le_three _ _ _⟩
    · exact ⟨Set.finite_empty, by simp⟩

end Papers.arxiv_2605_09732

end
