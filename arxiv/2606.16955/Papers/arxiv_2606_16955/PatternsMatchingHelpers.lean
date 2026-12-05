module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.Scycle
import Papers.arxiv_2606_16955.ExtensionsBasic
import Mathlib.Data.Finset.Sort

/-!
# Shared Construction and Conformity Helpers for 2-Edge Pattern Forcing

Reusable infrastructure for Section 3.3 of `arXiv:2606.16955`:

* `skeletonOfPairs`: building an `S`-cycle skeleton from pairs of endpoints.
* `scycle_forcing_edge` and `scycle_l_bound_of_k_bound`: cyclic homogeneity propagation along
  an `S`-cycle and length bound translation.
* `pushSubgraph`, `embedBranch`, and `exists_branch_amalgamation_forcing`: free amalgamation of
  branch forcing gadgets over a shared base copy `F₀`.
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. `S`-Cycle Skeletons and Cyclic Homogeneity Propagation -/

section SCycleHelpers

/-- Construct a skeleton subgraph from `l` pairs of distinct vertices `(x i, y i)`. -/
def skeletonOfPairs {V : Type*} {l : ℕ} (x y : Fin l → V)
    (hxy : ∀ i, x i ≠ y i) : Subgraph (⊤ : SimpleGraph V) where
  verts := ⋃ i : Fin l, {x i, y i}
  Adj u v := ∃ i : Fin l, (u = x i ∧ v = y i) ∨ (u = y i ∧ v = x i)
  adj_sub := by
    rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h
    · exact hxy i h
    · exact (hxy i).symm h
  edge_vert := by
    rintro u v ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inl rfl⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inr rfl⟩
  symm := ⟨fun _ _ ⟨i, h⟩ =>
    ⟨i, h.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h2 => Or.inl ⟨h2.2, h2.1⟩)⟩⟩

@[simp]
theorem skeletonOfPairs_verts {V : Type*} {l : ℕ} (x y : Fin l → V)
    (hxy : ∀ i, x i ≠ y i) :
    (skeletonOfPairs x y hxy).verts = ⋃ i : Fin l, {x i, y i} := by rfl

@[simp]
theorem skeletonOfPairs_adj {V : Type*} {l : ℕ} (x y : Fin l → V)
    (hxy : ∀ i, x i ≠ y i) (u v : V) :
    (skeletonOfPairs x y hxy).Adj u v ↔
      ∃ i : Fin l, (u = x i ∧ v = y i) ∨ (u = y i ∧ v = x i) := by rfl

theorem skeletonOfPairs_mem_edgeSet {V : Type*} {l : ℕ} (x y : Fin l → V)
    (hxy : ∀ i, x i ≠ y i) (i : Fin l) :
    s(x i, y i) ∈ (skeletonOfPairs x y hxy).spanningCoe.edgeSet := by
  rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj]
  exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

theorem skeletonOfPairs_edge_surj {V : Type*} {l : ℕ} (x y : Fin l → V)
    (hxy : ∀ i, x i ≠ y i) ⦃u v : V⦄ (hadj : (skeletonOfPairs x y hxy).Adj u v) :
    ∃ i : Fin l, s(u, v) = s(x i, y i) := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
  · exact ⟨i, rfl⟩
  · exact ⟨i, Sym2.eq_swap⟩

theorem skeletonOfPairs_no_isolated {V : Type*} {l : ℕ} (x y : Fin l → V)
    (hxy : ∀ i, x i ≠ y i) :
    (skeletonOfPairs x y hxy).verts ⊆ ⋃ i : Fin l, {v : V | v ∈ s(x i, y i)} := by
  intro v hv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  exact Set.mem_iUnion.mpr ⟨i, by simpa [Sym2.mem_iff] using hi⟩

/-- If `IsHomogeneous ℬ ψ` and `f₀ ∈ ℬ` is monochromatic under `pullbackColoring`, then every
copy `f ∈ ℬ` is monochromatic under `pullbackColoring`. -/
theorem isMonochromatic_pullback_of_isHomogeneous
    {W V C : Type*} [Preorder W] [Preorder V] {F : SimpleGraph W} {B : SimpleGraph V}
    {ℬ : Set (OrderedIndCopy F B)} {ψ : B.edgeSet → C}
    (hhom : IsHomogeneous ℬ ψ) {f₀ : OrderedIndCopy F B} (hf₀ : f₀ ∈ ℬ)
    (hmono₀ : IsMonochromatic F (pullbackColoring f₀.toGraphEmbedding ψ))
    {f : OrderedIndCopy F B} (hf : f ∈ ℬ) :
    IsMonochromatic F (pullbackColoring f.toGraphEmbedding ψ) := fun e₁ e₂ =>
  (hhom f₀ hf₀ f hf e₁ e₂).mp (hmono₀ e₁ e₂)

/-- Cyclic homogeneity propagation along an `S`-cycle whose skeleton edges are `s(x j, y j)`:
if `e₁` and `e₂` receive the same color in copy `0`, then `e₁` and `f` receive the same color
in copy `0`. -/
theorem scycle_forcing_edge {W V C : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {x y : Fin l → V}
    {φ : Fin l → (W ↪o V)} (hl3 : 3 ≤ l)
    (hS : IsSCycleWith Z F S (fun j => s(x j, y j)) φ)
    {e₁ e₂ f : F.edgeSet}
    {χ : Z.coe.edgeSet → C}
    (hhom : IsHomogeneous (copySet Z F (Set.range φ)) χ)
    (heq₁₂ : χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge e₁) =
      χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge e₂))
    (h0_f : Sym2.map (φ ⟨0, by omega⟩) f.1 = s(x ⟨0, by omega⟩, y ⟨0, by omega⟩))
    (h0_e₂ : Sym2.map (φ ⟨0, by omega⟩) e₂.1 = s(x ⟨1, by omega⟩, y ⟨1, by omega⟩))
    (hstep : ∀ (i : Fin l), 1 ≤ i.1 → i.1 + 1 < l →
      (Sym2.map (φ i) e₁.1 = s(x i, y i) ∧
        Sym2.map (φ i) e₂.1 = s(x (cyclicSucc i), y (cyclicSucc i))) ∨
      (Sym2.map (φ i) e₁.1 = s(x (cyclicSucc i), y (cyclicSucc i)) ∧
        Sym2.map (φ i) e₂.1 = s(x i, y i)))
    (hlast : (Sym2.map (φ ⟨l - 1, by omega⟩) e₁.1 = s(x ⟨0, by omega⟩, y ⟨0, by omega⟩) ∧
        Sym2.map (φ ⟨l - 1, by omega⟩) e₂.1 = s(x ⟨l - 1, by omega⟩, y ⟨l - 1, by omega⟩)) ∨
      (Sym2.map (φ ⟨l - 1, by omega⟩) e₁.1 = s(x ⟨l - 1, by omega⟩, y ⟨l - 1, by omega⟩) ∧
        Sym2.map (φ ⟨l - 1, by omega⟩) e₂.1 = s(x ⟨0, by omega⟩, y ⟨0, by omega⟩))) :
    χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge e₁) =
      χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge f) := by
  have he_adj : ∀ j : Fin l, Z.Adj (x j) (y j) := fun j =>
    (Subgraph.spanningCoe_le_of_le (hS.ind_copy j).copySubgraph_le)
      ((hS.edge_inter j j).mpr (Or.inl rfl))
  let c : Fin l → C := fun j =>
    χ ⟨s(⟨x j, (he_adj j).fst_mem⟩, ⟨y j, (he_adj j).snd_mem⟩), he_adj j⟩
  have hmap_eq : ∀ (i : Fin l) (g : F.edgeSet) (j : Fin l),
      Sym2.map (φ i) g.1 = s(x j, y j) →
      χ ((hS.ind_copy i).toOrderedIndCopy.mapEdge g) = c j := by
    intro i g j hmap
    dsimp only [c]
    congr 1
    apply Subtype.ext
    rw [OrderedIndCopy.mapEdge_coe]
    rcases g with ⟨gp, hgp⟩
    induction gp using Sym2.ind with
    | _ a b =>
      change s(φ i a, φ i b) = s(x j, y j) at hmap
      change s((⟨φ i a, (hS.ind_copy i).mem_verts a⟩ : Z.verts),
          (⟨φ i b, (hS.ind_copy i).mem_verts b⟩ : Z.verts)) =
        s(⟨x j, (he_adj j).fst_mem⟩, ⟨y j, (he_adj j).snd_mem⟩)
      rcases Sym2.eq_iff.mp hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
  have hc1 : χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge e₁) = c ⟨1, by omega⟩ :=
    heq₁₂.trans (hmap_eq ⟨0, by omega⟩ e₂ ⟨1, by omega⟩ h0_e₂)
  have hchain : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hml : m < l) → c ⟨1, by omega⟩ = c ⟨m, hml⟩ := by
    intro m hm1 hml
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; rfl
      · have hr1 : 1 ≤ r := by omega
        have hstep_r := hstep ⟨r, by omega⟩ hr1 hml
        have hhom_r := hhom
          ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy) ⟨⟨0, by omega⟩, rfl⟩
          ((hS.ind_copy ⟨r, by omega⟩).toOrderedIndCopy) ⟨⟨r, by omega⟩, rfl⟩
          e₁ e₂
        have heq_r : χ ((hS.ind_copy ⟨r, by omega⟩).toOrderedIndCopy.mapEdge e₁) =
            χ ((hS.ind_copy ⟨r, by omega⟩).toOrderedIndCopy.mapEdge e₂) :=
          hhom_r.mp heq₁₂
        have hs_r : cyclicSucc ⟨r, by omega⟩ = (⟨r + 1, hml⟩ : Fin l) := by
          apply Fin.ext; change (r + 1) % l = r + 1; exact Nat.mod_eq_of_lt hml
        rw [hs_r] at hstep_r
        rcases hstep_r with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hmap_eq ⟨r, by omega⟩ e₁ ⟨r, by omega⟩ h1,
            hmap_eq ⟨r, by omega⟩ e₂ ⟨r + 1, hml⟩ h2] at heq_r
          exact (ih hr1 (by omega)).trans heq_r
        · rw [hmap_eq ⟨r, by omega⟩ e₁ ⟨r + 1, hml⟩ h1,
            hmap_eq ⟨r, by omega⟩ e₂ ⟨r, by omega⟩ h2] at heq_r
          exact (ih hr1 (by omega)).trans heq_r.symm
  have hclast : c ⟨1, by omega⟩ = c ⟨l - 1, by omega⟩ := hchain (l - 1) (by omega) (by omega)
  have hhom_last := hhom
    ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy) ⟨⟨0, by omega⟩, rfl⟩
    ((hS.ind_copy ⟨l - 1, by omega⟩).toOrderedIndCopy) ⟨⟨l - 1, by omega⟩, rfl⟩
    e₁ e₂
  have heq_last : χ ((hS.ind_copy ⟨l - 1, by omega⟩).toOrderedIndCopy.mapEdge e₁) =
      χ ((hS.ind_copy ⟨l - 1, by omega⟩).toOrderedIndCopy.mapEdge e₂) :=
    hhom_last.mp heq₁₂
  have hc0 : c ⟨l - 1, by omega⟩ = c ⟨0, by omega⟩ := by
    rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hmap_eq ⟨l - 1, by omega⟩ e₁ ⟨0, by omega⟩ h1,
        hmap_eq ⟨l - 1, by omega⟩ e₂ ⟨l - 1, by omega⟩ h2] at heq_last
      exact heq_last.symm
    · rw [hmap_eq ⟨l - 1, by omega⟩ e₁ ⟨l - 1, by omega⟩ h1,
        hmap_eq ⟨l - 1, by omega⟩ e₂ ⟨0, by omega⟩ h2] at heq_last
      exact heq_last
  exact hc1.trans (hclast.trans (hc0.trans (hmap_eq ⟨0, by omega⟩ f ⟨0, by omega⟩ h0_f).symm))

/-- Translate the `k` lower bound for `separated`/`overtop`/`crossing` into the `S`-cycle length
bound of `isConform_of_isSCycleWith`. -/
theorem scycle_l_bound_of_k_bound {W : Type*} (F : SimpleGraph W) {n k : ℕ}
    (hk : max (8 : ℕ∞)
      (max (min (2 * F.eoddGirth) ((4 * n + 2 : ℕ) : ℕ∞)) ((2 * n + 4 : ℕ) : ℕ∞)) ≤ k) :
    max (10 : ℕ∞)
      (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞)) ((2 * n + 6 : ℕ) : ℕ∞)) ≤
        ((k + 2 : ℕ) : ℕ∞) := by
  have h8 : 8 ≤ k := ENat.natCast_le_natCast.mp ((le_max_left _ _).trans hk)
  have h24 : 2 * n + 4 ≤ k :=
    ENat.natCast_le_natCast.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have h10_le : ((10 : ℕ) : ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr (by omega)
  have h26_le : ((2 * n + 6 : ℕ) : ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.mpr (by omega)
  refine max_le h10_le (max_le ?_ h26_le)
  rcases min_le_iff.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hk)) with hog | h4n
  · refine (min_le_left _ _).trans ?_
    by_cases htop : F.eoddGirth = ⊤
    · have h2top : (2 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by decide)
      rw [htop, h2top] at hog
      exact absurd hog (not_le_of_gt (lt_top_iff_ne_top.mpr (ENat.natCast_ne_top k)))
    · let g := F.eoddGirth.toNat
      have hg : (g : ℕ∞) = F.eoddGirth := ENat.natCast_toNat htop
      rw [← hg] at hog ⊢
      have hog' : ((2 * g : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
        rw [Nat.cast_mul]; exact hog
      have h2g : 2 * g ≤ k := ENat.natCast_le_natCast.mp hog'
      have h2g2 : ((2 * g + 2 : ℕ) : ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞) :=
        ENat.natCast_le_natCast.mpr (by omega)
      rw [Nat.cast_add, Nat.cast_mul] at h2g2
      exact h2g2
  · have h4n' : 4 * n + 2 ≤ k := ENat.natCast_le_natCast.mp h4n
    exact (min_le_right _ _).trans (ENat.natCast_le_natCast.mpr (by omega))

end SCycleHelpers

/-! ### 2. Branch Embedding and Free Amalgamation over `F₀` -/

section BranchAmalgamation

/-- Underlying vertex map of `embedBranch`, sending `ψ₀ w` to `extInl w` and all other branch
vertices to interleaved `(i, a)`-tagged coordinates. -/
def embedBranchFun {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] (i : I) (ψ₀ : W ↪o A) (a : A) : ExtVert W I A :=
  let pre := Finset.univ.filter fun w : W => ψ₀ w = a
  if hne : pre.Nonempty then extInl (pre.min' hne)
  else toLex ((Finset.univ.filter fun w : W => ψ₀ w ≤ a).sup (fun w => (w : WithBot W)),
    ((toLex (i, a) : I ×ₗ A) : WithBot (I ×ₗ A)))

private lemma embedBranchFun_eq_of_mem {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] (i : I) (ψ₀ : W ↪o A) (w : W) :
    embedBranchFun i ψ₀ (ψ₀ w) = extInl w := by
  dsimp only [embedBranchFun]
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    exact congrArg extInl (ψ₀.injective (Finset.mem_filter.mp hmem).2)
  · exact (hne ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩).elim

private lemma embedBranchFun_eq_of_notMem {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] (i : I) (ψ₀ : W ↪o A) {a : A} (ha : a ∉ Set.range ψ₀) :
    embedBranchFun i ψ₀ a =
      toLex ((Finset.univ.filter fun w : W => ψ₀ w ≤ a).sup (fun w => (w : WithBot W)),
        ((toLex (i, a) : I ×ₗ A) : WithBot (I ×ₗ A))) := by
  dsimp only [embedBranchFun]
  split_ifs with hne
  · obtain ⟨w, hw⟩ := hne
    exact (ha ⟨w, (Finset.mem_filter.mp hw).2⟩).elim
  · rfl

private lemma embedBranchFun_strictMono {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] (i : I) (ψ₀ : W ↪o A) :
    StrictMono (embedBranchFun (I := I) i ψ₀) := by
  intro a₁ a₂ ha
  by_cases h₁ : a₁ ∈ Set.range ψ₀ <;> by_cases h₂ : a₂ ∈ Set.range ψ₀
  · obtain ⟨w₁, rfl⟩ := h₁
    obtain ⟨w₂, rfl⟩ := h₂
    rw [embedBranchFun_eq_of_mem, embedBranchFun_eq_of_mem]
    exact (extInl : W ↪o ExtVert W I A).strictMono (ψ₀.lt_iff_lt.mp ha)
  · obtain ⟨w₁, rfl⟩ := h₁
    rw [embedBranchFun_eq_of_mem, embedBranchFun_eq_of_notMem i ψ₀ h₂,
      extInl_apply, Prod.Lex.toLex_lt_toLex]
    have hmem : w₁ ∈ Finset.univ.filter fun w : W => ψ₀ w ≤ a₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, ha.le⟩
    have hle : (w₁ : WithBot W) ≤
        (Finset.univ.filter fun w : W => ψ₀ w ≤ a₂).sup (fun w => (w : WithBot W)) :=
      Finset.le_sup (f := fun w : W => (w : WithBot W)) hmem
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, WithBot.bot_lt_coe _⟩
  · obtain ⟨w₂, rfl⟩ := h₂
    rw [embedBranchFun_eq_of_notMem i ψ₀ h₁, embedBranchFun_eq_of_mem,
      extInl_apply, Prod.Lex.toLex_lt_toLex]
    refine Or.inl ?_
    have hsub : ∀ w ∈ Finset.univ.filter (fun w : W => ψ₀ w ≤ a₁),
        (w : WithBot W) < (w₂ : WithBot W) := fun w hw =>
      WithBot.coe_lt_coe.mpr (ψ₀.lt_iff_lt.mp ((Finset.mem_filter.mp hw).2.trans_lt ha))
    generalize Finset.univ.filter (fun w : W => ψ₀ w ≤ a₁) = S at hsub ⊢
    induction S using Finset.induction_on with
    | empty => simp [WithBot.bot_lt_coe]
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      have ha' := hsub a (Finset.mem_insert_self a s)
      have hs := ih fun w hw => hsub w (Finset.mem_insert_of_mem hw)
      rcases le_total (a : WithBot W) (s.sup fun w => (w : WithBot W)) with hle | hle
      · rwa [sup_of_le_right hle]
      · rwa [sup_of_le_left hle]
  · rw [embedBranchFun_eq_of_notMem i ψ₀ h₁, embedBranchFun_eq_of_notMem i ψ₀ h₂,
      Prod.Lex.toLex_lt_toLex]
    have hle : (Finset.univ.filter fun w : W => ψ₀ w ≤ a₁).sup (fun w => (w : WithBot W)) ≤
        (Finset.univ.filter fun w : W => ψ₀ w ≤ a₂).sup (fun w => (w : WithBot W)) :=
      Finset.sup_mono fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.trans ha.le⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, WithBot.coe_lt_coe.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, ha⟩))⟩

/-- Order embedding of a branch vertex order `A` into `ExtVert W I A` identifying `ψ₀ : W ↪o A`
with `extInl : W ↪o ExtVert W I A` and tagging all other vertices with branch index `i`. -/
def embedBranch {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] (i : I) (ψ₀ : W ↪o A) : A ↪o ExtVert W I A :=
  OrderEmbedding.ofStrictMono (embedBranchFun i ψ₀) (embedBranchFun_strictMono i ψ₀)

theorem embedBranch_apply {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] (i : I) (ψ₀ : W ↪o A) (a : A) :
    embedBranch i ψ₀ a = embedBranchFun i ψ₀ a := by rfl

theorem embedBranch_apply_of_mem {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] (i : I) (ψ₀ : W ↪o A) (w : W) :
    embedBranch i ψ₀ (ψ₀ w) = extInl w :=
  embedBranchFun_eq_of_mem i ψ₀ w

theorem embedBranch_trans_eq {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] (i : I) (ψ₀ : W ↪o A) :
    ψ₀.trans (embedBranch i ψ₀) = extInl := by
  ext w
  exact embedBranch_apply_of_mem i ψ₀ w

theorem embedBranch_mem_range_extInl_iff {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] {i : I} {ψ₀ : W ↪o A} {a : A} :
    embedBranch i ψ₀ a ∈ Set.range (extInl : W ↪o ExtVert W I A) ↔ a ∈ Set.range ψ₀ := by
  refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hw⟩ => ⟨w, hw ▸ (embedBranch_apply_of_mem i ψ₀ w).symm⟩⟩
  by_contra hnot
  rw [embedBranch_apply, embedBranchFun_eq_of_notMem i ψ₀ hnot] at hw
  have h2 := congrArg (fun x => (ofLex x).2) hw
  rw [extInl_apply] at h2
  exact WithBot.bot_ne_coe h2

theorem range_embedBranch_inter {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] [Fintype W] {i₁ i₂ : I} (hi : i₁ ≠ i₂) (ψ₁ ψ₂ : W ↪o A) :
    Set.range (embedBranch i₁ ψ₁) ∩ Set.range (embedBranch i₂ ψ₂) =
      Set.range (extInl : W ↪o ExtVert W I A) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a₁, rfl⟩, ⟨a₂, ha₂⟩⟩
    by_cases h₁ : a₁ ∈ Set.range ψ₁
    · exact embedBranch_mem_range_extInl_iff.mpr h₁
    · have h₂ : a₂ ∉ Set.range ψ₂ := by
        rintro ⟨w, rfl⟩
        apply h₁
        have hmem : embedBranch i₁ ψ₁ a₁ ∈ Set.range (extInl : W ↪o ExtVert W I A) :=
          ⟨w, (ha₂.symm.trans (embedBranch_apply_of_mem i₂ ψ₂ w)).symm⟩
        exact embedBranch_mem_range_extInl_iff.mp hmem
      rw [embedBranch_apply, embedBranchFun_eq_of_notMem i₂ ψ₂ h₂,
        embedBranch_apply, embedBranchFun_eq_of_notMem i₁ ψ₁ h₁] at ha₂
      have h2 := congrArg (fun z => (ofLex z).2) ha₂
      exact (hi (congrArg (fun z => (ofLex z).1) (WithBot.coe_injective h2)).symm).elim
  · rintro ⟨w, rfl⟩
    exact ⟨⟨ψ₁ w, embedBranch_apply_of_mem i₁ ψ₁ w⟩,
      ⟨ψ₂ w, embedBranch_apply_of_mem i₂ ψ₂ w⟩⟩

/-- Push forward a subgraph of `(⊤ : SimpleGraph A)` along an order embedding `η : A ↪o V`. -/
def pushSubgraph {A V : Type*} [Preorder A] [Preorder V] (η : A ↪o V)
    (B : Subgraph (⊤ : SimpleGraph A)) : Subgraph (⊤ : SimpleGraph V) where
  verts := η '' B.verts
  Adj u v := ∃ a b : A, η a = u ∧ η b = v ∧ B.Adj a b
  adj_sub := by
    rintro u v ⟨a, b, rfl, rfl, hadj⟩ h
    exact B.loopless.irrefl a (η.injective h ▸ hadj)
  edge_vert := by
    rintro u v ⟨a, _, ha, _, hadj⟩
    exact ⟨a, hadj.fst_mem, ha⟩
  symm := ⟨fun _ _ ⟨a, b, ha, hb, hadj⟩ => ⟨b, a, hb, ha, hadj.symm⟩⟩

@[simp]
theorem pushSubgraph_verts {A V : Type*} [Preorder A] [Preorder V] (η : A ↪o V)
    (B : Subgraph (⊤ : SimpleGraph A)) :
    (pushSubgraph η B).verts = η '' B.verts := by rfl

theorem pushSubgraph_adj_apply {A V : Type*} [Preorder A] [Preorder V] (η : A ↪o V)
    (B : Subgraph (⊤ : SimpleGraph A)) (a b : A) :
    (pushSubgraph η B).Adj (η a) (η b) ↔ B.Adj a b :=
  ⟨fun ⟨_, _, ha, hb, hadj⟩ => η.injective ha ▸ η.injective hb ▸ hadj,
   fun hadj => ⟨a, b, rfl, rfl, hadj⟩⟩

/-- Graph isomorphism between `B.coe` and `(pushSubgraph η B).coe`. -/
noncomputable def isoPushSubgraph {A V : Type*} [Preorder A] [Preorder V] (η : A ↪o V)
    (B : Subgraph (⊤ : SimpleGraph A)) : B.coe ≃g (pushSubgraph η B).coe where
  toFun a := ⟨η a.1, ⟨a.1, a.2, rfl⟩⟩
  invFun v := ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
  left_inv a := Subtype.ext
    (η.injective (Classical.choose_spec (⟨a.1, a.2, rfl⟩ : η a.1 ∈ η '' B.verts)).2)
  right_inv v := Subtype.ext (Classical.choose_spec v.2).2
  map_rel_iff' := fun {a b} => pushSubgraph_adj_apply η B a.1 b.1

theorem pushSubgraph_isIndCopyIn {W A V : Type*} [Preorder W] [Preorder A] [Preorder V]
    {η : A ↪o V} {B : Subgraph (⊤ : SimpleGraph A)} {F : SimpleGraph W} {φ : W ↪o A}
    (h : IsIndCopyIn B F φ) :
    IsIndCopyIn (pushSubgraph η B) F (φ.trans η) where
  mem_verts w := ⟨φ w, h.mem_verts w, rfl⟩
  map_adj_iff u v := (pushSubgraph_adj_apply η B (φ u) (φ v)).trans (h.map_adj_iff u v)

theorem pushSubgraph_isConform {W A V : Type*} [LinearOrder W] [LinearOrder A] [LinearOrder V]
    {B : Subgraph (⊤ : SimpleGraph A)} [Finite B.verts]
    {η : A ↪o V} {F : SimpleGraph W}
    {ℬ : Set (W ↪o A)} {n : ℕ}
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ)
    (hconf : IsConform F B.coe (copySet B F ℬ) n) :
    IsConform F (pushSubgraph η B).coe
      (copySet (pushSubgraph η B) F ((fun φ : W ↪o A => φ.trans η) '' ℬ)) n := by
  let g := isoPushSubgraph η B
  have : Finite (pushSubgraph η B).verts :=
    Set.Finite.to_subtype ((Set.finite_coe_iff.mp ‹Finite B.verts›).image η)
  have hlift : ∀ f : OrderedIndCopy F (pushSubgraph η B).coe,
      f ∈ copySet (pushSubgraph η B) F ((fun φ : W ↪o A => φ.trans η) '' ℬ) →
      ∃ φ ∈ ℬ, ∀ hφ : φ ∈ ℬ, g.symm.toEmbedding.comp f.toGraphEmbedding =
        (hB φ hφ).toOrderedIndCopy.toGraphEmbedding := by
    intro f hf
    rw [mem_copySet_iff] at hf
    obtain ⟨φ, hφ, hφeq⟩ := hf
    refine ⟨φ, hφ, fun _ => ?_⟩
    refine DFunLike.ext _ _ fun w => Subtype.ext ?_
    have hw : (f w : V) = η (φ w) := congrArg (fun h => h w) hφeq.symm
    exact η.injective ((Classical.choose_spec (f w).2).2.trans hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f₁ hf₁ f₂ hf₂ hne
    obtain ⟨φ₁, hφ₁, h1⟩ := hlift f₁ hf₁
    obtain ⟨φ₂, hφ₂, h2⟩ := hlift f₂ hf₂
    have hne' : (hB φ₁ hφ₁).toOrderedIndCopy ≠ (hB φ₂ hφ₂).toOrderedIndCopy := by
      intro heq
      apply hne
      ext w
      have hw1 : g.symm (f₁ w) = ⟨φ₁ w, (hB φ₁ hφ₁).mem_verts w⟩ :=
        congrArg (fun k => k w) (h1 hφ₁)
      have hw2 : g.symm (f₂ w) = ⟨φ₂ w, (hB φ₂ hφ₂).mem_verts w⟩ :=
        congrArg (fun k => k w) (h2 hφ₂)
      have hsub : g.symm (f₁ w) = g.symm (f₂ w) :=
        hw1.trans ((congrArg (fun k => k w) heq).trans hw2.symm)
      exact congrArg Subtype.val (g.symm.injective hsub)
    have hcl := hconf.clean ((hB φ₁ hφ₁).toOrderedIndCopy_mem_copySet hφ₁)
      ((hB φ₂ hφ₂).toOrderedIndCopy_mem_copySet hφ₂) hne'
    have himg : ∀ (f : OrderedIndCopy F (pushSubgraph η B).coe) (φ : W ↪o A) (hφ : φ ∈ ℬ),
        g.symm.toEmbedding.comp f.toGraphEmbedding = (hB φ hφ).toOrderedIndCopy.toGraphEmbedding →
        Set.range f = g '' Set.range (hB φ hφ).toOrderedIndCopy := by
      intro f φ hφ heq
      ext x
      refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨y, ⟨w, hw⟩, hy⟩ => ?_⟩
      · refine ⟨⟨φ w, (hB φ hφ).mem_verts w⟩, ⟨w, rfl⟩, ?_⟩
        have hgw : g.symm (f w) = ⟨φ w, (hB φ hφ).mem_verts w⟩ := congrArg (fun k => k w) heq
        rw [← hw, ← hgw, g.apply_symm_apply]
      · refine ⟨w, ?_⟩
        have hgw : g.symm (f w) = ⟨φ w, (hB φ hφ).mem_verts w⟩ := congrArg (fun k => k w) heq
        have hgw' : f w = g ⟨φ w, (hB φ hφ).mem_verts w⟩ := by
          rw [← hgw, g.apply_symm_apply]
        have hy' : y = ⟨φ w, (hB φ hφ).mem_verts w⟩ := hw.symm
        rw [hgw', ← hy', hy]
    rw [himg f₁ φ₁ hφ₁ (h1 hφ₁), himg f₂ φ₂ hφ₂ (h2 hφ₂)]
    rcases hcl with hs | ⟨u, v, huv, heq⟩
    · refine Or.inl fun x hx y hy => ?_
      obtain ⟨a, ha₁, rfl⟩ := hx.1
      obtain ⟨a', ha₂, haeq⟩ := hx.2
      obtain rfl := g.injective haeq
      obtain ⟨b, hb₁, rfl⟩ := hy.1
      obtain ⟨b', hb₂, hbeq⟩ := hy.2
      obtain rfl := g.injective hbeq
      exact congrArg g (hs ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩)
    · refine Or.inr ⟨g u, g v, g.map_rel_iff.mpr huv, ?_⟩
      rw [← Set.image_inter g.injective, heq, Set.image_pair]
  · exact (cliqueNum_eq_of_copy_of_hom g.toCopy g.symm.toHom).trans hconf.cliqueNum_eq
  · rw [g.symm.eoddGirth_eq]
    exact hconf.eoddGirth_ge
  · intro f hf x y hne p hp ⟨v, hv_supp, hv_range⟩ hplen
    obtain ⟨φ, hφ, h1⟩ := hlift f hf
    let p' := p.map g.symm.toHom
    have hp'_path : p'.IsPath := hp.map g.symm.injective
    have hv_supp' : g.symm v ∈ p'.support :=
      Walk.support_map g.symm.toHom p ▸ List.mem_map_of_mem hv_supp
    have hv_notin' : g.symm v ∉ Set.range (hB φ hφ).toOrderedIndCopy := by
      rintro ⟨w, hw⟩
      apply hv_range
      refine ⟨w, ?_⟩
      have hgw : g.symm (f w) = ⟨φ w, (hB φ hφ).mem_verts w⟩ := congrArg (fun k => k w) (h1 hφ)
      exact g.symm.injective (hgw.trans hw)
    have hx_eq : g.symm (f x) = (hB φ hφ).toOrderedIndCopy x :=
      congrArg (fun k => k x) (h1 hφ)
    have hy_eq : g.symm (f y) = (hB φ hφ).toOrderedIndCopy y :=
      congrArg (fun k => k y) (h1 hφ)
    let p'' := p'.copy hx_eq hy_eq
    have hp''_path : p''.IsPath :=
      { support_nodup := by rw [Walk.support_copy]; exact hp'_path.support_nodup
        edges_nodup := by rw [Walk.edges_copy]; exact hp'_path.edges_nodup }
    have hv_supp'' : g.symm v ∈ p''.support := (Walk.support_copy p' hx_eq hy_eq).symm ▸ hv_supp'
    have hp''_len : p''.length = p.length :=
      (Walk.length_copy p' hx_eq hy_eq).trans (Walk.length_map g.symm.toHom p)
    have hres := hconf.nInduced _ ((hB φ hφ).toOrderedIndCopy_mem_copySet hφ)
      hne p'' hp''_path ⟨g.symm v, hv_supp'', hv_notin'⟩ (hp''_len.symm ▸ hplen)
    exact hp''_len ▸ hres

theorem pushSubgraph_inf_eq_copySubgraph {W A I : Type*} [LinearOrder W] [LinearOrder A]
    [LinearOrder I] {η₁ η₂ : A ↪o ExtVert W I A} {B₁ B₂ : Subgraph (⊤ : SimpleGraph A)}
    {F : SimpleGraph W} {ψ₁ ψ₂ : W ↪o A}
    (hB₁ : IsIndCopyIn B₁ F ψ₁) (hB₂ : IsIndCopyIn B₂ F ψ₂)
    (hcomp₁ : ψ₁.trans η₁ = extInl) (hcomp₂ : ψ₂.trans η₂ = extInl)
    (hrange : Set.range η₁ ∩ Set.range η₂ = Set.range (extInl : W ↪o ExtVert W I A)) :
    pushSubgraph η₁ B₁ ⊓ pushSubgraph η₂ B₂ = copySubgraph F extInl := by
  have h1_le : copySubgraph F extInl ≤ pushSubgraph η₁ B₁ := by
    rw [← hcomp₁]
    exact (pushSubgraph_isIndCopyIn hB₁).copySubgraph_le
  have h2_le : copySubgraph F extInl ≤ pushSubgraph η₂ B₂ := by
    rw [← hcomp₂]
    exact (pushSubgraph_isIndCopyIn hB₂).copySubgraph_le
  refine le_antisymm ?_ (le_inf h1_le h2_le)
  refine ⟨fun v ⟨⟨a₁, _, ha₁⟩, ⟨a₂, _, ha₂⟩⟩ => ?_, fun u v ⟨hadj₁, hadj₂⟩ => ?_⟩
  · have hv_inter : v ∈ Set.range η₁ ∩ Set.range η₂ := ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
    rw [hrange] at hv_inter
    exact hv_inter
  · obtain ⟨a₁, b₁, rfl, rfl, hab₁⟩ := hadj₁
    obtain ⟨a₂, b₂, ha₂, hb₂, _⟩ := hadj₂
    have ha_in : η₁ a₁ ∈ Set.range η₁ ∩ Set.range η₂ := ⟨⟨a₁, rfl⟩, ⟨a₂, ha₂⟩⟩
    have hb_in : η₁ b₁ ∈ Set.range η₁ ∩ Set.range η₂ := ⟨⟨b₁, rfl⟩, ⟨b₂, hb₂⟩⟩
    rw [hrange] at ha_in hb_in
    obtain ⟨wa, hwa⟩ := ha_in
    obtain ⟨wb, hwb⟩ := hb_in
    have hwa' : η₁ a₁ = η₁ (ψ₁ wa) := hwa.symm.trans (congrArg (fun f => f wa) hcomp₁.symm)
    have hwb' : η₁ b₁ = η₁ (ψ₁ wb) := hwb.symm.trans (congrArg (fun f => f wb) hcomp₁.symm)
    rw [← hwa, ← hwb, copySubgraph_adj_apply]
    exact (hB₁.map_adj_iff wa wb).mp (η₁.injective hwa' ▸ η₁.injective hwb' ▸ hab₁)

/-- Free amalgamation of per-edge forcing gadgets over `F₀`: given for every
`f ∈ E(F) \ {e₁, e₂}` an `F`-system `(Bf f, ℬf f)` on a finite linearly ordered carrier `Vf`
with distinguished copy `ψ₀ f` forcing `χ(e₁) = χ(f)` whenever `χ(e₁) = χ(e₂)`, gluing all
branches along `ψ₀ f ≅ F₀` yields a global forcing system for `(e₁, e₂)`. -/
theorem exists_branch_amalgamation_forcing
    {W C : Type*} [Finite W] [LinearOrder W] (F : SimpleGraph W) (e₁ e₂ : F.edgeSet)
    (Vf : Type) [Finite Vf] [LinearOrder Vf]
    (n : ℕ) (P : Prop)
    (Bf : F.edgeSet → Subgraph (⊤ : SimpleGraph Vf))
    (ℬf : F.edgeSet → Set (W ↪o Vf))
    (ψ₀ : F.edgeSet → (W ↪o Vf))
    (hψ₀ : ∀ f : F.edgeSet, f ≠ e₁ → f ≠ e₂ → ψ₀ f ∈ ℬf f)
    (hBf : ∀ f : F.edgeSet, f ≠ e₁ → f ≠ e₂ → ∀ φ ∈ ℬf f, IsIndCopyIn (Bf f) F φ)
    (hforce_f : ∀ f : F.edgeSet, ∀ hf1 : f ≠ e₁, ∀ hf2 : f ≠ e₂,
      ∀ (χ : (Bf f).coe.edgeSet → C),
        IsHomogeneous (copySet (Bf f) F (ℬf f)) χ →
        χ ((hBf f hf1 hf2 (ψ₀ f) (hψ₀ f hf1 hf2)).toOrderedIndCopy.mapEdge e₁) =
          χ ((hBf f hf1 hf2 (ψ₀ f) (hψ₀ f hf1 hf2)).toOrderedIndCopy.mapEdge e₂) →
        χ ((hBf f hf1 hf2 (ψ₀ f) (hψ₀ f hf1 hf2)).toOrderedIndCopy.mapEdge e₁) =
          χ ((hBf f hf1 hf2 (ψ₀ f) (hψ₀ f hf1 hf2)).toOrderedIndCopy.mapEdge f))
    (hconf_f : P → ∀ f : F.edgeSet, f ≠ e₁ → f ≠ e₂ →
      IsConform F (Bf f).coe (copySet (Bf f) F (ℬf f)) n) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V)
      (B : Subgraph (⊤ : SimpleGraph V)) (ℬ : Set (W ↪o V)) (φ₀ : W ↪o V),
      φ₀ ∈ ℬ ∧
      (∀ φ ∈ ℬ, IsIndCopyIn B F φ) ∧
      (∀ (ψ : B.coe.edgeSet → C),
        IsHomogeneous (copySet B F ℬ) ψ →
        ∀ (hφ₀ : φ₀ ∈ ℬ) (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ),
        ψ ((hB φ₀ hφ₀).toOrderedIndCopy.mapEdge e₁) =
          ψ ((hB φ₀ hφ₀).toOrderedIndCopy.mapEdge e₂) →
        IsMonochromatic F (pullbackColoring (hB φ₀ hφ₀).toOrderedIndCopy.toGraphEmbedding ψ)) ∧
      (P → IsConform F B.coe (copySet B F ℬ) n) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype Vf := Fintype.ofFinite Vf
  let isoU := (Finset.univ : Finset W).orderIsoOfFin Finset.card_univ
  let eW : Fin (Fintype.card W) ≃o W :=
    RelIso.ofSurjective
      ⟨⟨fun i => (isoU i).1, fun a b h => isoU.injective (Subtype.ext h)⟩,
        fun {_ _} => isoU.map_rel_iff⟩
      (fun w => let ⟨i, hi⟩ := isoU.surjective ⟨w, Finset.mem_univ w⟩; ⟨i, congrArg Subtype.val hi⟩)
  let s : Finset F.edgeSet := Finset.univ.filter fun f : F.edgeSet => f ≠ e₁ ∧ f ≠ e₂
  by_cases hs : s.Nonempty
  · let eE : F.edgeSet ≃ Fin (Fintype.card F.edgeSet) := Fintype.equivFin F.edgeSet
    let sFin : Finset (Fin (Fintype.card F.edgeSet)) := s.map eE.toEmbedding
    let invS : sFin → s := fun k =>
      ⟨eE.symm k.1, by
        obtain ⟨f, hf, hfk⟩ := Finset.mem_map.mp k.2
        have hfeq : eE.symm k.1 = f := eE.symm_apply_eq.mpr hfk.symm
        exact hfeq ▸ hf⟩
    let V : Type := ExtVert (Fin (Fintype.card W)) sFin Vf
    let η : sFin → (Vf ↪o V) := fun i =>
      embedBranch i (eW.toOrderEmbedding.trans (ψ₀ (invS i).1))
    let Bs : sFin → Subgraph (⊤ : SimpleGraph V) := fun i => pushSubgraph (η i) (Bf (invS i).1)
    let ℬs : sFin → Set (W ↪o V) := fun i =>
      (fun φ : W ↪o Vf => φ.trans (η i)) '' ℬf (invS i).1
    let φ₀ : W ↪o V := eW.symm.toOrderEmbedding.trans extInl
    let B : Subgraph (⊤ : SimpleGraph V) := ⨆ i ∈ (Finset.univ : Finset sFin), Bs i
    let ℬ : Set (W ↪o V) := ⋃ i ∈ (Finset.univ : Finset sFin), ℬs i
    have hi_prop : ∀ i : sFin, (invS i).1 ≠ e₁ ∧ (invS i).1 ≠ e₂ :=
      fun i => (Finset.mem_filter.mp (invS i).2).2
    have hcomp_i : ∀ i : sFin, (ψ₀ (invS i).1).trans (η i) = φ₀ := by
      intro i
      ext w
      have h1 : (eW.toOrderEmbedding.trans (ψ₀ (invS i).1)) (eW.symm w) = ψ₀ (invS i).1 w := by
        simp [RelEmbedding.trans_apply]
      calc η i (ψ₀ (invS i).1 w)
          = embedBranch i (eW.toOrderEmbedding.trans (ψ₀ (invS i).1))
              ((eW.toOrderEmbedding.trans (ψ₀ (invS i).1)) (eW.symm w)) := by rw [h1]
        _ = extInl (eW.symm w) := embedBranch_apply_of_mem i _ (eW.symm w)
    have hφ₀_i : ∀ i : sFin, φ₀ ∈ ℬs i := fun i =>
      ⟨ψ₀ (invS i).1, hψ₀ (invS i).1 (hi_prop i).1 (hi_prop i).2, hcomp_i i⟩
    have hBs_ind : ∀ i : sFin, ∀ φ ∈ ℬs i, IsIndCopyIn (Bs i) F φ := by
      rintro i _ ⟨φ, hφ, rfl⟩
      exact pushSubgraph_isIndCopyIn (hBf (invS i).1 (hi_prop i).1 (hi_prop i).2 φ hφ)
    have hBs_conf : P → ∀ i : sFin, IsConform F (Bs i).coe (copySet (Bs i) F (ℬs i)) n :=
      fun hP i => pushSubgraph_isConform
        (hBf (invS i).1 (hi_prop i).1 (hi_prop i).2)
        (hconf_f hP (invS i).1 (hi_prop i).1 (hi_prop i).2)
    have hinter_ij : ∀ i ∈ (Finset.univ : Finset sFin), ∀ j ∈ (Finset.univ : Finset sFin),
        i ≠ j → Bs i ⊓ Bs j = copySubgraph F φ₀ := by
      intro i _ j _ hij
      have h1_le : copySubgraph F φ₀ ≤ Bs i := by
        rw [← hcomp_i i]
        exact (pushSubgraph_isIndCopyIn
          (hBf (invS i).1 (hi_prop i).1 (hi_prop i).2
            (ψ₀ (invS i).1) (hψ₀ (invS i).1 (hi_prop i).1 (hi_prop i).2))).copySubgraph_le
      have h2_le : copySubgraph F φ₀ ≤ Bs j := by
        rw [← hcomp_i j]
        exact (pushSubgraph_isIndCopyIn
          (hBf (invS j).1 (hi_prop j).1 (hi_prop j).2
            (ψ₀ (invS j).1) (hψ₀ (invS j).1 (hi_prop j).1 (hi_prop j).2))).copySubgraph_le
      refine le_antisymm ?_ (le_inf h1_le h2_le)
      refine ⟨fun v ⟨⟨a₁, _, ha₁⟩, ⟨a₂, _, ha₂⟩⟩ => ?_, fun u v ⟨hadj₁, hadj₂⟩ => ?_⟩
      · have hv_inter : v ∈ Set.range (η i) ∩ Set.range (η j) := ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
        rw [range_embedBranch_inter hij _ _] at hv_inter
        obtain ⟨k, rfl⟩ := hv_inter
        exact ⟨eW k, by simp [φ₀]⟩
      · obtain ⟨a₁, b₁, rfl, rfl, hab₁⟩ := hadj₁
        obtain ⟨a₂, b₂, ha₂, hb₂, _⟩ := hadj₂
        have ha_in : η i a₁ ∈ Set.range (η i) ∩ Set.range (η j) := ⟨⟨a₁, rfl⟩, ⟨a₂, ha₂⟩⟩
        have hb_in : η i b₁ ∈ Set.range (η i) ∩ Set.range (η j) := ⟨⟨b₁, rfl⟩, ⟨b₂, hb₂⟩⟩
        rw [range_embedBranch_inter hij _ _] at ha_in hb_in
        obtain ⟨ka, hka⟩ := ha_in
        obtain ⟨kb, hkb⟩ := hb_in
        have hwa : φ₀ (eW ka) = η i a₁ := by simpa [φ₀] using hka
        have hwb : φ₀ (eW kb) = η i b₁ := by simpa [φ₀] using hkb
        have hwa' : η i a₁ = η i (ψ₀ (invS i).1 (eW ka)) :=
          hwa.symm.trans (congrArg (fun f => f (eW ka)) (hcomp_i i).symm)
        have hwb' : η i b₁ = η i (ψ₀ (invS i).1 (eW kb)) :=
          hwb.symm.trans (congrArg (fun f => f (eW kb)) (hcomp_i i).symm)
        rw [← hwa, ← hwb, copySubgraph_adj_apply]
        exact ((hBf (invS i).1 (hi_prop i).1 (hi_prop i).2
          (ψ₀ (invS i).1) (hψ₀ (invS i).1 (hi_prop i).1 (hi_prop i).2)).map_adj_iff
          (eW ka) (eW kb)).mp ((η i).injective hwa' ▸ (η i).injective hwb' ▸ hab₁)
    obtain ⟨f₀, hf₀_mem⟩ := hs
    let i₀ : sFin := ⟨eE f₀, Finset.mem_map.mpr ⟨f₀, hf₀_mem, rfl⟩⟩
    have huniv_ne : (Finset.univ : Finset sFin).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    have hφ₀_all : φ₀ ∈ ℬ := Set.mem_biUnion (Finset.mem_univ i₀) (hφ₀_i i₀)
    have hBs_ind_sub : ∀ i : sFin, ∀ u v : Vf, B.Adj (η i u) (η i v) ↔ (Bf (invS i).1).Adj u v := by
      intro i u v
      refine ⟨fun hadj => ?_, fun hadj =>
        (le_biSup Bs (Finset.mem_univ i)).2
          ((pushSubgraph_adj_apply (η i) (Bf (invS i).1) u v).mpr hadj)⟩
      obtain ⟨j, hj⟩ := Subgraph.iSup_adj.mp hadj
      obtain ⟨_, hadj_j⟩ := Subgraph.iSup_adj.mp hj
      by_cases hij : i = j
      · subst hij
        exact (pushSubgraph_adj_apply (η i) (Bf (invS i).1) u v).mp hadj_j
      · have hu_in : η i u ∈ Set.range (η i) ∩ Set.range (η j) :=
          ⟨Set.mem_range_self u, let ⟨x, _, hx⟩ := hadj_j.fst_mem; ⟨x, hx⟩⟩
        have hv_in : η i v ∈ Set.range (η i) ∩ Set.range (η j) :=
          ⟨Set.mem_range_self v, let ⟨x, _, hx⟩ := hadj_j.snd_mem; ⟨x, hx⟩⟩
        rw [range_embedBranch_inter hij _ _] at hu_in hv_in
        obtain ⟨ka, hka⟩ := hu_in
        obtain ⟨kb, hkb⟩ := hv_in
        have hwa : φ₀ (eW ka) = η i u := by simpa [φ₀] using hka
        have hwb : φ₀ (eW kb) = η i v := by simpa [φ₀] using hkb
        have hF : F.Adj (eW ka) (eW kb) :=
          ((hBs_ind j φ₀ (hφ₀_i j)).map_adj_iff (eW ka) (eW kb)).mp
            (hwa ▸ hwb ▸ hadj_j)
        have hBsi : (Bs i).Adj (η i u) (η i v) :=
          hwa ▸ hwb ▸ ((hBs_ind i φ₀ (hφ₀_i i)).map_adj_iff (eW ka) (eW kb)).mpr hF
        exact (pushSubgraph_adj_apply (η i) (Bf (invS i).1) u v).mp hBsi
    have hB_all : ∀ φ ∈ ℬ, IsIndCopyIn B F φ := by
      intro φ hφ
      obtain ⟨i, _, φ', hφ', rfl⟩ := Set.mem_iUnion₂.mp hφ
      have hind := hBf (invS i).1 (hi_prop i).1 (hi_prop i).2 φ' hφ'
      have hle : Bs i ≤ B := le_biSup Bs (Finset.mem_univ i)
      exact ⟨fun w => hle.1 ⟨φ' w, hind.mem_verts w, rfl⟩,
        fun u v => (hBs_ind_sub i (φ' u) (φ' v)).trans (hind.map_adj_iff u v)⟩
    refine ⟨V, inferInstance, inferInstance, B, ℬ, φ₀, hφ₀_all, hB_all, ?_, ?_⟩
    · intro ψ hhom hφ₀ hB heq₁₂
      have hcol_e : ∀ g : F.edgeSet,
          ψ ((hB φ₀ hφ₀).toOrderedIndCopy.mapEdge e₁) =
          ψ ((hB φ₀ hφ₀).toOrderedIndCopy.mapEdge g) := by
        intro g
        by_cases hg1 : g = e₁
        · subst hg1; rfl
        · by_cases hg2 : g = e₂
          · subst hg2; exact heq₁₂
          · have hg_mem : g ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg1, hg2⟩
            let ig : sFin := ⟨eE g, Finset.mem_map.mpr ⟨g, hg_mem, rfl⟩⟩
            have hinv_eq : (invS ig).1 = g := eE.symm_apply_apply g
            have hle : Bs ig ≤ B := le_biSup Bs (Finset.mem_univ ig)
            let emb : (Bf g).coe ↪g B.coe :=
              { toFun := fun a =>
                  ⟨η ig a.1, hle.1 ⟨a.1, hinv_eq.symm ▸ a.2, rfl⟩⟩
                inj' := fun a b h => Subtype.ext ((η ig).injective (congrArg Subtype.val h))
                map_rel_iff' := fun {a b} =>
                  (hBs_ind_sub ig a.1 b.1).trans (by rw [hinv_eq]; rfl) }
            let χ : (Bf g).coe.edgeSet → C := pullbackColoring emb ψ
            have hhom_ig : IsHomogeneous (copySet (Bf g) F (ℬf g)) χ := by
              intro f₁ hf₁ f₂ hf₂ a b
              rw [mem_copySet_iff] at hf₁ hf₂
              let ψ₁ := f₁.valOrderEmbedding.trans (η ig)
              let ψ₂ := f₂.valOrderEmbedding.trans (η ig)
              have hψ₁ : ψ₁ ∈ ℬ :=
                Set.mem_biUnion (Finset.mem_univ ig)
                  ⟨f₁.valOrderEmbedding, hinv_eq.symm ▸ hf₁, rfl⟩
              have hψ₂ : ψ₂ ∈ ℬ :=
                Set.mem_biUnion (Finset.mem_univ ig)
                  ⟨f₂.valOrderEmbedding, hinv_eq.symm ▸ hf₂, rfl⟩
              have hmap : ∀ (f : OrderedIndCopy F (Bf g).coe)
                  (hmem : f.valOrderEmbedding.trans (η ig) ∈ ℬ) (e : F.edgeSet),
                  χ (f.mapEdge e) = ψ ((hB _ hmem).toOrderedIndCopy.mapEdge e) := by
                intro f hmem e
                dsimp only [χ]
                rw [pullbackColoring_apply]
                congr 1; apply Subtype.ext
                simp only [OrderedIndCopy.mapEdge_coe]
                rcases e with ⟨ep, hep⟩
                induction ep using Sym2.ind with
                | _ u v => rfl
              rw [hmap f₁ hψ₁ a, hmap f₁ hψ₁ b, hmap f₂ hψ₂ a, hmap f₂ hψ₂ b]
              exact hhom ((hB ψ₁ hψ₁).toOrderedIndCopy) hψ₁
                ((hB ψ₂ hψ₂).toOrderedIndCopy) hψ₂ a b
            have hψ₀_ig := hψ₀ g hg1 hg2
            have hB_ig := hBf g hg1 hg2
            have hcomp_g : (ψ₀ g).trans (η ig) = φ₀ := by
              have h := hcomp_i ig
              rwa [hinv_eq] at h
            have hmap₀ : ∀ e : F.edgeSet,
                χ ((hB_ig (ψ₀ g) hψ₀_ig).toOrderedIndCopy.mapEdge e) =
                  ψ ((hB φ₀ hφ₀).toOrderedIndCopy.mapEdge e) := by
              intro e
              dsimp only [χ]
              rw [pullbackColoring_apply]
              congr 1; apply Subtype.ext
              simp only [OrderedIndCopy.mapEdge_coe]
              rcases e with ⟨ep, hep⟩
              induction ep using Sym2.ind with
              | _ u v =>
                change s(emb ((hB_ig (ψ₀ g) hψ₀_ig).toOrderedIndCopy u),
                    emb ((hB_ig (ψ₀ g) hψ₀_ig).toOrderedIndCopy v)) =
                  s((hB φ₀ hφ₀).toOrderedIndCopy u, (hB φ₀ hφ₀).toOrderedIndCopy v)
                have hu : (emb ((hB_ig (ψ₀ g) hψ₀_ig).toOrderedIndCopy u) : V) =
                    ((hB φ₀ hφ₀).toOrderedIndCopy u : V) := congrArg (fun k => k u) hcomp_g
                have hv : (emb ((hB_ig (ψ₀ g) hψ₀_ig).toOrderedIndCopy v) : V) =
                    ((hB φ₀ hφ₀).toOrderedIndCopy v : V) := congrArg (fun k => k v) hcomp_g
                exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)
            have heq_ig : χ ((hB_ig (ψ₀ g) hψ₀_ig).toOrderedIndCopy.mapEdge e₁) =
                χ ((hB_ig (ψ₀ g) hψ₀_ig).toOrderedIndCopy.mapEdge e₂) := by
              rw [hmap₀ e₁, hmap₀ e₂]; exact heq₁₂
            have hres := hforce_f g hg1 hg2 χ hhom_ig heq_ig
            rw [hmap₀ e₁, hmap₀ g] at hres
            exact hres
      intro g₁ g₂
      exact (hcol_e g₁).symm.trans (hcol_e g₂)
    · intro hP
      exact (isConform_biSup (Finset.univ : Finset sFin) huniv_ne Bs ℬs F φ₀ n
        (fun i _ => inferInstance) (fun i _ => hBs_ind i) (fun i _ => hBs_conf hP i)
        (fun i _ => hφ₀_i i) hinter_ij).2.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    let φ₀ : W ↪o Fin (Fintype.card W) := eW.symm.toOrderEmbedding
    let B : Subgraph (⊤ : SimpleGraph (Fin (Fintype.card W))) := copySubgraph F φ₀
    let ℬ : Set (W ↪o Fin (Fintype.card W)) := {φ₀}
    refine ⟨Fin (Fintype.card W), inferInstance, inferInstance, B, ℬ, φ₀,
      Set.mem_singleton _, ?_, ?_, ?_⟩
    · rintro φ rfl
      exact isIndCopyIn_copySubgraph F φ₀
    · intro ψ _ hφ₀ hB heq₁₂ g₁ g₂
      have hpair : ∀ g : F.edgeSet, g = e₁ ∨ g = e₂ := by
        intro g
        by_contra hnot
        push Not at hnot
        have hmem : g ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hnot⟩
        rw [hs] at hmem
        exact Finset.notMem_empty g hmem
      rcases hpair g₁ with rfl | rfl <;> rcases hpair g₂ with rfl | rfl
      · rfl
      · exact heq₁₂
      · exact heq₁₂.symm
      · rfl
    · intro _
      exact isConform_singleton_copySubgraph F φ₀ n

end BranchAmalgamation

/-! ### 3. Shared Branch-Forcing and Skeleton Builders -/

section PatternHelpers

theorem edgeMin_adj_edgeMax {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e : F.edgeSet) : F.Adj (edgeMin e.1) (edgeMax e.1) := by
  have he : s(edgeMin e.1, edgeMax e.1) ∈ F.edgeSet := by
    rw [mk_edgeMin_edgeMax]; exact e.2
  exact F.mem_edgeSet.mp he

theorem sym2_eq_of_ordered_pair {A : Type*} [LinearOrder A]
    {a₁ b₁ a₂ b₂ : A} (h1 : a₁ < b₁) (h2 : a₂ < b₂) (heq : s(a₁, b₁) = s(a₂, b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨ha, hb⟩
  · exfalso; subst ha; subst hb; exact lt_asymm h1 h2

theorem copySubgraph_mem_edgeSet_of_endpoints {W V : Type*} [Preorder W] [Preorder V]
    (F : SimpleGraph W) (φ : W ↪o V) {a b : W} (hab : F.Adj a b)
    {u v : V} (hu : φ a = u) (hv : φ b = v) :
    s(u, v) ∈ (copySubgraph F φ).spanningCoe.edgeSet := by
  rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj, ← hu, ← hv, copySubgraph_adj_apply]
  exact hab

theorem map_edge_eq_of_endpoints {W V : Type*} [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} (φ : W ↪o V) (g : F.edgeSet)
    {u v : V} (hu : φ (edgeMin g.1) = u) (hv : φ (edgeMax g.1) = v) :
    Sym2.map φ g.1 = s(u, v) := by
  have hg := mk_edgeMin_edgeMax g.1
  rw [← hg]
  change s(φ (edgeMin g.1), φ (edgeMax g.1)) = s(u, v)
  rw [hu, hv]

/-- Send `u₁, u₂, u₃` to `v₁, v₂, v₃` respectively and all other vertices to `v₄`. -/
noncomputable def mapFour {W A : Type*} [LinearOrder W]
    (u₁ u₂ u₃ _u₄ : W) (v₁ v₂ v₃ v₄ : A) (w : W) : A := by
  classical
  exact if w = u₁ then v₁ else if w = u₂ then v₂ else if w = u₃ then v₃ else v₄

theorem mapFour_eval {W A : Type*} [LinearOrder W]
    {u₁ u₂ u₃ u₄ : W} (h12 : u₁ < u₂) (h23 : u₂ < u₃) (h34 : u₃ < u₄)
    (v₁ v₂ v₃ v₄ : A) :
    mapFour u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ u₁ = v₁ ∧
    mapFour u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ u₂ = v₂ ∧
    mapFour u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ u₃ = v₃ ∧
    mapFour u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ u₄ = v₄ := by
  have h13 : u₁ < u₃ := h12.trans h23
  have h14 : u₁ < u₄ := h13.trans h34
  have h24 : u₂ < u₄ := h23.trans h34
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [mapFour, h12.ne', h13.ne', h14.ne', h23.ne', h24.ne', h34.ne']

theorem mapFour_strictMono {W A : Type*} [LinearOrder W] [LinearOrder A]
    {u₁ u₂ u₃ u₄ : W} (h12 : u₁ < u₂) (h23 : u₂ < u₃) (h34 : u₃ < u₄)
    {v₁ v₂ v₃ v₄ : A} (hv12 : v₁ < v₂) (hv23 : v₂ < v₃) (hv34 : v₃ < v₄) :
    ∀ a ∈ ({u₁, u₂, u₃, u₄} : Finset W), ∀ b ∈ ({u₁, u₂, u₃, u₄} : Finset W),
      a < b → mapFour u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ a < mapFour u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ b := by
  obtain ⟨e1, e2, e3, e4⟩ := mapFour_eval h12 h23 h34 v₁ v₂ v₃ v₄
  have h13 : u₁ < u₃ := h12.trans h23
  have h14 : u₁ < u₄ := h13.trans h34
  have h24 : u₂ < u₄ := h23.trans h34
  have hv13 : v₁ < v₃ := hv12.trans hv23
  have hv14 : v₁ < v₄ := hv13.trans hv34
  have hv24 : v₂ < v₄ := hv23.trans hv34
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  all_goals first
    | exact (lt_irrefl _ hab).elim
    | exact (lt_asymm hab (by assumption)).elim
    | (rw [e1, e2]; exact hv12)
    | (rw [e1, e3]; exact hv13)
    | (rw [e1, e4]; exact hv14)
    | (rw [e2, e3]; exact hv23)
    | (rw [e2, e4]; exact hv24)
    | (rw [e3, e4]; exact hv34)

theorem mapFour_image {W A : Type*} [LinearOrder W]
    {u₁ u₂ u₃ u₄ : W} (h12 : u₁ < u₂) (h23 : u₂ < u₃) (h34 : u₃ < u₄)
    (v₁ v₂ v₃ v₄ : A) :
    mapFour u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ '' (({u₁, u₂, u₃, u₄} : Finset W) : Set W) =
      {v₁, v₂, v₃, v₄} := by
  obtain ⟨e1, e2, e3, e4⟩ := mapFour_eval h12 h23 h34 v₁ v₂ v₃ v₄
  ext z
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl e1
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr (Or.inl e3))
    · exact Or.inr (Or.inr (Or.inr e4))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨u₁, Or.inl rfl, e1⟩
    · exact ⟨u₂, Or.inr (Or.inl rfl), e2⟩
    · exact ⟨u₃, Or.inr (Or.inr (Or.inl rfl)), e3⟩
    · exact ⟨u₄, Or.inr (Or.inr (Or.inr rfl)), e4⟩

theorem amalgamate_branch_forcing
    {W C Vf : Type*} [Finite W] [LinearOrder W] [Finite Vf] [LinearOrder Vf]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (n : ℕ) (P : Prop)
    (hbranch : ∀ (f : F.edgeSet), f ≠ e₁ → f ≠ e₂ →
      ∃ (Z : Subgraph (⊤ : SimpleGraph Vf)) (ℬ : Set (W ↪o Vf)) (ψ₀ : W ↪o Vf),
        ψ₀ ∈ ℬ ∧
        (∀ φ ∈ ℬ, IsIndCopyIn Z F φ) ∧
        (∀ (χ : Z.coe.edgeSet → C),
          IsHomogeneous (copySet Z F ℬ) χ →
          ∀ (hψ₀ : ψ₀ ∈ ℬ) (hB : ∀ φ ∈ ℬ, IsIndCopyIn Z F φ),
          χ ((hB ψ₀ hψ₀).toOrderedIndCopy.mapEdge e₁) =
            χ ((hB ψ₀ hψ₀).toOrderedIndCopy.mapEdge e₂) →
          χ ((hB ψ₀ hψ₀).toOrderedIndCopy.mapEdge e₁) =
            χ ((hB ψ₀ hψ₀).toOrderedIndCopy.mapEdge f)) ∧
        (P → IsConform F Z.coe (copySet Z F ℬ) n)) :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V)
      (B : Subgraph (⊤ : SimpleGraph V)) (ℬ : Set (W ↪o V)) (φ₀ : W ↪o V),
      φ₀ ∈ ℬ ∧
      (∀ φ ∈ ℬ, IsIndCopyIn B F φ) ∧
      (∀ (ψ : B.coe.edgeSet → C),
        IsHomogeneous (copySet B F ℬ) ψ →
        ∀ (hφ₀ : φ₀ ∈ ℬ) (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ),
        ψ ((hB φ₀ hφ₀).toOrderedIndCopy.mapEdge e₁) =
          ψ ((hB φ₀ hφ₀).toOrderedIndCopy.mapEdge e₂) →
        IsMonochromatic F (pullbackColoring (hB φ₀ hφ₀).toOrderedIndCopy.toGraphEmbedding ψ)) ∧
      (P → IsConform F B.coe (copySet B F ℬ) n) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype Vf := Fintype.ofFinite Vf
  let isoV := (Finset.univ : Finset Vf).orderIsoOfFin Finset.card_univ
  let eV : Fin (Fintype.card Vf) ≃o Vf :=
    RelIso.ofSurjective
      ⟨⟨fun i => (isoV i).1, fun a b h => isoV.injective (Subtype.ext h)⟩,
        fun {_ _} => isoV.map_rel_iff⟩
      (fun v => let ⟨i, hi⟩ := isoV.surjective ⟨v, Finset.mem_univ v⟩; ⟨i, congrArg Subtype.val hi⟩)
  let V0 : Type := Fin (Fintype.card Vf)
  let ηV : Vf ↪o V0 := eV.symm.toOrderEmbedding
  by_cases hex : ∃ f₀ : F.edgeSet, f₀ ≠ e₁ ∧ f₀ ≠ e₂
  · obtain ⟨f₀, hf₀1, hf₀2⟩ := hex
    let fallback : W ↪o V0 := (hbranch f₀ hf₀1 hf₀2).choose_spec.choose_spec.choose.trans ηV
    let Bf : F.edgeSet → Subgraph (⊤ : SimpleGraph V0) := fun f =>
      if hf : f ≠ e₁ ∧ f ≠ e₂ then pushSubgraph ηV (hbranch f hf.1 hf.2).choose else ⊥
    let ℬf : F.edgeSet → Set (W ↪o V0) := fun f =>
      if hf : f ≠ e₁ ∧ f ≠ e₂ then
        (fun φ : W ↪o Vf => φ.trans ηV) '' (hbranch f hf.1 hf.2).choose_spec.choose
      else ∅
    let ψ₀ : F.edgeSet → (W ↪o V0) := fun f =>
      if hf : f ≠ e₁ ∧ f ≠ e₂ then
        (hbranch f hf.1 hf.2).choose_spec.choose_spec.choose.trans ηV
      else fallback
    have hspec : ∀ (f : F.edgeSet) (hf1 : f ≠ e₁) (hf2 : f ≠ e₂),
        Bf f = pushSubgraph ηV (hbranch f hf1 hf2).choose ∧
        ℬf f = (fun φ : W ↪o Vf => φ.trans ηV) '' (hbranch f hf1 hf2).choose_spec.choose ∧
        ψ₀ f = (hbranch f hf1 hf2).choose_spec.choose_spec.choose.trans ηV := by
      intro f hf1 hf2
      have hf : f ≠ e₁ ∧ f ≠ e₂ := ⟨hf1, hf2⟩
      exact ⟨by dsimp only [Bf]; split_ifs; rfl,
        by dsimp only [ℬf]; split_ifs; rfl,
        by dsimp only [ψ₀]; split_ifs; rfl⟩
    have hψ₀_all : ∀ f : F.edgeSet, f ≠ e₁ → f ≠ e₂ → ψ₀ f ∈ ℬf f := by
      intro f hf1 hf2
      obtain ⟨_, h2, h3⟩ := hspec f hf1 hf2; rw [h2, h3]
      exact ⟨_, (hbranch f hf1 hf2).choose_spec.choose_spec.choose_spec.1, rfl⟩
    have hBf_all : ∀ f : F.edgeSet, f ≠ e₁ → f ≠ e₂ → ∀ φ ∈ ℬf f, IsIndCopyIn (Bf f) F φ := by
      intro f hf1 hf2
      obtain ⟨h1, h2, _⟩ := hspec f hf1 hf2; rw [h1, h2]
      rintro _ ⟨φ, hφ, rfl⟩
      exact pushSubgraph_isIndCopyIn
        ((hbranch f hf1 hf2).choose_spec.choose_spec.choose_spec.2.1 φ hφ)
    exact exists_branch_amalgamation_forcing (C := C) F e₁ e₂ V0 n P Bf ℬf ψ₀
      hψ₀_all hBf_all
      (fun f hf1 hf2 χ hhom heq => by
        obtain ⟨h1, h2, h3⟩ := hspec f hf1 hf2
        have hψ₀_mem := hψ₀_all f hf1 hf2
        have hB_mem := hBf_all f hf1 hf2
        let Zf := (hbranch f hf1 hf2).choose
        let ℬZ := (hbranch f hf1 hf2).choose_spec.choose
        let ψZ := (hbranch f hf1 hf2).choose_spec.choose_spec.choose
        have hZ_spec := (hbranch f hf1 hf2).choose_spec.choose_spec.choose_spec
        have hψZ : ψZ ∈ ℬZ := hZ_spec.1
        have hBZ : ∀ φ ∈ ℬZ, IsIndCopyIn Zf F φ := hZ_spec.2.1
        let emb : Zf.coe ↪g (Bf f).coe :=
          { toFun := fun a => ⟨ηV a.1, h1 ▸ ⟨a.1, a.2, rfl⟩⟩
            inj' := fun a b h => Subtype.ext (ηV.injective (congrArg Subtype.val h))
            map_rel_iff' := fun {a b} => by
              have hrel : (Bf f).Adj (ηV a.1) (ηV b.1) ↔ Zf.Adj a.1 b.1 := by
                rw [h1]; exact pushSubgraph_adj_apply ηV Zf a.1 b.1
              exact hrel }
        let χZ : Zf.coe.edgeSet → C := pullbackColoring emb χ
        have hhomZ : IsHomogeneous (copySet Zf F ℬZ) χZ := by
          intro g₁ hg₁ g₂ hg₂ a b
          rw [mem_copySet_iff] at hg₁ hg₂
          have hg₁' : g₁.valOrderEmbedding.trans ηV ∈ ℬf f := by
            rw [h2]; exact ⟨g₁.valOrderEmbedding, hg₁, rfl⟩
          have hg₂' : g₂.valOrderEmbedding.trans ηV ∈ ℬf f := by
            rw [h2]; exact ⟨g₂.valOrderEmbedding, hg₂, rfl⟩
          have hmap : ∀ (g : OrderedIndCopy F Zf.coe)
              (hmem : g.valOrderEmbedding.trans ηV ∈ ℬf f) (e : F.edgeSet),
              χZ (g.mapEdge e) = χ ((hB_mem _ hmem).toOrderedIndCopy.mapEdge e) := by
            intro g hmem e
            dsimp only [χZ]
            rw [pullbackColoring_apply]
            congr 1; apply Subtype.ext
            simp only [OrderedIndCopy.mapEdge_coe]
            rcases e with ⟨ep, hep⟩
            induction ep using Sym2.ind with
            | _ u v => rfl
          rw [hmap g₁ hg₁' a, hmap g₁ hg₁' b, hmap g₂ hg₂' a, hmap g₂ hg₂' b]
          exact hhom ((hB_mem _ hg₁').toOrderedIndCopy) hg₁'
            ((hB_mem _ hg₂').toOrderedIndCopy) hg₂' a b
        have hmap₀ : ∀ e : F.edgeSet,
            χZ ((hBZ ψZ hψZ).toOrderedIndCopy.mapEdge e) =
              χ ((hB_mem (ψ₀ f) hψ₀_mem).toOrderedIndCopy.mapEdge e) := by
          intro e
          dsimp only [χZ]
          rw [pullbackColoring_apply]
          congr 1; apply Subtype.ext
          simp only [OrderedIndCopy.mapEdge_coe]
          rcases e with ⟨ep, hep⟩
          induction ep using Sym2.ind with
          | _ u v =>
            change s(emb ((hBZ ψZ hψZ).toOrderedIndCopy u),
                emb ((hBZ ψZ hψZ).toOrderedIndCopy v)) =
              s((hB_mem (ψ₀ f) hψ₀_mem).toOrderedIndCopy u,
                (hB_mem (ψ₀ f) hψ₀_mem).toOrderedIndCopy v)
            have hu : (emb ((hBZ ψZ hψZ).toOrderedIndCopy u) : V0) =
                ((hB_mem (ψ₀ f) hψ₀_mem).toOrderedIndCopy u : V0) :=
              congrArg (fun k => k u) h3.symm
            have hv : (emb ((hBZ ψZ hψZ).toOrderedIndCopy v) : V0) =
                ((hB_mem (ψ₀ f) hψ₀_mem).toOrderedIndCopy v : V0) :=
              congrArg (fun k => k v) h3.symm
            exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)
        have heqZ : χZ ((hBZ ψZ hψZ).toOrderedIndCopy.mapEdge e₁) =
            χZ ((hBZ ψZ hψZ).toOrderedIndCopy.mapEdge e₂) := by
          rw [hmap₀ e₁, hmap₀ e₂]; exact heq
        have hres := hZ_spec.2.2.1 χZ hhomZ hψZ hBZ heqZ
        rwa [hmap₀ e₁, hmap₀ f] at hres)
      (fun hP f hf1 hf2 => by
        obtain ⟨h1, h2, _⟩ := hspec f hf1 hf2; rw [h1, h2]
        have hZ_spec := (hbranch f hf1 hf2).choose_spec.choose_spec.choose_spec
        have : Finite (hbranch f hf1 hf2).choose.verts := Subtype.finite
        exact pushSubgraph_isConform hZ_spec.2.1 (hZ_spec.2.2.2 hP))
  · push Not at hex
    let isoW := (Finset.univ : Finset W).orderIsoOfFin Finset.card_univ
    let eW : Fin (Fintype.card W) ≃o W :=
      RelIso.ofSurjective
        ⟨⟨fun i => (isoW i).1, fun a b h => isoW.injective (Subtype.ext h)⟩,
          fun {_ _} => isoW.map_rel_iff⟩
        (fun w =>
          let ⟨i, hi⟩ := isoW.surjective ⟨w, Finset.mem_univ w⟩; ⟨i, congrArg Subtype.val hi⟩)
    let φ₀ : W ↪o Fin (Fintype.card W) := eW.symm.toOrderEmbedding
    refine ⟨Fin (Fintype.card W), inferInstance, inferInstance, copySubgraph F φ₀, {φ₀}, φ₀,
      Set.mem_singleton _, fun _ h => (Set.mem_singleton_iff.mp h) ▸ isIndCopyIn_copySubgraph F φ₀,
      ?_, fun _ => isConform_singleton_copySubgraph F φ₀ n⟩
    intro ψ _ hφ₀ hB heq₁₂ g₁ g₂
    have hpair : ∀ g : F.edgeSet, g = e₁ ∨ g = e₂ := by
      intro g
      by_cases hg1 : g = e₁
      · exact Or.inl hg1
      · exact Or.inr (hex g hg1)
    rcases hpair g₁ with rfl | rfl <;> rcases hpair g₂ with rfl | rfl
    · rfl
    · exact heq₁₂
    · exact heq₁₂.symm
    · rfl

theorem scycle_branch_forcing
    {W C Af : Type*} [Fintype W] [LinearOrder W] [LinearOrder Af]
    (F : SimpleGraph W) (e₁ e₂ f : F.edgeSet) (n : ℕ)
    {l : ℕ} (hl5 : 5 ≤ l)
    (ι₀ : W ↪o Af)
    (x y : Fin l → Af)
    (hxy : ∀ j : Fin l, x j < y j)
    (hxy_inj : ∀ i j : Fin l, x i = x j → y i = y j → i = j)
    (hconsec_A : ∀ i j : Fin l, i ≠ j →
      (x i = x j ∨ x i = y j ∨ y i = x j ∨ y i = y j) →
      j = cyclicSucc i ∨ i = cyclicSucc j)
    (hS_range_ι₀ : ∀ j : Fin l, ∀ a ∈ ({x j, y j} : Set Af),
      a ∈ Set.range ι₀ ↔ j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩)
    (K : Fin l → Finset W)
    (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b)
    (hK0 : K ⟨0, by omega⟩ = Finset.univ)
    (hι0 : ι ⟨0, by omega⟩ = ι₀)
    (hKi_img : ∀ i : Fin l, i ≠ ⟨0, by omega⟩ →
      ι i '' (K i : Set W) = {x i, y i, x (cyclicSucc i), y (cyclicSucc i)})
    (h0_f : ι₀ (edgeMin f.1) = x ⟨0, by omega⟩ ∧ ι₀ (edgeMax f.1) = y ⟨0, by omega⟩)
    (h0_e₂ : ι₀ (edgeMin e₂.1) = x ⟨1, by omega⟩ ∧ ι₀ (edgeMax e₂.1) = y ⟨1, by omega⟩)
    (hstep : ∀ (i : Fin l), 1 ≤ i.1 → i.1 + 1 < l →
      (edgeMin e₁.1 ∈ K i ∧ edgeMax e₁.1 ∈ K i ∧
        edgeMin e₂.1 ∈ K i ∧ edgeMax e₂.1 ∈ K i) ∧
      ((ι i (edgeMin e₁.1) = x i ∧ ι i (edgeMax e₁.1) = y i ∧
        ι i (edgeMin e₂.1) = x (cyclicSucc i) ∧ ι i (edgeMax e₂.1) = y (cyclicSucc i)) ∨
       (ι i (edgeMin e₁.1) = x (cyclicSucc i) ∧ ι i (edgeMax e₁.1) = y (cyclicSucc i) ∧
        ι i (edgeMin e₂.1) = x i ∧ ι i (edgeMax e₂.1) = y i)))
    (hlast : (edgeMin e₁.1 ∈ K ⟨l - 1, by omega⟩ ∧ edgeMax e₁.1 ∈ K ⟨l - 1, by omega⟩ ∧
        edgeMin e₂.1 ∈ K ⟨l - 1, by omega⟩ ∧ edgeMax e₂.1 ∈ K ⟨l - 1, by omega⟩) ∧
      ((ι ⟨l - 1, by omega⟩ (edgeMin e₁.1) = x ⟨0, by omega⟩ ∧
        ι ⟨l - 1, by omega⟩ (edgeMax e₁.1) = y ⟨0, by omega⟩ ∧
        ι ⟨l - 1, by omega⟩ (edgeMin e₂.1) = x ⟨l - 1, by omega⟩ ∧
        ι ⟨l - 1, by omega⟩ (edgeMax e₂.1) = y ⟨l - 1, by omega⟩) ∨
       (ι ⟨l - 1, by omega⟩ (edgeMin e₁.1) = x ⟨l - 1, by omega⟩ ∧
        ι ⟨l - 1, by omega⟩ (edgeMax e₁.1) = y ⟨l - 1, by omega⟩ ∧
        ι ⟨l - 1, by omega⟩ (edgeMin e₂.1) = x ⟨0, by omega⟩ ∧
        ι ⟨l - 1, by omega⟩ (edgeMax e₂.1) = y ⟨0, by omega⟩))) :
    ∃ (Z : Subgraph (⊤ : SimpleGraph (ExtVert Af (Fin l) W)))
      (ℬ : Set (W ↪o ExtVert Af (Fin l) W))
      (ψ₀ : W ↪o ExtVert Af (Fin l) W),
      ψ₀ ∈ ℬ ∧
      (∀ φ ∈ ℬ, IsIndCopyIn Z F φ) ∧
      (∀ (χ : Z.coe.edgeSet → C),
        IsHomogeneous (copySet Z F ℬ) χ →
        ∀ (hψ₀ : ψ₀ ∈ ℬ) (hB : ∀ φ ∈ ℬ, IsIndCopyIn Z F φ),
        χ ((hB ψ₀ hψ₀).toOrderedIndCopy.mapEdge e₁) =
          χ ((hB ψ₀ hψ₀).toOrderedIndCopy.mapEdge e₂) →
        χ ((hB ψ₀ hψ₀).toOrderedIndCopy.mapEdge e₁) =
          χ ((hB ψ₀ hψ₀).toOrderedIndCopy.mapEdge f)) ∧
      (max (10 : ℕ∞)
        (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞)) ((2 * n + 6 : ℕ) : ℕ∞)) ≤ l →
        IsConform F Z.coe (copySet Z F ℬ) n) := by
  let Vf := ExtVert Af (Fin l) W
  let xV : Fin l → Vf := fun j => extInl (x j)
  let yV : Fin l → Vf := fun j => extInl (y j)
  have hxyV : ∀ j : Fin l, xV j ≠ yV j := fun j h => (hxy j).ne (extInl.injective h)
  let eS : Fin l → Sym2 Vf := fun j => s(xV j, yV j)
  let S : Subgraph (⊤ : SimpleGraph Vf) := skeletonOfPairs xV yV hxyV
  have hconsecV : ∀ i j : Fin l, i ≠ j → (∃ v : Vf, v ∈ eS i ∧ v ∈ eS j) →
      j = cyclicSucc i ∨ i = cyclicSucc j := by
    intro i j hij ⟨v, hvi, hvj⟩
    simp only [eS, xV, yV, Sym2.mem_iff] at hvi hvj
    apply hconsec_A i j hij
    rcases hvi with rfl | rfl <;> rcases hvj with h2 | h2
    · exact Or.inl (extInl.injective h2)
    · exact Or.inr (Or.inl (extInl.injective h2))
    · exact Or.inr (Or.inr (Or.inl (extInl.injective h2)))
    · exact Or.inr (Or.inr (Or.inr (extInl.injective h2)))
  have hSkel : IsSCycleSkeleton S eS :=
    { three_le := by omega
      mem_edgeSet := fun i => skeletonOfPairs_mem_edgeSet xV yV hxyV i
      edge_inj := by
        intro i j hij
        have hlt_i : xV i < yV i := (extInl : Af ↪o Vf).strictMono (hxy i)
        have hlt_j : xV j < yV j := (extInl : Af ↪o Vf).strictMono (hxy j)
        obtain ⟨hx_eq, hy_eq⟩ := sym2_eq_of_ordered_pair hlt_i hlt_j hij
        exact hxy_inj i j (extInl.injective hx_eq) (extInl.injective hy_eq)
      edge_surj := fun _ _ hadj => skeletonOfPairs_edge_surj xV yV hxyV hadj
      no_isolated := skeletonOfPairs_no_isolated xV yV hxyV
      consecutive := hconsecV
      at_most_two_edges := fun _ _ _ _ hij hjk hik hi hj hk =>
        IsSCycleSkeleton.at_most_two_edges_of_four_le (by omega) hconsecV hij hjk hik hi hj hk }
  let φ : Fin l → (W ↪o Vf) := fun i => extCopyMap i (K i) (ι i) (hmono i)
  let Z : Subgraph (⊤ : SimpleGraph Vf) := ⨆ i : Fin l, copySubgraph F (φ i)
  have hφ0_apply : ∀ w : W, φ ⟨0, by omega⟩ w = extInl (ι₀ w) := by
    intro w
    dsimp only [φ]
    have hwK : w ∈ K ⟨0, by omega⟩ := by rw [hK0]; exact Finset.mem_univ w
    rw [extCopyMap_of_mem (hmono ⟨0, by omega⟩) hwK, hι0]
  have hφi_mem_eq : ∀ (i : Fin l) {w : W} (hw : w ∈ K i) {a : Af} (ha : ι i w = a),
      φ i w = extInl a := by
    intro i w hw a ha
    dsimp only [φ]
    rw [extCopyMap_of_mem (hmono i) hw, ha]
  have hedge : ∀ i j : Fin l,
      eS j ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet ↔ j = i ∨ j = cyclicSucc i := by
    intro i j
    refine ⟨fun hed => ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj, copySubgraph_adj] at hed
      obtain ⟨u, v, hu, hv, _⟩ := hed
      have huK : u ∈ K i :=
        (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨x j, hu.symm⟩
      have hvK : v ∈ K i :=
        (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨y j, hv.symm⟩
      have hιu : ι i u = x j := extInl.injective
        ((extCopyMap_of_mem (hmono i) huK).symm.trans hu)
      have hιv : ι i v = y j := extInl.injective
        ((extCopyMap_of_mem (hmono i) hvK).symm.trans hv)
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        rw [hι0] at hιu hιv
        have hxj : x j ∈ Set.range ι₀ := ⟨u, hιu⟩
        rcases (hS_range_ι₀ j (x j) (Or.inl rfl)).mp hxj with h0 | h1
        · exact Or.inl h0
        · right
          rw [h1]
          apply Fin.ext; change 1 = (0 + 1) % l; rw [Nat.mod_eq_of_lt (by omega)]
      · have hxu : x j ∈ ι i '' (K i : Set W) := ⟨u, huK, hιu⟩
        have hyv : y j ∈ ι i '' (K i : Set W) := ⟨v, hvK, hιv⟩
        rw [hKi_img i hi0] at hxu hyv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxu hyv
        by_cases hji : j = i
        · exact Or.inl hji
        · by_cases hjs : j = cyclicSucc i
          · exact Or.inr hjs
          · exfalso
            have h_in_i : x j = x i ∨ x j = y i ∨ y j = x i ∨ y j = y i := by
              rcases hxu with hx | hx | hx | hx
              · exact Or.inl hx
              · exact Or.inr (Or.inl hx)
              · rcases hyv with hy | hy | hy | hy
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact absurd (hxy_inj j (cyclicSucc i) hx hy) hjs
              · rcases hyv with hy | hy | hy | hy
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
                · have hlt := hxy j; rw [hx, hy] at hlt
                  exact absurd (hlt.trans (hxy (cyclicSucc i))) (lt_irrefl _)
                · exact absurd (hx.trans hy.symm) (hxy j).ne
            have h_in_si : x j = x (cyclicSucc i) ∨ x j = y (cyclicSucc i) ∨
                y j = x (cyclicSucc i) ∨ y j = y (cyclicSucc i) := by
              rcases hxu with hx | hx | hx | hx
              · rcases hyv with hy | hy | hy | hy
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact absurd (hxy_inj j i hx hy) hji
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
              · rcases hyv with hy | hy | hy | hy
                · have hlt := hxy j; rw [hx, hy] at hlt
                  exact absurd (hlt.trans (hxy i)) (lt_irrefl _)
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
              · exact Or.inl hx
              · exact Or.inr (Or.inl hx)
            have h1 : i = cyclicSucc j := by
              rcases hconsec_A j i hji h_in_i with h1 | h2
              · exact h1
              · exact absurd h2 hjs
            have h2 : j = cyclicSucc (cyclicSucc i) := by
              have hjs' : j ≠ cyclicSucc i := hjs
              rcases hconsec_A j (cyclicSucc i) hjs' h_in_si with h1 | h2
              · exact absurd (cyclicSucc_injective h1.symm) hji
              · exact h2
            have h3 : cyclicSucc (cyclicSucc (cyclicSucc j)) = j := by
              rw [← h1, ← h2]
            exact cyclicSucc_three_ne (by omega) j h3
    · rintro (hj_eq | hj_eq)
      · rw [hj_eq]
        by_cases hi0 : i = ⟨0, by omega⟩
        · rw [hi0]
          exact copySubgraph_mem_edgeSet_of_endpoints F (φ ⟨0, by omega⟩)
            (edgeMin_adj_edgeMax f) ((hφ0_apply _).trans (congrArg extInl h0_f.1))
            ((hφ0_apply _).trans (congrArg extInl h0_f.2))
        · rcases eq_or_ne i (⟨l - 1, by omega⟩ : Fin l) with hi_last | hil
          · rw [hi_last]
            obtain ⟨⟨he1a, he1b, he2a, he2b⟩, hor⟩ := hlast
            rcases hor with ⟨_, _, h2a, h2b⟩ | ⟨h1a, h1b, _, _⟩
            · exact copySubgraph_mem_edgeSet_of_endpoints F (φ ⟨l - 1, by omega⟩)
                (edgeMin_adj_edgeMax e₂) (hφi_mem_eq _ he2a h2a) (hφi_mem_eq _ he2b h2b)
            · exact copySubgraph_mem_edgeSet_of_endpoints F (φ ⟨l - 1, by omega⟩)
                (edgeMin_adj_edgeMax e₁) (hφi_mem_eq _ he1a h1a) (hφi_mem_eq _ he1b h1b)
          · have hi1 : 1 ≤ i.1 := by
              have : i.1 ≠ 0 := fun h => hi0 (Fin.ext h); omega
            have hil1 : i.1 + 1 < l := by
              have : i.1 ≠ l - 1 := fun h => hil (Fin.ext h); omega
            obtain ⟨⟨he1a, he1b, he2a, he2b⟩, hor⟩ := hstep i hi1 hil1
            rcases hor with ⟨h1a, h1b, _, _⟩ | ⟨_, _, h2a, h2b⟩
            · exact copySubgraph_mem_edgeSet_of_endpoints F (φ i)
                (edgeMin_adj_edgeMax e₁) (hφi_mem_eq i he1a h1a) (hφi_mem_eq i he1b h1b)
            · exact copySubgraph_mem_edgeSet_of_endpoints F (φ i)
                (edgeMin_adj_edgeMax e₂) (hφi_mem_eq i he2a h2a) (hφi_mem_eq i he2b h2b)
      · rw [hj_eq]
        by_cases hi0 : i = ⟨0, by omega⟩
        · rw [hi0]
          have hs0 : cyclicSucc (⟨0, by omega⟩ : Fin l) = ⟨1, by omega⟩ := by
            apply Fin.ext; change (0 + 1) % l = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [hs0]
          exact copySubgraph_mem_edgeSet_of_endpoints F (φ ⟨0, by omega⟩)
            (edgeMin_adj_edgeMax e₂) ((hφ0_apply _).trans (congrArg extInl h0_e₂.1))
            ((hφ0_apply _).trans (congrArg extInl h0_e₂.2))
        · rcases eq_or_ne i (⟨l - 1, by omega⟩ : Fin l) with hi_last | hil
          · rw [hi_last]
            have hsl : cyclicSucc (⟨l - 1, by omega⟩ : Fin l) = ⟨0, by omega⟩ := by
              apply Fin.ext; change (l - 1 + 1) % l = 0
              rw [show l - 1 + 1 = l by omega, Nat.mod_self]
            rw [hsl]
            obtain ⟨⟨he1a, he1b, he2a, he2b⟩, hor⟩ := hlast
            rcases hor with ⟨h1a, h1b, _, _⟩ | ⟨_, _, h2a, h2b⟩
            · exact copySubgraph_mem_edgeSet_of_endpoints F (φ ⟨l - 1, by omega⟩)
                (edgeMin_adj_edgeMax e₁) (hφi_mem_eq _ he1a h1a) (hφi_mem_eq _ he1b h1b)
            · exact copySubgraph_mem_edgeSet_of_endpoints F (φ ⟨l - 1, by omega⟩)
                (edgeMin_adj_edgeMax e₂) (hφi_mem_eq _ he2a h2a) (hφi_mem_eq _ he2b h2b)
          · have hi1 : 1 ≤ i.1 := by
              have : i.1 ≠ 0 := fun h => hi0 (Fin.ext h); omega
            have hil1 : i.1 + 1 < l := by
              have : i.1 ≠ l - 1 := fun h => hil (Fin.ext h); omega
            obtain ⟨⟨he1a, he1b, he2a, he2b⟩, hor⟩ := hstep i hi1 hil1
            rcases hor with ⟨_, _, h2a, h2b⟩ | ⟨h1a, h1b, _, _⟩
            · exact copySubgraph_mem_edgeSet_of_endpoints F (φ i)
                (edgeMin_adj_edgeMax e₂) (hφi_mem_eq i he2a h2a) (hφi_mem_eq i he2b h2b)
            · exact copySubgraph_mem_edgeSet_of_endpoints F (φ i)
                (edgeMin_adj_edgeMax e₁) (hφi_mem_eq i he1a h1a) (hφi_mem_eq i he1b h1b)
  have hvs : ∀ i : Fin l,
      Set.range (φ i) ∩ S.verts = {v : Vf | v ∈ eS i ∨ v ∈ eS (cyclicSucc i)} := by
    intro i
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨hvφ, hvS⟩
      obtain ⟨j, hjv⟩ := Set.mem_iUnion.mp (hSkel.no_isolated hvS)
      simp only [Set.mem_ofPred_eq, eS, xV, yV, Sym2.mem_iff] at hjv
      rcases hjv with rfl | rfl
      · have hxK : x j ∈ ι i '' (K i : Set W) := by
          obtain ⟨w, hw⟩ := hvφ
          have hwK : w ∈ K i :=
            (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨x j, hw.symm⟩
          exact ⟨w, hwK, extInl.injective ((extCopyMap_of_mem (hmono i) hwK).symm.trans hw)⟩
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          rw [hι0] at hxK
          obtain ⟨w, _, hwx⟩ := hxK
          rcases (hS_range_ι₀ j (x j) (Or.inl rfl)).mp ⟨w, hwx⟩ with h0 | h1
          · left; rw [h0, Sym2.mem_iff]; exact Or.inl rfl
          · right
            have hs0 : cyclicSucc (⟨0, by omega⟩ : Fin l) = ⟨1, by omega⟩ := by
              apply Fin.ext; change (0 + 1) % l = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [hs0, h1, Sym2.mem_iff]; exact Or.inl rfl
        · rw [hKi_img i hi0] at hxK
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            eS, xV, yV, Sym2.mem_iff] at hxK ⊢
          rcases hxK with h | h | h | h
          · exact Or.inl (Or.inl (congrArg extInl h))
          · exact Or.inl (Or.inr (congrArg extInl h))
          · exact Or.inr (Or.inl (congrArg extInl h))
          · exact Or.inr (Or.inr (congrArg extInl h))
      · have hyK : y j ∈ ι i '' (K i : Set W) := by
          obtain ⟨w, hw⟩ := hvφ
          have hwK : w ∈ K i :=
            (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨y j, hw.symm⟩
          exact ⟨w, hwK, extInl.injective ((extCopyMap_of_mem (hmono i) hwK).symm.trans hw)⟩
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          rw [hι0] at hyK
          obtain ⟨w, _, hwy⟩ := hyK
          rcases (hS_range_ι₀ j (y j) (Or.inr rfl)).mp ⟨w, hwy⟩ with h0 | h1
          · left; rw [h0, Sym2.mem_iff]; exact Or.inr rfl
          · right
            have hs0 : cyclicSucc (⟨0, by omega⟩ : Fin l) = ⟨1, by omega⟩ := by
              apply Fin.ext; change (0 + 1) % l = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [hs0, h1, Sym2.mem_iff]; exact Or.inr rfl
        · rw [hKi_img i hi0] at hyK
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            eS, xV, yV, Sym2.mem_iff] at hyK ⊢
          rcases hyK with h | h | h | h
          · exact Or.inl (Or.inl (congrArg extInl h))
          · exact Or.inl (Or.inr (congrArg extInl h))
          · exact Or.inr (Or.inl (congrArg extInl h))
          · exact Or.inr (Or.inr (congrArg extInl h))
    · intro hv
      have hv_in : ∀ k : Fin l, v ∈ eS k → k = i ∨ k = cyclicSucc i →
          v ∈ Set.range (φ i) ∧ v ∈ S.verts := by
        intro k hvk hk
        have hedS : eS k ∈ S.spanningCoe.edgeSet := hSkel.mem_edgeSet k
        have hedF : eS k ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet := (hedge i k).mpr hk
        simp only [eS, xV, yV, Sym2.mem_iff] at hvk
        rcases hvk with rfl | rfl
        · rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hedS hedF
          exact ⟨hedF.fst_mem, hedS.fst_mem⟩
        · rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hedS hedF
          exact ⟨hedF.snd_mem, hedS.snd_mem⟩
      rcases hv with hv1 | hv2
      · exact hv_in i hv1 (Or.inl rfl)
      · exact hv_in (cyclicSucc i) hv2 (Or.inr rfl)
  have hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : Vf | v ∈ eS i ∨ v ∈ eS (cyclicSucc i)} ∩
        {v : Vf | v ∈ eS j ∨ v ∈ eS (cyclicSucc j)} := by
    intro i j hij
    refine Set.Subset.antisymm ?_ ?_
    · intro v ⟨hvi, hvj⟩
      have hv_in_range : v ∈ Set.range (φ i) ∩ Set.range (φ j) := ⟨hvi, hvj⟩
      dsimp only [φ] at hv_in_range
      rw [range_extCopyMap_inter hij] at hv_in_range
      obtain ⟨a, ⟨ha_i, ha_j⟩, rfl⟩ := hv_in_range
      have hvS : (extInl a : Vf) ∈ S.verts := by
        by_cases hj0 : j = ⟨0, by omega⟩
        · have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hij (h.trans hj0.symm)
          rw [hKi_img i hi0] at ha_i
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_i
          rcases ha_i with rfl | rfl | rfl | rfl
          · exact (hSkel.mem_edgeSet i).fst_mem
          · exact (hSkel.mem_edgeSet i).snd_mem
          · exact (hSkel.mem_edgeSet (cyclicSucc i)).fst_mem
          · exact (hSkel.mem_edgeSet (cyclicSucc i)).snd_mem
        · rw [hKi_img j hj0] at ha_j
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_j
          rcases ha_j with rfl | rfl | rfl | rfl
          · exact (hSkel.mem_edgeSet j).fst_mem
          · exact (hSkel.mem_edgeSet j).snd_mem
          · exact (hSkel.mem_edgeSet (cyclicSucc j)).fst_mem
          · exact (hSkel.mem_edgeSet (cyclicSucc j)).snd_mem
      exact ⟨(Set.ext_iff.mp (hvs i) (extInl a)).mp ⟨hvi, hvS⟩,
        (Set.ext_iff.mp (hvs j) (extInl a)).mp ⟨hvj, hvS⟩⟩
    · intro v ⟨hvi, hvj⟩
      exact ⟨((Set.ext_iff.mp (hvs i) v).mpr hvi).1,
        ((Set.ext_iff.mp (hvs j) v).mpr hvj).1⟩
  have hSw : IsSCycleWith Z F S eS φ :=
    IsSCycleWith.of_five_le hl5 hSkel rfl hedge hvs hinter
  refine ⟨Z, Set.range φ, φ ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hSw.ind_copy i
  · intro χ hhom _ _ heq₁₂
    exact scycle_forcing_edge (by omega) hSw hhom heq₁₂
      (map_edge_eq_of_endpoints (φ ⟨0, by omega⟩) f
        ((hφ0_apply _).trans (congrArg extInl h0_f.1))
        ((hφ0_apply _).trans (congrArg extInl h0_f.2)))
      (map_edge_eq_of_endpoints (φ ⟨0, by omega⟩) e₂
        ((hφ0_apply _).trans (congrArg extInl h0_e₂.1))
        ((hφ0_apply _).trans (congrArg extInl h0_e₂.2)))
      (fun i hi1 hil1 => by
        obtain ⟨⟨he1a, he1b, he2a, he2b⟩, hor⟩ := hstep i hi1 hil1
        rcases hor with ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩
        · exact Or.inl ⟨map_edge_eq_of_endpoints (φ i) e₁
              (hφi_mem_eq i he1a h1a) (hφi_mem_eq i he1b h1b),
            map_edge_eq_of_endpoints (φ i) e₂
              (hφi_mem_eq i he2a h2a) (hφi_mem_eq i he2b h2b)⟩
        · exact Or.inr ⟨map_edge_eq_of_endpoints (φ i) e₁
              (hφi_mem_eq i he1a h1a) (hφi_mem_eq i he1b h1b),
            map_edge_eq_of_endpoints (φ i) e₂
              (hφi_mem_eq i he2a h2a) (hφi_mem_eq i he2b h2b)⟩)
      (by
        obtain ⟨⟨he1a, he1b, he2a, he2b⟩, hor⟩ := hlast
        rcases hor with ⟨h1a, h1b, h2a, h2b⟩ | ⟨h1a, h1b, h2a, h2b⟩
        · exact Or.inl ⟨map_edge_eq_of_endpoints (φ ⟨l - 1, by omega⟩) e₁
              (hφi_mem_eq _ he1a h1a) (hφi_mem_eq _ he1b h1b),
            map_edge_eq_of_endpoints (φ ⟨l - 1, by omega⟩) e₂
              (hφi_mem_eq _ he2a h2a) (hφi_mem_eq _ he2b h2b)⟩
        · exact Or.inr ⟨map_edge_eq_of_endpoints (φ ⟨l - 1, by omega⟩) e₁
              (hφi_mem_eq _ he1a h1a) (hφi_mem_eq _ he1b h1b),
            map_edge_eq_of_endpoints (φ ⟨l - 1, by omega⟩) e₂
              (hφi_mem_eq _ he2a h2a) (hφi_mem_eq _ he2b h2b)⟩)
  · intro hl
    exact isConform_of_isSCycleWith n hSw hl

end PatternHelpers

end Papers.arxiv_2606_16955
