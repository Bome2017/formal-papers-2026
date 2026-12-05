module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "Maximum Forest Number of
   General Bipartite Graphs: Structural and Complexity Results", arXiv:2606.26761 (v1),
   https://arxiv.org/abs/2606.26761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26761.Defs

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Extremal Constructions and Sharpness for Ore-Type Bipartite Forest Numbers

Explicit extremal bipartite graph constructions establishing the lower-bound (sharpness) half of
the closed-form maximum forest number formula over $\mathcal{B}_{m,n,d}$ (`arXiv:2606.26761v1`)
under standard Lean axioms.

For every triple `(m, n, d)` with `2 ≤ m ≤ n` and `2 ≤ d ≤ 2 * m`, we construct an explicit
canonical bipartite graph `B ∈ Papers.arxiv_2606_26761.bipartiteOreFamily m n d` attaining
`Papers.arxiv_2606_26761.maxForestNumOre m n d ≤ Papers.arxiv_2606_26761.forestNum B`:
1. **Star-plus-matching forest (`d = 2`)**: `Papers.arxiv_2606_26761.oreStarMatchingGraph m n`,
   consisting of `m - 1` independent edges and a star $K_{1, n - m + 1}$, which is acyclic with
   minimum degree `1` and forest number `m + n`.
2. **Alternating path (`d = 3`, `m = n`)**: `Papers.arxiv_2606_26761.oreAlternatingPathGraph n`
   ($P_{2n}$), which is acyclic with vertex degrees in `{1, 2}`, satisfying
   `3 ≤ Papers.arxiv_2606_26761.bipartiteOreSigma2` and forest number `n + n`.
3. **Complete bipartite baseline (`n + 1`)**: `completeBipartiteGraph (Fin m) (Fin n)`, handled
   via `Papers.arxiv_2606_26761.completeBipartiteGraph_mem_bipartiteOreFamily` and
   `Papers.arxiv_2606_26761.forestNum_completeBipartiteGraph_of_le`.
4. **Balanced-tree-plus-complete-cross graph (hyperbolic regime)**:
   `Papers.arxiv_2606_26761.oreExtremalGraph m n l r`, embedding a balanced-degree bipartite
   tree (`Papers.arxiv_2606_26761.balancedBipartiteTreeAdj l r`) on an induced forest
   `Papers.arxiv_2606_26761.oreExtremalForestSet m n l r` of size `l + r` while adding all cross
   edges outside the forest to satisfy the Ore-type degree-sum bound `d` whenever
   `r ≤ Papers.arxiv_2606_26761.oreBoundR1 n d l` and
   `(r : ℕ∞) ≤ Papers.arxiv_2606_26761.oreBoundR2 m d l`.

## Main declarations

- **Star-plus-matching construction (`d = 2`)**:
  `Papers.arxiv_2606_26761.oreStarMatchingGraph`,
  `Papers.arxiv_2606_26761.oreStarMatchingGraph_def`,
  `Papers.arxiv_2606_26761.oreStarMatchingGraph_adj_inl_inr`,
  `Papers.arxiv_2606_26761.oreStarMatchingGraph_adj_inr_inl`,
  `Papers.arxiv_2606_26761.not_oreStarMatchingGraph_adj_inl_inl`,
  `Papers.arxiv_2606_26761.not_oreStarMatchingGraph_adj_inr_inr`,
  `Papers.arxiv_2606_26761.isBipartiteWith_oreStarMatchingGraph`,
  `Papers.arxiv_2606_26761.isAcyclic_oreStarMatchingGraph`,
  `Papers.arxiv_2606_26761.forestNum_oreStarMatchingGraph`,
  `Papers.arxiv_2606_26761.oreStarMatchingGraph_mem_bipartiteOreFamily`.
- **Alternating path construction (`d = 3`, `m = n`)**:
  `Papers.arxiv_2606_26761.oreAlternatingPathGraph`,
  `Papers.arxiv_2606_26761.oreAlternatingPathGraph_def`,
  `Papers.arxiv_2606_26761.oreAlternatingPathGraph_adj_inl_inr`,
  `Papers.arxiv_2606_26761.oreAlternatingPathGraph_adj_inr_inl`,
  `Papers.arxiv_2606_26761.not_oreAlternatingPathGraph_adj_inl_inl`,
  `Papers.arxiv_2606_26761.not_oreAlternatingPathGraph_adj_inr_inr`,
  `Papers.arxiv_2606_26761.isBipartiteWith_oreAlternatingPathGraph`,
  `Papers.arxiv_2606_26761.isAcyclic_oreAlternatingPathGraph`,
  `Papers.arxiv_2606_26761.forestNum_oreAlternatingPathGraph`,
  `Papers.arxiv_2606_26761.oreAlternatingPathGraph_mem_bipartiteOreFamily`.
- **Hyperbolic extremal construction**:
  `Papers.arxiv_2606_26761.balancedTreeLE`,
  `Papers.arxiv_2606_26761.balancedTreeLE_def`,
  `Papers.arxiv_2606_26761.balancedTreeLE_iff`,
  `Papers.arxiv_2606_26761.balancedBipartiteTreeAdj`,
  `Papers.arxiv_2606_26761.balancedBipartiteTreeAdj_def`,
  `Papers.arxiv_2606_26761.balancedBipartiteTreeAdj_of_le`,
  `Papers.arxiv_2606_26761.balancedBipartiteTreeAdj_of_lt`,
  `Papers.arxiv_2606_26761.oreExtremalGraph`,
  `Papers.arxiv_2606_26761.oreExtremalGraph_def`,
  `Papers.arxiv_2606_26761.oreExtremalGraph_adj_inl_inr`,
  `Papers.arxiv_2606_26761.oreExtremalGraph_adj_inr_inl`,
  `Papers.arxiv_2606_26761.not_oreExtremalGraph_adj_inl_inl`,
  `Papers.arxiv_2606_26761.not_oreExtremalGraph_adj_inr_inr`,
  `Papers.arxiv_2606_26761.isBipartiteWith_oreExtremalGraph`,
  `Papers.arxiv_2606_26761.oreExtremalForestSet`,
  `Papers.arxiv_2606_26761.oreExtremalForestSet_def`,
  `Papers.arxiv_2606_26761.inl_mem_oreExtremalForestSet`,
  `Papers.arxiv_2606_26761.inr_mem_oreExtremalForestSet`,
  `Papers.arxiv_2606_26761.ncard_oreExtremalForestSet`,
  `Papers.arxiv_2606_26761.isInducedForest_oreExtremalForestSet`,
  `Papers.arxiv_2606_26761.add_le_forestNum_oreExtremalGraph`,
  `Papers.arxiv_2606_26761.oreExtremalGraph_mem_bipartiteOreFamily`.
- **Sharpness & hyperbolic-regime benchmark**:
  `Papers.arxiv_2606_26761.exists_mem_bipartiteOreFamily_maxForestNumOre_le`,
  `Papers.arxiv_2606_26761.maxForestNumOre_five_eight_six`,
  `Papers.arxiv_2606_26761.exists_mem_bipartiteOreFamily_eleven_le_forestNum`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2606.26761v1`), Section 3,
lower-bound / sharpness half of `\label{thm:main}`:
- Lines 100–103 (Rule 1 constructions):
  `Papers.arxiv_2606_26761.oreStarMatchingGraph`,
  `Papers.arxiv_2606_26761.isAcyclic_oreStarMatchingGraph`,
  `Papers.arxiv_2606_26761.forestNum_oreStarMatchingGraph`,
  `Papers.arxiv_2606_26761.oreStarMatchingGraph_mem_bipartiteOreFamily`,
  `Papers.arxiv_2606_26761.oreAlternatingPathGraph`,
  `Papers.arxiv_2606_26761.isAcyclic_oreAlternatingPathGraph`,
  `Papers.arxiv_2606_26761.forestNum_oreAlternatingPathGraph`, and
  `Papers.arxiv_2606_26761.oreAlternatingPathGraph_mem_bipartiteOreFamily`.
- Lines 158–181 (hyperbolic sharpness construction):
  `Papers.arxiv_2606_26761.balancedTreeLE`,
  `Papers.arxiv_2606_26761.balancedBipartiteTreeAdj`,
  `Papers.arxiv_2606_26761.oreExtremalGraph`,
  `Papers.arxiv_2606_26761.oreExtremalForestSet`,
  `Papers.arxiv_2606_26761.isInducedForest_oreExtremalForestSet`,
  `Papers.arxiv_2606_26761.add_le_forestNum_oreExtremalGraph`,
  `Papers.arxiv_2606_26761.oreExtremalGraph_mem_bipartiteOreFamily`, and
  `Papers.arxiv_2606_26761.exists_mem_bipartiteOreFamily_maxForestNumOre_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_26761

open SimpleGraph

/-! ### Private Bipartite & Cardinality Helpers -/

section PrivateHelpers

private lemma isBipartiteWith_of_le_completeBipartiteGraph {α β : Type*}
    {G : SimpleGraph (α ⊕ β)} (hG : G ≤ completeBipartiteGraph α β) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  ⟨(IsBipartiteWith.completeBipartiteGraph α β).disjoint,
    fun _ _ hadj ↦ (IsBipartiteWith.completeBipartiteGraph α β).mem_of_adj (hG hadj)⟩

private lemma ncard_neighborSet_inl {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hG : G ≤ completeBipartiteGraph α β) (i : α) :
    (G.neighborSet (Sum.inl i)).ncard = {j : β | G.Adj (Sum.inl i) (Sum.inr j)}.ncard := by
  have heq : G.neighborSet (Sum.inl i) = Sum.inr '' {j : β | G.Adj (Sum.inl i) (Sum.inr j)} := by
    ext w; cases w with
    | inl i' =>
      simp [show ¬G.Adj (Sum.inl i) (Sum.inl i') from fun h ↦ by simpa using hG h]
    | inr j => simp
  rw [heq, Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma ncard_neighborSet_inr {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hG : G ≤ completeBipartiteGraph α β) (j : β) :
    (G.neighborSet (Sum.inr j)).ncard = {i : α | G.Adj (Sum.inl i) (Sum.inr j)}.ncard := by
  have heq : G.neighborSet (Sum.inr j) = Sum.inl '' {i : α | G.Adj (Sum.inl i) (Sum.inr j)} := by
    ext w; cases w with
    | inl i => simp [adj_comm]
    | inr j' =>
      simp [show ¬G.Adj (Sum.inr j) (Sum.inr j') from fun h ↦ by simpa using hG h]
  rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma mem_bipartiteOreFamily_of_le_completeBipartiteGraph {m n d : ℕ}
    {G : SimpleGraph (Fin m ⊕ Fin n)} (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n))
    (hm : 2 ≤ m)
    (hL : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
      d ≤ {j : Fin n | G.Adj (Sum.inl i₁) (Sum.inr j)}.ncard +
        {j : Fin n | G.Adj (Sum.inl i₂) (Sum.inr j)}.ncard)
    (hR : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
      d ≤ {i : Fin m | G.Adj (Sum.inl i) (Sum.inr j₁)}.ncard +
        {i : Fin m | G.Adj (Sum.inl i) (Sum.inr j₂)}.ncard) :
    G ∈ bipartiteOreFamily m n d := by
  rw [mem_bipartiteOreFamily_iff]
  refine ⟨isBipartiteWith_of_le_completeBipartiteGraph hG, ?_⟩
  have hcardL : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).ncard = m := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  rw [le_bipartiteOreSigma2_iff' (Or.inl (hcardL.symm ▸ hm))]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    rw [ncard_neighborSet_inl hG, ncard_neighborSet_inl hG]
    exact hL i₁ i₂ (fun h ↦ hne (congrArg Sum.inl h))
  · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
    rw [ncard_neighborSet_inr hG, ncard_neighborSet_inr hG]
    exact hR j₁ j₂ (fun h ↦ hne (congrArg Sum.inr h))

private lemma one_le_ncard_of_mem {α : Type*} [Finite α] {s : Set α} {x : α} (hx : x ∈ s) :
    1 ≤ s.ncard :=
  (s.ncard_pos s.toFinite).mpr ⟨x, hx⟩

private lemma two_le_ncard_of_mem {α : Type*} [Finite α] {s : Set α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    2 ≤ s.ncard :=
  (Set.one_lt_ncard_iff s.toFinite).mpr ⟨x, y, hx, hy, hne⟩

private lemma ncard_fin_lt {c k : ℕ} (hk : k ≤ c) :
    {x : Fin c | x.1 < k}.ncard = k := by
  let g : Fin k → Fin c := fun x ↦ ⟨x.1, x.2.trans_le hk⟩
  have hg : Function.Injective g := fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin c → ℕ) h)
  have hrange : Set.range g = {x : Fin c | x.1 < k} := by
    ext x
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
  rw [← hrange, Set.ncard_range_of_injective hg, Nat.card_fin]

private lemma ncard_fin_ge {c k : ℕ} (hk : k ≤ c) :
    {x : Fin c | k ≤ x.1}.ncard = c - k := by
  let g : Fin (c - k) → Fin c := fun x ↦ ⟨k + x.1, by have := x.2; omega⟩
  have hg : Function.Injective g := fun a b h ↦ by
    have hv : k + a.1 = k + b.1 := congrArg (Fin.val : Fin c → ℕ) h
    exact Fin.ext (by omega)
  have hrange : Set.range g = {x : Fin c | k ≤ x.1} := by
    ext x
    refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ (by dsimp [g]; omega), fun hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq] at hx
    exact ⟨⟨x.1 - k, by have := x.2; omega⟩, Fin.ext (by dsimp [g]; omega)⟩
  rw [← hrange, Set.ncard_range_of_injective hg, Nat.card_fin]

private lemma ncard_fin_lt_and {c k : ℕ} (hk : k ≤ c) (P : ℕ → Prop) :
    {x : Fin c | x.1 < k ∧ P x.1}.ncard = {i : ℕ | i < k ∧ P i}.ncard := by
  have himg : Fin.val '' {x : Fin c | x.1 < k ∧ P x.1} = {i : ℕ | i < k ∧ P i} := by
    ext i
    exact ⟨fun ⟨x, hx, hxi⟩ ↦ hxi ▸ hx, fun ⟨hi, hP⟩ ↦ ⟨⟨i, hi.trans_le hk⟩, ⟨hi, hP⟩, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Fin.val_injective]

private lemma ncard_fin_ge_or {c k : ℕ} (hk : k ≤ c) (P : ℕ → Prop) :
    {x : Fin c | k ≤ x.1 ∨ P x.1}.ncard = c - k + {i : ℕ | i < k ∧ P i}.ncard := by
  have hunion : {x : Fin c | k ≤ x.1 ∨ P x.1} =
      {x : Fin c | k ≤ x.1} ∪ {x : Fin c | x.1 < k ∧ P x.1} := by
    ext x
    by_cases hx : k ≤ x.1
    · simp [hx]
    · simp [hx, Nat.lt_of_not_le hx]
  have hdisj : Disjoint {x : Fin c | k ≤ x.1} {x : Fin c | x.1 < k ∧ P x.1} := by
    rw [Set.disjoint_iff]
    rintro x ⟨h1, h2, _⟩; exact absurd h2 (Nat.not_lt.mpr h1)
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ncard_fin_ge hk, ncard_fin_lt_and hk P]

private lemma pair_sum_ge_of_at_most_one_below {c : ℕ} (p δ bad : ℕ) (hp : δ ≤ p)
    (deg : Fin c → ℕ) (hdeg : ∀ u : Fin c, p - δ ≤ deg u ∧ (u.1 ≠ bad → p ≤ deg u))
    {u₁ u₂ : Fin c} (hne : u₁ ≠ u₂) :
    2 * p - δ ≤ deg u₁ + deg u₂ := by
  have h1 := hdeg u₁; have h2 := hdeg u₂
  have hval : u₁.1 ≠ u₂.1 := fun h ↦ hne (Fin.ext h)
  by_cases hb : u₁.1 = bad
  · have := h2.2 (hb ▸ hval.symm); omega
  · have := h1.2 hb; omega

end PrivateHelpers

/-! ### 1. Star-Plus-Matching Forest (`d = 2`) -/

section StarMatching

/-- Bipartite forest on `Fin m ⊕ Fin n` consisting of `m - 1` independent matching edges
`(Sum.inl i, Sum.inr i)` for `i < m - 1` together with a star centered at `Sum.inl (m - 1)` joined
to every `Sum.inr j` with `m - 1 ≤ j`. -/
def oreStarMatchingGraph (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj
    | .inl i, .inr j => (i.1 < m - 1 ∧ j.1 = i.1) ∨ (i.1 = m - 1 ∧ m - 1 ≤ j.1)
    | .inr j, .inl i => (i.1 < m - 1 ∧ j.1 = i.1) ∨ (i.1 = m - 1 ∧ m - 1 ≤ j.1)
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

lemma oreStarMatchingGraph_def (m n : ℕ) :
    oreStarMatchingGraph m n =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr j => (i.1 < m - 1 ∧ j.1 = i.1) ∨ (i.1 = m - 1 ∧ m - 1 ≤ j.1)
          | .inr j, .inl i => (i.1 < m - 1 ∧ j.1 = i.1) ∨ (i.1 = m - 1 ∧ m - 1 ≤ j.1)
          | _, _ => False
        symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
        loopless := ⟨fun u ↦ by cases u <;> simp⟩ } := rfl

@[simp, grind =] theorem oreStarMatchingGraph_adj_inl_inr {m n : ℕ} (i : Fin m) (j : Fin n) :
    (oreStarMatchingGraph m n).Adj (Sum.inl i) (Sum.inr j) ↔
      (i.1 < m - 1 ∧ j.1 = i.1) ∨ (i.1 = m - 1 ∧ m - 1 ≤ j.1) := Iff.rfl

@[simp, grind =] theorem oreStarMatchingGraph_adj_inr_inl {m n : ℕ} (j : Fin n) (i : Fin m) :
    (oreStarMatchingGraph m n).Adj (Sum.inr j) (Sum.inl i) ↔
      (i.1 < m - 1 ∧ j.1 = i.1) ∨ (i.1 = m - 1 ∧ m - 1 ≤ j.1) := Iff.rfl

@[simp] theorem not_oreStarMatchingGraph_adj_inl_inl {m n : ℕ} (i₁ i₂ : Fin m) :
    ¬(oreStarMatchingGraph m n).Adj (Sum.inl i₁) (Sum.inl i₂) := id

@[simp] theorem not_oreStarMatchingGraph_adj_inr_inr {m n : ℕ} (j₁ j₂ : Fin n) :
    ¬(oreStarMatchingGraph m n).Adj (Sum.inr j₁) (Sum.inr j₂) := id

private lemma oreStarMatchingGraph_le_complete (m n : ℕ) :
    oreStarMatchingGraph m n ≤ completeBipartiteGraph (Fin m) (Fin n) := by
  intro u v hadj; cases u <;> cases v <;> simp_all

/-- `oreStarMatchingGraph m n` is bipartite with canonical parts
`(Set.range Sum.inl, Set.range Sum.inr)`. -/
theorem isBipartiteWith_oreStarMatchingGraph (m n : ℕ) :
    (oreStarMatchingGraph m n).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_le_completeBipartiteGraph (oreStarMatchingGraph_le_complete m n)

/-- `oreStarMatchingGraph m n` is acyclic, as every vertex on the right has at most one neighbor on
the left. -/
theorem isAcyclic_oreStarMatchingGraph (m n : ℕ) : (oreStarMatchingGraph m n).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq
    (f := Sum.elim (fun _ : Fin m ↦ (0 : ℕ)) (fun _ : Fin n ↦ 1)) ?_
  intro v u w hvu hvw hu hw
  match v, u, w with
  | .inl _, .inl _, _ | .inr _, .inr _, _ => exact False.elim hvu
  | .inr _, _, .inr _ => exact False.elim hvw
  | .inl _, .inr _, _ => simp at hu
  | .inr _, .inl _, .inl _ =>
    rw [oreStarMatchingGraph_adj_inr_inl] at hvu hvw
    exact congrArg Sum.inl (Fin.ext (by omega))

/-- Since `oreStarMatchingGraph m n` is acyclic, its forest number equals `m + n`. -/
@[simp] theorem forestNum_oreStarMatchingGraph (m n : ℕ) :
    forestNum (oreStarMatchingGraph m n) = m + n := by
  simpa using (forestNum_eq_card_iff_isAcyclic (G := oreStarMatchingGraph m n)).mpr
    (isAcyclic_oreStarMatchingGraph m n)

/-- For `2 ≤ m ≤ n`, `oreStarMatchingGraph m n` has minimum degree at least `1` and thus belongs
to `bipartiteOreFamily m n 2`. -/
theorem oreStarMatchingGraph_mem_bipartiteOreFamily {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    oreStarMatchingGraph m n ∈ bipartiteOreFamily m n 2 := by
  refine mem_bipartiteOreFamily_of_le_completeBipartiteGraph
    (oreStarMatchingGraph_le_complete m n) hm ?_ ?_
  · have hdegL : ∀ i : Fin m,
        1 ≤ {j : Fin n | (oreStarMatchingGraph m n).Adj (Sum.inl i) (Sum.inr j)}.ncard := by
      intro i
      have hi_lt : i.1 < m := i.2
      by_cases hi : i.1 < m - 1
      · exact one_le_ncard_of_mem (x := (⟨i.1, by omega⟩ : Fin n)) (by simp [hi])
      · exact one_le_ncard_of_mem (x := (⟨m - 1, by omega⟩ : Fin n)) (by simp; omega)
    intro i₁ i₂ _
    have := hdegL i₁; have := hdegL i₂; omega
  · have hdegR : ∀ j : Fin n,
        1 ≤ {i : Fin m | (oreStarMatchingGraph m n).Adj (Sum.inl i) (Sum.inr j)}.ncard := by
      intro j
      by_cases hj : j.1 < m - 1
      · exact one_le_ncard_of_mem (x := (⟨j.1, by omega⟩ : Fin m)) (by simp [hj])
      · exact one_le_ncard_of_mem (x := (⟨m - 1, by omega⟩ : Fin m)) (by simp; omega)
    intro j₁ j₂ _
    have := hdegR j₁; have := hdegR j₂; omega

end StarMatching

/-! ### 2. Alternating Path Construction (`d = 3`, `m = n`) -/

section AlternatingPath

/-- The alternating path graph $P_{2n}$ on `Fin n ⊕ Fin n`, connecting `Sum.inl i` and `Sum.inr j`
if and only if `j.1 = i.1 ∨ i.1 = j.1 + 1`. -/
def oreAlternatingPathGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j => j.1 = i.1 ∨ i.1 = j.1 + 1
    | .inr j, .inl i => j.1 = i.1 ∨ i.1 = j.1 + 1
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

lemma oreAlternatingPathGraph_def (n : ℕ) :
    oreAlternatingPathGraph n =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr j => j.1 = i.1 ∨ i.1 = j.1 + 1
          | .inr j, .inl i => j.1 = i.1 ∨ i.1 = j.1 + 1
          | _, _ => False
        symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
        loopless := ⟨fun u ↦ by cases u <;> simp⟩ } := rfl

@[simp, grind =] theorem oreAlternatingPathGraph_adj_inl_inr {n : ℕ} (i j : Fin n) :
    (oreAlternatingPathGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ j.1 = i.1 ∨ i.1 = j.1 + 1 := Iff.rfl

@[simp, grind =] theorem oreAlternatingPathGraph_adj_inr_inl {n : ℕ} (j i : Fin n) :
    (oreAlternatingPathGraph n).Adj (Sum.inr j) (Sum.inl i) ↔ j.1 = i.1 ∨ i.1 = j.1 + 1 := Iff.rfl

@[simp] theorem not_oreAlternatingPathGraph_adj_inl_inl {n : ℕ} (i₁ i₂ : Fin n) :
    ¬(oreAlternatingPathGraph n).Adj (Sum.inl i₁) (Sum.inl i₂) := id

@[simp] theorem not_oreAlternatingPathGraph_adj_inr_inr {n : ℕ} (j₁ j₂ : Fin n) :
    ¬(oreAlternatingPathGraph n).Adj (Sum.inr j₁) (Sum.inr j₂) := id

private lemma oreAlternatingPathGraph_le_complete (n : ℕ) :
    oreAlternatingPathGraph n ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v hadj; cases u <;> cases v <;> simp_all

/-- `oreAlternatingPathGraph n` is bipartite with canonical parts
`(Set.range Sum.inl, Set.range Sum.inr)`. -/
theorem isBipartiteWith_oreAlternatingPathGraph (n : ℕ) :
    (oreAlternatingPathGraph n).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_le_completeBipartiteGraph (oreAlternatingPathGraph_le_complete n)

/-- `oreAlternatingPathGraph n` is acyclic, witnessed by the linear path height
`Sum.inl i ↦ 2 * i` and `Sum.inr j ↦ 2 * j + 1`. -/
theorem isAcyclic_oreAlternatingPathGraph (n : ℕ) : (oreAlternatingPathGraph n).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq
    (f := Sum.elim (fun i : Fin n ↦ 2 * i.1) (fun j : Fin n ↦ 2 * j.1 + 1)) ?_
  intro v u w hvu hvw hu hw
  match v, u, w with
  | .inl _, .inl _, _ | .inr _, .inr _, _ => exact False.elim hvu
  | .inl _, _, .inl _ | .inr _, _, .inr _ => exact False.elim hvw
  | .inl _, .inr _, .inr _ =>
    simp only [Sum.elim_inl, Sum.elim_inr] at hu hw
    rw [oreAlternatingPathGraph_adj_inl_inr] at hvu hvw
    exact congrArg Sum.inr (Fin.ext (by omega))
  | .inr _, .inl _, .inl _ =>
    simp only [Sum.elim_inl, Sum.elim_inr] at hu hw
    rw [oreAlternatingPathGraph_adj_inr_inl] at hvu hvw
    exact congrArg Sum.inl (Fin.ext (by omega))

/-- Since `oreAlternatingPathGraph n` is acyclic, its forest number equals `n + n`. -/
@[simp] theorem forestNum_oreAlternatingPathGraph (n : ℕ) :
    forestNum (oreAlternatingPathGraph n) = n + n := by
  simpa using (forestNum_eq_card_iff_isAcyclic (G := oreAlternatingPathGraph n)).mpr
    (isAcyclic_oreAlternatingPathGraph n)

/-- For `2 ≤ n`, `oreAlternatingPathGraph n` has at most one degree-`1` vertex on each side (with
all remaining vertices of degree `2`) and hence belongs to `bipartiteOreFamily n n 3`. -/
theorem oreAlternatingPathGraph_mem_bipartiteOreFamily {n : ℕ} (hn : 2 ≤ n) :
    oreAlternatingPathGraph n ∈ bipartiteOreFamily n n 3 := by
  refine mem_bipartiteOreFamily_of_le_completeBipartiteGraph
    (oreAlternatingPathGraph_le_complete n) hn ?_ ?_
  · intro i₁ i₂ hne
    refine pair_sum_ge_of_at_most_one_below 2 1 0 (by omega)
      (fun i ↦ {j : Fin n | (oreAlternatingPathGraph n).Adj (Sum.inl i) (Sum.inr j)}.ncard)
      (fun i ↦ ?_) hne
    have hi_lt : i.1 < n := i.2
    refine ⟨one_le_ncard_of_mem (x := i) (by simp), fun hi0 ↦ ?_⟩
    exact two_le_ncard_of_mem (x := i) (y := ⟨i.1 - 1, by omega⟩)
      (by simp) (by simp; omega) (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  · intro j₁ j₂ hne
    refine pair_sum_ge_of_at_most_one_below 2 1 (n - 1) (by omega)
      (fun j ↦ {i : Fin n | (oreAlternatingPathGraph n).Adj (Sum.inl i) (Sum.inr j)}.ncard)
      (fun j ↦ ?_) hne
    refine ⟨one_le_ncard_of_mem (x := j) (by simp), fun hj ↦ ?_⟩
    have hjlt : j.1 + 1 < n := by have := j.2; omega
    exact two_le_ncard_of_mem (x := j) (y := ⟨j.1 + 1, hjlt⟩)
      (by simp) (by simp) (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

end AlternatingPath

/-! ### 3. Balanced Bipartite Tree & Hyperbolic Extremal Construction -/

section HyperbolicExtremal

/-- Adjacency relation on `ℕ × ℕ` for a balanced-degree bipartite tree on `[0, a) ⊕ [0, b)` when
`a ≤ b`: an alternating path on `[0, a) ⊕ [0, a)` (`j = i` or `i = j + 1`) together with `b - a`
leaves `j ∈ [a, b)` attached round-robin to `i = (j - a) % a`. -/
def balancedTreeLE (a b i j : ℕ) : Prop :=
  (j = i ∧ i < a) ∨ (i = j + 1 ∧ i < a) ∨ (a ≤ j ∧ j < b ∧ (j - a) % a = i)

lemma balancedTreeLE_def (a b i j : ℕ) :
    balancedTreeLE a b i j =
      ((j = i ∧ i < a) ∨ (i = j + 1 ∧ i < a) ∨ (a ≤ j ∧ j < b ∧ (j - a) % a = i)) := rfl

@[grind =] theorem balancedTreeLE_iff {a b i j : ℕ} :
    balancedTreeLE a b i j ↔
      (j = i ∧ i < a) ∨ (i = j + 1 ∧ i < a) ∨ (a ≤ j ∧ j < b ∧ (j - a) % a = i) := Iff.rfl

/-- Symmetric balanced-degree bipartite tree adjacency on `[0, l) ⊕ [0, r)`, orienting the smaller
side as the base of the alternating path and attaching excess vertices of the larger side as
round-robin leaves. -/
def balancedBipartiteTreeAdj (l r i j : ℕ) : Prop :=
  if l ≤ r then balancedTreeLE l r i j else balancedTreeLE r l j i

lemma balancedBipartiteTreeAdj_def (l r i j : ℕ) :
    balancedBipartiteTreeAdj l r i j =
      if l ≤ r then balancedTreeLE l r i j else balancedTreeLE r l j i := rfl

@[simp] theorem balancedBipartiteTreeAdj_of_le {l r i j : ℕ} (h : l ≤ r) :
    balancedBipartiteTreeAdj l r i j ↔ balancedTreeLE l r i j :=
  Eq.to_iff (by rw [balancedBipartiteTreeAdj_def, ite_eq_left h])

@[simp] theorem balancedBipartiteTreeAdj_of_lt {l r i j : ℕ} (h : r < l) :
    balancedBipartiteTreeAdj l r i j ↔ balancedTreeLE r l j i :=
  Eq.to_iff (by rw [balancedBipartiteTreeAdj_def, ite_eq_right (Nat.not_le.mpr h)])

/-- Extremal Ore-type bipartite graph on `Fin m ⊕ Fin n` for target forest partition sizes
`(l, r)`: inside `{Sum.inl i | i.1 < l} ∪ {Sum.inr j | j.1 < r}` it embeds
`balancedBipartiteTreeAdj l r`, while every cross pair with `l ≤ i.1` or `r ≤ j.1` is joined
completely. -/
def oreExtremalGraph (m n l r : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj
    | .inl i, .inr j => l ≤ i.1 ∨ r ≤ j.1 ∨ balancedBipartiteTreeAdj l r i.1 j.1
    | .inr j, .inl i => l ≤ i.1 ∨ r ≤ j.1 ∨ balancedBipartiteTreeAdj l r i.1 j.1
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

lemma oreExtremalGraph_def (m n l r : ℕ) :
    oreExtremalGraph m n l r =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr j => l ≤ i.1 ∨ r ≤ j.1 ∨ balancedBipartiteTreeAdj l r i.1 j.1
          | .inr j, .inl i => l ≤ i.1 ∨ r ≤ j.1 ∨ balancedBipartiteTreeAdj l r i.1 j.1
          | _, _ => False
        symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
        loopless := ⟨fun u ↦ by cases u <;> simp⟩ } := rfl

@[simp, grind =] theorem oreExtremalGraph_adj_inl_inr {m n l r : ℕ} (i : Fin m) (j : Fin n) :
    (oreExtremalGraph m n l r).Adj (Sum.inl i) (Sum.inr j) ↔
      l ≤ i.1 ∨ r ≤ j.1 ∨ balancedBipartiteTreeAdj l r i.1 j.1 := Iff.rfl

@[simp, grind =] theorem oreExtremalGraph_adj_inr_inl {m n l r : ℕ} (j : Fin n) (i : Fin m) :
    (oreExtremalGraph m n l r).Adj (Sum.inr j) (Sum.inl i) ↔
      l ≤ i.1 ∨ r ≤ j.1 ∨ balancedBipartiteTreeAdj l r i.1 j.1 := Iff.rfl

@[simp] theorem not_oreExtremalGraph_adj_inl_inl {m n l r : ℕ} (i₁ i₂ : Fin m) :
    ¬(oreExtremalGraph m n l r).Adj (Sum.inl i₁) (Sum.inl i₂) := id

@[simp] theorem not_oreExtremalGraph_adj_inr_inr {m n l r : ℕ} (j₁ j₂ : Fin n) :
    ¬(oreExtremalGraph m n l r).Adj (Sum.inr j₁) (Sum.inr j₂) := id

private lemma oreExtremalGraph_le_complete (m n l r : ℕ) :
    oreExtremalGraph m n l r ≤ completeBipartiteGraph (Fin m) (Fin n) := by
  intro u v hadj; cases u <;> cases v <;> simp_all

/-- `oreExtremalGraph m n l r` is bipartite with canonical parts
`(Set.range Sum.inl, Set.range Sum.inr)`. -/
theorem isBipartiteWith_oreExtremalGraph (m n l r : ℕ) :
    (oreExtremalGraph m n l r).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_le_completeBipartiteGraph (oreExtremalGraph_le_complete m n l r)

/-- Target induced forest subset `{Sum.inl i | i.1 < l} ∪ {Sum.inr j | j.1 < r}` in
`oreExtremalGraph m n l r`. -/
def oreExtremalForestSet (m n l r : ℕ) : Set (Fin m ⊕ Fin n) :=
  {u | Sum.elim (fun i : Fin m ↦ i.1 < l) (fun j : Fin n ↦ j.1 < r) u}

lemma oreExtremalForestSet_def (m n l r : ℕ) :
    oreExtremalForestSet m n l r =
      {u | Sum.elim (fun i : Fin m ↦ i.1 < l) (fun j : Fin n ↦ j.1 < r) u} := rfl

@[simp, grind =] theorem inl_mem_oreExtremalForestSet {m n l r : ℕ} (i : Fin m) :
    Sum.inl i ∈ oreExtremalForestSet m n l r ↔ i.1 < l := Iff.rfl

@[simp, grind =] theorem inr_mem_oreExtremalForestSet {m n l r : ℕ} (j : Fin n) :
    Sum.inr j ∈ oreExtremalForestSet m n l r ↔ j.1 < r := Iff.rfl

/-- When `l ≤ m` and `r ≤ n`, `oreExtremalForestSet m n l r` has cardinality `l + r`. -/
theorem ncard_oreExtremalForestSet {m n l r : ℕ} (hl : l ≤ m) (hr : r ≤ n) :
    (oreExtremalForestSet m n l r).ncard = l + r := by
  have hunion : oreExtremalForestSet m n l r =
      (Sum.inl '' {i : Fin m | i.1 < l}) ∪ (Sum.inr '' {j : Fin n | j.1 < r}) := by
    ext u; cases u <;> simp
  have hdisj : Disjoint
      (Sum.inl '' {i : Fin m | i.1 < l} : Set (Fin m ⊕ Fin n))
      (Sum.inr '' {j : Fin n | j.1 < r}) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; exact Sum.inl_ne_inr
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    ncard_fin_lt hl, ncard_fin_lt hr]

private def treeHeightR (a j : ℕ) : ℕ :=
  if j < a then 2 * j + 1 else 2 * a + j

private lemma balancedTreeLE_unique_right {a b i j₁ j₂ : ℕ} (ha : 1 ≤ a)
    (h1 : balancedTreeLE a b i j₁) (h2 : balancedTreeLE a b i j₂)
    (hle1 : treeHeightR a j₁ ≤ 2 * i) (hle2 : treeHeightR a j₂ ≤ 2 * i) :
    j₁ = j₂ := by
  have hstep : ∀ {j}, balancedTreeLE a b i j → treeHeightR a j ≤ 2 * i → i = j + 1 := by
    intro j hj hle
    rw [balancedTreeLE_iff] at hj
    dsimp [treeHeightR] at hle
    have hi : i < a := by
      rcases hj with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, _, rfl⟩
      · exact hi
      · exact hi
      · exact Nat.mod_lt _ ha
    split_ifs at hle with hlt <;> omega
  have := hstep h1 hle1; have := hstep h2 hle2; omega

private lemma balancedTreeLE_unique_left {a b i₁ i₂ j : ℕ} (ha : 1 ≤ a)
    (h1 : balancedTreeLE a b i₁ j) (h2 : balancedTreeLE a b i₂ j)
    (hle1 : 2 * i₁ ≤ treeHeightR a j) (hle2 : 2 * i₂ ≤ treeHeightR a j) :
    i₁ = i₂ := by
  rw [balancedTreeLE_iff] at h1 h2
  dsimp [treeHeightR] at hle1 hle2
  have hmod : (j - a) % a < a := Nat.mod_lt _ ha
  split_ifs at hle1 hle2 with hlt
  · omega
  · have hi₁ : i₁ = (j - a) % a := by omega
    have hi₂ : i₂ = (j - a) % a := by omega
    exact hi₁.trans hi₂.symm

/-- `oreExtremalForestSet m n l r` is an induced forest in `oreExtremalGraph m n l r`. -/
theorem isInducedForest_oreExtremalForestSet (m n l r : ℕ) :
    IsInducedForest (oreExtremalGraph m n l r) (oreExtremalForestSet m n l r) := by
  rw [isInducedForest_iff]
  by_cases hzero : l = 0 ∨ r = 0
  · have hbot : (oreExtremalGraph m n l r).induce (oreExtremalForestSet m n l r) = ⊥ := by
      ext ⟨u, hu⟩ ⟨w, hw⟩
      cases u <;> cases w <;> simp only [induce_adj, inl_mem_oreExtremalForestSet,
        inr_mem_oreExtremalForestSet] at hu hw ⊢
      · exact ⟨fun h ↦ not_oreExtremalGraph_adj_inl_inl _ _ h, False.elim⟩
      · omega
      · omega
      · exact ⟨fun h ↦ not_oreExtremalGraph_adj_inr_inr _ _ h, False.elim⟩
    rw [hbot]; exact isAcyclic_bot
  · push Not at hzero
    have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hzero.1
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hzero.2
    by_cases hlr : l ≤ r
    · refine isAcyclic_of_forall_adj_le_eq
        (f := fun v : oreExtremalForestSet m n l r ↦
          Sum.elim (fun i : Fin m ↦ 2 * i.1) (fun j : Fin n ↦ treeHeightR l j.1) v.1) ?_
      have hadj_iff : ∀ (i : Fin m) (j : Fin n), i.1 < l → j.1 < r →
          ((oreExtremalGraph m n l r).Adj (.inl i) (.inr j) ↔ balancedTreeLE l r i.1 j.1) := by
        intro i j hi hj
        rw [oreExtremalGraph_adj_inl_inr, balancedBipartiteTreeAdj_of_le hlr]
        exact ⟨fun h ↦ h.elim (fun hge ↦ absurd hi (Nat.not_lt.mpr hge))
          (fun h' ↦ h'.elim (fun hge ↦ absurd hj (Nat.not_lt.mpr hge)) id), Or.inr ∘ Or.inr⟩
      rintro ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩ hvu hvw hfu hfw
      match v, u, w with
      | .inl _, .inl _, _ | .inr _, .inr _, _ => simp at hvu
      | .inl _, _, .inl _ | .inr _, _, .inr _ => simp at hvw
      | .inl i, .inr j₁, .inr j₂ =>
        exact Subtype.ext (congrArg Sum.inr (Fin.ext
          (balancedTreeLE_unique_right hl1
            ((hadj_iff i j₁ hv hu).mp hvu) ((hadj_iff i j₂ hv hw).mp hvw) hfu hfw)))
      | .inr j, .inl i₁, .inl i₂ =>
        exact Subtype.ext (congrArg Sum.inl (Fin.ext
          (balancedTreeLE_unique_left hl1
            ((hadj_iff i₁ j hu hv).mp hvu.symm) ((hadj_iff i₂ j hw hv).mp hvw.symm) hfu hfw)))
    · have hrl : r < l := Nat.lt_of_not_le hlr
      refine isAcyclic_of_forall_adj_le_eq
        (f := fun v : oreExtremalForestSet m n l r ↦
          Sum.elim (fun i : Fin m ↦ treeHeightR r i.1) (fun j : Fin n ↦ 2 * j.1) v.1) ?_
      have hadj_iff : ∀ (i : Fin m) (j : Fin n), i.1 < l → j.1 < r →
          ((oreExtremalGraph m n l r).Adj (.inl i) (.inr j) ↔ balancedTreeLE r l j.1 i.1) := by
        intro i j hi hj
        rw [oreExtremalGraph_adj_inl_inr, balancedBipartiteTreeAdj_of_lt hrl]
        exact ⟨fun h ↦ h.elim (fun hge ↦ absurd hi (Nat.not_lt.mpr hge))
          (fun h' ↦ h'.elim (fun hge ↦ absurd hj (Nat.not_lt.mpr hge)) id), Or.inr ∘ Or.inr⟩
      rintro ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩ hvu hvw hfu hfw
      match v, u, w with
      | .inl _, .inl _, _ | .inr _, .inr _, _ => simp at hvu
      | .inl _, _, .inl _ | .inr _, _, .inr _ => simp at hvw
      | .inl i, .inr j₁, .inr j₂ =>
        exact Subtype.ext (congrArg Sum.inr (Fin.ext
          (balancedTreeLE_unique_left hr1
            ((hadj_iff i j₁ hv hu).mp hvu) ((hadj_iff i j₂ hv hw).mp hvw) hfu hfw)))
      | .inr j, .inl i₁, .inl i₂ =>
        exact Subtype.ext (congrArg Sum.inl (Fin.ext
          (balancedTreeLE_unique_right hr1
            ((hadj_iff i₁ j hu hv).mp hvu.symm) ((hadj_iff i₂ j hw hv).mp hvw.symm) hfu hfw)))

/-- Whenever `l ≤ m` and `r ≤ n`, `l + r ≤ forestNum (oreExtremalGraph m n l r)`. -/
theorem add_le_forestNum_oreExtremalGraph {m n l r : ℕ} (hl : l ≤ m) (hr : r ≤ n) :
    l + r ≤ forestNum (oreExtremalGraph m n l r) := by
  rw [← ncard_oreExtremalForestSet hl hr]
  exact IsInducedForest.ncard_le_forestNum (isInducedForest_oreExtremalForestSet m n l r)

/-! #### Degree Evaluations & Symmetric Ore Verification for `balancedTreeLE` -/

private lemma ncard_balancedTreeLE_leaves {a b i : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hi : i < a) :
    {j : ℕ | a ≤ j ∧ j < b ∧ (j - a) % a = i}.ncard =
      if i < (b - a) % a then (b - a) / a + 1 else (b - a) / a := by
  set q := (b - a) / a
  set rem := (b - a) % a
  set k := if i < rem then q + 1 else q
  have hdiv : a * q + rem = b - a := Nat.div_add_mod (b - a) a
  have hrem : rem < a := Nat.mod_lt (b - a) ha
  let φ : ℕ → ℕ := fun s ↦ a + a * s + i
  have hφ : Function.Injective φ := fun s₁ s₂ h ↦ by
    dsimp [φ] at h
    exact Nat.eq_of_mul_eq_mul_left ha (by omega)
  have himg : φ '' Set.Iio k = {j : ℕ | a ≤ j ∧ j < b ∧ (j - a) % a = i} := by
    ext j
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      rw [Set.mem_Iio] at hs
      dsimp [φ]
      refine ⟨by omega, ?_, ?_⟩
      · dsimp [k] at hs
        split_ifs at hs with hlt
        · have hle : a * s ≤ a * q := Nat.mul_le_mul_left a (by omega)
          omega
        · have hle : a * (s + 1) ≤ a * q := Nat.mul_le_mul_left a (by omega)
          have : a * s + a = a * (s + 1) := by ring
          omega
      · have hsub : a + a * s + i - a = i + a * s := by omega
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    · rintro ⟨haj, hjb, hmod⟩
      let s := (j - a) / a
      have hsdiv : a * s + (j - a) % a = j - a := Nat.div_add_mod (j - a) a
      refine ⟨s, ?_, by dsimp [φ]; omega⟩
      rw [Set.mem_Iio]
      dsimp [k]
      split_ifs with hlt
      · by_contra! hge
        have hmul : a * (q + 1) ≤ a * s := Nat.mul_le_mul_left a hge
        have : a * (q + 1) = a * q + a := by ring
        omega
      · by_contra! hge
        have hmul : a * q ≤ a * s := Nat.mul_le_mul_left a hge
        omega
  have hIio : (Set.Iio k).ncard = k := by
    rw [← Finset.coe_range k, Set.ncard_coe_finset, Finset.card_range]
  rw [← himg, Set.ncard_image_of_injective _ hφ, hIio]

private lemma ncard_balancedTreeLE_left {a b i : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hi : i < a) :
    {j : ℕ | j < b ∧ balancedTreeLE a b i j}.ncard =
      (if i = 0 then 1 else 2) + (if i < (b - a) % a then (b - a) / a + 1 else (b - a) / a) := by
  let P : Set ℕ := {j : ℕ | j < a ∧ (j = i ∨ i = j + 1)}
  let L : Set ℕ := {j : ℕ | a ≤ j ∧ j < b ∧ (j - a) % a = i}
  have hunion : {j : ℕ | j < b ∧ balancedTreeLE a b i j} = P ∪ L := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_union, balancedTreeLE_iff, P, L]
    omega
  have hdisj : Disjoint P L := by
    rw [Set.disjoint_iff]
    rintro j ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega
  have hPfin : P.Finite := (Set.finite_lt_nat a).subset fun _ h ↦ h.1
  have hLfin : L.Finite := (Set.finite_lt_nat b).subset fun _ h ↦ h.2.1
  have hPcard : P.ncard = if i = 0 then 1 else 2 := by
    split_ifs with hi0
    · have hPeq : P = {0} := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, P]; omega
      rw [hPeq, Set.ncard_singleton]
    · have hPeq : P = {i, i - 1} := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, P]
        omega
      rw [hPeq, Set.ncard_insert_of_notMem (by simp; omega) (Set.finite_singleton _),
        Set.ncard_singleton]
  rw [hunion, Set.ncard_union_eq hdisj hPfin hLfin, hPcard,
    ncard_balancedTreeLE_leaves (by omega) hab hi]

private lemma ncard_balancedTreeLE_right {a b j : ℕ} (ha : 2 ≤ a) (hj : j < b) :
    {i : ℕ | i < a ∧ balancedTreeLE a b i j}.ncard = if j + 1 < a then 2 else 1 := by
  split_ifs with hjlt
  · have heq : {i : ℕ | i < a ∧ balancedTreeLE a b i j} = {j, j + 1} := by
      ext i
      simp only [Set.mem_ofPred_eq, balancedTreeLE_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [heq, Set.ncard_insert_of_notMem (by simp) (Set.finite_singleton _), Set.ncard_singleton]
  · by_cases hja : j < a
    · have heq : {i : ℕ | i < a ∧ balancedTreeLE a b i j} = {j} := by
        ext i
        simp only [Set.mem_ofPred_eq, balancedTreeLE_iff, Set.mem_singleton_iff]
        omega
      rw [heq, Set.ncard_singleton]
    · have hmod_lt : (j - a) % a < a := Nat.mod_lt _ (by omega)
      have heq : {i : ℕ | i < a ∧ balancedTreeLE a b i j} = {(j - a) % a} := by
        ext i
        simp only [Set.mem_ofPred_eq, balancedTreeLE_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, h⟩ ↦ by omega,
          fun hi ↦ ⟨hi ▸ hmod_lt, Or.inr (Or.inr ⟨by omega, hj, hi.symm⟩)⟩⟩
      rw [heq, Set.ncard_singleton]

private lemma ore_pair_bound_base_side {c full a b p δ : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hb_full : b ≤ full)
    (hp_full : p ≤ full) (hδ : δ ≤ 1) (hp1 : 1 ≤ p)
    (hineq : a * p ≤ a * (full - b) + (a + b - 1) + δ)
    {u₁ u₂ : Fin c} (hne : u₁ ≠ u₂) :
    2 * p - δ ≤
      {v : Fin full | a ≤ u₁.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u₁.1 v.1}.ncard +
        {v : Fin full | a ≤ u₂.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u₂.1 v.1}.ncard := by
  set out := full - b
  set q := (b - a) / a
  set rem := (b - a) % a
  have hdiv : a * q + rem = b - a := Nat.div_add_mod (b - a) a
  have hrem : rem < a := Nat.mod_lt (b - a) (by omega)
  have hdeg_eval : ∀ u : Fin c,
      {v : Fin full | a ≤ u.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1}.ncard =
        if a ≤ u.1 then full
        else out + ((if u.1 = 0 then 1 else 2) + (if u.1 < rem then q + 1 else q)) := by
    intro u
    by_cases hu : a ≤ u.1
    · rw [ite_eq_left hu]
      have huniv : {v : Fin full | a ≤ u.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1} = Set.univ := by
        ext v; simp [hu]
      rw [huniv, Set.ncard_univ, Nat.card_fin]
    · rw [ite_eq_right hu]
      have heq : {v : Fin full | a ≤ u.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1} =
          {v : Fin full | b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1} := by
        ext v; simp [hu]
      rw [heq, ncard_fin_ge_or hb_full (fun j ↦ balancedTreeLE a b u.1 j),
        ncard_balancedTreeLE_left ha hab (Nat.lt_of_not_le hu)]
  refine pair_sum_ge_of_at_most_one_below p δ 0 (by omega)
    (fun u ↦ {v : Fin full | a ≤ u.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1}.ncard)
    (fun u ↦ ?_) hne
  rw [hdeg_eval u]
  by_cases hrem0 : rem = 0
  · have hmul : a * p ≤ a * (out + q + 2) - 1 + δ := by
      have : a * out + (a + b - 1) + δ = a * (out + q + 2) - 1 + δ := by
        have : a * (out + q + 2) = a * out + 2 * a + a * q := by ring
        omega
      omega
    by_cases hδ0 : δ = 0
    · have hp_le : p ≤ out + q + 1 := by
        by_contra! hlt
        have : a * (out + q + 2) ≤ a * p := Nat.mul_le_mul_left a hlt
        have : a * (out + q + 2) = a * out + 2 * a + a * q := by ring
        omega
      split_ifs <;> omega
    · have hδ1 : δ = 1 := by omega
      have hp_le : p ≤ out + q + 2 := by
        by_contra! hlt
        have : a * (out + q + 3) ≤ a * p := Nat.mul_le_mul_left a hlt
        have : a * (out + q + 3) = a * (out + q + 2) + a := by ring
        omega
      refine ⟨by split_ifs <;> omega, fun hu0 ↦ by split_ifs <;> omega⟩
  · have hp_le : p ≤ out + q + 2 := by
      by_contra! hlt
      have : a * (out + q + 3) ≤ a * p := Nat.mul_le_mul_left a hlt
      have : a * (out + q + 3) = a * out + 3 * a + a * q := by ring
      omega
    split_ifs <;> omega

private lemma ore_pair_bound_leaf_side {c full a b p δ : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (ha_full : a ≤ full)
    (hp_full : p ≤ full) (hδ : δ ≤ 1) (hp1 : 1 ≤ p)
    (hineq : b * p ≤ b * (full - a) + (a + b - 1) + δ)
    {v₁ v₂ : Fin c} (hne : v₁ ≠ v₂) :
    2 * p - δ ≤
      {u : Fin full | a ≤ u.1 ∨ b ≤ v₁.1 ∨ balancedTreeLE a b u.1 v₁.1}.ncard +
        {u : Fin full | a ≤ u.1 ∨ b ≤ v₂.1 ∨ balancedTreeLE a b u.1 v₂.1}.ncard := by
  set out := full - a
  have hdeg_eval : ∀ v : Fin c,
      {u : Fin full | a ≤ u.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1}.ncard =
        if b ≤ v.1 then full else out + (if v.1 + 1 < a then 2 else 1) := by
    intro v
    by_cases hv : b ≤ v.1
    · rw [ite_eq_left hv]
      have huniv : {u : Fin full | a ≤ u.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1} = Set.univ := by
        ext u; simp [hv]
      rw [huniv, Set.ncard_univ, Nat.card_fin]
    · rw [ite_eq_right hv]
      have heq : {u : Fin full | a ≤ u.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1} =
          {u : Fin full | a ≤ u.1 ∨ balancedTreeLE a b u.1 v.1} := by
        ext u; simp [hv]
      rw [heq, ncard_fin_ge_or ha_full (fun i ↦ balancedTreeLE a b i v.1),
        ncard_balancedTreeLE_right ha (Nat.lt_of_not_le hv)]
  refine pair_sum_ge_of_at_most_one_below p δ (b - 1) (by omega)
    (fun v ↦ {u : Fin full | a ≤ u.1 ∨ b ≤ v.1 ∨ balancedTreeLE a b u.1 v.1}.ncard)
    (fun v ↦ ?_) hne
  rw [hdeg_eval v]
  by_cases heq_ab : a = b ∧ δ = 1
  · rcases heq_ab with ⟨rfl, rfl⟩
    have hp_le : p ≤ out + 2 := by
      by_contra! hlt
      have : a * (out + 3) ≤ a * p := Nat.mul_le_mul_left a hlt
      have : a * (out + 3) = a * out + 3 * a := by ring
      omega
    refine ⟨by split_ifs <;> omega, fun hvb ↦ by split_ifs <;> omega⟩
  · have hp_le : p ≤ out + 1 := by
      by_contra! hlt
      have : b * (out + 2) ≤ b * p := Nat.mul_le_mul_left b hlt
      have : b * (out + 2) = b * out + 2 * b := by ring
      omega
    split_ifs <;> omega

private lemma algebraic_bound_of_le_oreBoundR1 {n d l r : ℕ}
    (hp_le_n : (d + 1) / 2 ≤ n) (hl2 : 2 ≤ l) (hr2 : 2 ≤ r) (hrn : r ≤ n)
    (hr1 : r ≤ oreBoundR1 n d l) :
    l * ((d + 1) / 2) ≤ l * (n - r) + (l + r - 1) + d % 2 := by
  rw [oreBoundR1_def] at hr1
  set p := (d + 1) / 2
  set δ := d % 2
  by_cases hlow : r ≤ (n - p) + 1
  · have hp_out : p ≤ (n - r) + 1 := by omega
    have hmul : l * p ≤ l * ((n - r) + 1) := Nat.mul_le_mul_left l hp_out
    have : l * ((n - r) + 1) = l * (n - r) + l := by ring
    omega
  · have hsub : r - ((n - p) + 1) ≤ (n - p + δ) / (l - 1) := by omega
    have hmul : (r - ((n - p) + 1)) * (l - 1) ≤ n - p + δ :=
      (Nat.le_div_iff_mul_le (by omega)).mp hsub
    zify [hp_le_n, hrn, (show 1 ≤ l by omega), (show (n - p) + 1 ≤ r by omega),
      (show 1 ≤ l + r by omega)] at hmul ⊢
    linarith [show (l : ℤ) * p - (l * (n - r) + (l + r - 1) + δ) =
      (r - (n - p + 1)) * (l - 1) - (n - p + δ) by ring]

private lemma algebraic_bound_of_le_oreBoundR2 {m d l r : ℕ}
    (hp_le_m : (d + 1) / 2 ≤ m) (hl2 : 2 ≤ l) (hlm : l ≤ m) (hr2 : 2 ≤ r)
    (hr2b : (r : ℕ∞) ≤ oreBoundR2 m d l) :
    r * ((d + 1) / 2) ≤ r * (m - l) + (l + r - 1) + d % 2 := by
  by_cases hl : m - (d + 1) / 2 + 2 ≤ l
  · rw [oreBoundR2_of_le hl, Nat.cast_le] at hr2b
    set p := (d + 1) / 2
    set δ := d % 2
    have hsub : r - 1 ≤ (m - p + δ) / (l - (m - p) - 1) := by omega
    have hmul : (r - 1) * (l - (m - p) - 1) ≤ m - p + δ :=
      (Nat.le_div_iff_mul_le (by omega)).mp hsub
    zify [hp_le_m, hlm, (show 1 ≤ r by omega), (show 1 ≤ l - (m - p) by omega),
      (show m - p ≤ l by omega), (show 1 ≤ l + r by omega)] at hmul ⊢
    linarith [show (r : ℤ) * p - (r * (m - l) + (l + r - 1) + δ) =
      (r - 1) * (l - (m - p) - 1) - (m - p + δ) by ring]
  · set p := (d + 1) / 2
    have hp_out : p ≤ (m - l) + 1 := by omega
    have hmul : r * p ≤ r * ((m - l) + 1) := Nat.mul_le_mul_left r hp_out
    have : r * ((m - l) + 1) = r * (m - l) + r := by ring
    omega

/-- Whenever `2 ≤ l ≤ m`, `2 ≤ r ≤ n`, `r ≤ oreBoundR1 n d l`, and `(r : ℕ∞) ≤ oreBoundR2 m d l`
(with `m ≤ n` and `2 ≤ d ≤ 2 * m`), `oreExtremalGraph m n l r` belongs to
`bipartiteOreFamily m n d`. -/
theorem oreExtremalGraph_mem_bipartiteOreFamily {m n d l r : ℕ}
    (hmn : m ≤ n) (hd2 : 2 ≤ d) (hdm : d ≤ 2 * m)
    (hl2 : 2 ≤ l) (hlm : l ≤ m) (hr2 : 2 ≤ r) (hrn : r ≤ n)
    (hr1 : r ≤ oreBoundR1 n d l) (hr2b : (r : ℕ∞) ≤ oreBoundR2 m d l) :
    oreExtremalGraph m n l r ∈ bipartiteOreFamily m n d := by
  have hp_le_m : (d + 1) / 2 ≤ m := by omega
  have hp_le_n : (d + 1) / 2 ≤ n := hp_le_m.trans hmn
  have hineqL := algebraic_bound_of_le_oreBoundR1 hp_le_n hl2 hr2 hrn hr1
  have hineqR := algebraic_bound_of_le_oreBoundR2 hp_le_m hl2 hlm hr2 hr2b
  set p := (d + 1) / 2
  set δ := d % 2
  have hd_eq : d = 2 * p - δ := by omega
  refine mem_bipartiteOreFamily_of_le_completeBipartiteGraph
    (oreExtremalGraph_le_complete m n l r) (hl2.trans hlm) ?_ ?_
  · intro i₁ i₂ hne
    rw [hd_eq]
    by_cases hlr : l ≤ r
    · simpa only [oreExtremalGraph_adj_inl_inr, balancedBipartiteTreeAdj_of_le hlr] using
        ore_pair_bound_base_side hl2 hlr hrn hp_le_n (by omega) (by omega) hineqL hne
    · have hrl : r < l := Nat.lt_of_not_le hlr
      have hineqL' : l * p ≤ l * (n - r) + (r + l - 1) + δ := by
        simpa only [Nat.add_comm l r] using hineqL
      have hset : ∀ i : Fin m,
          {j : Fin n | (oreExtremalGraph m n l r).Adj (Sum.inl i) (Sum.inr j)} =
            {j : Fin n | r ≤ j.1 ∨ l ≤ i.1 ∨ balancedTreeLE r l j.1 i.1} := by
        intro i; ext j
        simp only [Set.mem_ofPred_eq, oreExtremalGraph_adj_inl_inr,
          balancedBipartiteTreeAdj_of_lt hrl]
        tauto
      rw [hset i₁, hset i₂]
      exact ore_pair_bound_leaf_side hr2 hrl.le hrn hp_le_n (by omega) (by omega) hineqL' hne
  · intro j₁ j₂ hne
    rw [hd_eq]
    by_cases hlr : l ≤ r
    · simpa only [oreExtremalGraph_adj_inl_inr, balancedBipartiteTreeAdj_of_le hlr] using
        ore_pair_bound_leaf_side hl2 hlr hlm hp_le_m (by omega) (by omega) hineqR hne
    · have hrl : r < l := Nat.lt_of_not_le hlr
      have hineqR' : r * p ≤ r * (m - l) + (r + l - 1) + δ := by
        simpa only [Nat.add_comm l r] using hineqR
      have hset : ∀ j : Fin n,
          {i : Fin m | (oreExtremalGraph m n l r).Adj (Sum.inl i) (Sum.inr j)} =
            {i : Fin m | r ≤ j.1 ∨ l ≤ i.1 ∨ balancedTreeLE r l j.1 i.1} := by
        intro j; ext i
        simp only [Set.mem_ofPred_eq, oreExtremalGraph_adj_inl_inr,
          balancedBipartiteTreeAdj_of_lt hrl]
        tauto
      rw [hset j₁, hset j₂]
      exact ore_pair_bound_base_side hr2 hrl.le hlm hp_le_m (by omega) (by omega) hineqR' hne

end HyperbolicExtremal

/-! ### 4. Main Sharpness Theorem & Concrete Hyperbolic Benchmark -/

section MainSharpness

/-- **Sharpness of `maxForestNumOre`**: for every triple `(m, n, d)` with `2 ≤ m ≤ n` and
`2 ≤ d ≤ 2 * m`, there exists a bipartite graph `B ∈ bipartiteOreFamily m n d` satisfying
`maxForestNumOre m n d ≤ forestNum B`. -/
theorem exists_mem_bipartiteOreFamily_maxForestNumOre_le {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd2 : 2 ≤ d) (hdm : d ≤ 2 * m) :
    ∃ B ∈ bipartiteOreFamily m n d, maxForestNumOre m n d ≤ forestNum B := by
  by_cases h1 : d = 2 ∨ (d = 3 ∧ m = n)
  · rw [maxForestNumOre_of_rule1 h1]
    rcases h1 with rfl | ⟨rfl, rfl⟩
    · exact ⟨oreStarMatchingGraph m n, oreStarMatchingGraph_mem_bipartiteOreFamily hm hmn,
        (forestNum_oreStarMatchingGraph m n).ge⟩
    · exact ⟨oreAlternatingPathGraph m, oreAlternatingPathGraph_mem_bipartiteOreFamily hm,
        (forestNum_oreAlternatingPathGraph m).ge⟩
  · by_cases hβ : n - (d + 1) / 2 = 0
    · rw [maxForestNumOre_of_beta_eq_zero h1 hβ]
      exact ⟨completeBipartiteGraph (Fin m) (Fin n),
        completeBipartiteGraph_mem_bipartiteOreFamily hm hmn hdm,
        (forestNum_completeBipartiteGraph_of_le (by omega) hmn).ge⟩
    · have hβpos : 0 < n - (d + 1) / 2 := Nat.pos_of_ne_zero hβ
      rw [maxForestNumOre_of_beta_pos h1 hβpos]
      set S := (oreCandidateSet m n d).sup fun l ↦ l + oreRightBound m n d l
      by_cases hS : S ≤ n + 1
      · rw [Nat.max_eq_left hS]
        exact ⟨completeBipartiteGraph (Fin m) (Fin n),
          completeBipartiteGraph_mem_bipartiteOreFamily hm hmn hdm,
          (forestNum_completeBipartiteGraph_of_le (by omega) hmn).ge⟩
      · have hS_gt : n + 1 < S := Nat.lt_of_not_le hS
        rw [Nat.max_eq_right hS_gt.le]
        obtain ⟨l, hl, hl_eq⟩ := Finset.exists_mem_eq_sup (oreCandidateSet m n d)
          (oreCandidateSet_nonempty hm) (fun l ↦ l + oreRightBound m n d l)
        set r := oreRightBound m n d l
        obtain ⟨hl2, hlm⟩ := mem_Icc_of_mem_oreCandidateSet hl
        have hr2 : 2 ≤ r := by
          have : S = l + r := hl_eq
          omega
        exact ⟨oreExtremalGraph m n l r,
          oreExtremalGraph_mem_bipartiteOreFamily hmn hd2 hdm hl2 hlm hr2
            (oreRightBound_le_right m n d l)
            (oreRightBound_le_oreBoundR1 m n d l)
            (coe_oreRightBound_le_oreBoundR2 m n d l), by
          rw [show S = l + r from hl_eq]
          exact add_le_forestNum_oreExtremalGraph hlm (oreRightBound_le_right m n d l)⟩

/-- Concrete evaluation in the generic hyperbolic regime: for `(m, n, d) = (5, 8, 6)`, the interior
intersection candidate `l = oreTopIntersect 8 6 = 3` attains `maxForestNumOre 5 8 6 = 11`
(strictly exceeding both `n + 1 = 9` and the left-boundary value `2 + oreRightBound 5 8 6 2 = 10`).
-/
theorem maxForestNumOre_five_eight_six : maxForestNumOre 5 8 6 = 11 := by
  have h1 : ¬ (6 = 2 ∨ (6 = 3 ∧ 5 = 8)) := by omega
  have hβ : 0 < 8 - (6 + 1) / 2 := by omega
  have htop : oreTopIntersect 8 6 = 3 := by rw [oreTopIntersect_def]
  have h3mem : 3 ∈ oreCandidateSet 5 8 6 := by
    rw [← htop]
    exact oreTopIntersect_mem_oreCandidateSet (by omega) (by omega)
  have hR3 : oreRightBound 5 8 6 3 = 8 := by
    rw [oreRightBound_eq_ite, oreBoundR1_def]; decide
  refine le_antisymm ?_ ?_
  · rw [maxForestNumOre_of_beta_pos h1 hβ]
    refine max_le (by omega) (Finset.sup_le fun l hl ↦ ?_)
    obtain ⟨hl2, hl5⟩ := mem_Icc_of_mem_oreCandidateSet hl
    have hl_cases : l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
    rcases hl_cases with rfl | rfl | rfl | rfl <;>
      · rw [oreRightBound_eq_ite, oreBoundR1_def]; decide
  · have hle := add_oreRightBound_le_maxForestNumOre h1 hβ h3mem
    omega

/-- Concrete non-vacuity witness in the generic hyperbolic regime `(m, n, d) = (5, 8, 6)`: there
exists a bipartite graph `B ∈ bipartiteOreFamily 5 8 6` with `11 ≤ forestNum B` (`> 8 + 1`). -/
theorem exists_mem_bipartiteOreFamily_eleven_le_forestNum :
    ∃ B ∈ bipartiteOreFamily 5 8 6, 11 ≤ forestNum B := by
  obtain ⟨B, hB, hle⟩ := exists_mem_bipartiteOreFamily_maxForestNumOre_le
    (m := 5) (n := 8) (d := 6) (by omega) (by omega) (by omega) (by omega)
  exact ⟨B, hB, maxForestNumOre_five_eight_six ▸ hle⟩

end MainSharpness

end Papers.arxiv_2606_26761
