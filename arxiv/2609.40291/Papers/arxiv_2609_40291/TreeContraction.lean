module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Data.Fin.Rev

/-!
# Edge Reversal, Edge Contraction, and Global Orientation Reversal on Trees

This module formalizes single-edge reversal, edge contraction, and global orientation reversal on
oriented multigraphs from Sections 4.2, 5.6, and Appendix G of `arXiv:2609.40291v1`, proved under
standard Lean axioms:

- Single-edge reversal `flipEdge`, proving `flipEdge_symm`, `flipEdge_involutive`, preservation of
  `orientationsOf G`, and the `± 1` step law `flipCount_flipEdge_eq_add_one_or_sub_one` /
  `neg_one_pow_flipCount_flipEdge` on simple edges.
- Vertex contraction map `contractVertexMap` and edge contraction `contractEdge`, proving invariance
  under flipping the contracted edge (`contractEdge_flipEdge`) and preservation of simple trees and
  pure orientations (`isTree_contractEdge`, `contractEdge_isPureOrientation_and_simple`).
- Global arrow reversal `reverseOrientation`, proving commutation with `flipEdge` and
  `contractEdge` and preservation of linear-extension counts
  `card_linearExtensionFinset_reverseOrientation`.

## Main declarations

- `Papers.«arxiv-2609.40291».flipEdge`,
  `Papers.«arxiv-2609.40291».flipCount_flipEdge_eq_add_one_or_sub_one`,
  `Papers.«arxiv-2609.40291».neg_one_pow_flipCount_flipEdge`.
- `Papers.«arxiv-2609.40291».contractMergedVertex`,
  `Papers.«arxiv-2609.40291».contractVertexMap`,
  `Papers.«arxiv-2609.40291».contractEdge`,
  `Papers.«arxiv-2609.40291».contractEdge_flipEdge`,
  `Papers.«arxiv-2609.40291».isTree_contractEdge`,
  `Papers.«arxiv-2609.40291».contractEdge_isPureOrientation_and_simple`.
- `Papers.«arxiv-2609.40291».reverseOrientation`,
  `Papers.«arxiv-2609.40291».reverseOrientation_flipEdge`,
  `Papers.«arxiv-2609.40291».reverseOrientation_contractEdge`,
  `Papers.«arxiv-2609.40291».card_linearExtensionFinset_reverseOrientation`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 4.2 (parity / arrow-reversal symmetry), Section 5.6
  (`eq:edgecontraction`), and Appendix G (`app: recursionProof`, `eq:tree-contraction-system`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open scoped BigOperators

/-! ### Single-edge flip, edge contraction, and global orientation reversal -/

/-- Reversal of the directed edges between vertices `u` and `v` in an oriented multigraph `g`,
leaving all other unordered vertex pairs unchanged. -/
def flipEdge {n : ℕ} (g : OrientedMultigraph n) (u v : Fin n) : OrientedMultigraph n where
  dirMult i j := if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then g.dirMult j i else g.dirMult i j
  loopless i := by split_ifs <;> exact g.loopless i

/-- Unfolding characterization of `flipEdge`. -/
lemma flipEdge_def {n : ℕ} (g : OrientedMultigraph n) (u v : Fin n) :
    flipEdge g u v =
      { dirMult := fun i j ↦
          if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then g.dirMult j i else g.dirMult i j
        loopless := fun i ↦ by split_ifs <;> exact g.loopless i } := by
  rfl

/-- Directed multiplicity of `flipEdge g u v`. -/
@[simp]
lemma flipEdge_dirMult {n : ℕ} (g : OrientedMultigraph n) (u v i j : Fin n) :
    (flipEdge g u v).dirMult i j =
      if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then g.dirMult j i else g.dirMult i j := by
  rfl

/-- `flipEdge` is symmetric in the endpoint arguments `u` and `v`. -/
theorem flipEdge_symm {n : ℕ} (g : OrientedMultigraph n) (u v : Fin n) :
    flipEdge g u v = flipEdge g v u := by
  ext i j
  simp only [flipEdge_dirMult]
  by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  · have h' : (i = v ∧ j = u) ∨ (i = u ∧ j = v) := h.symm
    simp [h, h']
  · have h' : ¬ ((i = v ∧ j = u) ∨ (i = u ∧ j = v)) := fun hc ↦ h hc.symm
    simp [h, h']

/-- Flipping the same unordered pair `{u, v}` twice restores `g`. -/
@[simp]
theorem flipEdge_involutive {n : ℕ} (g : OrientedMultigraph n) (u v : Fin n) :
    flipEdge (flipEdge g u v) u v = g := by
  ext i j
  simp only [flipEdge_dirMult]
  by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  · have hswap : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [h, hswap]
  · simp [h]

/-- `flipEdge` preserves the underlying undirected multigraph. -/
@[simp]
theorem underlying_flipEdge {n : ℕ} (g : OrientedMultigraph n) (u v : Fin n) :
    (flipEdge g u v).underlying = g.underlying := by
  ext i j
  simp only [OrientedMultigraph.underlying_mult, flipEdge_dirMult]
  by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  · have hswap : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp only [h, hswap, ite_true]
    exact Nat.add_comm _ _
  · have hswap : ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h (by simp)
    simp [h, hswap]

/-- `flipEdge` preserves pure orientations of `G`. -/
theorem flipEdge_mem_orientationsOf {n : ℕ} {G : UndirectedMultigraph n} {g : OrientedMultigraph n}
    (hg : g ∈ orientationsOf G) (u v : Fin n) :
    flipEdge g u v ∈ orientationsOf G := by
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff] at hg ⊢
  refine ⟨(underlying_flipEdge g u v).trans hg.1, fun i j ↦ ?_⟩
  simp only [flipEdge_dirMult]
  by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  · have hswap : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    simp only [h, hswap, ite_true]
    exact (hg.2 i j).symm
  · have hswap : ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h (Or.inr ⟨h2, h1⟩)
      · exact h (Or.inl ⟨h2, h1⟩)
    simp only [h, hswap, ite_false]
    exact hg.2 i j

/-- Flipping a simple undirected edge (`G.mult u v = 1`) changes `flipCount g₀` by `± 1`. -/
theorem flipCount_flipEdge_eq_add_one_or_sub_one {n : ℕ} {G : UndirectedMultigraph n}
    {g₀ g : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) (hg : g ∈ orientationsOf G)
    {u v : Fin n} (hmult : G.mult u v = 1) :
    OrientedMultigraph.flipCount g₀ (flipEdge g u v) = OrientedMultigraph.flipCount g₀ g + 1 ∨
      OrientedMultigraph.flipCount g₀ g =
        OrientedMultigraph.flipCount g₀ (flipEdge g u v) + 1 := by
  classical
  have huv_ne : u ≠ v := fun heq ↦ by
    subst heq
    have := G.loopless u
    omega
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff] at hg₀ hg
  let pairSet : Finset (Fin n × Fin n) := {(u, v), (v, u)}
  have hsum_eq : ∀ h : OrientedMultigraph n,
      OrientedMultigraph.flipCount g₀ h =
        (∑ p ∈ Finset.univ \ pairSet,
          if 0 < g₀.dirMult p.1 p.2 then h.dirMult p.2 p.1 else 0) +
        ∑ p ∈ pairSet, if 0 < g₀.dirMult p.1 p.2 then h.dirMult p.2 p.1 else 0 := by
    intro h
    rw [OrientedMultigraph.flipCount_def, ← Finset.sum_product']
    symm
    simpa [Finset.univ_product_univ] using
      Finset.sum_sdiff (s₁ := pairSet) (s₂ := Finset.univ) (Finset.subset_univ _)
        (f := fun p : Fin n × Fin n ↦ if 0 < g₀.dirMult p.1 p.2 then h.dirMult p.2 p.1 else 0)
  have hrest :
      (∑ p ∈ Finset.univ \ pairSet,
        if 0 < g₀.dirMult p.1 p.2 then (flipEdge g u v).dirMult p.2 p.1 else 0) =
      ∑ p ∈ Finset.univ \ pairSet,
        if 0 < g₀.dirMult p.1 p.2 then g.dirMult p.2 p.1 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, pairSet, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff, not_or] at hp
    have hnot : ¬ ((p.2 = u ∧ p.1 = v) ∨ (p.2 = v ∧ p.1 = u)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hp.2 ⟨h2, h1⟩
      · exact hp.1 ⟨h2, h1⟩
    simp [flipEdge_dirMult, hnot]
  have hpair_ne : ((u, v) : Fin n × Fin n) ≠ (v, u) := fun h ↦ huv_ne (Prod.mk.inj h).1
  have hu₀ : g₀.dirMult u v + g₀.dirMult v u = 1 := by
    rw [← OrientedMultigraph.underlying_mult, hg₀.1, hmult]
  have hu : g.dirMult u v + g.dirMult v u = 1 := by
    rw [← OrientedMultigraph.underlying_mult, hg.1, hmult]
  rw [hsum_eq (flipEdge g u v), hsum_eq g, hrest]
  simp only [pairSet, Finset.sum_pair hpair_ne, flipEdge_dirMult, huv_ne, huv_ne.symm, and_self,
    or_false, false_or, ite_true]
  rcases hg₀.2 u v with h0 | h0 <;> rcases hg.2 u v with h1 | h1 <;> split_ifs <;> omega

/-- Flipping a simple undirected edge (`G.mult u v = 1`) negates the orientation sign
`(-1 : ℝ) ^ flipCount g₀ g`. -/
theorem neg_one_pow_flipCount_flipEdge {n : ℕ} {G : UndirectedMultigraph n}
    {g₀ g : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) (hg : g ∈ orientationsOf G)
    {u v : Fin n} (hmult : G.mult u v = 1) :
    (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ (flipEdge g u v) =
      -((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g) := by
  rcases flipCount_flipEdge_eq_add_one_or_sub_one hg₀ hg hmult with h | h
  · rw [h, pow_add, pow_one]; ring
  · rw [h, pow_add, pow_one]; ring

/-- Merged vertex index in `Fin n` representing `{u, v}` (`u < v`) after deleting `v`. -/
def contractMergedVertex {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) : Fin n :=
  ⟨u.1, Nat.lt_of_lt_of_le huv (Nat.le_of_lt_succ v.2)⟩

/-- Unfolding characterization of `contractMergedVertex`. -/
lemma contractMergedVertex_def {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    contractMergedVertex u v huv = ⟨u.1, Nat.lt_of_lt_of_le huv (Nat.le_of_lt_succ v.2)⟩ := by
  rfl

/-- Surjective vertex-contraction map `Fin (n + 1) → Fin n` collapsing `u` and `v` (`u < v`) to
`contractMergedVertex u v huv` and shifting indices above `v` down by `1`. -/
def contractVertexMap {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) (x : Fin (n + 1)) : Fin n :=
  if hx : x = v then contractMergedVertex u v huv
  else if hlt : x < v then ⟨x.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ v.2)⟩
  else ⟨x.1 - 1, by
    have hvx : v.1 < x.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hx))
    exact Nat.sub_lt_left_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) hvx)
      (Nat.add_comm n 1 ▸ x.2)⟩

/-- Unfolding characterization of `contractVertexMap`. -/
lemma contractVertexMap_def {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) (x : Fin (n + 1)) :
    contractVertexMap u v huv x =
      if hx : x = v then contractMergedVertex u v huv
      else if hlt : x < v then ⟨x.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ v.2)⟩
      else ⟨x.1 - 1, by
        have hvx : v.1 < x.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hx))
        exact Nat.sub_lt_left_of_lt_add (Nat.lt_of_le_of_lt (Nat.zero_le _) hvx)
          (Nat.add_comm n 1 ▸ x.2)⟩ := by
  rfl

private lemma contractVertexMap_u {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    contractVertexMap u v huv u = contractMergedVertex u v huv := by
  simp [contractVertexMap_def, huv.ne, huv, contractMergedVertex_def]

private lemma contractVertexMap_v {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    contractVertexMap u v huv v = contractMergedVertex u v huv := by
  simp [contractVertexMap_def]

private lemma contractVertexMap_succAbove {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) (a : Fin n) :
    contractVertexMap u v huv (v.succAbove a) = a := by
  have hne : v.succAbove a ≠ v := Fin.succAbove_ne v a
  by_cases hlt : a.castSucc < v
  · have hsv : v.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt v a hlt
    have hne' : a.castSucc ≠ v := hsv ▸ hne
    rw [hsv]
    ext; simp [contractVertexMap_def, hne', hlt]
  · have hsv : v.succAbove a = a.succ := Fin.succAbove_of_le_castSucc v a (not_lt.mp hlt)
    have hne' : a.succ ≠ v := hsv ▸ hne
    have hnotlt : ¬ a.succ < v := by
      have : v ≤ a.castSucc := not_lt.mp hlt
      rw [Fin.lt_def] at *; simp at *; omega
    rw [hsv]
    ext; simp [contractVertexMap_def, hne', hnotlt]

private lemma succAbove_contractMergedVertex {n : ℕ} (u v : Fin (n + 1)) (huv : u < v) :
    v.succAbove (contractMergedVertex u v huv) = u := by
  have hlt : (contractMergedVertex u v huv).castSucc < v := by
    rw [Fin.lt_def, contractMergedVertex_def]; exact huv
  rw [Fin.succAbove_of_castSucc_lt v _ hlt]
  ext; simp [contractMergedVertex_def]

private lemma contractVertexMap_eq_iff {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (x : Fin (n + 1)) (a : Fin n) :
    contractVertexMap u v huv x = a ↔
      if a = contractMergedVertex u v huv then x = u ∨ x = v else x = v.succAbove a := by
  by_cases hxv : x = v
  · subst hxv
    rw [contractVertexMap_v]
    split_ifs with ha
    · simp [ha.symm]
    · simp [Ne.symm ha, (Fin.succAbove_ne x a).symm]
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hxv
    rw [contractVertexMap_succAbove]
    split_ifs with ha
    · subst ha
      constructor
      · intro h
        left
        rw [h, succAbove_contractMergedVertex u v huv]
      · rintro (h | h)
        · rw [← succAbove_contractMergedVertex u v huv] at h
          exact Fin.succAbove_right_injective h
        · exact absurd h hxv
    · constructor
      · rintro rfl; rfl
      · intro h; exact Fin.succAbove_right_injective h

private lemma contractVertexMap_eq_merged_iff {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (x : Fin (n + 1)) :
    contractVertexMap u v huv x = contractMergedVertex u v huv ↔ x = u ∨ x = v := by
  simpa using contractVertexMap_eq_iff u v huv x (contractMergedVertex u v huv)

private lemma contractVertexMap_eq_of_ne {n : ℕ} (u v : Fin (n + 1)) (huv : u < v)
    (x : Fin (n + 1)) {a : Fin n} (ha : a ≠ contractMergedVertex u v huv) :
    contractVertexMap u v huv x = a ↔ x = v.succAbove a := by
  simpa [ha] using contractVertexMap_eq_iff u v huv x a

/-- Edge contraction `g / e` of an oriented multigraph `g` on `n + 1` vertices along `{u, v}`
(`u < v`), identifying `u` and `v` into `contractMergedVertex u v huv` and removing all edges
between `u` and `v`. -/
def contractEdge {n : ℕ} (g : OrientedMultigraph (n + 1)) (u v : Fin (n + 1)) (huv : u < v) :
    OrientedMultigraph n where
  dirMult a b :=
    if a = b then 0
    else
      ∑ x ∈ Finset.univ.filter (contractVertexMap u v huv · = a),
        ∑ y ∈ Finset.univ.filter (contractVertexMap u v huv · = b), g.dirMult x y
  loopless a := by simp

/-- Unfolding characterization of `contractEdge`. -/
lemma contractEdge_def {n : ℕ} (g : OrientedMultigraph (n + 1)) (u v : Fin (n + 1))
    (huv : u < v) :
    contractEdge g u v huv =
      { dirMult := fun a b ↦
          if a = b then 0
          else
            ∑ x ∈ Finset.univ.filter (contractVertexMap u v huv · = a),
              ∑ y ∈ Finset.univ.filter (contractVertexMap u v huv · = b), g.dirMult x y
        loopless := fun a ↦ by simp } := by
  rfl

/-- Directed multiplicity of `contractEdge g u v huv`. -/
@[simp]
lemma contractEdge_dirMult {n : ℕ} (g : OrientedMultigraph (n + 1)) (u v : Fin (n + 1))
    (huv : u < v) (a b : Fin n) :
    (contractEdge g u v huv).dirMult a b =
      if a = b then 0
      else
        ∑ x ∈ Finset.univ.filter (contractVertexMap u v huv · = a),
          ∑ y ∈ Finset.univ.filter (contractVertexMap u v huv · = b), g.dirMult x y := by
  rfl

/-- Contracting `{u, v}` yields the exact same oriented multigraph after flipping `{u, v}`. -/
@[simp]
theorem contractEdge_flipEdge {n : ℕ} (g : OrientedMultigraph (n + 1)) (u v : Fin (n + 1))
    (huv : u < v) :
    contractEdge (flipEdge g u v) u v huv = contractEdge g u v huv := by
  ext a b
  simp only [contractEdge_dirMult]
  split_ifs with hab
  · rfl
  · refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hnot : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1] at hx; rw [h2] at hy
        exact hab (hx.symm.trans ((contractVertexMap_u u v huv).trans
          ((contractVertexMap_v u v huv).symm.trans hy)))
      · rw [h1] at hx; rw [h2] at hy
        exact hab (hx.symm.trans ((contractVertexMap_v u v huv).trans
          ((contractVertexMap_u u v huv).symm.trans hy)))
    simp [flipEdge_dirMult, hnot]

/-- The underlying undirected multigraph of `contractEdge g u v huv` depends only on
`g.underlying`. -/
lemma underlying_mult_contractEdge {n : ℕ} (g : OrientedMultigraph (n + 1)) (u v : Fin (n + 1))
    (huv : u < v) (a b : Fin n) :
    (contractEdge g u v huv).underlying.mult a b =
      if a = b then 0
      else
        ∑ x ∈ Finset.univ.filter (contractVertexMap u v huv · = a),
          ∑ y ∈ Finset.univ.filter (contractVertexMap u v huv · = b), g.underlying.mult x y := by
  simp only [OrientedMultigraph.underlying_mult, contractEdge_dirMult]
  by_cases hab : a = b
  · simp [hab]
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false]
    rw [Finset.sum_comm (s := Finset.univ.filter (contractVertexMap u v huv · = b))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]

private lemma not_adj_both_of_isAcyclic {n : ℕ} {H : SimpleGraph (Fin (n + 1))}
    (hAcyc : H.IsAcyclic) {u v w : Fin (n + 1)} (huv : H.Adj u v) (huw : H.Adj u w)
    (hvw : H.Adj v w) : False := by
  have hne_uw : u ≠ w := huw.ne
  have hne_vw : v ≠ w := hvw.ne
  have hne_uv : u ≠ v := huv.ne
  let p₁ : H.Path u v := ⟨.cons huv .nil, by simp [hne_uv]⟩
  let p₂ : H.Path u v := ⟨.cons huw (.cons hvw.symm .nil), by
    simp [hne_uw, hne_uv, hne_vw.symm]⟩
  have hsub : Subsingleton (H.Path u v) := hAcyc.subsingleton_path u v
  have heq : p₁.1.length = p₂.1.length := congr_arg (fun p : H.Path u v ↦ p.1.length)
    (@Subsingleton.elim _ hsub p₁ p₂)
  simp [p₁, p₂] at heq

private lemma walk_pushforward_contractEdge {n : ℕ} {G : UndirectedMultigraph (n + 1)}
    (g : OrientedMultigraph (n + 1)) (hg : g.underlying = G) (u v : Fin (n + 1)) (huv : u < v) :
    ∀ {x y : Fin (n + 1)}, G.toSimpleGraph.Walk x y →
      (contractEdge g u v huv).underlying.toSimpleGraph.Reachable
        (contractVertexMap u v huv x) (contractVertexMap u v huv y)
  | _, _, .nil => SimpleGraph.Reachable.refl _
  | x, _, .cons (v := z) hadj rest => by
    have ih := walk_pushforward_contractEdge g hg u v huv rest
    by_cases heq : contractVertexMap u v huv x = contractVertexMap u v huv z
    · rwa [heq]
    · refine (SimpleGraph.Adj.reachable ?_).trans ih
      rw [UndirectedMultigraph.toSimpleGraph_adj, underlying_mult_contractEdge, hg,
        ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      rw [UndirectedMultigraph.toSimpleGraph_adj] at hadj
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨x, by simp, ?_⟩
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨z, by simp, hadj⟩

/-- Contracting an edge `{u, v}` (`u < v`, `0 < G.mult u v`) of an oriented multigraph whose
underlying graph `G` is a tree yields an oriented multigraph whose underlying simple graph is a
tree on `n` vertices. -/
theorem isTree_contractEdge {n : ℕ} {G : UndirectedMultigraph (n + 1)}
    {g : OrientedMultigraph (n + 1)} (hg : g.underlying = G) (hTree : G.toSimpleGraph.IsTree)
    {u v : Fin (n + 1)} (huv : u < v) (hmult : 0 < G.mult u v) :
    (contractEdge g u v huv).underlying.toSimpleGraph.IsTree := by
  classical
  let G' := (contractEdge g u v huv).underlying.toSimpleGraph
  have hn : 0 < n := by
    have := v.isLt; have : u.1 < v.1 := huv; omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have ha := contractVertexMap_succAbove u v huv a
    have hb := contractVertexMap_succAbove u v huv b
    obtain ⟨w⟩ := hTree.connected (v.succAbove a) (v.succAbove b)
    rw [← ha, ← hb]
    exact walk_pushforward_contractEdge g hg u v huv w
  · let π := contractVertexMap u v huv
    have huv_adj : G.toSimpleGraph.Adj u v := (UndirectedMultigraph.toSimpleGraph_adj G u v).mpr
      hmult
    have huv_mem : s(u, v) ∈ G.toSimpleGraph.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr huv_adj
    have hcard_G : G.toSimpleGraph.edgeFinset.card + 1 = n + 1 := by
      simpa using hTree.card_edgeFinset
    have hbij : Finset.card (G.toSimpleGraph.edgeFinset.erase s(u, v)) =
        G'.edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map π e) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_erase] at he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : G.toSimpleGraph.Adj x y := SimpleGraph.mem_edgeFinset.mp he.2
          have hne_π : π x ≠ π y := by
            intro hπ
            let u' := contractMergedVertex u v huv
            by_cases hc : π x = u'
            · have hx := (contractVertexMap_eq_merged_iff u v huv x).mp hc
              have hy := (contractVertexMap_eq_merged_iff u v huv y).mp (hπ.symm.trans hc)
              rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst hx hy
              · exact hadj.ne rfl
              · exact he.1 rfl
              · exact he.1 Sym2.eq_swap
              · exact hadj.ne rfl
            · have hx := (contractVertexMap_eq_of_ne u v huv x hc).mp rfl
              have hy := (contractVertexMap_eq_of_ne u v huv y hc).mp hπ.symm
              exact hadj.ne (hx.trans hy.symm)
          rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            UndirectedMultigraph.toSimpleGraph_adj, underlying_mult_contractEdge, hg,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne_π]
          rw [UndirectedMultigraph.toSimpleGraph_adj] at hadj
          refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨x, by simp [π], ?_⟩
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨y, by simp [π], hadj⟩
      · intro e₁ he₁ e₂ he₂ hmap
        rw [Finset.mem_erase] at he₁ he₂
        induction e₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with
          | _ x₂ y₂ =>
            have hadj₁ : G.toSimpleGraph.Adj x₁ y₁ := SimpleGraph.mem_edgeFinset.mp he₁.2
            have hadj₂ : G.toSimpleGraph.Adj x₂ y₂ := SimpleGraph.mem_edgeFinset.mp he₂.2
            rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hmap
            have hpair : ∀ a₁ b₁ a₂ b₂ : Fin (n + 1),
                G.toSimpleGraph.Adj a₁ b₁ → G.toSimpleGraph.Adj a₂ b₂ →
                s(a₁, b₁) ≠ s(u, v) → s(a₂, b₂) ≠ s(u, v) →
                π a₁ = π a₂ → π b₁ = π b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
              intro a₁ b₁ a₂ b₂ ha₁ ha₂ hne₁ hne₂ hπa hπb
              let u' := contractMergedVertex u v huv
              have hπne : π a₁ ≠ π b₁ := by
                intro hπ
                by_cases hc : π a₁ = u'
                · have hxa := (contractVertexMap_eq_merged_iff u v huv a₁).mp hc
                  have hxb := (contractVertexMap_eq_merged_iff u v huv b₁).mp (hπ.symm.trans hc)
                  rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb <;> subst hxa hxb
                  · exact ha₁.ne rfl
                  · exact hne₁ rfl
                  · exact hne₁ Sym2.eq_swap
                  · exact ha₁.ne rfl
                · have hxa := (contractVertexMap_eq_of_ne u v huv a₁ hc).mp rfl
                  have hxb := (contractVertexMap_eq_of_ne u v huv b₁ hc).mp hπ.symm
                  exact ha₁.ne (hxa.trans hxb.symm)
              have hsingle : ∀ z₁ z₂ : Fin (n + 1), π z₁ = π z₂ → π z₁ ≠ u' → z₁ = z₂ := by
                intro z₁ z₂ hz hzu
                have hz₁ := (contractVertexMap_eq_of_ne u v huv z₁ hzu).mp rfl
                have hz₂ := (contractVertexMap_eq_of_ne u v huv z₂ hzu).mp hz.symm
                exact hz₁.trans hz₂.symm
              by_cases ha_u : π a₁ = u'
              · have hb_nu : π b₁ ≠ u' := fun h ↦ hπne (ha_u.trans h.symm)
                have hb_eq : b₁ = b₂ := hsingle b₁ b₂ hπb hb_nu
                subst hb_eq
                refine ⟨?_, rfl⟩
                by_contra hne_a
                have ha₁_uv := (contractVertexMap_eq_merged_iff u v huv a₁).mp ha_u
                have ha₂_uv := (contractVertexMap_eq_merged_iff u v huv a₂).mp
                  (hπa.symm.trans ha_u)
                rcases ha₁_uv with h1 | h1 <;> rcases ha₂_uv with h2 | h2
                · exact hne_a (h1.trans h2.symm)
                · rw [h1] at ha₁; rw [h2] at ha₂
                  exact not_adj_both_of_isAcyclic hTree.isAcyclic huv_adj ha₁ ha₂
                · rw [h1] at ha₁; rw [h2] at ha₂
                  exact not_adj_both_of_isAcyclic hTree.isAcyclic huv_adj ha₂ ha₁
                · exact hne_a (h1.trans h2.symm)
              · have ha_eq : a₁ = a₂ := hsingle a₁ a₂ hπa ha_u
                subst ha_eq
                refine ⟨rfl, ?_⟩
                by_cases hb_u : π b₁ = u'
                · by_contra hne_b
                  have hb₁_uv := (contractVertexMap_eq_merged_iff u v huv b₁).mp hb_u
                  have hb₂_uv := (contractVertexMap_eq_merged_iff u v huv b₂).mp
                    (hπb.symm.trans hb_u)
                  rcases hb₁_uv with h1 | h1 <;> rcases hb₂_uv with h2 | h2
                  · exact hne_b (h1.trans h2.symm)
                  · rw [h1] at ha₁; rw [h2] at ha₂
                    exact not_adj_both_of_isAcyclic hTree.isAcyclic huv_adj ha₁.symm ha₂.symm
                  · rw [h1] at ha₁; rw [h2] at ha₂
                    exact not_adj_both_of_isAcyclic hTree.isAcyclic huv_adj ha₂.symm ha₁.symm
                  · exact hne_b (h1.trans h2.symm)
                · exact hsingle b₁ b₂ hπb hb_u
            rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain ⟨rfl, rfl⟩ := hpair x₁ y₁ x₂ y₂ hadj₁ hadj₂ he₁.1 he₂.1 h1 h2
              rfl
            · obtain ⟨rfl, rfl⟩ := hpair x₁ y₁ y₂ x₂ hadj₁ hadj₂.symm he₁.1
                (fun h ↦ he₂.1 (Sym2.eq_swap.trans h)) h1 h2
              exact Sym2.eq_swap
      · intro e' he'
        induction e' using Sym2.ind with
        | _ a b =>
          have hadj' : G'.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
          have hab : a ≠ b := hadj'.ne
          rw [UndirectedMultigraph.toSimpleGraph_adj, underlying_mult_contractEdge, hg,
            ite_eq_right_iff.mpr fun h ↦ absurd h hab] at hadj'
          obtain ⟨x, hx, hxpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hadj')
          obtain ⟨y, hy, hypos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have hadj_xy : G.toSimpleGraph.Adj x y :=
            (UndirectedMultigraph.toSimpleGraph_adj G x y).mpr (Nat.pos_of_ne_zero hypos)
          have hne_uv : s(x, y) ≠ s(u, v) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1] at hx; rw [h2] at hy
              exact hab (hx.symm.trans ((contractVertexMap_u u v huv).trans
                ((contractVertexMap_v u v huv).symm.trans hy)))
            · rw [h1] at hx; rw [h2] at hy
              exact hab (hx.symm.trans ((contractVertexMap_v u v huv).trans
                ((contractVertexMap_u u v huv).symm.trans hy)))
          refine ⟨s(x, y), Finset.mem_erase.mpr ⟨hne_uv, SimpleGraph.mem_edgeFinset.mpr hadj_xy⟩,
            ?_⟩
          rw [Sym2.map_mk]
          exact congr_arg₂ (fun c d ↦ s(c, d)) hx hy
    have herase : (G.toSimpleGraph.edgeFinset.erase s(u, v)).card + 1 =
        G.toSimpleGraph.edgeFinset.card := Finset.card_erase_add_one huv_mem
    have hcard_G' : G'.edgeFinset.card + 1 = n := by omega
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact hcard_G'

/-- Contracting an edge of a pure orientation of a simple tree produces a pure orientation of a
simple tree (`mult ≤ 1` everywhere). -/
theorem contractEdge_isPureOrientation_and_simple {n : ℕ} {G : UndirectedMultigraph (n + 1)}
    {g : OrientedMultigraph (n + 1)} (hg : g ∈ orientationsOf G)
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {u v : Fin (n + 1)} (huv : u < v) (hmult : 0 < G.mult u v) :
    (contractEdge g u v huv).IsPureOrientation ∧
      ∀ a b, (contractEdge g u v huv).underlying.mult a b ≤ 1 := by
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff] at hg
  have huv_adj : G.toSimpleGraph.Adj u v := (UndirectedMultigraph.toSimpleGraph_adj G u v).mpr hmult
  let u' := contractMergedVertex u v huv
  have hfilter_u' : Finset.univ.filter (contractVertexMap u v huv · = u') = {u, v} := by
    ext x; simp [contractVertexMap_eq_iff, u']
  have hfilter_other : ∀ c : Fin n, c ≠ u' →
      Finset.univ.filter (contractVertexMap u v huv · = c) = {v.succAbove c} := by
    intro c hc; ext x; simp [contractVertexMap_eq_iff, u', hc]
  have hno_both : ∀ w : Fin (n + 1), G.mult u w = 0 ∨ G.mult v w = 0 := by
    intro w
    by_contra hnot
    push Not at hnot
    exact not_adj_both_of_isAcyclic hTree.isAcyclic huv_adj
      ((UndirectedMultigraph.toSimpleGraph_adj G u w).mpr (Nat.pos_of_ne_zero hnot.1))
      ((UndirectedMultigraph.toSimpleGraph_adj G v w).mpr (Nat.pos_of_ne_zero hnot.2))
  rw [OrientedMultigraph.isPureOrientation_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · by_cases hab : a = b
    · left; simp [hab]
    · have hba : b ≠ a := Ne.symm hab
      simp only [contractEdge_dirMult, hab, hba, ite_false]
      by_cases ha : a = u'
      · have hb : b ≠ u' := fun h ↦ hab (ha.trans h.symm)
        rw [ha, hfilter_u', hfilter_other b hb]
        simp only [Finset.sum_pair huv.ne, Finset.sum_singleton]
        rcases hno_both (v.succAbove b) with h0 | h0
        · have h1 : g.dirMult u (v.succAbove b) = 0 ∧ g.dirMult (v.succAbove b) u = 0 := by
            have := OrientedMultigraph.underlying_mult g u (v.succAbove b)
            rw [hg.1, h0] at this; omega
          simp only [h1.1, h1.2, zero_add]
          exact hg.2 v (v.succAbove b)
        · have h1 : g.dirMult v (v.succAbove b) = 0 ∧ g.dirMult (v.succAbove b) v = 0 := by
            have := OrientedMultigraph.underlying_mult g v (v.succAbove b)
            rw [hg.1, h0] at this; omega
          simp only [h1.1, h1.2, add_zero]
          exact hg.2 u (v.succAbove b)
      · by_cases hb : b = u'
        · rw [hb, hfilter_other a ha, hfilter_u']
          simp only [Finset.sum_singleton, Finset.sum_pair huv.ne]
          rcases hno_both (v.succAbove a) with h0 | h0
          · have h1 : g.dirMult (v.succAbove a) u = 0 ∧ g.dirMult u (v.succAbove a) = 0 := by
              have := OrientedMultigraph.underlying_mult g (v.succAbove a) u
              rw [hg.1, G.symm, h0] at this; omega
            simp only [h1.1, h1.2, zero_add]
            exact hg.2 (v.succAbove a) v
          · have h1 : g.dirMult (v.succAbove a) v = 0 ∧ g.dirMult v (v.succAbove a) = 0 := by
              have := OrientedMultigraph.underlying_mult g (v.succAbove a) v
              rw [hg.1, G.symm, h0] at this; omega
            simp only [h1.1, h1.2, add_zero]
            exact hg.2 (v.succAbove a) u
        · rw [hfilter_other a ha, hfilter_other b hb]
          simp only [Finset.sum_singleton]
          exact hg.2 (v.succAbove a) (v.succAbove b)
  · rw [underlying_mult_contractEdge, hg.1]
    split_ifs with hab
    · exact Nat.zero_le _
    · by_cases ha : a = u'
      · have hb : b ≠ u' := fun h ↦ hab (ha.trans h.symm)
        rw [ha, hfilter_u', hfilter_other b hb]
        simp only [Finset.sum_pair huv.ne, Finset.sum_singleton]
        rcases hno_both (v.succAbove b) with h0 | h0
        · rw [h0, zero_add]; exact hSimple v (v.succAbove b)
        · rw [h0, add_zero]; exact hSimple u (v.succAbove b)
      · by_cases hb : b = u'
        · rw [hb, hfilter_other a ha, hfilter_u']
          simp only [Finset.sum_singleton, Finset.sum_pair huv.ne]
          rcases hno_both (v.succAbove a) with h0 | h0
          · rw [G.symm _ u, h0, zero_add]; exact hSimple (v.succAbove a) v
          · rw [G.symm _ v, h0, add_zero]; exact hSimple (v.succAbove a) u
        · rw [hfilter_other a ha, hfilter_other b hb]
          simp only [Finset.sum_singleton]
          exact hSimple (v.succAbove a) (v.succAbove b)

/-- Global arrow reversal of an oriented multigraph `g`, reversing all directed edges (`i ← j`). -/
def reverseOrientation {n : ℕ} (g : OrientedMultigraph n) : OrientedMultigraph n where
  dirMult i j := g.dirMult j i
  loopless i := g.loopless i

/-- Unfolding characterization of `reverseOrientation`. -/
lemma reverseOrientation_def {n : ℕ} (g : OrientedMultigraph n) :
    reverseOrientation g =
      { dirMult := fun i j ↦ g.dirMult j i
        loopless := fun i ↦ g.loopless i } := by
  rfl

/-- Directed multiplicity of `reverseOrientation g`. -/
@[simp]
lemma reverseOrientation_dirMult {n : ℕ} (g : OrientedMultigraph n) (i j : Fin n) :
    (reverseOrientation g).dirMult i j = g.dirMult j i := by
  rfl

/-- `reverseOrientation` is an involution. -/
@[simp]
theorem reverseOrientation_involutive {n : ℕ} (g : OrientedMultigraph n) :
    reverseOrientation (reverseOrientation g) = g := by
  ext i j; rfl

/-- `reverseOrientation` preserves the underlying undirected multigraph. -/
@[simp]
theorem underlying_reverseOrientation {n : ℕ} (g : OrientedMultigraph n) :
    (reverseOrientation g).underlying = g.underlying := by
  ext i j
  simp only [OrientedMultigraph.underlying_mult, reverseOrientation_dirMult]
  exact Nat.add_comm _ _

/-- `reverseOrientation` maps `orientationsOf G` into itself. -/
theorem reverseOrientation_mem_orientationsOf {n : ℕ} {G : UndirectedMultigraph n}
    {g : OrientedMultigraph n} (hg : g ∈ orientationsOf G) :
    reverseOrientation g ∈ orientationsOf G := by
  rw [mem_orientationsOf_iff, OrientedMultigraph.isOrientationOf_iff] at hg ⊢
  exact ⟨(underlying_reverseOrientation g).trans hg.1, fun i j ↦ (hg.2 i j).symm⟩

/-- `reverseOrientation` commutes with `flipEdge`. -/
theorem reverseOrientation_flipEdge {n : ℕ} (g : OrientedMultigraph n) (u v : Fin n) :
    reverseOrientation (flipEdge g u v) = flipEdge (reverseOrientation g) u v := by
  ext i j
  simp only [reverseOrientation_dirMult, flipEdge_dirMult]
  by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  · have hswap : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [h, hswap]
  · have hswap : ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h (by simp)
    simp [h, hswap]

/-- `reverseOrientation` commutes with `contractEdge`. -/
theorem reverseOrientation_contractEdge {n : ℕ} (g : OrientedMultigraph (n + 1))
    (u v : Fin (n + 1)) (huv : u < v) :
    reverseOrientation (contractEdge g u v huv) =
      contractEdge (reverseOrientation g) u v huv := by
  ext a b
  simp only [reverseOrientation_dirMult, contractEdge_dirMult]
  by_cases hab : a = b
  · simp [hab]
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false]
    exact Finset.sum_comm

/-- Reversing all arrows preserves the number of linear extensions (`φ(g^rev) = φ(g)`), witnessed by
right multiplication by the order-reversing permutation `Fin.revPerm`. -/
theorem card_linearExtensionFinset_reverseOrientation {n : ℕ} (g : OrientedMultigraph n) :
    (linearExtensionFinset (reverseOrientation g)).card = (linearExtensionFinset g).card := by
  symm
  refine Finset.card_bij (fun ρ _ ↦ ρ * Fin.revPerm) ?_ ?_ ?_
  · intro ρ hρ
    rw [mem_linearExtensionFinset, isGraphLinearExtension_iff] at hρ ⊢
    intro i j hij
    have hji : g.hasArc j i := by
      rw [OrientedMultigraph.hasArc_iff] at hij ⊢
      simpa using hij
    have hlt := hρ j i hji
    have hinv : (ρ * Fin.revPerm)⁻¹ = Fin.revPerm * ρ⁻¹ := by
      rw [mul_inv_rev]
      have hrev : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
        Equiv.ext fun x ↦ by simp
      rw [hrev]
    rw [hinv]
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    exact Fin.rev_lt_rev.mpr hlt
  · intro ρ₁ _ ρ₂ _ heq
    exact mul_right_cancel heq
  · intro σ hσ
    refine ⟨σ * Fin.revPerm, ?_, ?_⟩
    · rw [mem_linearExtensionFinset, isGraphLinearExtension_iff] at hσ ⊢
      intro i j hij
      have hji : (reverseOrientation g).hasArc j i := by
        rw [OrientedMultigraph.hasArc_iff] at hij ⊢
        simpa using hij
      have hlt := hσ j i hji
      have hinv : (σ * Fin.revPerm)⁻¹ = Fin.revPerm * σ⁻¹ := by
        rw [mul_inv_rev]
        have hrev : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
          Equiv.ext fun x ↦ by simp
        rw [hrev]
      rw [hinv]
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
      exact Fin.rev_lt_rev.mpr hlt
    · ext x
      simp [Equiv.Perm.mul_apply]

end Papers.arxiv_2609_40291
