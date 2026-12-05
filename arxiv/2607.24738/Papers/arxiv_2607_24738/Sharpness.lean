module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.FourPartSharpness

/-!
# Sharpness Constructions for Antipaths, Anticycles, and Pseudo-Semidegree

This module formalizes Proposition 1.4 and Section 4 (Concluding remarks) of Gao and Lo
(`arXiv:2607.24738v1`), assembling the unified sharpness family `sharpnessDigraph k` from
`cycTournamentFinThree`, `circulantTournament 2`, and `fourPartDigraph k` to show that
`2 * k - 1` is best possible for both minimum semidegree and minimum pseudo-semidegree `k ≥ 1`,
and constructing `completeBipartiteDigraph` to show that no minimum pseudo-semidegree bound forces
any non-anti-directed oriented path. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_24738.SharpnessVertex`, `Papers.arxiv_2607_24738.sharpnessDigraph`,
  `Papers.arxiv_2607_24738.isOriented_sharpnessDigraph`,
  `Papers.arxiv_2607_24738.minSemidegree_sharpnessDigraph`,
  `Papers.arxiv_2607_24738.minPseudoSemidegree_sharpnessDigraph`,
  `Papers.arxiv_2607_24738.not_containsAntipath_sharpnessDigraph`,
  `Papers.arxiv_2607_24738.not_containsAnticycle_sharpnessDigraph`: unified sharpness family and
  its degree and exclusion properties.
- `exists_isOriented_minSemidegree_eq_pseudoSemidegree_not_containsAntipath_anticycle`:
  Proposition 1.4, witnessing `δ^0 = pd = k` without `(2 * k)`-antipaths or `(2 * k)`-anticycles
  for every `1 ≤ k`.
- `Papers.arxiv_2607_24738.completeBipartiteDigraph`,
  `Papers.arxiv_2607_24738.completeBipartiteDigraph_isAntiDirected`,
  `Papers.arxiv_2607_24738.completeBipartiteDigraph_isOriented`,
  `Papers.arxiv_2607_24738.minPseudoSemidegree_completeBipartiteDigraph`: the oriented complete
  bipartite digraph with `pd = min |A| |B|`.
- `Papers.arxiv_2607_24738.containsCopy_directedPathTwo_of_not_isAntiDirected`,
  `Papers.arxiv_2607_24738.containsCopy_directedPathTwo_of_isOrientedPath_not_isAntiDirected`,
  `Papers.arxiv_2607_24738.not_containsCopy_orientedPath_completeBipartiteDigraph`,
  `exists_isOriented_pseudoSemidegree_eq_not_containsCopy_of_not_isAntiDirected`,
  `exists_isOriented_pseudoSemidegree_eq_not_containsCopy_of_isOrientedPath_not_isAntiDirected`:
  Section 4 counterexamples showing arbitrary non-anti-directed oriented paths fail under `pd`.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 1, Proposition 1.4 (`lines 158–185`): `SharpnessVertex`, `sharpnessDigraph`,
    `isOriented_sharpnessDigraph`, `minSemidegree_sharpnessDigraph`,
    `pseudoSemidegree_sharpnessDigraph`, `not_containsAntipath_sharpnessDigraph`,
    `not_containsAnticycle_sharpnessDigraph`,
    `exists_isOriented_minSemidegree_eq_pseudoSemidegree_not_containsAntipath_anticycle`.
  - Section 4, Concluding remarks (`lines 1826–1832`): `completeBipartiteDigraph`,
    `completeBipartiteDigraph_isAntiDirected`, `completeBipartiteDigraph_isOriented`,
    `pseudoSemidegree_completeBipartiteDigraph`,
    `not_containsCopy_of_not_isAntiDirected_of_isAntiDirected`,
    `containsCopy_directedPathTwo_of_not_isAntiDirected`,
    `containsCopy_directedPathTwo_of_isOrientedPath_not_isAntiDirected`,
    `not_containsCopy_orientedPath_completeBipartiteDigraph`,
    `exists_isOriented_pseudoSemidegree_eq_not_containsCopy_of_not_isAntiDirected`,
    `exists_isOriented_pseudoSemidegree_eq_not_containsCopy_of_isOrientedPath_not_isAntiDirected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

/-! ### Unified Sharpness Family (`1 ≤ k`) -/

section SharpnessFamily

/-- Unified vertex type for the sharpness oriented digraph of minimum semidegree and
minimum pseudo-semidegree `k` (`Fin 3` for `k = 1`, `ZMod 5` for `k = 2`, and
`FourPartVertex k` for `3 ≤ k`; `Fin 1` for `k = 0`). -/
@[expose] def SharpnessVertex (k : ℕ) : Type :=
  match k with
  | 0 => Fin 1
  | 1 => Fin 3
  | 2 => ZMod 5
  | n + 3 => FourPartVertex (n + 3)

/-- `Fintype` instance for `SharpnessVertex`. -/
instance instFintypeSharpnessVertex : (k : ℕ) → Fintype (SharpnessVertex k)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | 1 => inferInstanceAs (Fintype (Fin 3))
  | 2 => inferInstanceAs (Fintype (ZMod 5))
  | n + 3 => inferInstanceAs (Fintype (FourPartVertex (n + 3)))

/-- `DecidableEq` instance for `SharpnessVertex`. -/
instance instDecidableEqSharpnessVertex : (k : ℕ) → DecidableEq (SharpnessVertex k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | 1 => inferInstanceAs (DecidableEq (Fin 3))
  | 2 => inferInstanceAs (DecidableEq (ZMod 5))
  | n + 3 => inferInstanceAs (DecidableEq (FourPartVertex (n + 3)))

/-- `Nonempty` instance for `SharpnessVertex`. -/
instance instNonemptySharpnessVertex : (k : ℕ) → Nonempty (SharpnessVertex k)
  | 0 => inferInstanceAs (Nonempty (Fin 1))
  | 1 => inferInstanceAs (Nonempty (Fin 3))
  | 2 => inferInstanceAs (Nonempty (ZMod 5))
  | n + 3 => inferInstanceAs (Nonempty (FourPartVertex (n + 3)))

/-- Explicit oriented digraph on `SharpnessVertex k` with `δ^0 = pd = k` and no
`(2 * k)`-antipath or `(2 * k)`-anticycle for `1 ≤ k`. -/
def sharpnessDigraph : (k : ℕ) → Digraph (SharpnessVertex k)
  | 0 => (⊥ : Digraph (Fin 1))
  | 1 => cycTournamentFinThree
  | 2 => circulantTournament 2
  | n + 3 => fourPartDigraph (n + 3)

/-- Definitional unfolding of `sharpnessDigraph` at `k = 0`. -/
lemma sharpnessDigraph_zero : sharpnessDigraph 0 = (⊥ : Digraph (Fin 1)) := (rfl)

/-- Definitional unfolding of `sharpnessDigraph` at `k = 1`. -/
lemma sharpnessDigraph_one : sharpnessDigraph 1 = cycTournamentFinThree := (rfl)

/-- Definitional unfolding of `sharpnessDigraph` at `k = 2`. -/
lemma sharpnessDigraph_two : sharpnessDigraph 2 = circulantTournament 2 := (rfl)

/-- Definitional unfolding of `sharpnessDigraph` at `k = n + 3`. -/
lemma sharpnessDigraph_add_three (n : ℕ) :
    sharpnessDigraph (n + 3) = fourPartDigraph (n + 3) := (rfl)

/-- Decidable adjacency instance for `sharpnessDigraph`. -/
instance instDecidableRelSharpnessDigraphAdj : (k : ℕ) → DecidableRel (sharpnessDigraph k).Adj
  | 0 => fun (u v : Fin 1) ↦
      decidable_of_iff' ((⊥ : Digraph (Fin 1)).Adj u v) (by rw [sharpnessDigraph_zero])
  | 1 => fun (u v : Fin 3) ↦
      decidable_of_iff' (cycTournamentFinThree.Adj u v) (by rw [sharpnessDigraph_one])
  | 2 => fun (u v : ZMod 5) ↦
      decidable_of_iff' ((circulantTournament 2).Adj u v) (by rw [sharpnessDigraph_two])
  | n + 3 => fun (u v : FourPartVertex (n + 3)) ↦
      decidable_of_iff' ((fourPartDigraph (n + 3)).Adj u v) (by rw [sharpnessDigraph_add_three])

/-- `sharpnessDigraph k` is an oriented digraph for every `k : ℕ`. -/
theorem isOriented_sharpnessDigraph (k : ℕ) : (sharpnessDigraph k).IsOriented := by
  match k with
  | 0 => rw [sharpnessDigraph_zero]; exact isOriented_bot
  | 1 => rw [sharpnessDigraph_one]; exact isTournament_cycTournamentFinThree.isOriented
  | 2 => rw [sharpnessDigraph_two]; exact (isTournament_circulantTournament 2).isOriented
  | n + 3 => rw [sharpnessDigraph_add_three]; exact isOriented_fourPartDigraph (n + 3)

/-- For `1 ≤ k`, `sharpnessDigraph k` has minimum semidegree `k`. -/
theorem minSemidegree_sharpnessDigraph {k : ℕ} (hk : 1 ≤ k) :
    (sharpnessDigraph k).minSemidegree = k := by
  match k with
  | 0 => omega
  | 1 => rw [sharpnessDigraph_one]; exact minSemidegree_cycTournamentFinThree
  | 2 => rw [sharpnessDigraph_two]; exact minSemidegree_circulantTournament 2
  | n + 3 => rw [sharpnessDigraph_add_three]; exact minSemidegree_fourPartDigraph (by omega)

/-- For `1 ≤ k`, `sharpnessDigraph k` has minimum pseudo-semidegree `k`. -/
theorem pseudoSemidegree_sharpnessDigraph {k : ℕ} (hk : 1 ≤ k) :
    (sharpnessDigraph k).minPseudoSemidegree = k := by
  match k with
  | 0 => omega
  | 1 => rw [sharpnessDigraph_one]; exact minPseudoSemidegree_cycTournamentFinThree
  | 2 => rw [sharpnessDigraph_two]; exact pseudoSemidegree_circulantTournament 2
  | n + 3 => rw [sharpnessDigraph_add_three]; exact pseudoSemidegree_fourPartDigraph (by omega)

/-- For `1 ≤ k`, `sharpnessDigraph k` contains no antipath of length `2 * k`. -/
theorem not_containsAntipath_sharpnessDigraph {k : ℕ} (hk : 1 ≤ k) :
    ¬ (sharpnessDigraph k).ContainsAntipath (2 * k) := by
  match k with
  | 0 => omega
  | 1 => rw [sharpnessDigraph_one]; exact not_containsAntipath_two_cycTournamentFinThree
  | 2 => rw [sharpnessDigraph_two]; exact not_containsAntipath_four_circulantTournament_two
  | n + 3 =>
    rw [sharpnessDigraph_add_three]
    rintro ⟨b, hcopy⟩
    exact not_containsCopy_antipath_fourPart (by omega) b hcopy

/-- For `1 ≤ k`, `sharpnessDigraph k` contains no anticycle of length `2 * k`. -/
theorem not_containsAnticycle_sharpnessDigraph {k : ℕ} (hk : 1 ≤ k) :
    ¬ (sharpnessDigraph k).ContainsAnticycle (2 * k) := by
  match k with
  | 0 => omega
  | 1 => rintro ⟨_, h4, _⟩; omega
  | 2 => rw [sharpnessDigraph_two]; exact not_containsAnticycle_four_circulantTournament_two
  | n + 3 =>
    rw [sharpnessDigraph_add_three]
    rintro ⟨_, _, hcopy⟩
    have heq : (2 * (n + 3)) / 2 = n + 3 := by omega
    rw [heq] at hcopy
    exact not_containsCopy_anticycle_fourPart (by omega) hcopy

/-- Sharpness of `2 * k - 1` for antipaths and anticycles: for every `1 ≤ k`, there exists a
finite nonempty oriented digraph `G` with `G.minSemidegree = k`, `G.minPseudoSemidegree = k`, and
neither a `(2 * k)`-antipath nor a `(2 * k)`-anticycle. -/
theorem exists_isOriented_minSemidegree_eq_pseudoSemidegree_not_containsAntipath_anticycle
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : Digraph V),
      G.IsOriented ∧ G.minSemidegree = k ∧ G.minPseudoSemidegree = k ∧
        ¬ G.ContainsAntipath (2 * k) ∧ ¬ G.ContainsAnticycle (2 * k) :=
  ⟨SharpnessVertex k, instFintypeSharpnessVertex k, instNonemptySharpnessVertex k,
    sharpnessDigraph k, isOriented_sharpnessDigraph k, minSemidegree_sharpnessDigraph hk,
    pseudoSemidegree_sharpnessDigraph hk, not_containsAntipath_sharpnessDigraph hk,
    not_containsAnticycle_sharpnessDigraph hk⟩

end SharpnessFamily

/-! ### Section 4: Failure of Pseudo-Semidegree Bound for Non-Antidirected Paths -/

section ConcludingRemarks

/-- The complete bipartite oriented digraph on `A ⊕ B` with all arcs directed from `A` to
`B`. -/
def completeBipartiteDigraph (A B : Type*) : Digraph (A ⊕ B) where
  Adj x y := ∃ a b, x = .inl a ∧ y = .inr b

/-- Definitional unfolding of `completeBipartiteDigraph`. -/
lemma completeBipartiteDigraph_def (A B : Type*) :
    completeBipartiteDigraph A B = ⟨fun x y : A ⊕ B ↦ ∃ a b, x = .inl a ∧ y = .inr b⟩ :=
  (rfl)

/-- Adjacency characterization for `completeBipartiteDigraph`. -/
@[simp, grind =] theorem completeBipartiteDigraph_adj (A B : Type*) (x y : A ⊕ B) :
    (completeBipartiteDigraph A B).Adj x y ↔ ∃ a b, x = .inl a ∧ y = .inr b := by
  rw [completeBipartiteDigraph_def]

/-- `completeBipartiteDigraph A B` is anti-directed (contains no directed path of length `2`).
-/
theorem completeBipartiteDigraph_isAntiDirected (A B : Type*) :
    (completeBipartiteDigraph A B).IsAntiDirected := by
  rintro u v w ⟨huv, hvw⟩
  rw [completeBipartiteDigraph_adj] at huv hvw
  obtain ⟨_, _, rfl, rfl⟩ := huv
  obtain ⟨_, _, hv, _⟩ := hvw
  cases hv

/-- `completeBipartiteDigraph A B` is an oriented digraph. -/
theorem completeBipartiteDigraph_isOriented (A B : Type*) :
    (completeBipartiteDigraph A B).IsOriented :=
  (completeBipartiteDigraph_isAntiDirected A B).isOriented

/-- Every vertex `.inl a` in `completeBipartiteDigraph A B` has outdegree `Fintype.card B`. -/
theorem outDegree_completeBipartiteDigraph_inl {A B : Type*} [Fintype A] [Fintype B] (a : A) :
    (completeBipartiteDigraph A B).outDegree (.inl a) = Fintype.card B := by
  rw [outDegree_def, show (completeBipartiteDigraph A B).outNeighborSet (.inl a) =
      Sum.inr '' (Set.univ : Set B) from by ext x; cases x <;> simp,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Every vertex `.inr b` in `completeBipartiteDigraph A B` has outdegree `0`. -/
theorem outDegree_completeBipartiteDigraph_inr {A B : Type*} [Fintype A] [Fintype B] (b : B) :
    (completeBipartiteDigraph A B).outDegree (.inr b) = 0 :=
  outDegree_eq_zero_iff.mpr fun _ h ↦ by
    rcases (completeBipartiteDigraph_adj A B _ _).mp h with ⟨_, _, h1, _⟩
    exact Sum.inr_ne_inl h1

/-- Every vertex `.inl a` in `completeBipartiteDigraph A B` has indegree `0`. -/
theorem inDegree_completeBipartiteDigraph_inl {A B : Type*} [Fintype A] [Fintype B] (a : A) :
    (completeBipartiteDigraph A B).inDegree (.inl a) = 0 :=
  inDegree_eq_zero_iff.mpr fun _ h ↦ by
    rcases (completeBipartiteDigraph_adj A B _ _).mp h with ⟨_, _, _, h2⟩
    exact Sum.inl_ne_inr h2

/-- Every vertex `.inr b` in `completeBipartiteDigraph A B` has indegree `Fintype.card A`. -/
theorem inDegree_completeBipartiteDigraph_inr {A B : Type*} [Fintype A] [Fintype B] (b : B) :
    (completeBipartiteDigraph A B).inDegree (.inr b) = Fintype.card A := by
  rw [inDegree_def, show (completeBipartiteDigraph A B).inNeighborSet (.inr b) =
      Sum.inl '' (Set.univ : Set A) from by ext x; cases x <;> simp,
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- For finite nonempty types `A` and `B`, `completeBipartiteDigraph A B` has minimum
pseudo-semidegree `min (Fintype.card A) (Fintype.card B)`. -/
theorem pseudoSemidegree_completeBipartiteDigraph (A B : Type*)
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    (completeBipartiteDigraph A B).minPseudoSemidegree =
      min (Fintype.card A) (Fintype.card B) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hadj : (completeBipartiteDigraph A B).Adj (.inl a₀) (.inr b₀) :=
    (completeBipartiteDigraph_adj A B (.inl a₀) (.inr b₀)).mpr ⟨a₀, b₀, rfl, rfl⟩
  have h1 : 1 ≤ min (Fintype.card A) (Fintype.card B) :=
    le_min Fintype.card_pos Fintype.card_pos
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact (le_inDegree_of_le_minPseudoSemidegree_of_adj le_rfl hadj).trans_eq
      (inDegree_completeBipartiteDigraph_inr b₀)
  · exact (le_outDegree_of_le_minPseudoSemidegree_of_adj le_rfl hadj).trans_eq
      (outDegree_completeBipartiteDigraph_inl a₀)
  · rw [le_minPseudoSemidegree_iff_of_one_le h1]
    refine ⟨⟨.inl a₀, .inr b₀, hadj⟩, ?_⟩
    rintro (a | b)
    · exact ⟨.inr ((min_le_right _ _).trans_eq (outDegree_completeBipartiteDigraph_inl a).symm),
        .inl (inDegree_completeBipartiteDigraph_inl a)⟩
    · exact ⟨.inl (outDegree_completeBipartiteDigraph_inr b),
        .inr ((min_le_left _ _).trans_eq (inDegree_completeBipartiteDigraph_inr b).symm)⟩

/-- Any non-anti-directed digraph `H` has no copy inside any anti-directed digraph `D`. -/
theorem not_containsCopy_of_not_isAntiDirected_of_isAntiDirected {U V : Type*}
    {H : Digraph U} {D : Digraph V} (hnot : ¬ H.IsAntiDirected) (hD : D.IsAntiDirected) :
    ¬ H.ContainsCopy D := by
  rintro ⟨f⟩
  apply hnot
  intro u v w ⟨huv, hvw⟩
  exact hD (f u) (f v) (f w) ⟨f.map_adj huv, f.map_adj hvw⟩

/-- Any non-anti-directed canonical oriented path contains a directed path of length `2`. -/
theorem containsCopy_directedPathTwo_of_not_isAntiDirected {m : ℕ} {dirs : Fin m → Bool}
    (hnot : ¬ (orientedPath m dirs).IsAntiDirected) :
    (orientedPath 2 (fun _ ↦ true)).ContainsCopy (orientedPath m dirs) := by
  rw [isAntiDirected_orientedPath_iff] at hnot
  push Not at hnot
  obtain ⟨i, hi, heq⟩ := hnot
  have hik : i < m := Nat.lt_of_succ_lt hi
  cases hd : dirs ⟨i, hik⟩
  · refine ⟨⟨⟨fun t ↦ ⟨i + (2 - t.val), by omega⟩, fun {a b} hab ↦ ?_⟩, fun {a b} hab ↦ ?_⟩⟩
    · rw [orientedPath_adj] at hab ⊢
      rcases hab with ⟨ha, hb, _⟩ | ⟨hb, _, hfalse⟩
      · refine .inr ⟨by dsimp; omega, by dsimp; omega, ?_⟩
        have ha01 : a.val = 0 ∨ a.val = 1 := by omega
        rcases ha01 with ha0 | ha1
        · rw [show (⟨i + (2 - b.val), by omega⟩ : Fin m) = ⟨i + 1, hi⟩ from by
            ext; dsimp; omega]
          exact heq.symm.trans hd
        · rw [show (⟨i + (2 - b.val), by omega⟩ : Fin m) = ⟨i, hik⟩ from by
            ext; dsimp; omega]
          exact hd
      · simp at hfalse
    · have hval := congrArg Fin.val hab; dsimp at hval; exact Fin.ext (by omega)
  · refine ⟨⟨⟨fun t ↦ ⟨i + t.val, by omega⟩, fun {a b} hab ↦ ?_⟩, fun {a b} hab ↦ ?_⟩⟩
    · rw [orientedPath_adj] at hab ⊢
      rcases hab with ⟨ha, hb, _⟩ | ⟨hb, _, hfalse⟩
      · refine .inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩
        have ha01 : a.val = 0 ∨ a.val = 1 := by omega
        rcases ha01 with ha0 | ha1
        · rw [show (⟨i + a.val, by omega⟩ : Fin m) = ⟨i, hik⟩ from by
            ext; dsimp; omega]
          exact hd
        · rw [show (⟨i + a.val, by omega⟩ : Fin m) = ⟨i + 1, hi⟩ from by
            ext; dsimp; omega]
          exact heq.symm.trans hd
      · simp at hfalse
    · have hval := congrArg Fin.val hab; dsimp at hval; exact Fin.ext (by omega)

/-- Any non-anti-directed oriented path `P` on a finite type `U` contains a directed path of
length `2`. -/
theorem containsCopy_directedPathTwo_of_isOrientedPath_not_isAntiDirected
    {U : Type*} [Fintype U] {P : Digraph U} (hP : P.IsOrientedPath)
    (hnot : ¬ P.IsAntiDirected) :
    (orientedPath 2 (fun _ ↦ true)).ContainsCopy P := by
  have hne : 1 ≤ Fintype.card U := by
    by_contra h0
    have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp (by omega)
    exact hnot fun u ↦ hempty.elim u
  obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath hne
  have hnot' : ¬ (orientedPath (Fintype.card U - 1) dirs).IsAntiDirected :=
    fun h ↦ hnot (φ.isAntiDirected_iff.mpr h)
  exact φ.containsCopy_iff_right.mpr
    (containsCopy_directedPathTwo_of_not_isAntiDirected hnot')

/-- Every non-anti-directed oriented path `orientedPath m dirs` has no copy in
`completeBipartiteDigraph A B`. -/
theorem not_containsCopy_orientedPath_completeBipartiteDigraph {m : ℕ} {dirs : Fin m → Bool}
    (hnot : ¬ (orientedPath m dirs).IsAntiDirected) (A B : Type*) :
    ¬ (orientedPath m dirs).ContainsCopy (completeBipartiteDigraph A B) :=
  not_containsCopy_of_not_isAntiDirected_of_isAntiDirected hnot
    (completeBipartiteDigraph_isAntiDirected A B)

/-- For every non-anti-directed oriented path `orientedPath m dirs` and every `1 ≤ k`, there
exists a finite nonempty oriented digraph `G` with `G.minPseudoSemidegree = k` that contains no
copy of `orientedPath m dirs`. -/
theorem exists_isOriented_pseudoSemidegree_eq_not_containsCopy_of_not_isAntiDirected
    {m : ℕ} {dirs : Fin m → Bool} (hnot : ¬ (orientedPath m dirs).IsAntiDirected)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : Digraph V),
      G.IsOriented ∧ G.minPseudoSemidegree = k ∧ ¬ (orientedPath m dirs).ContainsCopy G :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  ⟨Fin k ⊕ Fin k, inferInstance, inferInstance, completeBipartiteDigraph (Fin k) (Fin k),
    completeBipartiteDigraph_isOriented (Fin k) (Fin k),
    (pseudoSemidegree_completeBipartiteDigraph (Fin k) (Fin k)).trans (by simp),
    not_containsCopy_orientedPath_completeBipartiteDigraph hnot (Fin k) (Fin k)⟩

/-- For every finite non-anti-directed oriented path `P` and every `1 ≤ k`, there exists a
finite nonempty oriented digraph `G` with `G.minPseudoSemidegree = k` that contains no copy of
`P`. -/
theorem exists_isOriented_pseudoSemidegree_eq_not_containsCopy_of_isOrientedPath_not_isAntiDirected
    {U : Type*} [Fintype U] {P : Digraph U} (hP : P.IsOrientedPath)
    (hnot : ¬ P.IsAntiDirected) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : Digraph V),
      G.IsOriented ∧ G.minPseudoSemidegree = k ∧ ¬ P.ContainsCopy G := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hdir2 : (orientedPath 2 (fun _ ↦ true)).ContainsCopy P :=
    containsCopy_directedPathTwo_of_isOrientedPath_not_isAntiDirected hP hnot
  have hnot_dir2 : ¬ (orientedPath 2 (fun _ ↦ true)).IsAntiDirected := by
    rw [isAntiDirected_orientedPath_iff]
    push Not
    exact ⟨0, by decide, rfl⟩
  refine ⟨Fin k ⊕ Fin k, inferInstance, inferInstance, completeBipartiteDigraph (Fin k) (Fin k),
    completeBipartiteDigraph_isOriented (Fin k) (Fin k),
    (pseudoSemidegree_completeBipartiteDigraph (Fin k) (Fin k)).trans (by simp), fun hcopy ↦ ?_⟩
  exact not_containsCopy_orientedPath_completeBipartiteDigraph hnot_dir2 (Fin k) (Fin k)
    (hdir2.trans hcopy)

end ConcludingRemarks

end Papers.arxiv_2607_24738
