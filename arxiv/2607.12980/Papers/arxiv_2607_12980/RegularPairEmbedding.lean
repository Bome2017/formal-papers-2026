module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Papers.arxiv_2607_12980.RefinedRegularity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular Pair Degree Bounds, Ramsey Bounds, and Greedy Embedding

This module formalizes the hereditary graph class $\mathcal{H}(a, b)$, degree-inheritance
bounds in $\eta$-uniform pairs, finite two-color Ramsey bounds, greedy independent-set extraction
in graphs with sparse off-diagonal bad pairs, and the one-vertex-per-part greedy induced
embedding lemma from Section 3 of *Even smaller universal posets* (`arXiv:2607.12980` by József
Balogh, Ramon I. Garcia, and Marcelo Sales), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_12980.InHereditaryClass`: the hereditary graph class $\mathcal{H}(a, b)$
  of graphs whose vertex set partitions into $a$ cliques and $b$ independent sets.
* `Papers.arxiv_2607_12980.card_bad_adj_lt`,
  `Papers.arxiv_2607_12980.card_bad_not_adj_lt`: bad-degree bounds for neighbors and
  non-neighbors into subsets of an $\eta$-uniform pair.
* `Papers.arxiv_2607_12980.erdosSzekeresBound`,
  `Papers.arxiv_2607_12980.erdosSzekeresBound_pos`,
  `Papers.arxiv_2607_12980.exists_isClique_or_isIndepSet`: symmetric two-color Ramsey bound
  $R(p, q)$ and finite two-color Ramsey theorem.
* `Papers.arxiv_2607_12980.exists_indep_of_sparse_offDiag`: greedy extraction of a `Bad`-free
  subset of size `R` from a symmetric irreflexive relation with at most $\varepsilon t^2$
  off-diagonal pairs.
* `Papers.arxiv_2607_12980.exists_induced_of_parts_regular`: one-vertex-per-part greedy
  induced embedding of `H : SimpleGraph (Fin k)` across pairwise disjoint regular parts.

## Source correspondence

Labels refer to `EvenSmallerUniversalPosets.tex`
(`arXiv:2607.12980`):
* Section 3 (lines 397–399): `InHereditaryClass`.
* `\label{lem: regularity and hereditary}` (preliminary embedding machinery): `card_bad_adj_lt`,
  `card_bad_not_adj_lt`, `erdosSzekeresBound`, `exists_isClique_or_isIndepSet`,
  `exists_indep_of_sparse_offDiag`, `exists_induced_of_parts_regular`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_12980

/-! ### Hereditary Graph Class -/

/-- A simple graph `H` belongs to the hereditary class $\mathcal{H}(a, b)$ if its vertex set can
be partitioned into `a` cliques and `b` independent sets. -/
def InHereditaryClass {U : Type*} (H : SimpleGraph U) (a b : ℕ) : Prop :=
  ∃ c : U → Fin (a + b),
    (∀ i : Fin a, H.IsClique {u | c u = Fin.castAdd b i}) ∧
    (∀ j : Fin b, H.IsIndepSet {u | c u = Fin.natAdd a j})

/-- Equivalence unfolding `InHereditaryClass H a b`. -/
@[simp, grind =]
theorem inHereditaryClass_iff {U : Type*} (H : SimpleGraph U) (a b : ℕ) :
    InHereditaryClass H a b ↔
      ∃ c : U → Fin (a + b),
        (∀ i : Fin a, H.IsClique {u | c u = Fin.castAdd b i}) ∧
        (∀ j : Fin b, H.IsIndepSet {u | c u = Fin.natAdd a j}) :=
  Iff.rfl

/-! ### Regular Pair Bad-Degree Bounds -/

/-- In an `η`-uniform pair `(A, B)`, fewer than `η |A|` vertices of `A` have fewer than `γ |B'|`
neighbors inside a subset `B' ⊆ B` of size `|B'| ≥ η |B|`, provided `γ + η ≤ d(A, B)`. -/
theorem card_bad_adj_lt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B B' : Finset V} {η γ : ℝ}
    (hA_pos : 0 < #A) (hB_pos : 0 < #B) (hB' : B' ⊆ B) (hB'_card : (#B : ℝ) * η ≤ #B')
    (hη : 0 < η) (hdens : γ + η ≤ (G.edgeDensity A B : ℝ))
    (hunif : G.IsUniform η A B) :
    (#(A.filter fun a ↦ (#(B'.filter fun b ↦ G.Adj a b) : ℝ) < γ * #B') : ℝ) < η * #A := by
  classical
  by_contra! hge
  set S := A.filter fun a ↦ (#(B'.filter fun b ↦ G.Adj a b) : ℝ) < γ * #B'
  have hSA : S ⊆ A := filter_subset _ _
  have hA_real : (0 : ℝ) < #A := Nat.cast_pos.2 hA_pos
  have hB_real : (0 : ℝ) < #B := Nat.cast_pos.2 hB_pos
  have hS_pos : 0 < #S := Nat.cast_pos.1 (lt_of_lt_of_le (mul_pos hη hA_real) hge)
  have hB'_pos : 0 < #B' := Nat.cast_pos.1 (lt_of_lt_of_le (mul_pos hB_real hη) hB'_card)
  have hS_real : (0 : ℝ) < #S := Nat.cast_pos.2 hS_pos
  have hB'_real : (0 : ℝ) < #B' := Nat.cast_pos.2 hB'_pos
  have hinter_eq : #(G.interedges S B') = ∑ a ∈ S, #(B'.filter fun b ↦ G.Adj a b) := by
    have hrel : G.interedges S B' = Rel.interedges G.Adj S B' := rfl
    rw [hrel, Rel.interedges_eq_biUnion, card_biUnion]
    · exact sum_congr rfl fun a _ ↦ card_map _
    · intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ ?_
      simp only [mem_map, Function.Embedding.coeFn_mk] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact hne (Prod.mk.inj heq).1.symm
  have hinter_lt : (#(G.interedges S B') : ℝ) < γ * ((#S : ℝ) * #B') := by
    rw [hinter_eq, Nat.cast_sum]
    have hsum : ∑ a ∈ S, (#(B'.filter fun b ↦ G.Adj a b) : ℝ) < ∑ _ ∈ S, γ * (#B' : ℝ) :=
      sum_lt_sum_of_nonempty (Finset.card_pos.1 hS_pos) fun a ha ↦ (mem_filter.1 ha).2
    simpa [sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm] using hsum
  have hSB'_dens : (G.edgeDensity S B' : ℝ) < γ := by
    rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_natCast, Rat.cast_natCast, div_lt_iff₀ (mul_pos hS_real hB'_real)]
    exact hinter_lt
  have hunif_SB' := hunif hSA hB' (by linarith) hB'_card
  rw [abs_lt] at hunif_SB'
  linarith

/-- Symmetric bad-degree bound for non-neighbors in an `η`-uniform pair `(A, B)` of density at
most `1 - γ - η`. -/
theorem card_bad_not_adj_lt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B B' : Finset V} {η γ : ℝ}
    (hdisj : Disjoint A B) (hA_pos : 0 < #A) (hB_pos : 0 < #B)
    (hB' : B' ⊆ B) (hB'_card : (#B : ℝ) * η ≤ #B')
    (hη : 0 < η) (hdens : (G.edgeDensity A B : ℝ) ≤ 1 - γ - η)
    (hunif : G.IsUniform η A B) :
    (#(A.filter fun a ↦ (#(B'.filter fun b ↦ ¬ G.Adj a b) : ℝ) < γ * #B') : ℝ) < η * #A := by
  classical
  have hA_real : (0 : ℝ) < #A := Nat.cast_pos.2 hA_pos
  have hB_real : (0 : ℝ) < #B := Nat.cast_pos.2 hB_pos
  have hcompl_AB : (Gᶜ.edgeDensity A B : ℝ) + (G.edgeDensity A B : ℝ) = 1 := by
    exact_mod_cast add_comm (G.edgeDensity A B) (Gᶜ.edgeDensity A B) ▸
      G.edgeDensity_add_edgeDensity_compl (Finset.card_pos.1 hA_pos)
        (Finset.card_pos.1 hB_pos) hdisj
  have hunif_compl : Gᶜ.IsUniform η A B := by
    intro s' hs' t' ht' hs'card ht'card
    have hs'_ne : s'.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1
      (lt_of_lt_of_le (mul_pos hA_real hη) hs'card))
    have ht'_ne : t'.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1
      (lt_of_lt_of_le (mul_pos hB_real hη) ht'card))
    have h1 : (Gᶜ.edgeDensity s' t' : ℝ) + (G.edgeDensity s' t' : ℝ) = 1 := by
      exact_mod_cast add_comm (G.edgeDensity s' t') (Gᶜ.edgeDensity s' t') ▸
        G.edgeDensity_add_edgeDensity_compl hs'_ne ht'_ne (hdisj.mono hs' ht')
    have h3 := hunif hs' ht' hs'card ht'card
    have h4 : (Gᶜ.edgeDensity s' t' : ℝ) - (Gᶜ.edgeDensity A B : ℝ) =
        -((G.edgeDensity s' t' : ℝ) - (G.edgeDensity A B : ℝ)) := by linarith
    rwa [h4, abs_neg]
  have hlt := card_bad_adj_lt Gᶜ (γ := γ) hA_pos hB_pos hB' hB'_card hη (by linarith) hunif_compl
  refine lt_of_eq_of_lt (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_)) hlt
  ext a
  simp only [mem_filter]
  refine and_congr_right fun ha ↦ ?_
  refine iff_of_eq (congrArg (fun x : ℝ ↦ x < γ * #B')
    (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_)))
  ext b
  simp only [mem_filter]
  refine and_congr_right fun hb ↦ ?_
  have hne : a ≠ b := fun h ↦ Finset.disjoint_left.1 hdisj ha (h ▸ hB' hb)
  simp [SimpleGraph.compl_adj, hne]

/-! ### Ramsey Numbers and Sparse Bad-Pair Extraction -/

/-- Symmetric two-color diagonal/off-diagonal Ramsey bound `R(p, q)`. -/
def erdosSzekeresBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | p + 1, q + 1 => erdosSzekeresBound p (q + 1) + erdosSzekeresBound (p + 1) q

/-- Equation lemma for `erdosSzekeresBound 0 q`. -/
@[simp]
theorem erdosSzekeresBound_zero_left (q : ℕ) : erdosSzekeresBound 0 q = 1 := by
  simp [erdosSzekeresBound]

/-- Equation lemma for `erdosSzekeresBound p 0`. -/
@[simp]
theorem erdosSzekeresBound_zero_right (p : ℕ) : erdosSzekeresBound p 0 = 1 := by
  cases p <;> simp [erdosSzekeresBound]

/-- Equation lemma for `erdosSzekeresBound (p + 1) (q + 1)`. -/
@[simp]
theorem erdosSzekeresBound_succ_succ (p q : ℕ) :
    erdosSzekeresBound (p + 1) (q + 1) =
      erdosSzekeresBound p (q + 1) + erdosSzekeresBound (p + 1) q := by
  simp [erdosSzekeresBound]

/-- Positivity `0 < erdosSzekeresBound p q` for all `p, q : ℕ`. -/
theorem erdosSzekeresBound_pos (p q : ℕ) : 0 < erdosSzekeresBound p q := by
  match p, q with
  | 0, _ => simp
  | _ + 1, 0 => simp
  | p + 1, q + 1 =>
    rw [erdosSzekeresBound_succ_succ]
    exact Nat.add_pos_left (erdosSzekeresBound_pos p (q + 1)) _
termination_by p + q

/-- Finite two-color Ramsey theorem: any vertex subset of size at least
`erdosSzekeresBound p q` in a simple graph contains either a `p`-clique or a
`q`-independent set. -/
theorem exists_isClique_or_isIndepSet {V : Type*} (G : SimpleGraph V) :
    ∀ (s p q : ℕ), p + q = s → ∀ {A : Finset V}, erdosSzekeresBound p q ≤ #A →
      (∃ S ⊆ A, #S = p ∧ G.IsClique S) ∨ (∃ S ⊆ A, #S = q ∧ G.IsIndepSet S) := by
  classical
  intro s
  induction s with
  | zero =>
    intro p q hpq A _
    have hp : p = 0 := by omega
    subst hp; exact Or.inl ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ s ih =>
    intro p q hpq A hA
    cases p with
    | zero => exact Or.inl ⟨∅, empty_subset _, card_empty, by simp⟩
    | succ p =>
      cases q with
      | zero => exact Or.inr ⟨∅, empty_subset _, card_empty, by simp⟩
      | succ q =>
        rw [erdosSzekeresBound_succ_succ] at hA
        have hpos1 := erdosSzekeresBound_pos p (q + 1)
        have hpos2 := erdosSzekeresBound_pos (p + 1) q
        obtain ⟨v, hvA⟩ := Finset.card_pos.1 (by omega : 0 < #A)
        let A' := A.erase v
        let N₁ := A'.filter fun u ↦ G.Adj v u
        let N₂ := A'.filter fun u ↦ ¬ G.Adj v u
        have hN_sum : #N₁ + #N₂ = #A' :=
          Finset.card_filter_add_card_filter_not (fun u ↦ G.Adj v u)
        have hA'_card : #A' = #A - 1 := card_erase_of_mem hvA
        have hA'_sub : A' ⊆ A := erase_subset v A
        have hN₁_sub : N₁ ⊆ A := (filter_subset _ _).trans hA'_sub
        have hN₂_sub : N₂ ⊆ A := (filter_subset _ _).trans hA'_sub
        by_cases h1 : erdosSzekeresBound p (q + 1) ≤ #N₁
        · rcases ih p (q + 1) (by omega) h1 with
              ⟨S, hSN, hScard, hSclq⟩ | ⟨S, hSN, hScard, hSind⟩
          · refine Or.inl ⟨insert v S, insert_subset hvA (hSN.trans hN₁_sub), ?_, ?_⟩
            · rw [card_insert_of_notMem
                (fun hv ↦ (notMem_erase v A) (filter_subset _ _ (hSN hv))), hScard]
            · rw [coe_insert]; exact hSclq.insert fun u hu _ ↦ (mem_filter.1 (hSN hu)).2
          · exact Or.inr ⟨S, hSN.trans hN₁_sub, hScard, hSind⟩
        · have h2 : erdosSzekeresBound (p + 1) q ≤ #N₂ := by omega
          rcases ih (p + 1) q (by omega) h2 with
              ⟨S, hSN, hScard, hSclq⟩ | ⟨S, hSN, hScard, hSind⟩
          · exact Or.inl ⟨S, hSN.trans hN₂_sub, hScard, hSclq⟩
          · refine Or.inr ⟨insert v S, insert_subset hvA (hSN.trans hN₂_sub), ?_, ?_⟩
            · rw [card_insert_of_notMem
                (fun hv ↦ (notMem_erase v A) (filter_subset _ _ (hSN hv))), hScard]
            · rw [coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
              refine ⟨hSind, fun u hu _ ↦ ?_⟩
              have hadj : ¬ G.Adj v u := (mem_filter.1 (hSN hu)).2
              exact ⟨hadj, fun h ↦ hadj h.symm⟩

/-- Any symmetric irreflexive relation `Bad` on `Fin t` with at most `ε * t ^ 2` off-diagonal
bad pairs contains a `Bad`-free subset of size `R` whenever `2 * R ^ 2 * ε < 1` and
`2 * R ^ 2 ≤ t`. -/
theorem exists_indep_of_sparse_offDiag {t R : ℕ} {Bad : Fin t → Fin t → Prop}
    [DecidableRel Bad] (hsymm : ∀ i j, Bad i j → Bad j i) (hirr : ∀ i, ¬ Bad i i)
    {ε : ℝ} (hR_pos : 1 ≤ R) (hR_t : 2 * R ^ 2 ≤ t)
    (hR_eps : 2 * (R : ℝ) ^ 2 * ε < 1)
    (hsparse : (#(Finset.univ.offDiag.filter fun p : Fin t × Fin t ↦ Bad p.1 p.2) : ℝ) ≤
      ε * (t : ℝ) ^ 2) :
    ∃ S : Finset (Fin t), #S = R ∧ ∀ i ∈ S, ∀ j ∈ S, ¬ Bad i j := by
  have ht_pos : 0 < t := by
    have : 2 * 1 ^ 2 ≤ 2 * R ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hR_pos 2)
    omega
  have ht_real : (0 : ℝ) < t := Nat.cast_pos.2 ht_pos
  have hR_real : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR_pos
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  let deg : Fin t → ℕ := fun i ↦ #(Finset.univ.filter fun j : Fin t ↦ i ≠ j ∧ Bad i j)
  have hdeg_sum : ∑ i : Fin t, deg i =
      #(Finset.univ.offDiag.filter fun p : Fin t × Fin t ↦ Bad p.1 p.2) := by
    have hoff : (Finset.univ.offDiag : Finset (Fin t × Fin t)) =
        Finset.univ.biUnion fun i ↦ (Finset.univ.filter fun j ↦ i ≠ j).map
          ⟨(i, ·), Prod.mk_right_injective i⟩ := by
      ext ⟨i, j⟩; simp [mem_offDiag]
    rw [hoff, filter_biUnion, card_biUnion]
    · refine sum_congr rfl fun i _ ↦ ?_
      simp only [deg, filter_map, card_map, Function.comp_def, filter_filter]
      exact congrArg Finset.card (filter_congr fun j _ ↦ by simp [and_comm])
    · intro i _ j _ hij
      refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ ?_
      rcases mem_map.1 (filter_subset _ _ hp₁) with ⟨_, _, rfl⟩
      rcases mem_map.1 (filter_subset _ _ hp₂) with ⟨_, _, heq⟩
      exact hij (Prod.mk.inj heq).1.symm
  let thresh : ℝ := (t : ℝ) / (2 * (R : ℝ))
  let High := Finset.univ.filter fun i : Fin t ↦ thresh < (deg i : ℝ)
  let Good := Finset.univ \ High
  have hHigh_lt : (#High : ℝ) < (t : ℝ) / (R : ℝ) := by
    have h1 : (#High : ℝ) * thresh ≤ ∑ i ∈ High, (deg i : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun i hi ↦ (mem_filter.1 hi).2.le
    have h2 : ∑ i ∈ High, (deg i : ℝ) ≤ ε * (t : ℝ) ^ 2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _).trans
        (by rw [← Nat.cast_sum, hdeg_sum]; exact hsparse)
    have h3 : ε * (t : ℝ) ^ 2 < (t : ℝ) ^ 2 / (2 * (R : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hsq : (0 : ℝ) < (t : ℝ) ^ 2 := sq_pos_of_pos ht_real
      nlinarith
    have h4 : (#High : ℝ) * ((t : ℝ) / (2 * (R : ℝ))) < (t : ℝ) ^ 2 / (2 * (R : ℝ) ^ 2) := by
      dsimp only [thresh] at h1; linarith
    rw [lt_div_iff₀ (by positivity)]
    have hid1 : (#High : ℝ) * (R : ℝ) * ((t : ℝ) / (2 * (R : ℝ))) =
        (#High : ℝ) * ((t : ℝ) / (2 * (R : ℝ))) * (R : ℝ) := by ring
    have hid2 : (t : ℝ) ^ 2 / (2 * (R : ℝ) ^ 2) * (R : ℝ) =
        (t : ℝ) * ((t : ℝ) / (2 * (R : ℝ))) := by field_simp
    have hmul : (#High : ℝ) * (R : ℝ) * ((t : ℝ) / (2 * (R : ℝ))) <
        (t : ℝ) * ((t : ℝ) / (2 * (R : ℝ))) := by
      rw [hid1, ← hid2]; exact mul_lt_mul_of_pos_right h4 (by positivity)
    exact lt_of_mul_lt_mul_right hmul (div_pos ht_real h2R_pos).le
  have hbuild : ∀ k : ℕ, k ≤ R →
      ∃ S : Finset (Fin t), S ⊆ Good ∧ #S = k ∧ ∀ i ∈ S, ∀ j ∈ S, ¬ Bad i j := by
    intro k
    induction k with
    | zero => intro _; exact ⟨∅, empty_subset _, card_empty, fun _ h ↦ (notMem_empty _ h).elim⟩
    | succ k ih =>
      intro hkR
      obtain ⟨S, hS_good, hS_card, hS_indep⟩ := ih (Nat.le_of_succ_le hkR)
      let forb : Finset (Fin t) :=
        S.biUnion fun u ↦ insert u (Finset.univ.filter fun j : Fin t ↦ u ≠ j ∧ Bad u j)
      have hforb_card : (#forb : ℝ) ≤ (k : ℝ) * (1 + thresh) := by
        calc
          (#forb : ℝ) ≤ ∑ u ∈ S,
              (#(insert u (Finset.univ.filter fun j : Fin t ↦ u ≠ j ∧ Bad u j)) : ℝ) := by
            exact_mod_cast card_biUnion_le
          _ ≤ ∑ _ ∈ S, (1 + thresh) := by
            refine sum_le_sum fun u hu ↦ ?_
            have h1 : #(insert u (Finset.univ.filter fun j : Fin t ↦ u ≠ j ∧ Bad u j)) ≤
                1 + deg u := (card_insert_le _ _).trans (by dsimp [deg]; omega)
            have h2 : ((1 + deg u : ℕ) : ℝ) = 1 + (deg u : ℝ) := by push_cast; ring
            have hu_good := hS_good hu
            simp only [Good, High, mem_sdiff, mem_univ, true_and, mem_filter, not_lt] at hu_good
            linarith [h2 ▸ (Nat.cast_le (α := ℝ).2 h1)]
          _ = (k : ℝ) * (1 + thresh) := by simp [hS_card]
      have hrem_pos : 0 < #(Good \ forb) := by
        have h1 : (#Good : ℝ) - (#forb : ℝ) ≤ (#(Good \ forb) : ℝ) := by
          have : #Good ≤ #(Good \ forb) + #forb :=
            (card_le_card fun x hx ↦ by by_cases hxf : x ∈ forb <;> simp [hx, hxf]).trans
              (card_union_le _ _)
          have hcast : (#Good : ℝ) ≤ (#(Good \ forb) : ℝ) + (#forb : ℝ) := by exact_mod_cast this
          linarith
        have hGood_eq : (#Good : ℝ) = (t : ℝ) - (#High : ℝ) := by
          rw [card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
          exact Nat.cast_sub (by simpa using card_le_univ High)
        have hk_le : (k : ℝ) ≤ (R : ℝ) - 1 := by
          have hcast : (k : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ R - 1)
          rw [Nat.cast_sub hR_pos, Nat.cast_one] at hcast; exact hcast
        have hR_t_real : 2 * (R : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast hR_t
        have hthresh_pos : 0 < thresh := div_pos ht_real h2R_pos
        have hterm2 : (k : ℝ) * (1 + thresh) ≤ ((R : ℝ) - 1) * (1 + thresh) :=
          mul_le_mul_of_nonneg_right hk_le (by linarith)
        have hsum_le : (t : ℝ) / (R : ℝ) + ((R : ℝ) - 1) * (1 + thresh) ≤ (t : ℝ) := by
          dsimp only [thresh]
          have hident :
              (t : ℝ) - ((t : ℝ) / (R : ℝ) + ((R : ℝ) - 1) * (1 + (t : ℝ) / (2 * (R : ℝ)))) =
              (((R : ℝ) - 1) * ((t : ℝ) - 2 * (R : ℝ) ^ 2) +
                2 * (R : ℝ) * ((R : ℝ) - 1) ^ 2) / (2 * (R : ℝ)) := by
            field_simp; ring
          rw [← sub_nonneg, hident]
          have hnum : 0 ≤ ((R : ℝ) - 1) * ((t : ℝ) - 2 * (R : ℝ) ^ 2) +
              2 * (R : ℝ) * ((R : ℝ) - 1) ^ 2 := by
            have hR1 : 0 ≤ (R : ℝ) - 1 := by linarith
            have htR : 0 ≤ (t : ℝ) - 2 * (R : ℝ) ^ 2 := by linarith
            nlinarith [sq_nonneg ((R : ℝ) - 1)]
          exact div_nonneg hnum h2R_pos.le
        have hpos : (0 : ℝ) < (#(Good \ forb) : ℝ) := by linarith
        exact Nat.cast_pos.1 hpos
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hrem_pos
      rw [mem_sdiff] at hw
      have hwS : w ∉ S := fun hwS ↦ hw.2 (mem_biUnion.2 ⟨w, hwS, mem_insert_self w _⟩)
      refine ⟨insert w S, insert_subset hw.1 hS_good,
        by rw [card_insert_of_notMem hwS, hS_card], ?_⟩
      intro i hi j hj hbad
      rcases mem_insert.1 hi with rfl | hiS <;> rcases mem_insert.1 hj with rfl | hjS
      · exact hirr _ hbad
      · exact hw.2 (mem_biUnion.2 ⟨j, hjS, mem_insert.2 (Or.inr
          (mem_filter.2 ⟨mem_univ _, fun h ↦ hirr _ (h ▸ hbad), hsymm _ j hbad⟩))⟩)
      · exact hw.2 (mem_biUnion.2 ⟨i, hiS, mem_insert.2 (Or.inr
          (mem_filter.2 ⟨mem_univ _, fun h ↦ hirr i (h ▸ hbad), hbad⟩))⟩)
      · exact hS_indep i hiS j hjS hbad
  obtain ⟨S, _, hS_card, hS_indep⟩ := hbuild R le_rfl
  exact ⟨S, hS_card, hS_indep⟩

/-! ### One-Vertex-Per-Part Greedy Embedding -/

/-- One-vertex-per-part greedy embedding lemma: if `B : Fin k → Finset V` are pairwise disjoint
sets of size at least `N₀` and every distinct pair `(B u, B v)` is `η`-uniform with density
`≥ γ` when `H.Adj u v` and `≤ 1 - γ` when `¬ H.Adj u v`, then `H` embeds as an induced subgraph
of `G`. -/
theorem exists_induced_of_parts_regular {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {k N₀ : ℕ} (H : SimpleGraph (Fin k))
    {γ η : ℝ} (hγ : 0 < γ) (hγ_half : γ ≤ 1 / 2) (hη : 0 < η)
    (hη_small : ((k : ℝ) + 1) * η ≤ (γ / 2) ^ k)
    (hN₀ : 1 ≤ (γ / 2) ^ k * (N₀ : ℝ))
    (B : Fin k → Finset V) (hB_disj : Pairwise fun u v ↦ Disjoint (B u) (B v))
    (hB_card : ∀ u : Fin k, N₀ ≤ #(B u))
    (hB_reg : ∀ u v : Fin k, u ≠ v →
      G.IsUniform η (B u) (B v) ∧
      (H.Adj u v → γ ≤ (G.edgeDensity (B u) (B v) : ℝ)) ∧
      (¬ H.Adj u v → (G.edgeDensity (B u) (B v) : ℝ) ≤ 1 - γ)) :
    Nonempty (H ↪g G) := by
  classical
  have hγ2_pos : 0 < γ / 2 := by positivity
  have hγ2_lt1 : γ / 2 < 1 := by linarith
  have hγ2_pow_mono : ∀ s t : ℕ, s ≤ t → (γ / 2) ^ t ≤ (γ / 2) ^ s := fun s t hst ↦
    pow_le_pow_of_le_one hγ2_pos.le hγ2_lt1.le hst
  have hN₀_pos : 0 < N₀ := by
    by_contra h
    simp only [not_lt, Nat.le_zero] at h
    subst h
    simp only [Nat.cast_zero, mul_zero] at hN₀
    linarith
  have hB_pos : ∀ u : Fin k, 0 < #(B u) := fun u ↦ lt_of_lt_of_le hN₀_pos (hB_card u)
  have hη_le_pow : ∀ t : ℕ, t ≤ k → η ≤ (γ / 2) ^ t := fun t htk ↦
    (by nlinarith [Nat.cast_nonneg (α := ℝ) k] : η ≤ ((k : ℝ) + 1) * η).trans
      (hη_small.trans (hγ2_pow_mono t k htk))
  have hstep : ∀ t : ℕ, (htk : t ≤ k) →
      ∃ f : Fin t → V,
        (∀ u : Fin t, f u ∈ B ⟨u.1, lt_of_lt_of_le u.2 htk⟩) ∧
        (∀ u v : Fin t, u ≠ v →
          (G.Adj (f u) (f v) ↔
            H.Adj ⟨u.1, lt_of_lt_of_le u.2 htk⟩ ⟨v.1, lt_of_lt_of_le v.2 htk⟩)) ∧
        (∀ (w : Fin k), t ≤ w.1 →
          (γ / 2) ^ t * (#(B w) : ℝ) ≤
            (#((B w).filter fun y ↦ ∀ u : Fin t,
              G.Adj (f u) y ↔ H.Adj ⟨u.1, lt_of_lt_of_le u.2 htk⟩ w) : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _; refine ⟨Fin.elim0, fun u ↦ u.elim0, fun u ↦ u.elim0, fun w _ ↦ by simp⟩
    | succ t ih =>
      intro htk
      have htk_le : t ≤ k := by omega
      have h1k : 1 ≤ k := by omega
      obtain ⟨f, hf_mem, hf_adj, hf_cand⟩ := ih htk_le
      let u₀ : Fin k := ⟨t, htk⟩
      let C : Fin k → Finset V := fun w ↦
        (B w).filter fun y ↦ ∀ u : Fin t, G.Adj (f u) y ↔ H.Adj ⟨u.1, lt_of_lt_of_le u.2 htk_le⟩ w
      have hC_sub : ∀ w : Fin k, C w ⊆ B w := fun w ↦ filter_subset _ _
      have hC_big_eta : ∀ w : Fin k, t ≤ w.1 → (#(B w) : ℝ) * η ≤ #(C w) := fun w hw ↦ by
        have hmul : (#(B w) : ℝ) * η ≤ (γ / 2) ^ t * (#(B w) : ℝ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hη_le_pow t htk_le) (Nat.cast_nonneg _)
        exact hmul.trans (hf_cand w hw)
      let badFor : Fin k → Finset V := fun w ↦
        if t + 1 ≤ w.1 then
          if H.Adj u₀ w then
            (B u₀).filter fun x ↦ (#((C w).filter fun y ↦ G.Adj x y) : ℝ) < (γ / 2) * #(C w)
          else
            (B u₀).filter fun x ↦ (#((C w).filter fun y ↦ ¬ G.Adj x y) : ℝ) < (γ / 2) * #(C w)
        else ∅
      have hbad_lt : ∀ w : Fin k, (#(badFor w) : ℝ) < η * #(B u₀) := by
        intro w
        simp only [badFor]
        split_ifs with hw hadj
        · have huw : u₀ ≠ w := fun h ↦ by have : t = w.1 := congrArg Fin.val h; omega
          obtain ⟨hunif, hdens_hi, _⟩ := hB_reg u₀ w huw
          have h1 := hdens_hi hadj
          have h2 := (hη_le_pow 1 h1k).trans (by simp : (γ / 2) ^ 1 ≤ γ / 2)
          exact card_bad_adj_lt G (hB_pos u₀) (hB_pos w) (hC_sub w)
            (hC_big_eta w (by omega)) hη (by linarith) hunif
        · have huw : u₀ ≠ w := fun h ↦ by have : t = w.1 := congrArg Fin.val h; omega
          obtain ⟨hunif, _, hdens_lo⟩ := hB_reg u₀ w huw
          have h1 := hdens_lo hadj
          have h2 := (hη_le_pow 1 h1k).trans (by simp : (γ / 2) ^ 1 ≤ γ / 2)
          exact card_bad_not_adj_lt G (hB_disj huw) (hB_pos u₀) (hB_pos w) (hC_sub w)
            (hC_big_eta w (by omega)) hη (by linarith) hunif
        · rw [Finset.card_empty, Nat.cast_zero]
          exact mul_pos hη (Nat.cast_pos.2 (hB_pos u₀))
      let allBad := Finset.univ.biUnion badFor
      have hallBad_le : (#allBad : ℝ) ≤ (k : ℝ) * (η * #(B u₀)) := by
        calc
          (#allBad : ℝ) ≤ ∑ w : Fin k, (#(badFor w) : ℝ) := by exact_mod_cast card_biUnion_le
          _ ≤ ∑ _ : Fin k, (η * #(B u₀)) := sum_le_sum fun w _ ↦ (hbad_lt w).le
          _ = (k : ℝ) * (η * #(B u₀)) := by simp
      have hrem_pos : 0 < #(C u₀ \ allBad) := by
        have h1 : (#(C u₀) : ℝ) - (#allBad : ℝ) ≤ (#(C u₀ \ allBad) : ℝ) := by
          have : #(C u₀) ≤ #(C u₀ \ allBad) + #allBad :=
            (card_le_card fun x hx ↦ by by_cases hxb : x ∈ allBad <;> simp [hx, hxb]).trans
              (card_union_le _ _)
          have hcast : (#(C u₀) : ℝ) ≤ (#(C u₀ \ allBad) : ℝ) + (#allBad : ℝ) := by
            exact_mod_cast this
          linarith
        have hBu₀_pos : (0 : ℝ) < #(B u₀) := Nat.cast_pos.2 (hB_pos u₀)
        have h2 : ((k : ℝ) + 1) * η * (#(B u₀) : ℝ) ≤ (γ / 2) ^ t * (#(B u₀) : ℝ) :=
          mul_le_mul_of_nonneg_right (hη_small.trans (hγ2_pow_mono t k htk_le)) hBu₀_pos.le
        have h3 : (k : ℝ) * (η * #(B u₀)) < ((k : ℝ) + 1) * η * (#(B u₀) : ℝ) := by nlinarith
        have hCu₀ : (γ / 2) ^ t * (#(B u₀) : ℝ) ≤ (#(C u₀) : ℝ) := hf_cand u₀ le_rfl
        have hpos : (0 : ℝ) < (#(C u₀ \ allBad) : ℝ) := by linarith
        exact Nat.cast_pos.1 hpos
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hrem_pos
      rw [mem_sdiff] at hx₀
      let f' : Fin (t + 1) → V := Fin.snoc f x₀
      refine ⟨f', ?_, ?_, ?_⟩
      · intro u
        refine Fin.lastCases ?_ (fun u' ↦ ?_) u
        · simpa [f', u₀] using hC_sub u₀ hx₀.1
        · simpa [f'] using hf_mem u'
      · intro u v
        revert u v
        refine Fin.lastCases ?_ (fun u' ↦ ?_) <;>
          refine Fin.lastCases ?_ (fun v' ↦ ?_) <;> intro huv
        · exact False.elim (huv rfl)
        · simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
          rw [G.adj_comm, H.adj_comm]; exact (mem_filter.1 hx₀.1).2 v'
        · simp only [f', Fin.snoc_last, Fin.snoc_castSucc]; exact (mem_filter.1 hx₀.1).2 u'
        · simp only [f', Fin.snoc_castSucc]
          exact hf_adj u' v' fun h ↦ huv (congrArg Fin.castSucc h)
      · intro w hw
        have hsub_cand :
            ((C w).filter fun y ↦ (G.Adj x₀ y ↔ H.Adj u₀ w)) ⊆
              ((B w).filter fun y ↦ ∀ u : Fin (t + 1),
                G.Adj (f' u) y ↔ H.Adj ⟨u.1, lt_of_lt_of_le u.2 htk⟩ w) := by
          intro y hy
          simp only [C, mem_filter] at hy ⊢
          refine ⟨hy.1.1, fun u ↦ Fin.lastCases ?_ (fun u' ↦ ?_) u⟩
          · simpa [f', u₀] using hy.2
          · simpa [f'] using hy.1.2 u'
        have hnot_bad : x₀ ∉ badFor w := fun hw' ↦ hx₀.2 (mem_biUnion.2 ⟨w, mem_univ w, hw'⟩)
        have hstep_w : (γ / 2) * (#(C w) : ℝ) ≤
            (#((C w).filter fun y ↦ (G.Adj x₀ y ↔ H.Adj u₀ w)) : ℝ) := by
          dsimp only [badFor] at hnot_bad
          split_ifs at hnot_bad with hadj
          · simp only [mem_filter, not_and, not_lt] at hnot_bad
            have hfilt : ((C w).filter fun y ↦ (G.Adj x₀ y ↔ H.Adj u₀ w)) =
                (C w).filter fun y ↦ G.Adj x₀ y := filter_congr fun y _ ↦ by simp [hadj]
            rw [hfilt]; exact hnot_bad (hC_sub u₀ hx₀.1)
          · simp only [mem_filter, not_and, not_lt] at hnot_bad
            have hfilt : ((C w).filter fun y ↦ (G.Adj x₀ y ↔ H.Adj u₀ w)) =
                (C w).filter fun y ↦ ¬ G.Adj x₀ y := filter_congr fun y _ ↦ by simp [hadj]
            rw [hfilt]; exact hnot_bad (hC_sub u₀ hx₀.1)
        have hcard_mono : (#((C w).filter fun y ↦ (G.Adj x₀ y ↔ H.Adj u₀ w)) : ℝ) ≤
            (#((B w).filter fun y ↦ ∀ u : Fin (t + 1),
              G.Adj (f' u) y ↔ H.Adj ⟨u.1, lt_of_lt_of_le u.2 htk⟩ w) : ℝ) := by
          exact_mod_cast card_le_card hsub_cand
        calc
          (γ / 2) ^ (t + 1) * (#(B w) : ℝ) = (γ / 2) * ((γ / 2) ^ t * (#(B w) : ℝ)) := by ring
          _ ≤ (γ / 2) * (#(C w) : ℝ) :=
            mul_le_mul_of_nonneg_left (hf_cand w (by omega)) hγ2_pos.le
          _ ≤ (#((C w).filter fun y ↦ (G.Adj x₀ y ↔ H.Adj u₀ w)) : ℝ) := hstep_w
          _ ≤ (#((B w).filter fun y ↦ ∀ u : Fin (t + 1),
              G.Adj (f' u) y ↔ H.Adj ⟨u.1, lt_of_lt_of_le u.2 htk⟩ w) : ℝ) := hcard_mono
  obtain ⟨f, hf_mem, hf_adj, _⟩ := hstep k le_rfl
  refine ⟨⟨⟨f, fun u v huv ↦ ?_⟩, ?_⟩⟩
  · by_contra hne
    have hmem : f u ∈ B v := by rw [huv]; exact hf_mem v
    exact Finset.disjoint_left.1 (hB_disj hne) (hf_mem u) hmem
  · intro u v
    by_cases huv : u = v
    · subst huv; simp
    · exact hf_adj u v huv

end Papers.arxiv_2607_12980
