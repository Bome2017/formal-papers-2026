module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Balanced Cyclic Generalized Hadamard Graphs and Odd-Parity Bipartition

This module formalizes the definition of the balanced cyclic generalized Hadamard graph
`balancedHadamardGraph q ℓ n`, its basic combinatorial and symmetry properties (Section 2,
Lemma `lem:graph-properties`), the explicit bipartition in the odd-parity regime
(Lemma `lem:odd-bipartition`), and the worked examples `ex:balanced-promise` and
`ex:shift-neighborhood` from Julius A. Zeiss, *"Optimal entanglement-assisted source coding under
a balanced-difference promise"* (`arXiv:2609.15757v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.15757».Word`, `Papers.«arxiv-2609.15757».letterCount`,
  `Papers.«arxiv-2609.15757».IsBalancedShift`, `Papers.«arxiv-2609.15757».balancedShifts`,
  `Papers.«arxiv-2609.15757».balancedShiftsFinset`, `Papers.«arxiv-2609.15757».balancedDegree`,
  `Papers.«arxiv-2609.15757».balancedHadamardGraph`.
* `Papers.«arxiv-2609.15757».card_word`, `Papers.«arxiv-2609.15757».balancedHadamardGraph_loopless`,
  `Papers.«arxiv-2609.15757».balancedHadamardGraph_symm`,
  `Papers.«arxiv-2609.15757».neighborSet_balancedHadamardGraph`,
  `Papers.«arxiv-2609.15757».neighborFinset_balancedHadamardGraph`,
  `Papers.«arxiv-2609.15757».card_words_of_letterCount_eq`,
  `Papers.«arxiv-2609.15757».card_balancedShiftsFinset`,
  `Papers.«arxiv-2609.15757».isRegularOfDegree_balancedHadamardGraph`,
  `Papers.«arxiv-2609.15757».translationEquiv`, `Papers.«arxiv-2609.15757».translationIso`,
  `Papers.«arxiv-2609.15757».exists_translationIso_apply_eq`,
  `Papers.«arxiv-2609.15757».coordPermAction`, `Papers.«arxiv-2609.15757».coordPermIso`.
* `Papers.«arxiv-2609.15757».coordSumRep`, `Papers.«arxiv-2609.15757».oddBipartitionLabel`,
  `Papers.«arxiv-2609.15757».sum_balancedShift_eq_half_of_odd`,
  `Papers.«arxiv-2609.15757».oddBipartitionLabel_eq_one_sub_of_adj`,
  `Papers.«arxiv-2609.15757».oddBipartition_isBipartition`,
  `Papers.«arxiv-2609.15757».balancedHadamardGraph_colorable_two_of_odd`.
* `Papers.«arxiv-2609.15757».example1_u`, `Papers.«arxiv-2609.15757».example1_v`,
  `Papers.«arxiv-2609.15757».example1_sub`, `Papers.«arxiv-2609.15757».isBalancedShift_example1`,
  `Papers.«arxiv-2609.15757».adj_example1`,
  `Papers.«arxiv-2609.15757».balancedShiftsFinset_two_one_two`,
  `Papers.«arxiv-2609.15757».neighborFinset_two_one_two`,
  `Papers.«arxiv-2609.15757».not_adj_two_one_two`.

## Source correspondence

* `\label{eq:allowed-shifts}`, `\label{eq:adjacency-definition}`, `\label{eq:degree}`:
  `Word`, `letterCount`, `IsBalancedShift`, `balancedShifts`, `balancedShiftsFinset`,
  `balancedDegree`, `balancedDegree_eq_multinomial`, `balancedHadamardGraph`,
  `balancedHadamardGraph_adj_iff`.
* `\label{lem:graph-properties}` (`\label{item:graph-size}`, `\label{item:graph-simple}`,
  `\label{item:graph-degree}`, `\label{item:graph-translations}`,
  `\label{item:graph-coordinates}`): `card_word`, `balancedHadamardGraph_loopless`,
  `balancedHadamardGraph_symm`, `neighborSet_balancedHadamardGraph`,
  `neighborFinset_balancedHadamardGraph`, `card_words_of_letterCount_eq`,
  `card_balancedShiftsFinset`, `isRegularOfDegree_balancedHadamardGraph`, `translationEquiv`,
  `translationIso`, `exists_translationIso_apply_eq`, `coordPermAction`, `coordPermIso`.
* `\label{lem:odd-bipartition}` (`\label{eq:odd-bipartition}`): `coordSumRep`,
  `oddBipartitionLabel`, `sum_balancedShift_eq_half_of_odd`,
  `oddBipartitionLabel_eq_one_sub_of_adj`, `oddBipartition_isBipartition`,
  `balancedHadamardGraph_colorable_two_of_odd`.
* `\label{ex:balanced-promise}`, `\label{ex:shift-neighborhood}`:
  `example1_u`, `example1_v`, `example1_sub`, `isBalancedShift_example1`, `adj_example1`,
  `balancedShiftsFinset_two_one_two`, `neighborFinset_two_one_two`, `not_adj_two_one_two`.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2609_15757

/-! ### 1. Carriers, Letter Counts, Balanced Shifts, and the Balanced Hadamard Graph -/

/-- A word of length `n` over the cyclic alphabet `ZMod q`. -/
abbrev Word (q n : ℕ) : Type := Fin n → ZMod q

/-- The number of coordinates `j : Fin n` at which a word `s : Fin n → ZMod q` takes the residue
value `c : ZMod q`. -/
def letterCount {q n : ℕ} (s : Fin n → ZMod q) (c : ZMod q) : ℕ :=
  #{j : Fin n | s j = c}

/-- Definitional expansion of `letterCount`. -/
theorem letterCount_def {q n : ℕ} (s : Fin n → ZMod q) (c : ZMod q) :
    letterCount s c = #{j : Fin n | s j = c} :=
  rfl

/-- Negating a word negates the residue counted by `letterCount`. -/
@[simp]
theorem letterCount_neg {q n : ℕ} (s : Fin n → ZMod q) (c : ZMod q) :
    letterCount (-s) c = letterCount s (-c) := by
  simp only [letterCount, Pi.neg_apply, neg_eq_iff_eq_neg]

/-- The zero word has all `n` coordinates equal to `0`. -/
@[simp]
theorem letterCount_zero_self {q n : ℕ} :
    letterCount (0 : Fin n → ZMod q) 0 = n := by
  simp [letterCount]

/-- At any nonzero residue `c ≠ 0`, the zero word has letter count `0`. -/
theorem letterCount_zero_of_ne {q n : ℕ} {c : ZMod q} (hc : c ≠ 0) :
    letterCount (0 : Fin n → ZMod q) c = 0 := by
  simp [letterCount, hc.symm]

/-- The sum of `letterCount s c` over all residues `c : ZMod q` equals the word length `n`. -/
theorem sum_letterCount {q n : ℕ} [NeZero q] (s : Fin n → ZMod q) :
    ∑ c : ZMod q, letterCount s c = n := by
  simpa [letterCount] using
    (Finset.card_eq_sum_card_fiberwise (f := s) (s := Finset.univ) (t := Finset.univ)
      (fun j _ ↦ Finset.mem_univ (s j))).symm

/-- A shift `s : Fin n → ZMod q` is balanced with multiplicity `ℓ` if every residue `c : ZMod q`
occurs exactly `ℓ` times among the coordinates of `s`. -/
def IsBalancedShift (q ℓ n : ℕ) (s : Fin n → ZMod q) : Prop :=
  ∀ c : ZMod q, letterCount s c = ℓ

/-- Definitional expansion of `IsBalancedShift`. -/
theorem isBalancedShift_def (q ℓ n : ℕ) (s : Fin n → ZMod q) :
    IsBalancedShift q ℓ n s = (∀ c : ZMod q, letterCount s c = ℓ) :=
  rfl

/-- Characterization of `IsBalancedShift` in terms of `letterCount`. -/
@[simp, grind =]
theorem isBalancedShift_iff {q ℓ n : ℕ} {s : Fin n → ZMod q} :
    IsBalancedShift q ℓ n s ↔ ∀ c : ZMod q, letterCount s c = ℓ :=
  Iff.rfl

/-- Decidability of `IsBalancedShift q ℓ n` for all parameters `q ℓ n : ℕ`. -/
instance instDecidablePredIsBalancedShift (q ℓ n : ℕ) :
    DecidablePred (IsBalancedShift q ℓ n) := fun s ↦ by
  if hq : q = 0 then
    subst hq
    by_cases hn : n = 0
    · by_cases hℓ : ℓ = 0
      · exact isTrue fun c ↦ by
          subst hn hℓ
          simp [letterCount]
      · exact isFalse fun hs ↦ by
          subst hn
          have h0 : letterCount s 0 = 0 := by simp [letterCount]
          exact hℓ (h0 ▸ (hs 0).symm)
    · exact isFalse fun hs ↦ by
        obtain ⟨M, hM⟩ := Infinite.exists_notMem_finset (Finset.univ.image s)
        have h0 : letterCount s M = 0 := by
          rw [letterCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hEq
          exact hM (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq⟩)
        have hℓ0 : ℓ = 0 := h0 ▸ (hs M).symm
        let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        have hpos : 0 < letterCount s (s j₀) := by
          rw [letterCount]
          exact Finset.card_pos.mpr ⟨j₀, by simp⟩
        rw [hs (s j₀), hℓ0] at hpos
        exact lt_irrefl 0 hpos
  else
    have : NeZero q := ⟨hq⟩
    exact Fintype.decidableForallFintype

/-- A word `-s` is a balanced shift if and only if `s` is a balanced shift. -/
theorem isBalancedShift_neg_iff {q ℓ n : ℕ} {s : Fin n → ZMod q} :
    IsBalancedShift q ℓ n (-s) ↔ IsBalancedShift q ℓ n s :=
  ⟨fun h c ↦ by simpa using h (-c), fun h c ↦ by simpa using h (-c)⟩

/-- Symmetry of the balanced-difference relation between two words `u` and `v`. -/
theorem isBalancedShift_sub_comm {q ℓ n : ℕ} (u v : Fin n → ZMod q) :
    IsBalancedShift q ℓ n (v - u) ↔ IsBalancedShift q ℓ n (u - v) := by
  rw [← neg_sub u v, isBalancedShift_neg_iff]

/-- When `2 ≤ q` and `1 ≤ ℓ`, the zero word is not a balanced shift because the residue `1 ≠ 0`
never occurs. -/
theorem zero_not_isBalancedShift {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) :
    ¬ IsBalancedShift q ℓ n 0 := by
  intro hs
  have h1 : letterCount (0 : Fin n → ZMod q) 1 = ℓ := hs 1
  have : Fact (1 < q) := ⟨hq⟩
  rw [letterCount_zero_of_ne one_ne_zero] at h1
  omega

/-- The set $S_{q,n}$ of balanced shifts in `Fin n → ZMod q`. -/
def balancedShifts (q ℓ n : ℕ) : Set (Fin n → ZMod q) :=
  {s | IsBalancedShift q ℓ n s}

/-- Definitional expansion of `balancedShifts`. -/
theorem balancedShifts_def (q ℓ n : ℕ) :
    balancedShifts q ℓ n = {s | IsBalancedShift q ℓ n s} :=
  rfl

/-- Membership characterization for `balancedShifts`. -/
@[simp, grind =]
theorem mem_balancedShifts_iff {q ℓ n : ℕ} {s : Fin n → ZMod q} :
    s ∈ balancedShifts q ℓ n ↔ IsBalancedShift q ℓ n s :=
  Iff.rfl

/-- The finite set $S_{q,n}$ of balanced shifts in `Fin n → ZMod q`. -/
def balancedShiftsFinset (q ℓ n : ℕ) [NeZero q] : Finset (Fin n → ZMod q) :=
  Finset.univ.filter (IsBalancedShift q ℓ n)

/-- Definitional expansion of `balancedShiftsFinset`. -/
theorem balancedShiftsFinset_def (q ℓ n : ℕ) [NeZero q] :
    balancedShiftsFinset q ℓ n = Finset.univ.filter (IsBalancedShift q ℓ n) :=
  rfl

/-- Membership characterization for `balancedShiftsFinset`. -/
@[simp, grind =]
theorem mem_balancedShiftsFinset_iff {q ℓ n : ℕ} [NeZero q] {s : Fin n → ZMod q} :
    s ∈ balancedShiftsFinset q ℓ n ↔ IsBalancedShift q ℓ n s := by
  simp [balancedShiftsFinset]

/-- Coercion of `balancedShiftsFinset` to `Set` recovers `balancedShifts`. -/
@[simp]
theorem coe_balancedShiftsFinset (q ℓ n : ℕ) [NeZero q] :
    (balancedShiftsFinset q ℓ n : Set (Fin n → ZMod q)) = balancedShifts q ℓ n := by
  ext s
  simp

/-- The regular degree $D_{q,n} = n! / (\ell!)^q$ of the balanced Hadamard graph. -/
def balancedDegree (q ℓ n : ℕ) : ℕ :=
  n.factorial / (ℓ.factorial ^ q)

/-- Definitional expansion of `balancedDegree`. -/
theorem balancedDegree_def (q ℓ n : ℕ) :
    balancedDegree q ℓ n = n.factorial / (ℓ.factorial ^ q) :=
  rfl

/-- When `n = q * ℓ`, the uniform multinomial coefficient over `ZMod q` with all parts equal to `ℓ`
equals `balancedDegree q ℓ n`. -/
theorem balancedDegree_eq_multinomial {q ℓ n : ℕ} [NeZero q] (hn : n = q * ℓ) :
    Nat.multinomial Finset.univ (fun _ : ZMod q ↦ ℓ) = balancedDegree q ℓ n := by
  simp [Nat.multinomial, balancedDegree, ZMod.card, hn]

/-- When `n = q * ℓ` and `q ≠ 0`, the degree `balancedDegree q ℓ n` is strictly positive. -/
theorem balancedDegree_pos {q ℓ n : ℕ} [NeZero q] (hn : n = q * ℓ) :
    0 < balancedDegree q ℓ n := by
  rw [← balancedDegree_eq_multinomial hn]
  exact Nat.multinomial_pos _ _

/-- The balanced cyclic generalized Hadamard graph $\Omega = \mathrm{Cay}(\mathbb{Z}_q^n, S_{q,n})$,
whose vertices are words in `Fin n → ZMod q` and whose edges connect distinct words `u, v` with
balanced difference `v - u`. -/
def balancedHadamardGraph (q ℓ n : ℕ) : SimpleGraph (Fin n → ZMod q) where
  Adj u v := u ≠ v ∧ IsBalancedShift q ℓ n (v - u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (isBalancedShift_sub_comm _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `balancedHadamardGraph q ℓ n`. -/
instance instDecidableRelBalancedHadamardGraphAdj (q ℓ n : ℕ) :
    DecidableRel (balancedHadamardGraph q ℓ n).Adj :=
  fun _ _ ↦ instDecidableAnd

/-- When `2 ≤ q` and `1 ≤ ℓ`, two words `u, v` are adjacent in `balancedHadamardGraph q ℓ n` if and
only if their difference `v - u` is a balanced shift (distinctness is automatic since `0` is not
balanced). -/
@[simp]
theorem balancedHadamardGraph_adj_iff {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    {u v : Fin n → ZMod q} :
    (balancedHadamardGraph q ℓ n).Adj u v ↔ IsBalancedShift q ℓ n (v - u) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rw [sub_self] at h
  exact zero_not_isBalancedShift hq hℓ h

/-! ### 2. Basic Graph Properties: Cardinality, Neighborhoods, Degree, and Symmetries -/

/-- The vertex space `Fin n → ZMod q` has cardinality `q ^ n`. -/
theorem card_word (q n : ℕ) [NeZero q] :
    Fintype.card (Fin n → ZMod q) = q ^ n := by
  simp [ZMod.card]

/-- The graph `balancedHadamardGraph q ℓ n` has no self-loops. -/
theorem balancedHadamardGraph_loopless (q ℓ n : ℕ) (u : Fin n → ZMod q) :
    ¬ (balancedHadamardGraph q ℓ n).Adj u u :=
  (balancedHadamardGraph q ℓ n).loopless.irrefl u

/-- Adjacency in `balancedHadamardGraph q ℓ n` is symmetric. -/
theorem balancedHadamardGraph_symm (q ℓ n : ℕ) {u v : Fin n → ZMod q} :
    (balancedHadamardGraph q ℓ n).Adj u v ↔ (balancedHadamardGraph q ℓ n).Adj v u :=
  (balancedHadamardGraph q ℓ n).adj_comm u v

/-- For `2 ≤ q` and `1 ≤ ℓ`, the neighbor set of `u` in `balancedHadamardGraph q ℓ n` is the
translate `(u + ·) '' balancedShifts q ℓ n`. -/
theorem neighborSet_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (u : Fin n → ZMod q) :
    (balancedHadamardGraph q ℓ n).neighborSet u = (fun s ↦ u + s) '' balancedShifts q ℓ n := by
  ext v
  simp only [SimpleGraph.mem_neighborSet, balancedHadamardGraph_adj_iff hq hℓ, Set.mem_image,
    mem_balancedShifts_iff]
  exact ⟨fun h ↦ ⟨v - u, h, add_sub_cancel u v⟩, by rintro ⟨s, hs, rfl⟩; simpa using hs⟩

/-- For `2 ≤ q` and `1 ≤ ℓ`, the neighbor finset of `u` in `balancedHadamardGraph q ℓ n` is the
image of `balancedShiftsFinset q ℓ n` under translation by `u`. -/
theorem neighborFinset_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) [NeZero q]
    (u : Fin n → ZMod q) :
    (balancedHadamardGraph q ℓ n).neighborFinset u =
      (balancedShiftsFinset q ℓ n).image (fun s ↦ u + s) := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, balancedHadamardGraph_adj_iff hq hℓ, Finset.mem_image,
    mem_balancedShiftsFinset_iff]
  exact ⟨fun h ↦ ⟨v - u, h, add_sub_cancel u v⟩, by rintro ⟨s, hs, rfl⟩; simpa using hs⟩

/-- Fiber cardinality for words on a finite index type `ι` with prescribed letter counts on a
subset `s : Finset α`: the number of functions `w : ι → α` taking values in `s` with each `c ∈ s`
occurring `r c` times is `Nat.multinomial s r` whenever `∑ c ∈ s, r c = Fintype.card ι`. -/
private lemma card_fun_of_count_eq_on {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (r : α → ℕ),
      ∑ c ∈ s, r c = Fintype.card ι →
      #{w : ι → α | (∀ j, w j ∈ s) ∧ ∀ c ∈ s, #{j : ι | w j = c} = r c} =
        Nat.multinomial s r := by
  induction s using Finset.cons_induction with
  | empty =>
    intro ι _ _ r hr
    simp only [Finset.sum_empty] at hr
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hr.symm
    rw [Nat.multinomial_empty]
    refine Finset.card_eq_one.mpr ⟨isEmptyElim, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, and_self, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim w isEmptyElim
  | cons a s ha ih =>
    intro ι _ _ r hr
    rw [Finset.sum_cons] at hr
    let S : Finset (ι → α) :=
      {w : ι → α | (∀ j, w j ∈ s.cons a ha) ∧ ∀ c ∈ s.cons a ha, #{j : ι | w j = c} = r c}
    let fiberA : (ι → α) → Finset ι := fun w ↦ {j : ι | w j = a}
    have hmaps : ∀ w ∈ S, fiberA w ∈ (Finset.univ : Finset ι).powersetCard (r a) := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hw.2 a (Finset.mem_cons_self a s)⟩
    have hdecomp :
        S.card = ∑ A ∈ (Finset.univ : Finset ι).powersetCard (r a),
          #{w ∈ S | fiberA w = A} :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hfiber : ∀ A ∈ (Finset.univ : Finset ι).powersetCard (r a),
        #{w ∈ S | fiberA w = A} = Nat.multinomial s r := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      let ι' := {j : ι // j ∉ A}
      have hcard_ι' : ∑ c ∈ s, r c = Fintype.card ι' := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, ← hr, hA.2, Nat.add_sub_cancel_left]
      let S' : Finset (ι' → α) :=
        {w' : ι' → α | (∀ j', w' j' ∈ s) ∧ ∀ c ∈ s, #{j' : ι' | w' j' = c} = r c}
      rw [← ih r hcard_ι']
      refine Finset.card_bij' (fun w _ ↦ fun (j' : ι') ↦ w j'.1)
        (fun w' _ ↦ fun x ↦ if hx : x ∉ A then w' ⟨x, hx⟩ else a) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [S, fiberA, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨fun j' ↦ ?_, fun c hc ↦ ?_⟩
        · have hmem := hw.1.1 j'.1
          have hne : w j'.1 ≠ a := by
            have hjnot : j'.1 ∉ fiberA w := hw.2.symm ▸ j'.2
            simpa [fiberA] using hjnot
          simpa [Finset.mem_cons, hne] using hmem
        · have hca : c ≠ a := fun hEq ↦ ha (hEq ▸ hc)
          have hbij : #{j' : ι' | w j'.1 = c} = #{x : ι | w x = c} := by
            refine Finset.card_bij (fun j' _ ↦ j'.1) ?_ ?_ ?_
            · intro j' hj'
              simpa using hj'
            · intro j₁ _ j₂ _ hEq
              exact Subtype.ext hEq
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have hxnot : x ∉ A := by
                rw [← hw.2]
                simp [hx, hca]
              exact ⟨⟨x, hxnot⟩, by simp [hx], rfl⟩
          rw [hbij]
          exact hw.1.2 c (Finset.mem_cons_of_mem hc)
      · intro w' hw'
        simp only [S, fiberA, Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
        have hfiber_eq :
            ({x : ι | (if hx : x ∉ A then w' ⟨x, hx⟩ else a) = a} : Finset ι) = A := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hx : x ∉ A
          · have hne : w' ⟨x, hx⟩ ≠ a := fun hEq ↦ ha (hEq ▸ hw'.1 ⟨x, hx⟩)
            simp [hx, hne]
          · rw [not_not] at hx
            simp [hx]
        refine ⟨⟨fun x ↦ ?_, fun c hc ↦ ?_⟩, hfiber_eq⟩
        · by_cases hx : x ∉ A
          · simp [hx, hw'.1 ⟨x, hx⟩]
          · simp [hx]
        · rw [Finset.mem_cons] at hc
          rcases hc with rfl | hc
          · rw [hfiber_eq, hA.2]
          · have hca : c ≠ a := fun hEq ↦ ha (hEq ▸ hc)
            rw [← hw'.2 c hc]
            refine Finset.card_bij (fun (x : ι) (hx : x ∈ ({x : ι |
                (if hx : x ∉ A then w' ⟨x, hx⟩ else a) = c} : Finset ι)) ↦
              ⟨x, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                intro hxA
                simp [hxA, hca.symm] at hx⟩) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              by_cases hxA : x ∉ A
              · simpa [hxA] using hx
              · exfalso
                simp [hxA, hca.symm] at hx
            · intro x₁ _ x₂ _ hEq
              exact congrArg Subtype.val hEq
            · intro j' hj'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
              exact ⟨j'.1, by simp [j'.2, hj'], Subtype.ext rfl⟩
      · intro w hw
        simp only [S, fiberA, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        ext x
        by_cases hx : x ∉ A
        · simp [hx]
        · rw [not_not] at hx
          have hwx : w x = a := by
            rw [← hw.2] at hx
            simpa [fiberA] using hx
          simp [hx, hwx]
      · intro w' _
        ext ⟨x, hx⟩
        simp [hx]
    change S.card = Nat.multinomial (s.cons a ha) r
    rw [hdecomp, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul, Nat.multinomial_cons, hr]

/-- For any residue composition `r : ZMod q → ℕ` with `∑ c, r c = n`, the number of words
`w : Fin n → ZMod q` having `letterCount w c = r c` for every `c : ZMod q` equals the multinomial
coefficient `Nat.multinomial Finset.univ r`. -/
theorem card_words_of_letterCount_eq {q n : ℕ} [NeZero q] (r : ZMod q → ℕ)
    (hr : ∑ c : ZMod q, r c = n) :
    #{w : Fin n → ZMod q | ∀ c : ZMod q, letterCount w c = r c} =
      Nat.multinomial Finset.univ r := by
  rw [← card_fun_of_count_eq_on (Finset.univ : Finset (ZMod q)) (ι := Fin n) r
    (by simpa using hr)]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [letterCount_def]

/-- When `n = q * ℓ`, the cardinality of `balancedShiftsFinset q ℓ n` equals
`balancedDegree q ℓ n = n! / (ℓ!)^q`. -/
theorem card_balancedShiftsFinset {q ℓ n : ℕ} [NeZero q] (hn : n = q * ℓ) :
    (balancedShiftsFinset q ℓ n).card = balancedDegree q ℓ n := by
  rw [← balancedDegree_eq_multinomial hn,
    ← card_words_of_letterCount_eq (n := n) (fun _ : ZMod q ↦ ℓ) (by simp [ZMod.card, hn])]
  congr 1
  ext w
  simp only [balancedShiftsFinset_def, Finset.mem_filter, Finset.mem_univ, true_and,
    isBalancedShift_iff]

/-- For `2 ≤ q`, `1 ≤ ℓ`, and `n = q * ℓ`, the balanced Hadamard graph
`balancedHadamardGraph q ℓ n` is regular of degree `balancedDegree q ℓ n`. -/
theorem isRegularOfDegree_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] :
    (balancedHadamardGraph q ℓ n).IsRegularOfDegree (balancedDegree q ℓ n) := by
  intro u
  rw [SimpleGraph.degree, neighborFinset_balancedHadamardGraph hq hℓ u,
    Finset.card_image_of_injective _ (add_right_injective u), card_balancedShiftsFinset hn]

/-- Translation on words `u ↦ u + t` as a bijection of `Fin n → ZMod q`. -/
def translationEquiv {q n : ℕ} (t : Fin n → ZMod q) :
    (Fin n → ZMod q) ≃ (Fin n → ZMod q) :=
  Equiv.addRight t

/-- Evaluation of `translationEquiv`. -/
@[simp]
theorem translationEquiv_apply {q n : ℕ} (t u : Fin n → ZMod q) :
    translationEquiv t u = u + t :=
  rfl

/-- Translation by any word `t : Fin n → ZMod q` is a graph automorphism of
`balancedHadamardGraph q ℓ n`. -/
def translationIso (q ℓ n : ℕ) (t : Fin n → ZMod q) :
    balancedHadamardGraph q ℓ n ≃g balancedHadamardGraph q ℓ n where
  toEquiv := translationEquiv t
  map_rel_iff' := by
    intro u v
    simp only [balancedHadamardGraph, translationEquiv_apply, ne_eq, add_left_inj,
      add_sub_add_right_eq_sub]

/-- Evaluation of `translationIso`. -/
@[simp]
theorem translationIso_apply (q ℓ n : ℕ) (t u : Fin n → ZMod q) :
    translationIso q ℓ n t u = u + t :=
  rfl

/-- Vertex-transitivity of `balancedHadamardGraph q ℓ n`: for any two vertices `u, v`, translation
by `v - u` is a graph automorphism sending `u` to `v`. -/
theorem exists_translationIso_apply_eq (q ℓ n : ℕ) (u v : Fin n → ZMod q) :
    ∃ φ : balancedHadamardGraph q ℓ n ≃g balancedHadamardGraph q ℓ n, φ u = v :=
  ⟨translationIso q ℓ n (v - u), add_sub_cancel u v⟩

/-- Coordinate-permutation action `(π u)_j = u_{π⁻¹(j)}` of `π : Equiv.Perm (Fin n)` on words
`u : Fin n → ZMod q`. -/
def coordPermAction {q n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n → ZMod q) : Fin n → ZMod q :=
  fun j ↦ u (π⁻¹ j)

/-- Coordinate evaluation of `coordPermAction`. -/
@[simp]
theorem coordPermAction_apply {q n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n → ZMod q)
    (j : Fin n) :
    coordPermAction π u j = u (π⁻¹ j) :=
  rfl

/-- The identity permutation acts trivially on words. -/
@[simp]
theorem coordPermAction_one {q n : ℕ} (u : Fin n → ZMod q) :
    coordPermAction 1 u = u :=
  rfl

/-- Composition compatibility `coordPermAction (π * σ) u = coordPermAction π (coordPermAction σ u)`
for coordinate permutations. -/
theorem coordPermAction_mul {q n : ℕ} (π σ : Equiv.Perm (Fin n)) (u : Fin n → ZMod q) :
    coordPermAction (π * σ) u = coordPermAction π (coordPermAction σ u) := by
  ext j
  simp [coordPermAction]

/-- Coordinate permutation distributes over word addition. -/
@[simp]
theorem coordPermAction_add {q n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n → ZMod q) :
    coordPermAction π (u + v) = coordPermAction π u + coordPermAction π v :=
  rfl

/-- Coordinate permutation distributes over word subtraction. -/
@[simp]
theorem coordPermAction_sub {q n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n → ZMod q) :
    coordPermAction π (u - v) = coordPermAction π u - coordPermAction π v :=
  rfl

/-- Permuting coordinates preserves `letterCount` for every residue `c : ZMod q`. -/
@[simp]
theorem letterCount_coordPermAction {q n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n → ZMod q)
    (c : ZMod q) :
    letterCount (coordPermAction π s) c = letterCount s c := by
  rw [letterCount_def, letterCount_def]
  refine Finset.card_bij (fun j _ ↦ π⁻¹ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj
  · intro j₁ _ j₂ _ hEq
    exact π⁻¹.injective hEq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨π j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using hj

/-- Permuting coordinates preserves `IsBalancedShift`. -/
theorem isBalancedShift_coordPermAction_iff {q ℓ n : ℕ} (π : Equiv.Perm (Fin n))
    {s : Fin n → ZMod q} :
    IsBalancedShift q ℓ n (coordPermAction π s) ↔ IsBalancedShift q ℓ n s := by
  simp [IsBalancedShift]

/-- Coordinate permutation `u ↦ coordPermAction π u` as a graph automorphism of
`balancedHadamardGraph q ℓ n`. -/
def coordPermIso (q ℓ n : ℕ) (π : Equiv.Perm (Fin n)) :
    balancedHadamardGraph q ℓ n ≃g balancedHadamardGraph q ℓ n where
  toEquiv :=
    { toFun := coordPermAction π
      invFun := coordPermAction π⁻¹
      left_inv := fun u ↦ by simp [← coordPermAction_mul]
      right_inv := fun u ↦ by simp [← coordPermAction_mul] }
  map_rel_iff' := by
    intro u v
    simp only [balancedHadamardGraph, Equiv.coe_fn_mk, ne_eq, ← coordPermAction_sub,
      isBalancedShift_coordPermAction_iff, and_congr_left_iff]
    refine fun _ ↦ ⟨fun h hEq ↦ h (congrArg (coordPermAction π) hEq), fun h hEq ↦ h ?_⟩
    simpa [← coordPermAction_mul] using congrArg (coordPermAction π⁻¹) hEq

/-- Evaluation of `coordPermIso`. -/
@[simp]
theorem coordPermIso_apply (q ℓ n : ℕ) (π : Equiv.Perm (Fin n)) (u : Fin n → ZMod q) :
    coordPermIso q ℓ n π u = coordPermAction π u :=
  rfl

/-! ### 3. Odd-Parity Bipartition -/

/-- The canonical representative $\sigma(x) \in \{0, \ldots, q - 1\}$ of the coordinate sum
$\sum_j x_j \pmod q$. -/
def coordSumRep {q n : ℕ} (x : Fin n → ZMod q) : ℕ :=
  (∑ j : Fin n, x j).val

/-- Definitional expansion of `coordSumRep`. -/
theorem coordSumRep_def {q n : ℕ} (x : Fin n → ZMod q) :
    coordSumRep x = (∑ j : Fin n, x j).val :=
  rfl

/-- The binary bipartition class label $b(x) \in \{0, 1\}$, equal to `0` when
`coordSumRep x < q / 2` and `1` otherwise. -/
def oddBipartitionLabel {q n : ℕ} (x : Fin n → ZMod q) : ℕ :=
  if coordSumRep x < q / 2 then 0 else 1

/-- Definitional expansion of `oddBipartitionLabel`. -/
theorem oddBipartitionLabel_def {q n : ℕ} (x : Fin n → ZMod q) :
    oddBipartitionLabel x = if coordSumRep x < q / 2 then 0 else 1 :=
  rfl

/-- Every word `x` has `oddBipartitionLabel x = 0` or `oddBipartitionLabel x = 1`. -/
theorem oddBipartitionLabel_eq_zero_or_one {q n : ℕ} (x : Fin n → ZMod q) :
    oddBipartitionLabel x = 0 ∨ oddBipartitionLabel x = 1 := by
  unfold oddBipartitionLabel
  split_ifs <;> simp

/-- For any balanced shift `s`, the sum of its coordinates in `ZMod q` equals
`∑ c : ZMod q, ℓ • c`. -/
private lemma sum_coords_of_isBalancedShift {q ℓ n : ℕ} [NeZero q] {s : Fin n → ZMod q}
    (hs : IsBalancedShift q ℓ n s) :
    ∑ j : Fin n, s j = ∑ c : ZMod q, ℓ • c := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := Finset.univ)
    (fun j _ ↦ Finset.mem_univ (s j))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = c), s j =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = c), c :=
    Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
  rw [hcongr, Finset.sum_const, ← letterCount_def, hs c]

/-- The sum of all elements of `ZMod q` equals the cast of `∑ k ∈ Finset.range q, k`. -/
private lemma sum_univ_zmod_eq_natCast_sum_range (q : ℕ) [NeZero q] :
    (∑ c : ZMod q, c) = ((∑ k ∈ Finset.range q, k : ℕ) : ZMod q) := by
  rw [Nat.cast_sum]
  refine Finset.sum_bij (fun (c : ZMod q) _ ↦ c.val) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_range.mpr (ZMod.val_lt c)
  · intro c₁ _ c₂ _ hEq
    exact ZMod.val_injective q hEq
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨(k : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt hk⟩
  · intro c _
    exact (ZMod.natCast_zmod_val c).symm

/-- In the odd-parity regime `Odd ((q - 1) * ℓ)` with `2 ≤ q`, every balanced shift
`s : Fin n → ZMod q` has coordinate sum representative `(∑ j, s j).val = q / 2`. -/
theorem sum_balancedShift_eq_half_of_odd {q ℓ n : ℕ} (hq : 2 ≤ q) (hodd : Odd ((q - 1) * ℓ))
    {s : Fin n → ZMod q} (hs : IsBalancedShift q ℓ n s) :
    (∑ j : Fin n, s j).val = q / 2 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hodd_qm1, _⟩ := Nat.odd_mul.mp hodd
  obtain ⟨m, hm⟩ := hodd_qm1
  have hq_even : 2 * (q / 2) = q := by omega
  have hsum_range : ∑ k ∈ Finset.range q, k = (q / 2) * (q - 1) := by
    have h2 : (∑ k ∈ Finset.range q, k) * 2 = q * (q - 1) := Finset.sum_range_id_mul_two q
    calc ∑ k ∈ Finset.range q, k
      _ = ((∑ k ∈ Finset.range q, k) * 2) / 2 := (Nat.mul_div_cancel _ two_pos).symm
      _ = ((2 * (q / 2)) * (q - 1)) / 2 := by rw [h2, hq_even]
      _ = (2 * ((q / 2) * (q - 1))) / 2 := by rw [mul_assoc]
      _ = (q / 2) * (q - 1) := Nat.mul_div_cancel_left _ two_pos
  obtain ⟨k, hk⟩ := hodd
  have hnat : ℓ * (∑ i ∈ Finset.range q, i) = q * k + q / 2 := by
    calc ℓ * (∑ i ∈ Finset.range q, i)
      _ = (q / 2) * ((q - 1) * ℓ) := by rw [hsum_range]; ring
      _ = (q / 2) * (2 * k + 1) := by rw [hk]
      _ = (2 * (q / 2)) * k + q / 2 := by ring
      _ = q * k + q / 2 := by rw [hq_even]
  have hzmod : (∑ j : Fin n, s j) = ((q / 2 : ℕ) : ZMod q) := by
    rw [sum_coords_of_isBalancedShift hs, ← Finset.smul_sum,
      sum_univ_zmod_eq_natCast_sum_range, nsmul_eq_mul, ← Nat.cast_mul, hnat]
    push_cast
    simp
  rw [hzmod]
  exact ZMod.val_natCast_of_lt (by omega)

/-- In the odd-parity regime `Odd ((q - 1) * ℓ)`, every edge `{u, v}` of
`balancedHadamardGraph q ℓ n` flips the bipartition label:
`oddBipartitionLabel v = 1 - oddBipartitionLabel u`. -/
theorem oddBipartitionLabel_eq_one_sub_of_adj {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hodd : Odd ((q - 1) * ℓ)) {u v : Fin n → ZMod q}
    (huv : (balancedHadamardGraph q ℓ n).Adj u v) :
    oddBipartitionLabel v = 1 - oddBipartitionLabel u := by
  have : NeZero q := ⟨by omega⟩
  have hs : IsBalancedShift q ℓ n (v - u) := (balancedHadamardGraph_adj_iff hq hℓ).mp huv
  have hsum_s : (∑ j : Fin n, (v - u) j).val = q / 2 :=
    sum_balancedShift_eq_half_of_odd hq hodd hs
  obtain ⟨hodd_qm1, _⟩ := Nat.odd_mul.mp hodd
  obtain ⟨m, hm⟩ := hodd_qm1
  have hq_even : 2 * (q / 2) = q := by omega
  have hv_sum : (∑ j : Fin n, v j) = (∑ j : Fin n, u j) + ∑ j : Fin n, (v - u) j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (add_sub_cancel (u j) (v j)).symm
  have hval_v : coordSumRep v = (coordSumRep u + q / 2) % q := by
    rw [coordSumRep_def, hv_sum, ZMod.val_add, coordSumRep_def, hsum_s]
  have hu_lt : coordSumRep u < q := ZMod.val_lt _
  unfold oddBipartitionLabel
  by_cases hu : coordSumRep u < q / 2
  · have hmod : (coordSumRep u + q / 2) % q = coordSumRep u + q / 2 :=
      Nat.mod_eq_of_lt (by omega)
    have hv : ¬ coordSumRep v < q / 2 := by omega
    simp [hu, hv]
  · have hmod : (coordSumRep u + q / 2) % q = coordSumRep u - q / 2 := by
      have h1 : coordSumRep u + q / 2 = (coordSumRep u - q / 2) + q := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hv : coordSumRep v < q / 2 := by omega
    simp [hu, hv]

/-- In the odd-parity regime `Odd ((q - 1) * ℓ)`, the sets `{x | oddBipartitionLabel x = 0}` and
`{x | oddBipartitionLabel x = 1}` form a bipartition of `balancedHadamardGraph q ℓ n`: they are
disjoint, cover `Set.univ`, and every edge has one endpoint in each class. -/
theorem oddBipartition_isBipartition {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hodd : Odd ((q - 1) * ℓ)) :
    Disjoint {x : Fin n → ZMod q | oddBipartitionLabel x = 0}
      {x : Fin n → ZMod q | oddBipartitionLabel x = 1} ∧
    {x : Fin n → ZMod q | oddBipartitionLabel x = 0} ∪
      {x : Fin n → ZMod q | oddBipartitionLabel x = 1} = Set.univ ∧
    ∀ {u v : Fin n → ZMod q}, (balancedHadamardGraph q ℓ n).Adj u v →
      (oddBipartitionLabel u = 0 ∧ oddBipartitionLabel v = 1) ∨
      (oddBipartitionLabel u = 1 ∧ oddBipartitionLabel v = 0) := by
  refine ⟨Set.disjoint_left.mpr fun x h0 h1 ↦ by simp_all,
    Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ oddBipartitionLabel_eq_zero_or_one x⟩,
    fun {u v} huv ↦ ?_⟩
  have hflip := oddBipartitionLabel_eq_one_sub_of_adj hq hℓ hodd huv
  rcases oddBipartitionLabel_eq_zero_or_one u with hu0 | hu1
  · exact Or.inl ⟨hu0, by omega⟩
  · exact Or.inr ⟨hu1, by omega⟩

/-- In the odd-parity regime `Odd ((q - 1) * ℓ)`, `balancedHadamardGraph q ℓ n` is 2-colorable. -/
theorem balancedHadamardGraph_colorable_two_of_odd {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hodd : Odd ((q - 1) * ℓ)) :
    (balancedHadamardGraph q ℓ n).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ ⟨oddBipartitionLabel x, by
      rcases oddBipartitionLabel_eq_zero_or_one x with h | h <;> omega⟩) ?_⟩
  intro u v huv hEq
  have hval : oddBipartitionLabel u = oddBipartitionLabel v := congrArg Fin.val hEq
  have hflip := oddBipartitionLabel_eq_one_sub_of_adj hq hℓ hodd huv
  rcases oddBipartitionLabel_eq_zero_or_one u with h | h <;> omega

/-! ### 4. Worked Examples (`ex:balanced-promise`, `ex:shift-neighborhood`) -/

section Examples

/-- Alice's word $u = (0, 0, 0, 1, 1, 1, 1, 1) \in \mathbb{Z}_4^8$ from the balanced-difference
example. -/
def example1_u : Fin 8 → ZMod 4 :=
  ![0, 0, 0, 1, 1, 1, 1, 1]

/-- Candidate word $v = (0, 1, 3, 3, 2, 1, 3, 0) \in \mathbb{Z}_4^8$ from the balanced-difference
example. -/
def example1_v : Fin 8 → ZMod 4 :=
  ![0, 1, 3, 3, 2, 1, 3, 0]

/-- Coordinatewise difference $v - u = (0, 1, 3, 2, 1, 0, 2, 3) \in \mathbb{Z}_4^8$. -/
theorem example1_sub :
    example1_v - example1_u = ![0, 1, 3, 2, 1, 0, 2, 3] := by
  decide

/-- The difference `example1_v - example1_u` is a balanced shift for `(q, ℓ, n) = (4, 2, 8)`. -/
theorem isBalancedShift_example1 :
    IsBalancedShift 4 2 8 (example1_v - example1_u) := by
  decide

/-- The words `example1_u` and `example1_v` are adjacent in `balancedHadamardGraph 4 2 8`. -/
theorem adj_example1 :
    (balancedHadamardGraph 4 2 8).Adj example1_u example1_v := by
  decide

/-- For `(q, ℓ, n) = (2, 1, 2)`, the balanced shifts are `![0, 1]` and `![1, 0]`. -/
theorem balancedShiftsFinset_two_one_two :
    balancedShiftsFinset 2 1 2 = {![0, 1], ![1, 0]} := by
  decide

/-- In `balancedHadamardGraph 2 1 2`, the neighbors of `![0, 1]` are `![0, 0]` and `![1, 1]`. -/
theorem neighborFinset_two_one_two :
    (balancedHadamardGraph 2 1 2).neighborFinset ![0, 1] = {![0, 0], ![1, 1]} := by
  decide

/-- In `balancedHadamardGraph 2 1 2`, the words `![0, 1]` and `![1, 0]` are not adjacent because
their difference `![1, 1]` is not balanced. -/
theorem not_adj_two_one_two :
    ¬ (balancedHadamardGraph 2 1 2).Adj ![0, 1] ![1, 0] := by
  decide

end Examples

end Papers.arxiv_2609_15757
