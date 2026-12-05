module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanay Bhattacharjee, Ameya Panse, Jayalal
   Sarma, "A Hierarchy of Tinhofer Graphs: Separations and Membership Testing",
   arXiv:2605.19702, https://arxiv.org/abs/2605.19702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19702.SeparationGadget

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Strict Separation of the $k$-Tinhofer Hierarchy (`Lemma 4.2` Repair and `Theorem 1.3`)

Proves the lower-bound half of the symmetric Section 4 repair (`isKTinhofer_symSec4Graph`),
establishes `Theorem 1.3` (`introthmseparation`), and deduces the all-$k$ refutation of
`Theorem 1.2` (`not_introthmcharacterizationirtree`) for Bhattacharjee, Panse, and Sarma
(`arXiv:2605.19702`) under standard Lean axioms:

1. **Refinability (`1`-Tinhoferness) of `twoCFIGraph a b`**: `isKTinhofer_one_twoCFIGraph` and the
   $k = 1$ base case of `Lemma 4.2` (`isKTinhofer_one_sec4Graph_one`,
   `not_isKTinhofer_two_sec4Graph_one`).
2. **Symmetric `Lemma 4.2` repair (`isKTinhofer_symSec4Graph`)**: for every $k \ge 1$,
   `symSec4Graph k = twoCFIGraph k k` is $k$-Tinhofer (while `not_isKTinhofer_succ_symSec4Graph`
   in `SeparationGadget.lean` shows it is not $(k + 1)$-Tinhofer).
3. **`Theorem 1.3` (`theo:introthmseparation`, `k-tinhofer.tex:172-175`)**: for every $k \ge 0$,
   `hierarchySeparator k` is a finite vertex-colored graph that is $k$-Tinhofer and not
   $(k + 1)$-Tinhofer.
4. **All-$k$ refutation of `Theorem 1.2` (`not_introthmcharacterizationirtree`)**: for every
   $k \ge 0$, `hierarchySeparator k` has $\ge k + 1$ vertices and satisfies the existential IR-tree
   quotient condition for every isomorphic graph $H$ and every isomorphism-invariant cell selector,
   yet fails to be $(k + 1)$-Tinhofer.
-/

public section

namespace Papers.arxiv_2605_19702

open PaperLib
open scoped CharTwo

/-! ### 1. Lower Bounds: `symSec4Graph k` is $k$-Tinhofer for Every $k \ge 1$ -/

section LowerBounds

private def singleFlip {a b : ℕ} (p q : TwoCFIPairIdx a b) : ZMod 2 :=
  if q = p then 1 else 0

private lemma singleFlip_of_ne {a b : ℕ} {p q : TwoCFIPairIdx a b} (h : q ≠ p) :
    singleFlip p q = 0 := by
  simp [singleFlip, h]

private lemma sum_leftPairIdx_single {a b : ℕ} (p : TwoCFIPairIdx a b) :
    (∑ idx : Fin 2 ⊕ Fin a, singleFlip p (leftPairIdx idx)) =
      match p with
      | .inl _ => 1
      | .inr (.inl _) => 1
      | .inr (.inr _) => 0 := by
  rw [Fintype.sum_sum_type]
  simp only [leftPairIdx_inl, leftPairIdx_inr]
  rcases p with s | (i | j)
  · have h1 : (∑ t : Fin 2, singleFlip (.inl s : TwoCFIPairIdx a b) (.inl t)) = 1 := by
      simp [singleFlip]
    have h2 : (∑ t : Fin a, singleFlip (.inl s : TwoCFIPairIdx a b) (.inr (.inl t))) = 0 := by
      simp [singleFlip]
    rw [h1, h2, add_zero]
  · have h1 : (∑ t : Fin 2, singleFlip (.inr (.inl i) : TwoCFIPairIdx a b) (.inl t)) = 0 := by
      simp [singleFlip]
    have h2 : (∑ t : Fin a, singleFlip (.inr (.inl i) : TwoCFIPairIdx a b) (.inr (.inl t))) =
        1 := by
      simp [singleFlip]
    rw [h1, h2, zero_add]
  · have h1 : (∑ t : Fin 2, singleFlip (.inr (.inr j) : TwoCFIPairIdx a b) (.inl t)) = 0 := by
      simp [singleFlip]
    have h2 : (∑ t : Fin a, singleFlip (.inr (.inr j) : TwoCFIPairIdx a b) (.inr (.inl t))) =
        0 := by
      simp [singleFlip]
    rw [h1, h2, add_zero]

private lemma sum_rightPairIdx_single {a b : ℕ} (p : TwoCFIPairIdx a b) :
    (∑ idx : Fin 2 ⊕ Fin b, singleFlip p (rightPairIdx idx)) =
      match p with
      | .inl _ => 1
      | .inr (.inl _) => 0
      | .inr (.inr _) => 1 := by
  rw [Fintype.sum_sum_type]
  simp only [rightPairIdx_inl, rightPairIdx_inr]
  rcases p with s | (i | j)
  · have h1 : (∑ t : Fin 2, singleFlip (.inl s : TwoCFIPairIdx a b) (.inl t)) = 1 := by
      simp [singleFlip]
    have h2 : (∑ t : Fin b, singleFlip (.inl s : TwoCFIPairIdx a b) (.inr (.inr t))) = 0 := by
      simp [singleFlip]
    rw [h1, h2, add_zero]
  · have h1 : (∑ t : Fin 2, singleFlip (.inr (.inl i) : TwoCFIPairIdx a b) (.inl t)) = 0 := by
      simp [singleFlip]
    have h2 : (∑ t : Fin b, singleFlip (.inr (.inl i) : TwoCFIPairIdx a b) (.inr (.inr t))) =
        0 := by
      simp [singleFlip]
    rw [h1, h2, add_zero]
  · have h1 : (∑ t : Fin 2, singleFlip (.inr (.inr j) : TwoCFIPairIdx a b) (.inl t)) = 0 := by
      simp [singleFlip]
    have h2 : (∑ t : Fin b, singleFlip (.inr (.inr j) : TwoCFIPairIdx a b) (.inr (.inr t))) =
        1 := by
      simp [singleFlip]
    rw [h1, h2, zero_add]

private lemma not_PS_pair_of_mem {a b : ℕ} {S : Finset (TwoCFIVertex a b)}
    {p : TwoCFIPairIdx a b} {bit : ZMod 2} (hmem : TwoCFIVertex.pair p bit ∈ S) :
    ¬ (twoCFIGraph a b).stablePartitionAfter S (.pair p 0) (.pair p 1) := by
  intro hPS
  have hinit := (twoCFIGraph a b).graph.ker_stableColoring_le hPS
  rcases zmod2_eq_zero_or_one bit with rfl | rfl
  · have heq := PaperLib.SimpleGraph.eq_of_ker_individualizeSet_of_mem hmem hinit
    cases heq
  · have heq := PaperLib.SimpleGraph.eq_of_ker_individualizeSet_of_mem hmem
      ((Setoid.ker _).symm hinit)
    cases heq

private lemma not_PS_leftPair_of_leftMid_mem {a b : ℕ} {S : Finset (TwoCFIVertex a b)}
    {x₀ : EvenBitVec (Fin 2 ⊕ Fin a)} (hx₀ : TwoCFIVertex.leftMid x₀ ∈ S)
    (idx : Fin 2 ⊕ Fin a) :
    ¬ (twoCFIGraph a b).stablePartitionAfter S
        (.pair (leftPairIdx idx) 0) (.pair (leftPairIdx idx) 1) := by
  intro hPS
  let χ_S := PaperLib.SimpleGraph.individualizeSet (twoCFIGraph a b).color (S : Set _)
  let c_stab := (twoCFIGraph a b).graph.stableColoring χ_S
  have hmult :
      ((twoCFIGraph a b).graph.neighborFinset (.pair (leftPairIdx idx) 0)).val.map c_stab =
        ((twoCFIGraph a b).graph.neighborFinset (.pair (leftPairIdx idx) 1)).val.map c_stab :=
    ((twoCFIGraph a b).graph.isEquitable_iff.mp
      (twoCFIGraph a b).graph.isEquitable_stableColoring) hPS
  have hmem_iff : ∀ bit : ZMod 2,
      c_stab (.leftMid x₀) ∈
        (((twoCFIGraph a b).graph.neighborFinset (.pair (leftPairIdx idx) bit)).val.map c_stab) ↔
        x₀.1 idx = bit := by
    intro bit
    simp only [Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, hadj, hcw⟩
      have hinit : Setoid.ker χ_S (.leftMid x₀) w :=
        (twoCFIGraph a b).graph.ker_stableColoring_le hcw.symm
      have hw : .leftMid x₀ = w :=
        PaperLib.SimpleGraph.eq_of_ker_individualizeSet_of_mem hx₀ hinit
      subst hw
      obtain ⟨idx', hidx', hbit⟩ := hadj
      cases leftPairIdx_injective hidx'
      exact hbit
    · intro hbit
      exact ⟨.leftMid x₀, ⟨idx, rfl, hbit⟩, rfl⟩
  have h01 : x₀.1 idx = 0 ↔ x₀.1 idx = 1 := by
    rw [← hmem_iff 0, hmult, hmem_iff 1]
  rcases zmod2_eq_zero_or_one (x₀.1 idx) with hb | hb <;> rw [hb] at h01 <;> simp at h01

private lemma not_PS_rightPair_of_rightMid_mem {a b : ℕ} {S : Finset (TwoCFIVertex a b)}
    {y₀ : EvenBitVec (Fin 2 ⊕ Fin b)} (hy₀ : TwoCFIVertex.rightMid y₀ ∈ S)
    (idx : Fin 2 ⊕ Fin b) :
    ¬ (twoCFIGraph a b).stablePartitionAfter S
        (.pair (rightPairIdx idx) 0) (.pair (rightPairIdx idx) 1) := by
  intro hPS
  let χ_S := PaperLib.SimpleGraph.individualizeSet (twoCFIGraph a b).color (S : Set _)
  let c_stab := (twoCFIGraph a b).graph.stableColoring χ_S
  have hmult :
      ((twoCFIGraph a b).graph.neighborFinset (.pair (rightPairIdx idx) 0)).val.map c_stab =
        ((twoCFIGraph a b).graph.neighborFinset (.pair (rightPairIdx idx) 1)).val.map c_stab :=
    ((twoCFIGraph a b).graph.isEquitable_iff.mp
      (twoCFIGraph a b).graph.isEquitable_stableColoring) hPS
  have hmem_iff : ∀ bit : ZMod 2,
      c_stab (.rightMid y₀) ∈
        (((twoCFIGraph a b).graph.neighborFinset (.pair (rightPairIdx idx) bit)).val.map c_stab) ↔
        y₀.1 idx = bit := by
    intro bit
    simp only [Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, hadj, hcw⟩
      have hinit : Setoid.ker χ_S (.rightMid y₀) w :=
        (twoCFIGraph a b).graph.ker_stableColoring_le hcw.symm
      have hw : .rightMid y₀ = w :=
        PaperLib.SimpleGraph.eq_of_ker_individualizeSet_of_mem hy₀ hinit
      subst hw
      obtain ⟨idx', hidx', hbit⟩ := hadj
      cases rightPairIdx_injective hidx'
      exact hbit
    · intro hbit
      exact ⟨.rightMid y₀, ⟨idx, rfl, hbit⟩, rfl⟩
  have h01 : y₀.1 idx = 0 ↔ y₀.1 idx = 1 := by
    rw [← hmem_iff 0, hmult, hmem_iff 1]
  rcases zmod2_eq_zero_or_one (y₀.1 idx) with hb | hb <;> rw [hb] at h01 <;> simp at h01

private lemma leftMid_coord_eq_of_PS_of_split {a b : ℕ} {S : Finset (TwoCFIVertex a b)}
    {x₁ x₂ : EvenBitVec (Fin 2 ⊕ Fin a)} {idx : Fin 2 ⊕ Fin a}
    (hPS : (twoCFIGraph a b).stablePartitionAfter S (.leftMid x₁) (.leftMid x₂))
    (hsplit : ¬ (twoCFIGraph a b).stablePartitionAfter S
      (.pair (leftPairIdx idx) 0) (.pair (leftPairIdx idx) 1)) :
    x₁.1 idx = x₂.1 idx := by
  by_contra hne
  let χ_S := PaperLib.SimpleGraph.individualizeSet (twoCFIGraph a b).color (S : Set _)
  let c_stab := (twoCFIGraph a b).graph.stableColoring χ_S
  have heq_mult :
      ((twoCFIGraph a b).graph.neighborFinset (.leftMid x₁)).val.map c_stab =
        ((twoCFIGraph a b).graph.neighborFinset (.leftMid x₂)).val.map c_stab :=
    ((twoCFIGraph a b).graph.isEquitable_iff.mp
      (twoCFIGraph a b).graph.isEquitable_stableColoring) hPS
  have hmem₁ : c_stab (.pair (leftPairIdx idx) (x₁.1 idx)) ∈
      ((twoCFIGraph a b).graph.neighborFinset (.leftMid x₁)).val.map c_stab := by
    refine Multiset.mem_map.mpr ⟨.pair (leftPairIdx idx) (x₁.1 idx), ?_, rfl⟩
    exact Finset.mem_val.mpr
      (((twoCFIGraph a b).graph.mem_neighborFinset _ _).mpr ⟨idx, rfl, rfl⟩)
  rw [heq_mult] at hmem₁
  obtain ⟨w, hw_nei, hw_col⟩ := Multiset.mem_map.mp hmem₁
  rw [Finset.mem_val, SimpleGraph.mem_neighborFinset] at hw_nei
  have hw_init : (twoCFIGraph a b).color w = .inl (leftPairIdx idx) :=
    (PaperLib.SimpleGraph.ker_individualizeSet_iff.mp
      ((twoCFIGraph a b).graph.ker_stableColoring_le hw_col)).2.2
  cases w with
  | leftMid _ | rightMid _ => simp at hw_init
  | pair p bit =>
    have hp : p = leftPairIdx idx := by simpa using hw_init
    subst hp
    obtain ⟨idx', hidx', hx₂bit⟩ := hw_nei
    cases leftPairIdx_injective hidx'
    subst hx₂bit
    have hPS_pair : (twoCFIGraph a b).stablePartitionAfter S
        (.pair (leftPairIdx idx) (x₂.1 idx)) (.pair (leftPairIdx idx) (x₁.1 idx)) := hw_col
    rcases zmod2_eq_zero_or_one (x₁.1 idx) with hx₁ | hx₁ <;>
      rcases zmod2_eq_zero_or_one (x₂.1 idx) with hx₂ | hx₂ <;>
      rw [hx₁, hx₂] at hne hPS_pair
    · exact (hne rfl).elim
    · exact hsplit ((twoCFIGraph a b).stablePartitionAfter S |>.symm hPS_pair)
    · exact hsplit hPS_pair
    · exact (hne rfl).elim

private lemma rightMid_coord_eq_of_PS_of_split {a b : ℕ} {S : Finset (TwoCFIVertex a b)}
    {y₁ y₂ : EvenBitVec (Fin 2 ⊕ Fin b)} {idx : Fin 2 ⊕ Fin b}
    (hPS : (twoCFIGraph a b).stablePartitionAfter S (.rightMid y₁) (.rightMid y₂))
    (hsplit : ¬ (twoCFIGraph a b).stablePartitionAfter S
      (.pair (rightPairIdx idx) 0) (.pair (rightPairIdx idx) 1)) :
    y₁.1 idx = y₂.1 idx := by
  by_contra hne
  let χ_S := PaperLib.SimpleGraph.individualizeSet (twoCFIGraph a b).color (S : Set _)
  let c_stab := (twoCFIGraph a b).graph.stableColoring χ_S
  have heq_mult :
      ((twoCFIGraph a b).graph.neighborFinset (.rightMid y₁)).val.map c_stab =
        ((twoCFIGraph a b).graph.neighborFinset (.rightMid y₂)).val.map c_stab :=
    ((twoCFIGraph a b).graph.isEquitable_iff.mp
      (twoCFIGraph a b).graph.isEquitable_stableColoring) hPS
  have hmem₁ : c_stab (.pair (rightPairIdx idx) (y₁.1 idx)) ∈
      ((twoCFIGraph a b).graph.neighborFinset (.rightMid y₁)).val.map c_stab := by
    refine Multiset.mem_map.mpr ⟨.pair (rightPairIdx idx) (y₁.1 idx), ?_, rfl⟩
    exact Finset.mem_val.mpr
      (((twoCFIGraph a b).graph.mem_neighborFinset _ _).mpr ⟨idx, rfl, rfl⟩)
  rw [heq_mult] at hmem₁
  obtain ⟨w, hw_nei, hw_col⟩ := Multiset.mem_map.mp hmem₁
  rw [Finset.mem_val, SimpleGraph.mem_neighborFinset] at hw_nei
  have hw_init : (twoCFIGraph a b).color w = .inl (rightPairIdx idx) :=
    (PaperLib.SimpleGraph.ker_individualizeSet_iff.mp
      ((twoCFIGraph a b).graph.ker_stableColoring_le hw_col)).2.2
  cases w with
  | leftMid _ | rightMid _ => simp at hw_init
  | pair p bit =>
    have hp : p = rightPairIdx idx := by simpa using hw_init
    subst hp
    obtain ⟨idx', hidx', hy₂bit⟩ := hw_nei
    cases rightPairIdx_injective hidx'
    subst hy₂bit
    have hPS_pair : (twoCFIGraph a b).stablePartitionAfter S
        (.pair (rightPairIdx idx) (y₂.1 idx)) (.pair (rightPairIdx idx) (y₁.1 idx)) := hw_col
    rcases zmod2_eq_zero_or_one (y₁.1 idx) with hy₁ | hy₁ <;>
      rcases zmod2_eq_zero_or_one (y₂.1 idx) with hy₂ | hy₂ <;>
      rw [hy₁, hy₂] at hne hPS_pair
    · exact (hne rfl).elim
    · exact hsplit ((twoCFIGraph a b).stablePartitionAfter S |>.symm hPS_pair)
    · exact hsplit hPS_pair
    · exact (hne rfl).elim

/-- Every graph `twoCFIGraph a b` is $1$-Tinhofer (refinable) for all $a \ge 1, b \ge 1$. -/
theorem isKTinhofer_one_twoCFIGraph {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (twoCFIGraph a b).IsKTinhofer 1 := by
  rw [introthmcharacterization (twoCFIGraph a b) 0]
  intro S hScard
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hScard)
  subst hS0
  refine le_antisymm (stabilizerOrbitSetoid_le_stablePartitionAfter _ _) fun u v huv => ?_
  have hcol : (twoCFIGraph a b).color u = (twoCFIGraph a b).color v :=
    (PaperLib.SimpleGraph.ker_individualizeSet_iff.mp
      ((twoCFIGraph a b).graph.ker_stableColoring_le huv)).2.2
  let i₀ : Fin a := ⟨0, ha⟩
  let j₀ : Fin b := ⟨0, hb⟩
  cases u with
  | pair p₁ b₁ =>
    cases v with
    | leftMid _ | rightMid _ => simp at hcol
    | pair p₂ b₂ =>
      have hp : p₁ = p₂ := by simpa using hcol
      subst hp
      by_cases hbb : b₁ = b₂
      · subst hbb; exact ((twoCFIGraph a b).stabilizerOrbitSetoid ∅).refl _
      · have hb₂ : b₂ = b₁ + 1 := zmod2_eq_or_add_one hbb
        subst hb₂
        rcases p₁ with s | (i | j)
        · let δ : TwoCFIPairIdx a b → ZMod 2 :=
            singleFlip (.inl s) + singleFlip (.inr (.inl i₀)) +
              singleFlip (.inr (.inr j₀))
          have hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0 := by
            simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
          have hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0 := by
            simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
          refine ⟨autOfFlip δ hL hR, by simp, ?_⟩
          rw [autOfFlip_pair]
          simp [δ, singleFlip]
        · let δ : TwoCFIPairIdx a b → ZMod 2 :=
            singleFlip (.inr (.inl i)) + singleFlip (.inl 0) +
              singleFlip (.inr (.inr j₀))
          have hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0 := by
            simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
          have hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0 := by
            simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
          refine ⟨autOfFlip δ hL hR, by simp, ?_⟩
          rw [autOfFlip_pair]
          simp [δ, singleFlip]
        · let δ : TwoCFIPairIdx a b → ZMod 2 :=
            singleFlip (.inr (.inr j)) + singleFlip (.inl 0) +
              singleFlip (.inr (.inl i₀))
          have hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0 := by
            simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
          have hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0 := by
            simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
          refine ⟨autOfFlip δ hL hR, by simp, ?_⟩
          rw [autOfFlip_pair]
          simp [δ, singleFlip]
  | leftMid x₁ =>
    cases v with
    | pair _ _ | rightMid _ => simp at hcol
    | leftMid x₂ =>
      let dL : Fin 2 ⊕ Fin a → ZMod 2 := fun idx => x₁.1 idx + x₂.1 idx
      let σ : ZMod 2 := dL (.inl 0) + dL (.inl 1)
      let δ : TwoCFIPairIdx a b → ZMod 2
        | .inl s => dL (.inl s)
        | .inr (.inl i) => dL (.inr i)
        | .inr (.inr j) => if j = j₀ then σ else 0
      have hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0 := by
        have h : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) =
            ∑ idx : Fin 2 ⊕ Fin a, (x₁.1 idx + x₂.1 idx) :=
          Finset.sum_congr rfl fun idx _ => by cases idx <;> rfl
        rw [h, Finset.sum_add_distrib, x₁.2, x₂.2, add_zero]
      have hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp [δ, σ, CharTwo.add_self_eq_zero]
      refine ⟨autOfFlip δ hL hR, by simp, ?_⟩
      rw [autOfFlip_leftMid]
      congr 1; ext idx
      cases idx <;> simp [δ, dL]
  | rightMid y₁ =>
    cases v with
    | pair _ _ | leftMid _ => simp at hcol
    | rightMid y₂ =>
      let dR : Fin 2 ⊕ Fin b → ZMod 2 := fun idx => y₁.1 idx + y₂.1 idx
      let σ : ZMod 2 := dR (.inl 0) + dR (.inl 1)
      let δ : TwoCFIPairIdx a b → ZMod 2
        | .inl s => dR (.inl s)
        | .inr (.inl i) => if i = i₀ then σ else 0
        | .inr (.inr j) => dR (.inr j)
      have hL : (∑ idx : Fin 2 ⊕ Fin a, δ (leftPairIdx idx)) = 0 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp [δ, σ, CharTwo.add_self_eq_zero]
      have hR : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) = 0 := by
        have h : (∑ idx : Fin 2 ⊕ Fin b, δ (rightPairIdx idx)) =
            ∑ idx : Fin 2 ⊕ Fin b, (y₁.1 idx + y₂.1 idx) :=
          Finset.sum_congr rfl fun idx _ => by cases idx <;> rfl
        rw [h, Finset.sum_add_distrib, y₁.2, y₂.2, add_zero]
      refine ⟨autOfFlip δ hL hR, by simp, ?_⟩
      rw [autOfFlip_rightMid]
      congr 1; ext idx
      cases idx <;> simp [δ, dR]

/-- `sec4Graph 1` is $1$-Tinhofer (base case $k = 1$ of `Lemma 4.2`). -/
theorem isKTinhofer_one_sec4Graph_one : (sec4Graph 1).IsKTinhofer 1 :=
  isKTinhofer_one_twoCFIGraph le_rfl le_rfl

/-- `sec4Graph 1` is not $2$-Tinhofer (base case $k = 1$ of `Lemma 4.2`). -/
theorem not_isKTinhofer_two_sec4Graph_one : ¬ (sec4Graph 1).IsKTinhofer 2 :=
  not_isKTinhofer_two_sec4Graph le_rfl

/-- **Sharp Symmetric Repair of `Lemma 4.2`**: for **every** $k \ge 1$, the symmetric two-gadget
graph `symSec4Graph k = twoCFIGraph k k` is $k$-Tinhofer. -/
theorem isKTinhofer_symSec4Graph {k : ℕ} (hk : 1 ≤ k) :
    (symSec4Graph k).IsKTinhofer k := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m]
  rw [introthmcharacterization (symSec4Graph (m + 1)) m]
  intro S hScard
  refine le_antisymm (stabilizerOrbitSetoid_le_stablePartitionAfter _ _) fun u v huv => ?_
  by_cases huv_eq : u = v
  · subst huv_eq
    exact ((symSec4Graph (m + 1)).stabilizerOrbitSetoid S).refl u
  have hcol : (symSec4Graph (m + 1)).color u = (symSec4Graph (m + 1)).color v :=
    (PaperLib.SimpleGraph.ker_individualizeSet_iff.mp
      ((symSec4Graph (m + 1)).graph.ker_stableColoring_le huv)).2.2
  by_cases hL_mem : ∃ x₀, TwoCFIVertex.leftMid x₀ ∈ S
  · by_cases hR_mem : ∃ y₀, TwoCFIVertex.rightMid y₀ ∈ S
    · obtain ⟨x₀, hx₀⟩ := hL_mem
      obtain ⟨y₀, hy₀⟩ := hR_mem
      exfalso
      apply huv_eq
      cases u with
      | pair p₁ b₁ =>
        cases v with
        | leftMid _ | rightMid _ => simp at hcol
        | pair p₂ b₂ =>
          have hp : p₁ = p₂ := by simpa using hcol
          subst hp
          by_cases hbb : b₁ = b₂
          · rw [hbb]
          · exfalso
            have hPS01 : (symSec4Graph (m + 1)).stablePartitionAfter S
                (.pair p₁ 0) (.pair p₁ 1) := by
              rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
                rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
              · exact (hbb rfl).elim
              · exact huv
              · exact ((symSec4Graph (m + 1)).stablePartitionAfter S).symm huv
              · exact (hbb rfl).elim
            rcases p₁ with s | (i | j)
            · exact not_PS_leftPair_of_leftMid_mem hx₀ (.inl s) hPS01
            · exact not_PS_leftPair_of_leftMid_mem hx₀ (.inr i) hPS01
            · exact not_PS_rightPair_of_rightMid_mem hy₀ (.inr j) hPS01
      | leftMid x₁ =>
        cases v with
        | pair _ _ | rightMid _ => simp at hcol
        | leftMid x₂ =>
          congr 1; ext idx
          exact leftMid_coord_eq_of_PS_of_split huv (not_PS_leftPair_of_leftMid_mem hx₀ idx)
      | rightMid y₁ =>
        cases v with
        | pair _ _ | leftMid _ => simp at hcol
        | rightMid y₂ =>
          congr 1; ext idx
          exact rightMid_coord_eq_of_PS_of_split huv (not_PS_rightPair_of_rightMid_mem hy₀ idx)
    · obtain ⟨x₀, hx₀⟩ := hL_mem
      let R_hit : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun j => ∃ bit, TwoCFIVertex.pair (.inr (.inr j)) bit ∈ S)
      have hR_hit_card : R_hit.card + 1 ≤ S.card := by
        have hinj_map : ∀ j ∈ R_hit, ∃ w ∈ S.erase (.leftMid x₀),
            w = .pair (.inr (.inr j)) 0 ∨ w = .pair (.inr (.inr j)) 1 := by
          intro j hj
          obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨.pair (.inr (.inr j)) bit, Finset.mem_erase.mpr ⟨by simp, hbitS⟩, ?_⟩
          rcases zmod2_eq_zero_or_one bit with rfl | rfl <;> simp
        let pick (j : Fin (m + 1)) : TwoCFIVertex (m + 1) (m + 1) :=
          if h : j ∈ R_hit then Classical.choose (hinj_map j h) else .leftMid x₀
        have hsub : R_hit.image pick ⊆ S.erase (.leftMid x₀) := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
          simpa [pick, hj] using (Classical.choose_spec (hinj_map j hj)).1
        have hinj_on : Set.InjOn pick (R_hit : Set (Fin (m + 1))) := by
          intro j₁ hj₁ j₂ hj₂ heq
          have h₁ := (Classical.choose_spec (hinj_map j₁ hj₁)).2
          have h₂ := (Classical.choose_spec (hinj_map j₂ hj₂)).2
          simp only [pick, Finset.mem_coe.mp hj₁, Finset.mem_coe.mp hj₂, ↓reduceDIte] at heq
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
            (rw [h₁, h₂] at heq; exact Sum.inr.inj (Sum.inr.inj (TwoCFIVertex.pair.inj heq).1))
        have hle_erase : R_hit.card ≤ (S.erase (.leftMid x₀)).card := by
          rw [← Finset.card_image_of_injOn hinj_on]
          exact Finset.card_le_card hsub
        have herase := Finset.card_erase_add_one hx₀
        omega
      have htwo_free : 2 ≤ (Finset.univ \ R_hit).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ R_hit), Finset.card_univ,
          Fintype.card_fin]
        omega
      cases u with
      | pair p₁ b₁ =>
        cases v with
        | leftMid _ | rightMid _ => simp at hcol
        | pair p₂ b₂ =>
          have hp : p₁ = p₂ := by simpa using hcol
          subst hp
          have hbb : b₁ ≠ b₂ := fun h => huv_eq (h ▸ rfl)
          have hPS01 : (symSec4Graph (m + 1)).stablePartitionAfter S
              (.pair p₁ 0) (.pair p₁ 1) := by
            rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
            · exact (hbb rfl).elim
            · exact huv
            · exact ((symSec4Graph (m + 1)).stablePartitionAfter S).symm huv
            · exact (hbb rfl).elim
          rcases p₁ with s | (i | j)
          · exact False.elim (not_PS_leftPair_of_leftMid_mem hx₀ (.inl s) hPS01)
          · exact False.elim (not_PS_leftPair_of_leftMid_mem hx₀ (.inr i) hPS01)
          · have hj_notMem : j ∉ R_hit := by
              intro hjR
              obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hjR).2
              exact not_PS_pair_of_mem hbitS hPS01
            have hmem_sdiff : j ∈ Finset.univ \ R_hit :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_notMem⟩
            have hpos_erase : 0 < ((Finset.univ \ R_hit).erase j).card := by
              have hc := Finset.card_erase_add_one hmem_sdiff; omega
            obtain ⟨j', hj'⟩ := Finset.card_pos.mp hpos_erase
            have hj'_ne : j' ≠ j := (Finset.mem_erase.mp hj').1
            have hj'_notMem : j' ∉ R_hit :=
              (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj').2).2
            let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2 :=
              singleFlip (.inr (.inr j)) + singleFlip (.inr (.inr j'))
            have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
              simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
            have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
              simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
            refine ⟨autOfFlip δ hL hR, ?_, ?_⟩
            · intro w hwS
              cases w with
              | rightMid y => exact False.elim (hR_mem ⟨y, hwS⟩)
              | leftMid x =>
                rw [autOfFlip_leftMid]
                congr 1; ext idx; rcases idx with s | i <;>
                  simp [δ, singleFlip]
              | pair p bit =>
                rw [autOfFlip_pair]
                rcases p with s | (i | j₂)
                · simp [δ, singleFlip]
                · simp [δ, singleFlip]
                · have hj₂R : j₂ ∈ R_hit :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit, hwS⟩
                  have hj₂_ne_j : j₂ ≠ j := fun h => hj_notMem (h ▸ hj₂R)
                  have hj₂_ne_j' : j₂ ≠ j' := fun h => hj'_notMem (h ▸ hj₂R)
                  simp [δ, singleFlip, hj₂_ne_j, hj₂_ne_j']
            · have hb₂ : b₂ = b₁ + 1 := zmod2_eq_or_add_one hbb
              subst hb₂
              rw [autOfFlip_pair]
              simp [δ, singleFlip, hj'_ne.symm]
      | leftMid x₁ =>
        cases v with
        | pair _ _ | rightMid _ => simp at hcol
        | leftMid x₂ =>
          exfalso
          apply huv_eq
          congr 1; ext idx
          exact leftMid_coord_eq_of_PS_of_split huv (not_PS_leftPair_of_leftMid_mem hx₀ idx)
      | rightMid y₁ =>
        cases v with
        | pair _ _ | leftMid _ => simp at hcol
        | rightMid y₂ =>
          have hs0 : y₁.1 (.inl 0) = y₂.1 (.inl 0) :=
            rightMid_coord_eq_of_PS_of_split huv (not_PS_leftPair_of_leftMid_mem hx₀ (.inl 0))
          have hs1 : y₁.1 (.inl 1) = y₂.1 (.inl 1) :=
            rightMid_coord_eq_of_PS_of_split huv (not_PS_leftPair_of_leftMid_mem hx₀ (.inl 1))
          have hj_eq : ∀ j ∈ R_hit, y₁.1 (.inr j) = y₂.1 (.inr j) := by
            intro j hj
            obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hj).2
            exact rightMid_coord_eq_of_PS_of_split huv (not_PS_pair_of_mem hbitS)
          let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2
            | .inl _ => 0
            | .inr (.inl _) => 0
            | .inr (.inr j) => y₁.1 (.inr j) + y₂.1 (.inr j)
          have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
            have hz : ∀ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx) = 0 := by
              rintro (_ | _) <;> rfl
            simp [hz]
          have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
            have heq_sum : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) =
                ∑ idx : Fin 2 ⊕ Fin (m + 1), (y₁.1 idx + y₂.1 idx) := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rcases idx with s | j
              · fin_cases s <;> simp [δ, hs0, hs1, CharTwo.add_self_eq_zero]
              · rfl
            rw [heq_sum, Finset.sum_add_distrib, y₁.2, y₂.2, add_zero]
          refine ⟨autOfFlip δ hL hR, ?_, ?_⟩
          · intro w hwS
            cases w with
            | rightMid y => exact False.elim (hR_mem ⟨y, hwS⟩)
            | leftMid x =>
              rw [autOfFlip_leftMid]
              congr 1; ext idx; cases idx <;> simp [δ]
            | pair p bit =>
              rw [autOfFlip_pair]
              rcases p with s | (i | j)
              · simp [δ]
              · simp [δ]
              · have hjR : j ∈ R_hit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit, hwS⟩
                dsimp only [δ]
                rw [hj_eq j hjR, CharTwo.add_self_eq_zero, add_zero]
          · rw [autOfFlip_rightMid]
            congr 1; ext idx
            rcases idx with s | j
            · fin_cases s <;> simp [δ, hs0, hs1]
            · simp [δ]
  · by_cases hR_mem : ∃ y₀, TwoCFIVertex.rightMid y₀ ∈ S
    · obtain ⟨y₀, hy₀⟩ := hR_mem
      let L_hit : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun i => ∃ bit, TwoCFIVertex.pair (.inr (.inl i)) bit ∈ S)
      have hL_hit_card : L_hit.card + 1 ≤ S.card := by
        have hinj_map : ∀ i ∈ L_hit, ∃ w ∈ S.erase (.rightMid y₀),
            w = .pair (.inr (.inl i)) 0 ∨ w = .pair (.inr (.inl i)) 1 := by
          intro i hi
          obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hi).2
          refine ⟨.pair (.inr (.inl i)) bit, Finset.mem_erase.mpr ⟨by simp, hbitS⟩, ?_⟩
          rcases zmod2_eq_zero_or_one bit with rfl | rfl <;> simp
        let pick (i : Fin (m + 1)) : TwoCFIVertex (m + 1) (m + 1) :=
          if h : i ∈ L_hit then Classical.choose (hinj_map i h) else .rightMid y₀
        have hsub : L_hit.image pick ⊆ S.erase (.rightMid y₀) := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
          simpa [pick, hi] using (Classical.choose_spec (hinj_map i hi)).1
        have hinj_on : Set.InjOn pick (L_hit : Set (Fin (m + 1))) := by
          intro i₁ hi₁ i₂ hi₂ heq
          have h₁ := (Classical.choose_spec (hinj_map i₁ hi₁)).2
          have h₂ := (Classical.choose_spec (hinj_map i₂ hi₂)).2
          simp only [pick, Finset.mem_coe.mp hi₁, Finset.mem_coe.mp hi₂, ↓reduceDIte] at heq
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
            (rw [h₁, h₂] at heq; exact Sum.inl.inj (Sum.inr.inj (TwoCFIVertex.pair.inj heq).1))
        have hle_erase : L_hit.card ≤ (S.erase (.rightMid y₀)).card := by
          rw [← Finset.card_image_of_injOn hinj_on]
          exact Finset.card_le_card hsub
        have herase := Finset.card_erase_add_one hy₀
        omega
      have htwo_free : 2 ≤ (Finset.univ \ L_hit).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ L_hit), Finset.card_univ,
          Fintype.card_fin]
        omega
      cases u with
      | pair p₁ b₁ =>
        cases v with
        | leftMid _ | rightMid _ => simp at hcol
        | pair p₂ b₂ =>
          have hp : p₁ = p₂ := by simpa using hcol
          subst hp
          have hbb : b₁ ≠ b₂ := fun h => huv_eq (h ▸ rfl)
          have hPS01 : (symSec4Graph (m + 1)).stablePartitionAfter S
              (.pair p₁ 0) (.pair p₁ 1) := by
            rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
            · exact (hbb rfl).elim
            · exact huv
            · exact ((symSec4Graph (m + 1)).stablePartitionAfter S).symm huv
            · exact (hbb rfl).elim
          rcases p₁ with s | (i | j)
          · exact False.elim (not_PS_rightPair_of_rightMid_mem hy₀ (.inl s) hPS01)
          · have hi_notMem : i ∉ L_hit := by
              intro hiL
              obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hiL).2
              exact not_PS_pair_of_mem hbitS hPS01
            have hmem_sdiff : i ∈ Finset.univ \ L_hit :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_notMem⟩
            have hpos_erase : 0 < ((Finset.univ \ L_hit).erase i).card := by
              have hc := Finset.card_erase_add_one hmem_sdiff; omega
            obtain ⟨i', hi'⟩ := Finset.card_pos.mp hpos_erase
            have hi'_ne : i' ≠ i := (Finset.mem_erase.mp hi').1
            have hi'_notMem : i' ∉ L_hit :=
              (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi').2).2
            let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2 :=
              singleFlip (.inr (.inl i)) + singleFlip (.inr (.inl i'))
            have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
              simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
            have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
              simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
            refine ⟨autOfFlip δ hL hR, ?_, ?_⟩
            · intro w hwS
              cases w with
              | leftMid x => exact False.elim (hL_mem ⟨x, hwS⟩)
              | rightMid y =>
                rw [autOfFlip_rightMid]
                congr 1; ext idx; rcases idx with s | j <;>
                  simp [δ, singleFlip]
              | pair p bit =>
                rw [autOfFlip_pair]
                rcases p with s | (i₂ | j)
                · simp [δ, singleFlip]
                · have hi₂L : i₂ ∈ L_hit :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit, hwS⟩
                  have hi₂_ne_i : i₂ ≠ i := fun h => hi_notMem (h ▸ hi₂L)
                  have hi₂_ne_i' : i₂ ≠ i' := fun h => hi'_notMem (h ▸ hi₂L)
                  simp [δ, singleFlip, hi₂_ne_i, hi₂_ne_i']
                · simp [δ, singleFlip]
            · have hb₂ : b₂ = b₁ + 1 := zmod2_eq_or_add_one hbb
              subst hb₂
              rw [autOfFlip_pair]
              simp [δ, singleFlip, hi'_ne.symm]
          · exact False.elim (not_PS_rightPair_of_rightMid_mem hy₀ (.inr j) hPS01)
      | leftMid x₁ =>
        cases v with
        | pair _ _ | rightMid _ => simp at hcol
        | leftMid x₂ =>
          have hs0 : x₁.1 (.inl 0) = x₂.1 (.inl 0) :=
            leftMid_coord_eq_of_PS_of_split huv (not_PS_rightPair_of_rightMid_mem hy₀ (.inl 0))
          have hs1 : x₁.1 (.inl 1) = x₂.1 (.inl 1) :=
            leftMid_coord_eq_of_PS_of_split huv (not_PS_rightPair_of_rightMid_mem hy₀ (.inl 1))
          have hi_eq : ∀ i ∈ L_hit, x₁.1 (.inr i) = x₂.1 (.inr i) := by
            intro i hi
            obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hi).2
            exact leftMid_coord_eq_of_PS_of_split huv (not_PS_pair_of_mem hbitS)
          let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2
            | .inl _ => 0
            | .inr (.inl i) => x₁.1 (.inr i) + x₂.1 (.inr i)
            | .inr (.inr _) => 0
          have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
            have heq_sum : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) =
                ∑ idx : Fin 2 ⊕ Fin (m + 1), (x₁.1 idx + x₂.1 idx) := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rcases idx with s | i
              · fin_cases s <;> simp [δ, hs0, hs1, CharTwo.add_self_eq_zero]
              · rfl
            rw [heq_sum, Finset.sum_add_distrib, x₁.2, x₂.2, add_zero]
          have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
            have hz : ∀ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx) = 0 := by
              rintro (_ | _) <;> rfl
            simp [hz]
          refine ⟨autOfFlip δ hL hR, ?_, ?_⟩
          · intro w hwS
            cases w with
            | leftMid x => exact False.elim (hL_mem ⟨x, hwS⟩)
            | rightMid y =>
              rw [autOfFlip_rightMid]
              congr 1; ext idx; cases idx <;> simp [δ]
            | pair p bit =>
              rw [autOfFlip_pair]
              rcases p with s | (i | j)
              · simp [δ]
              · have hiL : i ∈ L_hit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit, hwS⟩
                dsimp only [δ]
                rw [hi_eq i hiL, CharTwo.add_self_eq_zero, add_zero]
              · simp [δ]
          · rw [autOfFlip_leftMid]
            congr 1; ext idx
            rcases idx with s | i
            · fin_cases s <;> simp [δ, hs0, hs1]
            · simp [δ]
      | rightMid y₁ =>
        cases v with
        | pair _ _ | leftMid _ => simp at hcol
        | rightMid y₂ =>
          exfalso
          apply huv_eq
          congr 1; ext idx
          exact rightMid_coord_eq_of_PS_of_split huv (not_PS_rightPair_of_rightMid_mem hy₀ idx)
    · let P_hit : Finset (TwoCFIPairIdx (m + 1) (m + 1)) :=
        Finset.univ.filter (fun p => ∃ bit, TwoCFIVertex.pair p bit ∈ S)
      have hP_hit_card : P_hit.card ≤ m := by
        have hpick_ex : ∀ p ∈ P_hit, ∃ w ∈ S, w = .pair p 0 ∨ w = .pair p 1 := by
          intro p hp
          obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hp).2
          refine ⟨.pair p bit, hbitS, ?_⟩
          rcases zmod2_eq_zero_or_one bit with rfl | rfl <;> simp
        let pick (p : TwoCFIPairIdx (m + 1) (m + 1)) : TwoCFIVertex (m + 1) (m + 1) :=
          if h : p ∈ P_hit then Classical.choose (hpick_ex p h) else .pair (.inl 0) 0
        have hsub : P_hit.image pick ⊆ S := by
          intro w hw
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
          simpa [pick, hp] using (Classical.choose_spec (hpick_ex p hp)).1
        have hinj_on : Set.InjOn pick (P_hit : Set _) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h₁ := (Classical.choose_spec (hpick_ex p₁ hp₁)).2
          have h₂ := (Classical.choose_spec (hpick_ex p₂ hp₂)).2
          simp only [pick, Finset.mem_coe.mp hp₁, Finset.mem_coe.mp hp₂, ↓reduceDIte] at heq
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
            (rw [h₁, h₂] at heq; exact (TwoCFIVertex.pair.inj heq).1)
        calc P_hit.card = (P_hit.image pick).card := (Finset.card_image_of_injOn hinj_on).symm
          _ ≤ S.card := Finset.card_le_card hsub
          _ ≤ m := hScard
      have hex_i₀ : ∃ i₀ : Fin (m + 1),
          (.inr (.inl i₀) : TwoCFIPairIdx (m + 1) (m + 1)) ∉ P_hit := by
        by_contra hall_in
        push Not at hall_in
        have hinj : Function.Injective
            (fun i : Fin (m + 1) => (.inr (.inl i) : TwoCFIPairIdx (m + 1) (m + 1))) :=
          fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
        have hle_m : (Finset.univ.image
            (fun i : Fin (m + 1) => (.inr (.inl i) : TwoCFIPairIdx (m + 1) (m + 1)))).card ≤
            P_hit.card :=
          Finset.card_le_card fun p hp => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hall_in i
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle_m
        omega
      have hex_j₀ : ∃ j₀ : Fin (m + 1),
          (.inr (.inr j₀) : TwoCFIPairIdx (m + 1) (m + 1)) ∉ P_hit := by
        by_contra hall_in
        push Not at hall_in
        have hinj : Function.Injective
            (fun j : Fin (m + 1) => (.inr (.inr j) : TwoCFIPairIdx (m + 1) (m + 1))) :=
          fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
        have hle_m : (Finset.univ.image
            (fun j : Fin (m + 1) => (.inr (.inr j) : TwoCFIPairIdx (m + 1) (m + 1)))).card ≤
            P_hit.card :=
          Finset.card_le_card fun p hp => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; exact hall_in j
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle_m
        omega
      obtain ⟨i₀, hi₀⟩ := hex_i₀
      obtain ⟨j₀, hj₀⟩ := hex_j₀
      have hfix_of_zero_on_hit : ∀ (δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2)
          (hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0)
          (hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0),
          (∀ p ∈ P_hit, δ p = 0) →
          autOfFlip δ hL hR ∈ (symSec4Graph (m + 1)).stabilizerSubgroup S := by
        intro δ hL hR hδ0 w hwS
        cases w with
        | leftMid x => exact False.elim (hL_mem ⟨x, hwS⟩)
        | rightMid y => exact False.elim (hR_mem ⟨y, hwS⟩)
        | pair p bit =>
          have hp : p ∈ P_hit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit, hwS⟩
          rw [autOfFlip_pair, hδ0 p hp, add_zero]
      cases u with
      | pair p₁ b₁ =>
        cases v with
        | leftMid _ | rightMid _ => simp at hcol
        | pair p₂ b₂ =>
          have hp : p₁ = p₂ := by simpa using hcol
          subst hp
          have hbb : b₁ ≠ b₂ := fun h => huv_eq (h ▸ rfl)
          have hb₂ : b₂ = b₁ + 1 := zmod2_eq_or_add_one hbb
          subst hb₂
          have hPS01 : (symSec4Graph (m + 1)).stablePartitionAfter S
              (.pair p₁ 0) (.pair p₁ 1) := by
            rcases zmod2_eq_zero_or_one b₁ with rfl | rfl
            · exact huv
            · exact ((symSec4Graph (m + 1)).stablePartitionAfter S).symm huv
          have hp₁_notMem : p₁ ∉ P_hit := by
            intro hpP
            obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hpP).2
            exact not_PS_pair_of_mem hbitS hPS01
          rcases p₁ with s | (i | j)
          · let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2 :=
              singleFlip (.inl s) + singleFlip (.inr (.inl i₀)) +
                singleFlip (.inr (.inr j₀))
            have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
              simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
            have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
              simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
            refine ⟨autOfFlip δ hL hR, hfix_of_zero_on_hit δ hL hR fun p hp => ?_, ?_⟩
            · have hne1 : p ≠ .inl s := fun h => hp₁_notMem (h ▸ hp)
              have hne2 : p ≠ .inr (.inl i₀) := fun h => hi₀ (h ▸ hp)
              have hne3 : p ≠ .inr (.inr j₀) := fun h => hj₀ (h ▸ hp)
              simp only [δ, Pi.add_apply, singleFlip_of_ne hne1, singleFlip_of_ne hne2,
                singleFlip_of_ne hne3, add_zero]
            · rw [autOfFlip_pair]
              simp [δ, singleFlip]
          · let L_free : Finset (Fin 2 ⊕ Fin (m + 1)) :=
              Finset.univ.filter (fun idx => leftPairIdx idx ∉ P_hit)
            have hL_free_card : 3 ≤ L_free.card := by
              have hcomp : (Finset.univ.filter
                  (fun idx : Fin 2 ⊕ Fin (m + 1) => leftPairIdx idx ∈ P_hit)).card +
                  L_free.card = m + 3 := by
                have hc := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin 2 ⊕ Fin (m + 1))))
                  (p := fun idx => leftPairIdx idx ∈ P_hit)
                rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
                dsimp only [L_free]
                omega
              have hhit_le : (Finset.univ.filter
                  (fun idx : Fin 2 ⊕ Fin (m + 1) => leftPairIdx idx ∈ P_hit)).card ≤
                    P_hit.card := by
                rw [← Finset.card_image_of_injective _ leftPairIdx_injective]
                exact Finset.card_le_card fun p hp => by
                  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hp
                  exact (Finset.mem_filter.mp hidx).2
              omega
            have hi_mem : (.inr i : Fin 2 ⊕ Fin (m + 1)) ∈ L_free :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁_notMem⟩
            have herase_pos : 0 < (L_free.erase (.inr i)).card := by
              have hc := Finset.card_erase_add_one hi_mem; omega
            obtain ⟨idx', hidx'⟩ := Finset.card_pos.mp herase_pos
            have hidx'_ne : idx' ≠ .inr i := (Finset.mem_erase.mp hidx').1
            have hidx'_free : leftPairIdx idx' ∉ P_hit :=
              (Finset.mem_filter.mp (Finset.mem_erase.mp hidx').2).2
            rcases idx' with s' | i'
            · let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2 :=
                singleFlip (.inr (.inl i)) + singleFlip (.inl s') +
                  singleFlip (.inr (.inr j₀))
              have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
                simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
              have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
                simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
              refine ⟨autOfFlip δ hL hR, hfix_of_zero_on_hit δ hL hR fun p hp => ?_, ?_⟩
              · have hne1 : p ≠ .inr (.inl i) := fun h => hp₁_notMem (h ▸ hp)
                have hne2 : p ≠ .inl s' := fun h => by rw [h] at hp; exact hidx'_free hp
                have hne3 : p ≠ .inr (.inr j₀) := fun h => hj₀ (h ▸ hp)
                simp only [δ, Pi.add_apply, singleFlip_of_ne hne1, singleFlip_of_ne hne2,
                  singleFlip_of_ne hne3, add_zero]
              · rw [autOfFlip_pair]
                simp [δ, singleFlip]
            · have hi'_ne : i' ≠ i := fun h => hidx'_ne (congrArg Sum.inr h)
              let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2 :=
                singleFlip (.inr (.inl i)) + singleFlip (.inr (.inl i'))
              have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
                simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
              have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
                simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
              refine ⟨autOfFlip δ hL hR, hfix_of_zero_on_hit δ hL hR fun p hp => ?_, ?_⟩
              · have hne1 : p ≠ .inr (.inl i) := fun h => hp₁_notMem (h ▸ hp)
                have hne2 : p ≠ .inr (.inl i') := fun h => by rw [h] at hp; exact hidx'_free hp
                simp only [δ, Pi.add_apply, singleFlip_of_ne hne1, singleFlip_of_ne hne2, add_zero]
              · rw [autOfFlip_pair]
                simp [δ, singleFlip, hi'_ne.symm]
          · let R_free : Finset (Fin 2 ⊕ Fin (m + 1)) :=
              Finset.univ.filter (fun idx => rightPairIdx idx ∉ P_hit)
            have hR_free_card : 3 ≤ R_free.card := by
              have hcomp : (Finset.univ.filter
                  (fun idx : Fin 2 ⊕ Fin (m + 1) => rightPairIdx idx ∈ P_hit)).card +
                  R_free.card = m + 3 := by
                have hc := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin 2 ⊕ Fin (m + 1))))
                  (p := fun idx => rightPairIdx idx ∈ P_hit)
                rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
                dsimp only [R_free]
                omega
              have hhit_le : (Finset.univ.filter
                  (fun idx : Fin 2 ⊕ Fin (m + 1) => rightPairIdx idx ∈ P_hit)).card ≤
                    P_hit.card := by
                rw [← Finset.card_image_of_injective _ rightPairIdx_injective]
                exact Finset.card_le_card fun p hp => by
                  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hp
                  exact (Finset.mem_filter.mp hidx).2
              omega
            have hj_mem : (.inr j : Fin 2 ⊕ Fin (m + 1)) ∈ R_free :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁_notMem⟩
            have herase_pos : 0 < (R_free.erase (.inr j)).card := by
              have hc := Finset.card_erase_add_one hj_mem; omega
            obtain ⟨idx', hidx'⟩ := Finset.card_pos.mp herase_pos
            have hidx'_ne : idx' ≠ .inr j := (Finset.mem_erase.mp hidx').1
            have hidx'_free : rightPairIdx idx' ∉ P_hit :=
              (Finset.mem_filter.mp (Finset.mem_erase.mp hidx').2).2
            rcases idx' with s' | j'
            · let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2 :=
                singleFlip (.inr (.inr j)) + singleFlip (.inl s') +
                  singleFlip (.inr (.inl i₀))
              have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
                simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
              have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
                simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
              refine ⟨autOfFlip δ hL hR, hfix_of_zero_on_hit δ hL hR fun p hp => ?_, ?_⟩
              · have hne1 : p ≠ .inr (.inr j) := fun h => hp₁_notMem (h ▸ hp)
                have hne2 : p ≠ .inl s' := fun h => by rw [h] at hp; exact hidx'_free hp
                have hne3 : p ≠ .inr (.inl i₀) := fun h => hi₀ (h ▸ hp)
                simp only [δ, Pi.add_apply, singleFlip_of_ne hne1, singleFlip_of_ne hne2,
                  singleFlip_of_ne hne3, add_zero]
              · rw [autOfFlip_pair]
                simp [δ, singleFlip]
            · have hj'_ne : j' ≠ j := fun h => hidx'_ne (congrArg Sum.inr h)
              let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2 :=
                singleFlip (.inr (.inr j)) + singleFlip (.inr (.inr j'))
              have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
                simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_leftPairIdx_single]; decide
              have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
                simp only [δ, Pi.add_apply, Finset.sum_add_distrib, sum_rightPairIdx_single]; decide
              refine ⟨autOfFlip δ hL hR, hfix_of_zero_on_hit δ hL hR fun p hp => ?_, ?_⟩
              · have hne1 : p ≠ .inr (.inr j) := fun h => hp₁_notMem (h ▸ hp)
                have hne2 : p ≠ .inr (.inr j') := fun h => by rw [h] at hp; exact hidx'_free hp
                simp only [δ, Pi.add_apply, singleFlip_of_ne hne1, singleFlip_of_ne hne2, add_zero]
              · rw [autOfFlip_pair]
                simp [δ, singleFlip, hj'_ne.symm]
      | leftMid x₁ =>
        cases v with
        | pair _ _ | rightMid _ => simp at hcol
        | leftMid x₂ =>
          let dL : Fin 2 ⊕ Fin (m + 1) → ZMod 2 := fun idx => x₁.1 idx + x₂.1 idx
          let σ : ZMod 2 := dL (.inl 0) + dL (.inl 1)
          let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2
            | .inl s => dL (.inl s)
            | .inr (.inl i) => dL (.inr i)
            | .inr (.inr j) => if j = j₀ then σ else 0
          have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
            have h : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) =
                ∑ idx : Fin 2 ⊕ Fin (m + 1), (x₁.1 idx + x₂.1 idx) :=
              Finset.sum_congr rfl fun idx _ => by cases idx <;> rfl
            rw [h, Finset.sum_add_distrib, x₁.2, x₂.2, add_zero]
          have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
            rw [Fintype.sum_sum_type, Fin.sum_univ_two]
            simp [δ, σ, CharTwo.add_self_eq_zero]
          refine ⟨autOfFlip δ hL hR, hfix_of_zero_on_hit δ hL hR fun p hp => ?_, ?_⟩
          · obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hp).2
            rcases p with s | (i | j)
            · have heq := leftMid_coord_eq_of_PS_of_split (idx := .inl s) huv
                (not_PS_pair_of_mem hbitS)
              dsimp only [δ, dL]
              rw [heq, CharTwo.add_self_eq_zero]
            · have heq := leftMid_coord_eq_of_PS_of_split (idx := .inr i) huv
                (not_PS_pair_of_mem hbitS)
              dsimp only [δ, dL]
              rw [heq, CharTwo.add_self_eq_zero]
            · have hj_ne : j ≠ j₀ := fun h => hj₀ (h ▸ hp)
              simp [δ, hj_ne]
          · rw [autOfFlip_leftMid]
            congr 1; ext idx
            cases idx <;> simp [δ, dL]
      | rightMid y₁ =>
        cases v with
        | pair _ _ | leftMid _ => simp at hcol
        | rightMid y₂ =>
          let dR : Fin 2 ⊕ Fin (m + 1) → ZMod 2 := fun idx => y₁.1 idx + y₂.1 idx
          let σ : ZMod 2 := dR (.inl 0) + dR (.inl 1)
          let δ : TwoCFIPairIdx (m + 1) (m + 1) → ZMod 2
            | .inl s => dR (.inl s)
            | .inr (.inl i) => if i = i₀ then σ else 0
            | .inr (.inr j) => dR (.inr j)
          have hL : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (leftPairIdx idx)) = 0 := by
            rw [Fintype.sum_sum_type, Fin.sum_univ_two]
            simp [δ, σ, CharTwo.add_self_eq_zero]
          have hR : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) = 0 := by
            have h : (∑ idx : Fin 2 ⊕ Fin (m + 1), δ (rightPairIdx idx)) =
                ∑ idx : Fin 2 ⊕ Fin (m + 1), (y₁.1 idx + y₂.1 idx) :=
              Finset.sum_congr rfl fun idx _ => by cases idx <;> rfl
            rw [h, Finset.sum_add_distrib, y₁.2, y₂.2, add_zero]
          refine ⟨autOfFlip δ hL hR, hfix_of_zero_on_hit δ hL hR fun p hp => ?_, ?_⟩
          · obtain ⟨bit, hbitS⟩ := (Finset.mem_filter.mp hp).2
            rcases p with s | (i | j)
            · have heq := rightMid_coord_eq_of_PS_of_split (idx := .inl s) huv
                (not_PS_pair_of_mem hbitS)
              dsimp only [δ, dR]
              rw [heq, CharTwo.add_self_eq_zero]
            · have hi_ne : i ≠ i₀ := fun h => hi₀ (h ▸ hp)
              simp [δ, hi_ne]
            · have heq := rightMid_coord_eq_of_PS_of_split (idx := .inr j) huv
                (not_PS_pair_of_mem hbitS)
              dsimp only [δ, dR]
              rw [heq, CharTwo.add_self_eq_zero]
          · rw [autOfFlip_rightMid]
            congr 1; ext idx
            cases idx <;> simp [δ, dR]

end LowerBounds

/-! ### 2. `Theorem 1.3` (`theo:introthmseparation`) & All-$k$ Refutation of `Theorem 1.2` -/

/-- Vertex type of the uniform separating graph `hierarchySeparator k` for every $k \in \mathbb{N}$.
-/
abbrev SeparatorVertex : ℕ → Type
  | 0 => Fin 6 ⊕ (Fin 3 ⊕ Fin 3)
  | k + 1 => TwoCFIVertex (k + 1) (k + 1)

/-- Color type of the uniform separating graph `hierarchySeparator k` for every $k \in \mathbb{N}$.
-/
abbrev SeparatorColor : ℕ → Type
  | 0 => Unit
  | k + 1 => TwoCFIColor (k + 1) (k + 1)

instance instFintypeSeparatorVertex : (k : ℕ) → Fintype (SeparatorVertex k)
  | 0 => inferInstanceAs (Fintype (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)))
  | k + 1 => instFintypeTwoCFIVertex (k + 1) (k + 1)

instance instDecidableEqSeparatorVertex : (k : ℕ) → DecidableEq (SeparatorVertex k)
  | 0 => inferInstanceAs (DecidableEq (Fin 6 ⊕ (Fin 3 ⊕ Fin 3)))
  | k + 1 => inferInstanceAs (DecidableEq (TwoCFIVertex (k + 1) (k + 1)))

/-- Explicit separating vertex-colored graph at level $k \ge 0$:
* `k = 0`: the 12-vertex $2$-regular graph $C_6 \sqcup (C_3 \sqcup C_3)$;
* `k + 1`: `symSec4Graph (k + 1)`. -/
def hierarchySeparator : (k : ℕ) → VertexColoredGraph (SeparatorVertex k) (SeparatorColor k)
  | 0 => nonRefinableTwelveGraph
  | k + 1 => symSec4Graph (k + 1)

instance instLocallyFiniteHierarchySeparator :
    (k : ℕ) → (hierarchySeparator k).graph.LocallyFinite
  | 0 => inferInstanceAs nonRefinableTwelveGraph.graph.LocallyFinite
  | k + 1 => inferInstanceAs (symSec4Graph (k + 1)).graph.LocallyFinite

/-- `hierarchySeparator k` has at least $k + 1$ vertices for every $k \ge 0$. -/
theorem card_separatorVertex_ge_succ (k : ℕ) :
    k + 1 ≤ Fintype.card (SeparatorVertex k) := by
  cases k with
  | zero => decide
  | succ m =>
    have hinj : Function.Injective
        (fun i : Fin (m + 1) =>
          (TwoCFIVertex.pair (.inr (.inl i)) 0 : SeparatorVertex (m + 1))) := by
      intro i₁ i₂ h
      exact Sum.inl.inj (Sum.inr.inj (TwoCFIVertex.pair.inj h).1)
    have h2 : (TwoCFIVertex.pair (.inl 0) 0 : SeparatorVertex (m + 1)) ∉
        Finset.univ.image (fun i : Fin (m + 1) =>
          (TwoCFIVertex.pair (.inr (.inl i)) 0 : SeparatorVertex (m + 1))) := by
      simp
    have h3 : (insert (TwoCFIVertex.pair (.inl 0) 0 : SeparatorVertex (m + 1))
        (Finset.univ.image (fun i : Fin (m + 1) =>
          (TwoCFIVertex.pair (.inr (.inl i)) 0 : SeparatorVertex (m + 1))))).card ≤
        Fintype.card (SeparatorVertex (m + 1)) :=
      Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem h2, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin] at h3
    omega

/-- `hierarchySeparator k` is $k$-Tinhofer and not $(k + 1)$-Tinhofer for every $k \ge 0$. -/
theorem isKTinhofer_and_not_succ_hierarchySeparator (k : ℕ) :
    (hierarchySeparator k).IsKTinhofer k ∧ ¬ (hierarchySeparator k).IsKTinhofer (k + 1) := by
  cases k with
  | zero =>
    exact ⟨isKTinhofer_zero nonRefinableTwelveGraph,
      not_isKTinhofer_one_nonRefinableTwelveGraph⟩
  | succ m =>
    exact ⟨isKTinhofer_symSec4Graph (Nat.succ_pos m),
      not_isKTinhofer_succ_symSec4Graph (Nat.succ_pos m)⟩

/-- **`Theorem 1.3` (`theo:introthmseparation`, `k-tinhofer.tex:172-175`)**:
For every integer $k \ge 0$, there exists a finite vertex-colored graph that is $k$-Tinhofer
and not $(k + 1)$-Tinhofer. -/
theorem introthmseparation (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (α : Type)
      (G : VertexColoredGraph V α) (_ : G.graph.LocallyFinite),
      G.IsKTinhofer k ∧ ¬ G.IsKTinhofer (k + 1) :=
  ⟨SeparatorVertex k, inferInstance, inferInstance, SeparatorColor k,
    hierarchySeparator k, inferInstance, isKTinhofer_and_not_succ_hierarchySeparator k⟩

/-- **Refutation of `Theorem 1.2` (`introthmcharacterizationirtree`, `k-tinhofer.tex:162-165,
375`) for Every $k \ge 0$**: for every $k \in \mathbb{N}$, `hierarchySeparator k` has
$n \ge k + 1$ vertices and satisfies the existential IR-tree quotient condition for every
isomorphic graph $H$ and every isomorphism-invariant cell selector `Sel`, yet is **not**
$(k + 1)$-Tinhofer. -/
theorem not_introthmcharacterizationirtree (k : ℕ) :
    ¬ ∀ (G : VertexColoredGraph (SeparatorVertex k) (SeparatorColor k))
        [G.graph.LocallyFinite],
        k + 1 ≤ Fintype.card (SeparatorVertex k) →
        (G.IsKTinhofer (k + 1) ↔
          ∀ ⦃W : Type⦄ [Fintype W] [DecidableEq W]
            (H : VertexColoredGraph W (SeparatorColor k)) [H.graph.LocallyFinite],
            Nonempty (ColoredIso G H) →
            ∀ (Sel : CellSelector.{0, 0} (SeparatorColor k))
              (γ : Fin k → SeparatorVertex k),
              IsIRTreePath Sel G γ →
              ∃ μ : Fin k → W, IsIRTreePath Sel H μ ∧
                quotientGraph (G.afterSequence γ) = quotientGraph (H.afterSequence μ)) := by
  intro hall
  have hTin : (hierarchySeparator k).IsKTinhofer (k + 1) :=
    (hall (hierarchySeparator k) (card_separatorVertex_ge_succ k)).mpr
      fun W _ _ H _ hGH Sel γ hγ =>
        forall_irtree_quotientGraph_match (hierarchySeparator k) H hGH Sel γ hγ
  exact (isKTinhofer_and_not_succ_hierarchySeparator k).2 hTin

/-- Standing-hypothesis non-vacuity witness for `not_introthmcharacterizationirtree`:
`hierarchySeparator k` has $\ge k + 1$ vertices, is $k$-Tinhofer, and satisfies the universal
IR-tree quotient matching condition together with an explicit `CellSelector`. -/
theorem nonvacuity_not_introthmcharacterizationirtree (k : ℕ) :
    k + 1 ≤ Fintype.card (SeparatorVertex k) ∧
      Nonempty (CellSelector.{0, 0} (SeparatorColor k)) ∧
      (hierarchySeparator k).IsKTinhofer k ∧
      ¬ (hierarchySeparator k).IsKTinhofer (k + 1) :=
  ⟨card_separatorVertex_ge_succ k, ⟨canonicalCellSelector (SeparatorColor k)⟩,
    (isKTinhofer_and_not_succ_hierarchySeparator k).1,
    (isKTinhofer_and_not_succ_hierarchySeparator k).2⟩

end Papers.arxiv_2605_19702
