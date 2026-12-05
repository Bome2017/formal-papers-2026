module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16406.DeletionBallBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Deletion Tail Extensions (`Proposition 4.1`)

Formalization of Proposition 4.1 from Section 4.2 of *Bounds and Constructions of Codes for
Ordered Composite DNA Sequences* (`arXiv:2602.16406v1`): for any binary sequence
$\mathbf{y} \in \{0, 1\}^{n-1}$ of Hamming weight $w$, the number of tail tuples
$(\mathbf{s}_2, \dots, \mathbf{s}_k) \in (\{0, 1\}^n)^{k-1}$ extendable by some first row
$\mathbf{s}_1$ with $\mathbf{y} \in \mathcal{D}_1(\mathbf{s}_1)$ and
$\mathbf{s}_1 \le \dots \le \mathbf{s}_k$ equals
$t(n, k; w) = k^{n-w} + w(k-1)k^{n-w-1}$.

## Main declarations

* `delTailExtensions`, `mem_delTailExtensions_iff`: valid tail row tuples extending a deleted
  first row $\mathbf{y}$.
* `delTailExtCount`, `delTailExtCount_def`: closed-form count
  $t(n, k; w) = k^{n-w} + w(k-1)k^{n-w-1}$.
* `card_delTailExtensions_eq`: `Proposition 4.1` (`\label{prop_GSPB1}`).

## Source correspondence

* `main.tex`, Section 4.2 (`\label{prop_GSPB1}`, lines 703–731).

## Formalization notes

None for Proposition 4.1 (making `1 ≤ k` and `1 ≤ n` explicit).
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### Tail extensions `t(n, k; w)` (Proposition 4.1) -/

section Prop41

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma bin_eq_one_of_ne_zero {b : Fin 2} (h : b ≠ 0) : b = 1 := by
  rcases fin2_cases b with rfl | rfl
  · exact False.elim (h rfl)
  · rfl

private lemma monotone_finCons_iff {k : ℕ} {α : Type*} [Preorder α]
    (b : α) (u : Fin k → α) :
    Monotone (Fin.cons b u) ↔ (∀ i : Fin k, b ≤ u i) ∧ Monotone u := by
  constructor
  · intro hm
    exact ⟨fun i ↦ by simpa using hm (Fin.zero_le i.succ),
      fun i j hij ↦ by simpa using hm (Fin.succ_le_succ_iff.mpr hij)⟩
  · rintro ⟨h0, hu⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j' => simpa using h0 j'
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.succ_ne_zero i' (le_zero_iff.mp hij))
      | succ j' => simpa using hu (Fin.succ_le_succ_iff.mp hij)

private lemma monotone_finCons_zero_iff {k : ℕ} (u : Fin k → Fin 2) :
    Monotone (Fin.cons 0 u) ↔ Monotone u := by
  rw [monotone_finCons_iff]
  exact ⟨fun h ↦ h.2, fun hu ↦ ⟨fun _ ↦ Fin.zero_le _, hu⟩⟩

private lemma monotone_finCons_one_iff {k : ℕ} (u : Fin k → Fin 2) :
    Monotone (Fin.cons 1 u) ↔ u = fun _ ↦ 1 := by
  rw [monotone_finCons_iff]
  constructor
  · rintro ⟨h1, _⟩
    funext i
    have h := h1 i
    rcases fin2_cases (u i) with h0 | h1'
    · exfalso; rw [h0] at h; exact absurd h (by decide)
    · exact h1'
  · rintro rfl
    exact ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩

private def binColSet (k : ℕ) (b : Fin 2) : Finset (Fin (k - 1) → Fin 2) := by
  classical exact Finset.univ.filter fun u ↦ Monotone (Fin.cons b u)

private lemma card_binColSet_zero {k : ℕ} (hk : 1 ≤ k) : (binColSet k 0).card = k := by
  have hk_card : Fintype.card (OrderedLetter 2 (k - 1)) = k := by
    rw [card_orderedLetter 2 (k - 1) (by decide), alphabetSize_two, Nat.sub_add_cancel hk]
  conv_rhs => rw [← hk_card]
  refine Finset.card_bij
    (fun u hu ↦ ⟨u, (monotone_finCons_zero_iff u).mp (Finset.mem_filter.mp hu).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ congrArg OrderedLetter.vec heq) ?_
  intro σ _
  refine ⟨σ.vec, ?_, rfl⟩
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (monotone_finCons_zero_iff σ.vec).mpr σ.mono⟩

private lemma card_binColSet_one (k : ℕ) : (binColSet k 1).card = 1 := by
  have huniq : binColSet k 1 = {fun _ ↦ 1} := by
    ext u
    classical
    simp only [binColSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      monotone_finCons_one_iff]
  rw [huniq, Finset.card_singleton]

private def binColSet0 (k : ℕ) (hk : 1 < k) : Finset (Fin (k - 1) → Fin 2) := by
  classical exact Finset.univ.filter fun u ↦ Monotone (Fin.cons 0 u) ∧ u ⟨0, by omega⟩ = 0

private lemma card_binColSet0 {k : ℕ} (hk : 1 < k) : (binColSet0 k hk).card = k - 1 := by
  classical
  have hcol0 := card_binColSet_zero (by omega : 1 ≤ k)
  have hsplit : binColSet k 0 = insert (fun _ ↦ 1) (binColSet0 k hk) := by
    ext u
    simp only [binColSet, binColSet0, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · intro hm
      by_cases hu0 : u ⟨0, by omega⟩ = 0
      · exact Or.inr ⟨hm, hu0⟩
      · left
        have hm' := (monotone_finCons_zero_iff u).mp hm
        funext i
        have h1 : u ⟨0, by omega⟩ = 1 := bin_eq_one_of_ne_zero hu0
        have hle : u ⟨0, by omega⟩ ≤ u i :=
          hm' (Fin.le_def.mpr (Nat.zero_le i.val))
        rw [h1] at hle
        rcases fin2_cases (u i) with h0' | h1'
        · exfalso; rw [h0'] at hle; exact absurd hle (by decide)
        · exact h1'
    · rintro (rfl | ⟨hm, _⟩)
      · exact (monotone_finCons_zero_iff _).mpr (fun _ _ _ ↦ le_rfl)
      · exact hm
  have hnot : (fun _ : Fin (k - 1) ↦ (1 : Fin 2)) ∉ binColSet0 k hk := by
    intro hmem
    have h0 : (1 : Fin 2) = 0 := (Finset.mem_filter.mp hmem).2.2
    exact absurd h0 (by decide)
  rw [hsplit, Finset.card_insert_of_notMem hnot] at hcol0
  omega

/-- Set of tail row tuples $(\mathbf{s}_2, \ldots, \mathbf{s}_k) \in (\Sigma_q^n)^{k-1}$ for which
there exists $\mathbf{s}_1$ with $\mathbf{y} \in \mathcal{D}_1(\mathbf{s}_1)$ and
$\mathbf{s} = (\mathbf{s}_1, \mathbf{s}_2, \ldots, \mathbf{s}_k) \in \Phi_{q,k}^n$. -/
noncomputable def delTailExtensions {q k n : ℕ} (hk : 1 ≤ k) (y : Fin (n - 1) → Fin q) :
    Finset (Fin (k - 1) → Fin n → Fin q) := by
  classical
  exact (Finset.univ.filter fun s : OrderedSeq q k n ↦
    IsSubseqOf (seqRow s ⟨0, hk⟩) y).image fun s i ↦ seqRow s ⟨i.val + 1, by omega⟩

theorem mem_delTailExtensions_iff {q k n : ℕ} (hk : 1 ≤ k) {y : Fin (n - 1) → Fin q}
    {tail : Fin (k - 1) → Fin n → Fin q} :
    tail ∈ delTailExtensions hk y ↔
      ∃ s : OrderedSeq q k n, IsSubseqOf (seqRow s ⟨0, hk⟩) y ∧
        ∀ i : Fin (k - 1), seqRow s ⟨i.val + 1, by omega⟩ = tail i := by
  classical
  simp only [delTailExtensions, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, fun _ ↦ rfl⟩
  · rintro ⟨s, hs, htail⟩
    exact ⟨s, hs, funext htail⟩

/-- Closed form $t(n, k; w) = k^{n - w} + w (k - 1) k^{n - w - 1}$. -/
def delTailExtCount (n k w : ℕ) : ℕ :=
  k ^ (n - w) + w * (k - 1) * k ^ (n - w - 1)

theorem delTailExtCount_def (n k w : ℕ) :
    delTailExtCount n k w = k ^ (n - w) + w * (k - 1) * k ^ (n - w - 1) :=
  rfl

private lemma card_tail_of_head {k n : ℕ} (hk : 1 ≤ k) (z : Fin n → Fin 2) :
    (Finset.univ.filter fun tail : Fin (k - 1) → Fin n → Fin 2 ↦
      ∀ j : Fin n, Monotone (Fin.cons (z j) (fun i : Fin (k - 1) ↦ tail i j))).card =
      k ^ (n - hammingNorm z) := by
  classical
  have hpi :
      (Finset.univ.filter fun tail : Fin (k - 1) → Fin n → Fin 2 ↦
        ∀ j : Fin n, Monotone (Fin.cons (z j) (fun i : Fin (k - 1) ↦ tail i j))).card =
        ∏ j : Fin n, (binColSet k (z j)).card := by
    rw [← Fintype.card_piFinset (fun j : Fin n ↦ binColSet k (z j))]
    refine Finset.card_bij (fun tail _ j i ↦ tail i j) ?_ ?_ ?_
    · intro tail htail
      exact Fintype.mem_piFinset.mpr fun j ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htail).2 j⟩
    · intro t₁ _ t₂ _ heq
      funext i j
      exact congrFun (congrFun heq j) i
    · intro f hf
      refine ⟨fun i j ↦ f j i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩, rfl⟩
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf j)).2
  rw [hpi]
  have hprod : (∏ j : Fin n, (binColSet k (z j)).card) =
      ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ z j = 0), k := by
    have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin n ↦ z j = 0) (fun j : Fin n ↦ (binColSet k (z j)).card)).symm
    rw [hpart]
    have hleft : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ z j = 0),
        (binColSet k (z j)).card) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ z j = 0), k :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2, card_binColSet_zero hk]
    have hright : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(z j = 0)),
        (binColSet k (z j)).card) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [bin_eq_one_of_ne_zero (Finset.mem_filter.mp hj).2, card_binColSet_one]
    rw [hleft, hright, mul_one]
  rw [hprod, Finset.prod_const]
  congr 1
  rw [hammingNorm]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun j ↦ z j = 0)
  have hne_eq : (Finset.univ.filter fun j : Fin n ↦ ¬z j = 0) =
      Finset.univ.filter fun j : Fin n ↦ z j ≠ 0 := rfl
  rw [hne_eq] at hcompl
  simp only [Finset.card_univ, Fintype.card_fin] at hcompl
  omega

private lemma card_tail_of_head_zeroAt {k n : ℕ} (hk : 1 ≤ k) (z : Fin n → Fin 2)
    (p : Fin n) (hp : z p = 0) :
    (Finset.univ.filter fun tail : Fin (k - 1) → Fin n → Fin 2 ↦
      (∀ j : Fin n, Monotone (Fin.cons (z j) (fun i : Fin (k - 1) ↦ tail i j))) ∧
        (∃ h : 1 < k, tail ⟨0, Nat.sub_pos_of_lt h⟩ p = 0)).card =
      (k - 1) * k ^ (n - hammingNorm z - 1) := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hempty : (Finset.univ.filter fun tail : Fin (1 - 1) → Fin n → Fin 2 ↦
        (∀ j : Fin n, Monotone (Fin.cons (z j) (fun i : Fin (1 - 1) ↦ tail i j))) ∧
          (∃ h : 1 < 1, tail ⟨0, Nat.sub_pos_of_lt h⟩ p = 0)) = ∅ := by
      ext tail
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, h, _⟩
      exact Nat.lt_irrefl 1 h
    rw [hempty, Finset.card_empty]
    simp
  have hk2 : 1 < k := by omega
  have hpi :
      (Finset.univ.filter fun tail : Fin (k - 1) → Fin n → Fin 2 ↦
        (∀ j : Fin n, Monotone (Fin.cons (z j) (fun i : Fin (k - 1) ↦ tail i j))) ∧
          (∃ h : 1 < k, tail ⟨0, Nat.sub_pos_of_lt h⟩ p = 0)).card =
        ∏ j : Fin n, (if j = p then binColSet0 k hk2 else binColSet k (z j)).card := by
    rw [← Fintype.card_piFinset
      (fun j : Fin n ↦ if j = p then binColSet0 k hk2 else binColSet k (z j))]
    refine Finset.card_bij (fun tail _ j i ↦ tail i j) ?_ ?_ ?_
    · intro tail htail
      rcases (Finset.mem_filter.mp htail).2 with ⟨hm, _, hp0⟩
      refine Fintype.mem_piFinset.mpr fun j ↦ ?_
      split_ifs with hj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hj ▸ hp) ▸ hm j, hj ▸ hp0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm j⟩
    · intro t₁ _ t₂ _ heq
      funext i j
      exact congrFun (congrFun heq j) i
    · intro f hf
      refine ⟨fun i j ↦ f j i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_, ⟨hk2, ?_⟩⟩, rfl⟩
      · have hfj := Fintype.mem_piFinset.mp hf j
        split_ifs at hfj with hj
        · subst hj
          rw [hp]
          exact (Finset.mem_filter.mp hfj).2.1
        · exact (Finset.mem_filter.mp hfj).2
      · have hfp := Fintype.mem_piFinset.mp hf p
        simp only [↓reduceIte] at hfp
        exact (Finset.mem_filter.mp hfp).2.2
  rw [hpi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  simp only [↓reduceIte, card_binColSet0 hk2]
  congr 1
  let Z0 : Finset (Fin n) := (Finset.univ.filter fun j : Fin n ↦ z j = 0).erase p
  have hZ0_card : Z0.card = n - hammingNorm z - 1 := by
    have hmem : p ∈ Finset.univ.filter fun j : Fin n ↦ z j = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    rw [Finset.card_erase_of_mem hmem, hammingNorm]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j ↦ z j = 0)
    have hne_eq : (Finset.univ.filter fun j : Fin n ↦ ¬z j = 0) =
        Finset.univ.filter fun j : Fin n ↦ z j ≠ 0 := rfl
    rw [hne_eq] at hcompl
    simp only [Finset.card_univ, Fintype.card_fin] at hcompl
    omega
  have hprod_rest :
      (∏ j ∈ Finset.univ.erase p,
        (if j = p then binColSet0 k hk2 else binColSet k (z j)).card) =
        ∏ _j ∈ Z0, k := by
    have h1 :
        (∏ j ∈ Finset.univ.erase p,
          (if j = p then binColSet0 k hk2 else binColSet k (z j)).card) =
          ∏ j ∈ Finset.univ.erase p, (binColSet k (z j)).card :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
    rw [h1]
    have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase p)
      (fun j : Fin n ↦ z j = 0) (fun j : Fin n ↦ (binColSet k (z j)).card)).symm
    rw [hpart]
    have hfilt : (Finset.univ.erase p).filter (fun j : Fin n ↦ z j = 0) = Z0 := by
      ext j; simp only [Z0, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
    have hleft : (∏ j ∈ (Finset.univ.erase p).filter (fun j : Fin n ↦ z j = 0),
        (binColSet k (z j)).card) = ∏ _j ∈ Z0, k := by
      rw [hfilt]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [(Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2, card_binColSet_zero hk]
    have hright : (∏ j ∈ (Finset.univ.erase p).filter (fun j : Fin n ↦ ¬(z j = 0)),
        (binColSet k (z j)).card) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [bin_eq_one_of_ne_zero (Finset.mem_filter.mp hj).2, card_binColSet_one]
    rw [hleft, hright, mul_one]
  rw [hprod_rest, Finset.prod_const, hZ0_card]

private lemma card_delTailExtensions_succ {k m : ℕ} (hk : 1 ≤ k) (y : Fin m → Fin 2) :
    (delTailExtensions hk (n := m + 1) y).card =
      delTailExtCount (m + 1) k (hammingNorm y) := by
  classical
  let onesSet : Finset (Fin m) := Finset.univ.filter fun i ↦ y i = 1
  set w : ℕ := hammingNorm y
  have hw_eq : onesSet.card = w := by
    simp only [w, hammingNorm, onesSet]
    congr 1
    ext i
    rcases fin2_cases (y i) with h | h <;> simp [h]
  let onesEmb : Fin w ↪o Fin m := onesSet.orderEmbOfFin hw_eq
  have hones_mem : ∀ r : Fin w, y (onesEmb r) = 1 := fun r ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem onesSet hw_eq r)).2
  have hones_iff : ∀ i : Fin m, y i = 1 ↔ ∃ r : Fin w, onesEmb r = i := fun i ↦ by
    constructor
    · intro hi
      have hmem : i ∈ onesSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      let iso := onesSet.orderIsoOfFin hw_eq
      exact ⟨iso.symm ⟨i, hmem⟩, by simp [onesEmb, Finset.orderEmbOfFin, iso]⟩
    · rintro ⟨r, rfl⟩; exact hones_mem r
  let insPos : Fin (w + 1) → Fin (m + 1) :=
    Fin.cases 0 (fun r : Fin w ↦ (onesEmb r).succ)
  let z : Fin (w + 1) → Fin (m + 1) → Fin 2 :=
    fun j ↦ Fin.insertNth (α := fun _ ↦ Fin 2) (insPos j) 0 y
  have hz_sub : ∀ j : Fin (w + 1), IsSubseqOf (z j) y := fun j ↦ by
    rw [isSubseqOf_one_iff_deleteAt (Nat.succ_pos m)]
    refine ⟨insPos j, ?_⟩
    ext i
    simp [TauCeti.deleteAt_apply, Fin.deleteIdx_succ, z]
  have hz_wt : ∀ j : Fin (w + 1), hammingNorm (z j) = w := fun j ↦ by
    have hnorm : hammingNorm (z j) = ∑ t : Fin (m + 1), if z j t ≠ 0 then 1 else 0 := by
      rw [hammingNorm, Finset.card_filter]
    rw [hnorm, Fin.sum_univ_succAbove _ (insPos j)]
    have h0 : z j (insPos j) = 0 := by
      dsimp only [z]
      exact Fin.insertNth_apply_same (α := fun _ ↦ Fin 2) (insPos j) 0 y
    have hrest : (∑ i : Fin m, if z j ((insPos j).succAbove i) ≠ 0 then 1 else 0) = w := by
      change (∑ i : Fin m, if z j ((insPos j).succAbove i) ≠ 0 then 1 else 0) = hammingNorm y
      rw [hammingNorm, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [z, Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2)]
    rw [h0, hrest]
    simp
  have hz_insPos_val : ∀ (j : Fin w), (z j.succ) (insPos j.succ) = 0 := fun j ↦ by
    dsimp only [z]
    exact Fin.insertNth_apply_same (α := fun _ ↦ Fin 2) (insPos j.succ) 0 y
  have hz_prev_one : ∀ (p : Fin (w + 1)) (j : Fin w), p ≤ j.castSucc →
      (z p) (insPos j.succ) = 1 := by
    intro p j hpj
    have hins_le : insPos p ≤ (onesEmb j).castSucc := by
      cases p using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ p' =>
        have hp' : p' < j := Fin.succ_le_castSucc_iff.mp hpj
        have he := onesEmb.strictMono hp'
        simpa [insPos, Fin.succ_le_castSucc_iff] using he
    have hsucc_ab : (insPos p).succAbove (onesEmb j) = insPos j.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ hins_le]
      rfl
    rw [← hsucc_ab]
    dsimp only [z]
    rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2)]
    exact hones_mem j
  have hins_lt : ∀ j : Fin w, insPos j.castSucc < insPos j.succ := fun j ↦ by
    by_cases hj0 : j.val = 0
    · have hjc : j.castSucc = 0 := Fin.ext hj0
      rw [hjc]
      simp [insPos, Fin.succ_pos]
    · let j' : Fin w := ⟨j.val - 1, by omega⟩
      have hjc : j.castSucc = j'.succ := Fin.ext (by simp [j']; omega)
      have hj'_lt : j' < j := Fin.lt_def.mpr (by simp [j']; omega)
      rw [hjc]
      simpa [insPos, Fin.succ_lt_succ_iff] using onesEmb.strictMono hj'_lt
  have hz_step_le : ∀ (j : Fin w) (tail : Fin (k - 1) → Fin (m + 1) → Fin 2),
      (∀ t : Fin (m + 1), Monotone (Fin.cons (z j.succ t) (fun i ↦ tail i t))) →
      (∀ h : 1 < k, tail ⟨0, Nat.sub_pos_of_lt h⟩ (insPos j.succ) ≠ 0) →
      ∀ t : Fin (m + 1), Monotone (Fin.cons (z j.castSucc t) (fun i ↦ tail i t)) := by
    intro j tail hm ht1 t
    obtain ⟨hm0, hm_tail⟩ := (monotone_finCons_iff _ _).mp (hm t)
    by_cases heq_j : t = insPos j.succ
    · subst heq_j
      rw [monotone_finCons_iff]
      refine ⟨fun i ↦ ?_, hm_tail⟩
      by_cases hk1 : k = 1
      · exfalso; have hlt_i := i.isLt; omega
      · have hk2 : 1 < k := by omega
        have htail0 : tail ⟨0, Nat.sub_pos_of_lt hk2⟩ (insPos j.succ) = 1 :=
          bin_eq_one_of_ne_zero (ht1 hk2)
        have h0i : tail ⟨0, Nat.sub_pos_of_lt hk2⟩ (insPos j.succ) ≤
            tail i (insPos j.succ) :=
          hm_tail (Fin.le_def.mpr (Nat.zero_le _))
        rw [htail0] at h0i
        have hle1 : z j.castSucc (insPos j.succ) ≤ (1 : Fin 2) :=
          Fin.le_def.mpr (Nat.lt_succ_iff.mp (z j.castSucc (insPos j.succ)).isLt)
        exact hle1.trans h0i
    · have hcol : z j.castSucc t ≤ z j.succ t := by
        by_cases hlt : t < insPos j.castSucc
        · have hlt2 : t < insPos j.succ := hlt.trans (hins_lt j)
          obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hlt.ne
          have hu1 : (insPos j.castSucc).succAbove u = u.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _
              (by simpa [Fin.succAbove_of_castSucc_lt] using hlt)
          have hlt_u : u.castSucc < insPos j.succ := by
            have hlt2' : (insPos j.castSucc).succAbove u < insPos j.succ := hlt2
            simpa [hu1] using hlt2'
          have hu2 : (insPos j.succ).succAbove u = u.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ hlt_u
          have h1 : z j.castSucc ((insPos j.castSucc).succAbove u) = y u := by
            dsimp only [z]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2) _ _ _ _
          have h2 : z j.succ ((insPos j.castSucc).succAbove u) = y u := by
            dsimp only [z]
            rw [hu1, ← hu2, Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2)]
          rw [h1, h2]
        · have hle : insPos j.castSucc ≤ t := not_lt.mp hlt
          by_cases hgt : insPos j.succ < t
          · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hgt.ne'
            have hgt' : insPos j.castSucc < (insPos j.succ).succAbove u :=
              lt_of_lt_of_le (hins_lt j) hgt.le
            have hu1 : (insPos j.succ).succAbove u = u.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by
                by_contra hnot
                have hlt_u : u.castSucc < insPos j.succ := not_le.mp hnot
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt_u] at hgt
                exact absurd hlt_u (not_lt.mpr hgt.le))
            have hu2 : (insPos j.castSucc).succAbove u = u.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by
                by_contra hnot
                rw [hu1] at hgt'
                have hlt_u : u.val < (insPos j.castSucc).val := not_le.mp hnot
                have hgt_val : (insPos j.castSucc).val < u.val + 1 := hgt'
                omega)
            have h1 : z j.succ ((insPos j.succ).succAbove u) = y u := by
              dsimp only [z]
              exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2) _ _ _ _
            have h2 : z j.castSucc ((insPos j.succ).succAbove u) = y u := by
              dsimp only [z]
              rw [hu1, ← hu2, Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2)]
            rw [h1, h2]
          · have hlt_succ : t < insPos j.succ := lt_of_le_of_ne (not_lt.mp hgt) heq_j
            by_cases heq_prev : t = insPos j.castSucc
            · subst heq_prev
              dsimp only [z]
              rw [Fin.insertNth_apply_same (α := fun _ ↦ Fin 2)]
              exact Fin.zero_le _
            · have hgt_prev : insPos j.castSucc < t := lt_of_le_of_ne hle (Ne.symm heq_prev)
              have ht_pos : 0 < t.val := lt_of_le_of_lt (Nat.zero_le _) hgt_prev
              let u : Fin m := ⟨t.val - 1, by have hlt_t := t.isLt; omega⟩
              have hu_ab : (insPos j.castSucc).succAbove u = t := by
                have hu_ge : insPos j.castSucc ≤ u.castSucc := Fin.le_def.mpr (by
                  have hval : (insPos j.castSucc).val < t.val := hgt_prev
                  change (insPos j.castSucc).val ≤ t.val - 1
                  omega)
                rw [Fin.succAbove_of_le_castSucc _ _ hu_ge]
                ext; dsimp [u]; omega
              have hyu_zero : y u = 0 := by
                by_contra hne0
                obtain ⟨r, hr⟩ := (hones_iff u).mp (bin_eq_one_of_ne_zero hne0)
                have hr_lt : r < j := by
                  have hlt1 : u.val < (onesEmb j).val := by
                    have hlt_s : t.val < (insPos j.succ).val := hlt_succ
                    change t.val < (onesEmb j).val + 1 at hlt_s
                    dsimp [u]; omega
                  rw [← hr] at hlt1
                  exact onesEmb.strictMono.lt_iff_lt.mp hlt1
                by_cases hj0 : j.val = 0
                · have hr_lt0 : r.val < 0 := hj0 ▸ hr_lt
                  omega
                · let j' : Fin w := ⟨j.val - 1, by omega⟩
                  have hjc : j.castSucc = j'.succ := Fin.ext (by simp [j']; omega)
                  have hprev_val : (insPos j.castSucc).val = (onesEmb j').val + 1 := by
                    rw [hjc]; rfl
                  have hge_r : (onesEmb j').val + 1 ≤ u.val := by
                    have h2 : (insPos j.castSucc).val < t.val := hgt_prev
                    rw [hprev_val] at h2
                    dsimp [u]; omega
                  have hr_le : r ≤ j' := Fin.le_def.mpr (by
                    have hlt_r : r.val < j.val := hr_lt
                    change r.val ≤ j.val - 1; omega)
                  have hr_le_j' : (onesEmb r).val ≤ (onesEmb j').val := onesEmb.monotone hr_le
                  rw [hr] at hr_le_j'
                  omega
              dsimp only [z]
              rw [← hu_ab, Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2), hyu_zero]
              exact Fin.zero_le _
      exact (monotone_finCons_iff _ _).mpr ⟨fun i ↦ hcol.trans (hm0 i), hm_tail⟩
  have hcover : delTailExtensions hk (n := m + 1) y =
      (Finset.univ : Finset (Fin (w + 1))).biUnion fun j ↦
        Finset.univ.filter fun tail : Fin (k - 1) → Fin (m + 1) → Fin 2 ↦
          ∀ t : Fin (m + 1), Monotone (Fin.cons (z j t) (fun i ↦ tail i t)) := by
    ext tail
    rw [mem_delTailExtensions_iff, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, htail⟩
      rw [isSubseqOf_one_iff_deleteAt (Nat.succ_pos m)] at hs
      rcases hs with ⟨d, hd⟩
      let s1 : Fin (m + 1) → Fin 2 := Function.update (seqRow s ⟨0, hk⟩) d 0
      have hs1_del : y = TauCeti.deleteAt s1 d := by
        ext i
        have hi := congrFun hd i
        simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ, s1,
          Function.update_of_ne (Fin.succAbove_ne d i)] at hi ⊢
        exact congrArg Fin.val hi
      have hs1_eq : s1 = Fin.insertNth (α := fun _ ↦ Fin 2) d 0 y := by
        ext t
        by_cases ht : t = d
        · subst ht; simp [s1]
        · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq ht
          have hu := congrFun hs1_del u
          simp only [TauCeti.deleteAt_apply, Fin.deleteIdx_succ] at hu
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2), ← hu]
      have hs1_le : ∀ t : Fin (m + 1), s1 t ≤ seqRow s ⟨0, hk⟩ t := fun t ↦ by
        by_cases ht : t = d
        · subst ht; simp [s1]
        · simp [s1, ht]
      let p_set : Finset (Fin (w + 1)) := Finset.univ.filter fun j ↦ insPos j ≤ d
      have hp_ne : p_set.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le _⟩⟩
      let j₀ := p_set.max' hp_ne
      have hj₀_le : insPos j₀ ≤ d := (Finset.mem_filter.mp (Finset.max'_mem p_set hp_ne)).2
      have hz_eq_s1 : z j₀ = s1 := by
        rw [hs1_eq]
        ext t
        by_cases hlt : t < insPos j₀
        · have hlt2 : t < d := lt_of_lt_of_le hlt hj₀_le
          obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hlt.ne
          have hu1 : (insPos j₀).succAbove u = u.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _
              (by simpa [Fin.succAbove_of_castSucc_lt] using hlt)
          have hlt_u : u.castSucc < d := by rw [← hu1]; exact hlt2
          have hu2 : d.succAbove u = u.castSucc := Fin.succAbove_of_castSucc_lt _ _ hlt_u
          have hL : z j₀ ((insPos j₀).succAbove u) = y u := by
            dsimp only [z]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2) _ _ _ _
          have hR : Fin.insertNth (α := fun _ ↦ Fin 2) d 0 y ((insPos j₀).succAbove u) = y u := by
            rw [hu1, ← hu2]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2) _ _ _ _
          rw [hL, hR]
        · have hle : insPos j₀ ≤ t := not_lt.mp hlt
          by_cases hgt : d < t
          · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hgt.ne'
            have hu1 : d.succAbove u = u.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by
                by_contra hnot
                have hcast := Fin.succAbove_of_castSucc_lt d u (not_le.mp hnot)
                rw [hcast] at hgt
                exact absurd (not_le.mp hnot) (not_lt.mpr hgt.le))
            have hle_u : insPos j₀ ≤ u.castSucc := by
              by_contra hnot
              have h1 : (insPos j₀).val ≤ d.val := hj₀_le
              have h2 : d.val < u.val + 1 := by
                have hgt' : d.val < (d.succAbove u).val := hgt
                rw [hu1] at hgt'
                exact hgt'
              have h3 : u.val < (insPos j₀).val := not_le.mp hnot
              omega
            have hu2 : (insPos j₀).succAbove u = u.succ :=
              Fin.succAbove_of_le_castSucc _ _ hle_u
            have hL : z j₀ (d.succAbove u) = y u := by
              dsimp only [z]
              rw [hu1, ← hu2]
              exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2) _ _ _ _
            have hR : Fin.insertNth (α := fun _ ↦ Fin 2) d 0 y (d.succAbove u) = y u :=
              Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2) _ _ _ _
            rw [hL, hR]
          · have hle_d : t ≤ d := not_lt.mp hgt
            have hs1_t : Fin.insertNth (α := fun _ ↦ Fin 2) d 0 y t = 0 := by
              by_cases htd : t = d
              · subst htd; exact Fin.insertNth_apply_same (α := fun _ ↦ Fin 2) _ _ _
              · have htd_lt : t < d := lt_of_le_of_ne hle_d htd
                obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq htd
                have hu1 : d.succAbove u = u.castSucc :=
                  Fin.succAbove_of_castSucc_lt _ _ (by
                    by_contra hnot
                    have hcast := Fin.succAbove_of_le_castSucc d u (not_lt.mp hnot)
                    have hdv : (d.succAbove u).val < d.val := htd_lt
                    rw [hcast] at hdv
                    have hdu : d.val ≤ u.val := not_lt.mp hnot
                    change u.val + 1 < d.val at hdv
                    omega)
                rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2)]
                by_contra hne0
                obtain ⟨r, hr⟩ := (hones_iff u).mp (bin_eq_one_of_ne_zero hne0)
                have hlt_r : insPos r.succ ≤ d := by
                  have hdv : (d.succAbove u).val < d.val := htd_lt
                  rw [hu1] at hdv
                  change (onesEmb r).val + 1 ≤ d.val
                  rw [hr]
                  exact hdv
                have hr_le : r.succ ≤ j₀ := Finset.le_max' p_set r.succ
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r⟩)
                have hpos_r : (insPos r.succ).val ≤ (insPos j₀).val := by
                  cases hj0_eq : j₀ using Fin.cases with
                  | zero =>
                    exfalso
                    exact absurd (hj0_eq ▸ hr_le) (not_le_of_gt (Fin.succ_pos r))
                  | succ j0' =>
                    have hmono := onesEmb.monotone (Fin.succ_le_succ_iff.mp (hj0_eq ▸ hr_le))
                    simp only [insPos, Fin.cases_succ, Fin.val_succ]
                    omega
                have hle_t : (insPos j₀).val ≤ (d.succAbove u).val := hle
                have hu_val : u.val = (d.succAbove u).val := (congrArg Fin.val hu1).symm
                have hones_le : (onesEmb r).val + 1 ≤ u.val := by
                  have hval_r : (insPos r.succ).val = (onesEmb r).val + 1 := rfl
                  omega
                rw [hr] at hones_le
                omega
            have hzj_t : z j₀ t = 0 := by
              by_cases htj : t = insPos j₀
              · subst htj
                dsimp only [z]
                exact Fin.insertNth_apply_same (α := fun _ ↦ Fin 2) _ _ _
              · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq htj
                have hgt_j : insPos j₀ < (insPos j₀).succAbove u :=
                  lt_of_le_of_ne hle (Ne.symm htj)
                have hu1 : (insPos j₀).succAbove u = u.succ :=
                  Fin.succAbove_of_le_castSucc _ _ (by
                    by_contra hnot
                    have hcast := Fin.succAbove_of_castSucc_lt (insPos j₀) u (not_le.mp hnot)
                    rw [hcast] at hgt_j
                    have huj : u.val < (insPos j₀).val := not_le.mp hnot
                    omega)
                dsimp only [z]
                rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2)]
                by_contra hne0
                obtain ⟨r, hr⟩ := (hones_iff u).mp (bin_eq_one_of_ne_zero hne0)
                have hlt_r : insPos r.succ ≤ d := by
                  have h1 : (u.succ).val ≤ d.val := by rw [← hu1]; exact hle_d
                  change (onesEmb r).val + 1 ≤ d.val
                  rw [hr]
                  exact h1
                have hr_le : r.succ ≤ j₀ := Finset.le_max' p_set r.succ
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r⟩)
                have hle_ins : (insPos j₀).val ≤ u.val := by
                  have hlt_j : (insPos j₀).val < ((insPos j₀).succAbove u).val := hgt_j
                  rw [hu1] at hlt_j
                  change (insPos j₀).val < u.val + 1 at hlt_j
                  omega
                cases hj0_eq : j₀ using Fin.cases with
                | zero =>
                  exfalso
                  exact absurd (hj0_eq ▸ hr_le) (not_le_of_gt (Fin.succ_pos r))
                | succ j0' =>
                  have h1 := onesEmb.monotone (Fin.succ_le_succ_iff.mp (hj0_eq ▸ hr_le))
                  have hle_ins' : (insPos j0'.succ).val ≤ u.val := hj0_eq ▸ hle_ins
                  change (onesEmb j0').val + 1 ≤ u.val at hle_ins'
                  rw [hr] at h1
                  omega
            rw [hzj_t, hs1_t]
      refine ⟨j₀, fun t ↦ ?_⟩
      rw [hz_eq_s1, monotone_finCons_iff]
      refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
      · have hle0 : (⟨0, hk⟩ : Fin k) ≤ ⟨i.val + 1, by omega⟩ := Fin.le_def.mpr (Nat.zero_le _)
        have h0 := (hs1_le t).trans ((s t).mono hle0)
        simpa [seqRow_apply, ← htail i] using h0
      · have hle_ab : (⟨a.val + 1, by omega⟩ : Fin k) ≤ ⟨b.val + 1, by omega⟩ :=
          Fin.le_def.mpr (Nat.add_le_add_right hab 1)
        have hmono := (s t).mono hle_ab
        simpa [seqRow_apply, ← htail] using hmono
    · rintro ⟨j, hmon⟩
      let colVec (t : Fin (m + 1)) (i : Fin k) : Fin 2 :=
        @Fin.cons (k - 1) (fun _ ↦ Fin 2) (z j t) (fun r ↦ tail r t)
          (i.cast (Nat.sub_add_cancel hk).symm)
      let s : OrderedSeq 2 k (m + 1) := fun t ↦
        ⟨colVec t, (hmon t).comp (Fin.castOrderIso (Nat.sub_add_cancel hk).symm).monotone⟩
      refine ⟨s, ?_, fun i ↦ ?_⟩
      · have hs0 : seqRow s ⟨0, hk⟩ = z j := by
          ext t
          have h0 : (⟨0, hk⟩ : Fin k).cast (Nat.sub_add_cancel hk).symm = 0 := rfl
          simp only [seqRow_apply, s, colVec]
          rw [h0, Fin.cons_zero]
        rw [hs0]
        exact hz_sub j
      · funext t
        have hi : (⟨i.val + 1, by omega⟩ : Fin k).cast (Nat.sub_add_cancel hk).symm =
            i.succ := rfl
        simp only [seqRow_apply, s, colVec]
        rw [hi, Fin.cons_succ]
  rw [hcover]
  let T (j : Fin (w + 1)) : Finset (Fin (k - 1) → Fin (m + 1) → Fin 2) :=
    Finset.univ.filter fun tail ↦
      ∀ t : Fin (m + 1), Monotone (Fin.cons (z j t) (fun i ↦ tail i t))
  have hT_card : ∀ j : Fin (w + 1), (T j).card = k ^ (m + 1 - w) := fun j ↦ by
    simpa [T, hz_wt j] using card_tail_of_head hk (z j)
  let P (n' : ℕ) : Finset (Fin (k - 1) → Fin (m + 1) → Fin 2) :=
    (Finset.univ.filter fun j : Fin (w + 1) ↦ j.val < n').biUnion T
  have hP_card : ∀ n' : ℕ, 1 ≤ n' → n' ≤ w + 1 →
      (P n').card = k ^ (m + 1 - w) + (n' - 1) * (k - 1) * k ^ (m - w) := by
    intro n' hn1 hn'
    induction n' with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        have hP1 : P 1 = T 0 := by
          ext tail
          simp only [P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, ht⟩
            have hjeq : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
            rw [hjeq] at ht
            exact ht
          · intro ht
            exact ⟨0, Nat.zero_lt_one, ht⟩
        rw [hP1, hT_card 0]
        simp
      · have hih := ih (by omega) (by omega)
        obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
        let j : Fin w := ⟨d', by omega⟩
        have hP_split : P (d' + 2) = P (d' + 1) ∪ T j.succ := by
          ext tail
          simp only [P, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨i, hi, ht⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact Or.inl ⟨i, hlt, ht⟩
            · have hieq : j.succ = i := Fin.ext (by simp [j, heq])
              rw [← hieq] at ht
              exact Or.inr ht
          · rintro (⟨i, hi, ht⟩ | ht)
            · exact ⟨i, Nat.lt_succ_of_lt hi, ht⟩
            · exact ⟨j.succ, by simp [j], ht⟩
        have hdiff_eq : T j.succ \ P (d' + 1) =
            Finset.univ.filter fun tail : Fin (k - 1) → Fin (m + 1) → Fin 2 ↦
              (∀ t : Fin (m + 1), Monotone (Fin.cons (z j.succ t) (fun i ↦ tail i t))) ∧
                (∃ h : 1 < k, tail ⟨0, Nat.sub_pos_of_lt h⟩ (insPos j.succ) = 0) := by
          ext tail
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, T, P,
            Finset.mem_biUnion]
          constructor
          · rintro ⟨hm, hnot⟩
            by_cases hk1 : k = 1
            · exfalso
              apply hnot
              refine ⟨j.castSucc, by simp [j], fun t a b _ ↦ ?_⟩
              have hab : a = b := Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)
              rw [hab]
            · have hk2 : 1 < k := by omega
              refine ⟨hm, hk2, ?_⟩
              by_contra hne0
              apply hnot
              refine ⟨j.castSucc, by simp [j], hz_step_le j tail hm (fun _ ↦ hne0)⟩
          · rintro ⟨hm, hk2, hp0⟩
            refine ⟨hm, ?_⟩
            rintro ⟨p, hp, hmp⟩
            have hp_le : p ≤ j.castSucc := Fin.le_def.mpr (by dsimp [j] at hp ⊢; omega)
            have h1 := hz_prev_one p j hp_le
            have hmon := hmp (insPos j.succ)
              (Fin.zero_le (⟨0, Nat.sub_pos_of_lt hk2⟩ : Fin (k - 1)).succ)
            change z p (insPos j.succ) ≤ tail ⟨0, Nat.sub_pos_of_lt hk2⟩ (insPos j.succ) at hmon
            rw [h1, hp0] at hmon
            exact absurd hmon (by decide)
        have hdiff_card : (T j.succ \ P (d' + 1)).card = (k - 1) * k ^ (m - w) := by
          rw [hdiff_eq]
          have hsub : m + 1 - w - 1 = m - w := by omega
          simpa [hz_wt j.succ, hsub] using
            card_tail_of_head_zeroAt hk (z j.succ) (insPos j.succ) (hz_insPos_val j)
        rw [hP_split, ← Finset.union_sdiff_self_eq_union,
          Finset.card_union_of_disjoint disjoint_sdiff_self_right, hih, hdiff_card]
        rw [Nat.succ_sub_one, show d' + 2 - 1 = d' + 1 by omega]
        ring
  have hP_all : (Finset.univ.biUnion T) = P (w + 1) := by
    ext tail
    simp only [P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun a ↦ ⟨fun h ↦ ⟨a.isLt, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hP_all, hP_card (w + 1) (by omega) le_rfl]
  have hsub : m + 1 - w - 1 = m - w := by omega
  simp [delTailExtCount_def, hsub]

/-- Proposition 4.1 (`prop_GSPB1`): for any binary sequence $\mathbf{y} \in \{0,1\}^{n-1}$ of
Hamming weight $w$ ($1 \le n$, $1 \le k$), $t(\mathbf{y}) = t(n, k; w) =
k^{n - w} + w (k - 1) k^{n - w - 1}$. -/
theorem card_delTailExtensions_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (y : Fin (n - 1) → Fin 2) :
    (delTailExtensions hk y).card = delTailExtCount n k (hammingNorm y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact card_delTailExtensions_succ hk y

end Prop41

end Papers.arxiv_2602_16406
