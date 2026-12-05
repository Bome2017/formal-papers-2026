module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Disjoint Bell
   measurements enable near-projective GHZ certification", arXiv:2606.09947,
   https://arxiv.org/abs/2606.09947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Perfect Matchings and Cut-Avoidance Probabilities

This module formalizes quasi-perfect matchings (Section 3.1, Definition 5), uniform sampling from
random permutations (Section 3.2), and the exact cut-avoidance probabilities and maxima for even
and odd `n` (Section 5, Lemmas `lem:even-count` and `lem:odd-count`) of Hyunho Cha and Jungwoo
Lee, *Disjoint Bell measurements enable near-projective GHZ certification* (`arXiv:2606.09947`),
building directly on `TauCeti.PerfectMatching` and `TauCeti.card_perfectMatching`.

## Main definitions

* `Papers.arxiv_2606_09947.extDoubleFactorial`: extended double factorial on `ℤ` satisfying the
  convention `(-1)!! = 1` and `n!!` for `n : ℕ` (Section 3.1).
* `Papers.arxiv_2606_09947.QuasiPerfectMatching`: a quasi-perfect matching of a finite type `α`
  represented as an involution with `Fintype.card α % 2` fixed points (Section 3.1, Definition 5),
  with unordered pairs `pairs`, partition blocks `blocks`, and unique `singleton` for odd size.
* `Papers.arxiv_2606_09947.QuasiPerfectMatching.ofPerm`: pairing consecutive elements of a
  permutation of `Fin n` (Section 3.2).
* `Papers.arxiv_2606_09947.QuasiPerfectMatching.avoidsCut`,
  `Papers.arxiv_2606_09947.QuasiPerfectMatching.cutAvoidProb`,
  `Papers.arxiv_2606_09947.QuasiPerfectMatching.evenCutProb`,
  `Papers.arxiv_2606_09947.QuasiPerfectMatching.oddCutProb`: cut avoidance and closed-form
  probabilities.

## Main results

* `Papers.arxiv_2606_09947.QuasiPerfectMatching.card_quasiPerfectMatching_even`,
  `Papers.arxiv_2606_09947.QuasiPerfectMatching.card_quasiPerfectMatching_odd`: exact counts
  `(n - 1)!!` and `n (n - 2)!!` (Section 3.1).
* `Papers.arxiv_2606_09947.QuasiPerfectMatching.card_fiber_ofPerm_eq`: uniformity of `ofPerm`
  (Section 3.2).
* `Papers.arxiv_2606_09947.QuasiPerfectMatching.cutAvoidProb_even`,
  `Papers.arxiv_2606_09947.QuasiPerfectMatching.isGreatest_evenCutProb`: Lemma `lem:even-count`.
* `Papers.arxiv_2606_09947.QuasiPerfectMatching.cutAvoidProb_odd`,
  `Papers.arxiv_2606_09947.QuasiPerfectMatching.isGreatest_oddCutProb`: Lemma `lem:odd-count`.
-/

public section

namespace Papers.arxiv_2606_09947

open Finset TauCeti
open scoped Nat

section DoubleFactorial

/-- Extended double factorial on `ℤ`, agreeing with `n‼` on nonnegative integers and obeying
the convention `(-1)!! = 1` (Section 3.1). -/
def extDoubleFactorial : ℤ → ℕ
  | Int.ofNat n => n‼
  | Int.negSucc 0 => 1
  | Int.negSucc (_ + 1) => 0

/-- On natural numbers, `extDoubleFactorial` agrees with `Nat.doubleFactorial`. -/
@[simp]
theorem extDoubleFactorial_ofNat (n : ℕ) : extDoubleFactorial (n : ℤ) = n‼ := by rfl

/-- The convention `(-1)!! = 1` (Section 3.1). -/
@[simp]
theorem extDoubleFactorial_neg_one : extDoubleFactorial (-1) = 1 := by rfl

/-- Bridge to `(2 * m - 1)‼`: `extDoubleFactorial (2 * m - 1) = (2 * m - 1)‼` for all `m : ℕ`. -/
theorem extDoubleFactorial_two_mul_sub_one (m : ℕ) :
    extDoubleFactorial (2 * (m : ℤ) - 1) = (2 * m - 1)‼ := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 : (2 * ((m + 1 : ℕ) : ℤ) - 1) = ((2 * (m + 1) - 1 : ℕ) : ℤ) := by omega
    rw [h1, extDoubleFactorial_ofNat]

/-- Positivity of `extDoubleFactorial z` for all `z ≥ -1`. -/
theorem extDoubleFactorial_pos {z : ℤ} (hz : -1 ≤ z) : 0 < extDoubleFactorial z := by
  cases z with
  | ofNat n => exact Nat.doubleFactorial_pos n
  | negSucc k =>
    cases k with
    | zero => exact Nat.one_pos
    | succ k => omega

/-- For any `k : ℕ`, `extDoubleFactorial (k - 1) = (k - 1)‼`. -/
theorem extDoubleFactorial_nat_sub_one (k : ℕ) :
    extDoubleFactorial ((k : ℤ) - 1) = (k - 1)‼ := by
  cases k with
  | zero => simp
  | succ k =>
    have h : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [h, extDoubleFactorial_ofNat, Nat.add_sub_cancel]

/-- For any `k ≥ 1`, `extDoubleFactorial (k - 2) = (k - 2)‼`. -/
theorem extDoubleFactorial_nat_sub_two {k : ℕ} (hk : 1 ≤ k) :
    extDoubleFactorial ((k : ℤ) - 2) = (k - 2)‼ := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp
    | succ k =>
      have h : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
      rw [h, extDoubleFactorial_ofNat]
      simp

private theorem odd_doubleFactorial_mul_le_of_half {m j : ℕ} (hj1 : 1 ≤ j)
    (hjm : 2 * j ≤ m) :
    (2 * j - 1)‼ * (2 * (m - j) - 1)‼ ≤ (2 * m - 3)‼ := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      have hm : 2 * (m - 1) - 1 = 2 * m - 3 := by omega
      rw [hm]
      simp
    | succ j =>
      set j' := j + 1
      have hj'1 : 1 ≤ j' := Nat.succ_pos j
      have hj'm : 2 * j' ≤ m := by omega
      have hprev := ih hj'1 hj'm
      have hstep : (2 * (j' + 1) - 1)‼ * (2 * (m - (j' + 1)) - 1)‼ ≤
          (2 * j' - 1)‼ * (2 * (m - j') - 1)‼ := by
        have h1 : 2 * (j' + 1) - 1 = (2 * j' - 1) + 2 := by omega
        have h2 : 2 * (m - j') - 1 = (2 * (m - (j' + 1)) - 1) + 2 := by omega
        rw [h1, h2, Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
        have hcmp : (2 * j' - 1) + 2 ≤ (2 * (m - (j' + 1)) - 1) + 2 := by omega
        calc ((2 * j' - 1) + 2) * (2 * j' - 1)‼ * (2 * (m - (j' + 1)) - 1)‼
            = ((2 * j' - 1) + 2) * ((2 * j' - 1)‼ * (2 * (m - (j' + 1)) - 1)‼) := by ring
          _ ≤ ((2 * (m - (j' + 1)) - 1) + 2) *
                ((2 * j' - 1)‼ * (2 * (m - (j' + 1)) - 1)‼) :=
              Nat.mul_le_mul_right _ hcmp
          _ = (2 * j' - 1)‼ *
                (((2 * (m - (j' + 1)) - 1) + 2) * (2 * (m - (j' + 1)) - 1)‼) := by ring
      exact hstep.trans hprev

private theorem odd_doubleFactorial_mul_le {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    (2 * j - 1)‼ * (2 * (m - j) - 1)‼ ≤ (2 * m - 3)‼ := by
  by_cases h : 2 * j ≤ m
  · exact odd_doubleFactorial_mul_le_of_half hj1 h
  · have hsym : 2 * (m - j) ≤ m := by omega
    have h1 : 1 ≤ m - j := by omega
    have hsub : m - (m - j) = j := by omega
    have hres := odd_doubleFactorial_mul_le_of_half h1 hsym
    rw [hsub, mul_comm] at hres
    exact hres

end DoubleFactorial

/-- A quasi-perfect matching of a finite type `α` (Section 3.1, Definition 5):
an involution `perm : Equiv.Perm α` with no fixed points when `Fintype.card α` is even,
and a unique fixed point (the singleton) when `Fintype.card α` is odd. -/
@[ext]
structure QuasiPerfectMatching (α : Type*) [Fintype α] where
  /-- The underlying involution pairing matched vertices and fixing the optional singleton. -/
  perm : Equiv.Perm α
  /-- Pairing is symmetric: `perm (perm x) = x`. -/
  involutive : Function.Involutive perm
  /-- Number of fixed points equals `Fintype.card α % 2` (`0` if even, `1` if odd). -/
  card_fixed_eq : Nat.card {x : α // perm x = x} = Fintype.card α % 2

namespace QuasiPerfectMatching

private def mkInvolutivePerm {γ : Type*} (f : γ → γ) (hf : ∀ x, f (f x) = x) :
    Equiv.Perm γ :=
  ⟨f, f, hf, hf⟩

private theorem mkInvolutivePerm_apply {γ : Type*} (f : γ → γ) (hf : ∀ x, f (f x) = x)
    (x : γ) : mkInvolutivePerm f hf x = f x := rfl

private def mkPM {γ : Type*} (f : γ → γ) (hf : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    PerfectMatching γ :=
  PerfectMatching.ofInvolutive (f := f) hf hne

private theorem mkPM_apply {γ : Type*} (f : γ → γ) (hf : ∀ x, f (f x) = x)
    (hne : ∀ x, f x ≠ x) (x : γ) : (mkPM f hf hne).val x = f x :=
  PerfectMatching.ofInvolutive_apply (f := f) hf hne x

private theorem perfectMatching_heq_of_val_eq {γ : Type*} {s₁ s₂ : γ} (hs : s₁ = s₂)
    (P₁ : PerfectMatching {x : γ // x ≠ s₁}) (P₂ : PerfectMatching {x : γ // x ≠ s₂})
    (h : ∀ x (hx₁ : x ≠ s₁) (hx₂ : x ≠ s₂), (P₁.val ⟨x, hx₁⟩).1 = (P₂.val ⟨x, hx₂⟩).1) :
    HEq P₁ P₂ := by
  subst hs
  rw [heq_eq_eq]
  apply PerfectMatching.ext
  rintro ⟨x, hx⟩
  exact Subtype.ext (h x hx hx)

variable {α β : Type*} [Fintype α]

/-- `Q.perm` is an involution. -/
@[simp]
theorem apply_apply (Q : QuasiPerfectMatching α) (x : α) : Q.perm (Q.perm x) = x :=
  Q.involutive x

/-- Symmetry of the pairing relation. -/
theorem apply_eq_comm (Q : QuasiPerfectMatching α) {x y : α} :
    Q.perm x = y ↔ Q.perm y = x := by
  constructor <;> rintro rfl <;> exact Q.apply_apply _

/-- `Q.perm.symm = Q.perm`. -/
@[simp]
theorem perm_symm (Q : QuasiPerfectMatching α) : Q.perm.symm = Q.perm := by
  ext x
  exact (Q.perm.symm_apply_eq).mpr (Q.apply_apply x).symm

/-- Transport of a quasi-perfect matching along a bijection `α ≃ β`. -/
def congr [Fintype β] (e : α ≃ β) : QuasiPerfectMatching α ≃ QuasiPerfectMatching β where
  toFun Q :=
    { perm := e.permCongr Q.perm
      involutive := fun b ↦ by simp [Equiv.permCongr_apply]
      card_fixed_eq := by
        have heq : {y : β // e.permCongr Q.perm y = y} ≃ {x : α // Q.perm x = x} :=
          { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
              have h' : e (Q.perm (e.symm y)) = y := by simpa [Equiv.permCongr_apply] using hy
              exact e.injective (by simpa using h')⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨e x, by simp [Equiv.permCongr_apply, hx]⟩
            left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y)
            right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x) }
        rw [Nat.card_congr heq, Q.card_fixed_eq, Fintype.card_congr e] }
  invFun Q :=
    { perm := e.symm.permCongr Q.perm
      involutive := fun a ↦ by simp [Equiv.permCongr_apply]
      card_fixed_eq := by
        have heq : {x : α // e.symm.permCongr Q.perm x = x} ≃ {y : β // Q.perm y = y} :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
              have h' : e.symm (Q.perm (e x)) = x := by simpa [Equiv.permCongr_apply] using hx
              exact e.symm.injective (by simpa using h')⟩
            invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simp [Equiv.permCongr_apply, hy]⟩
            left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
        rw [Nat.card_congr heq, Q.card_fixed_eq, Fintype.card_congr e] }
  left_inv Q := by
    apply QuasiPerfectMatching.ext
    ext a
    simp [Equiv.permCongr_apply]
  right_inv Q := by
    apply QuasiPerfectMatching.ext
    ext b
    simp [Equiv.permCongr_apply]

/-- Evaluation of `congr` on the underlying involution. -/
theorem congr_perm_apply [Fintype β] (e : α ≃ β) (Q : QuasiPerfectMatching α) (b : β) :
    (congr e Q).perm b = e (Q.perm (e.symm b)) := by
  simp [congr, Equiv.permCongr_apply]

/-- When `Fintype.card α` is even, `Q.perm` has no fixed points. -/
theorem apply_ne_of_even (Q : QuasiPerfectMatching α) (heven : Even (Fintype.card α)) (x : α) :
    Q.perm x ≠ x := by
  classical
  intro hx
  have hmod : Fintype.card α % 2 = 0 := Nat.even_iff.mp heven
  have hcard := Q.card_fixed_eq
  rw [hmod, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hcard
  exact hcard.false ⟨x, hx⟩

/-- When `Fintype.card α` is odd, `Q.perm` has a unique fixed point. -/
theorem existsUnique_fixed_of_odd (Q : QuasiPerfectMatching α) (hodd : Odd (Fintype.card α)) :
    ∃! s : α, Q.perm s = s := by
  classical
  have hmod : Fintype.card α % 2 = 1 := Nat.odd_iff.mp hodd
  have hcard : Fintype.card {x : α // Q.perm x = x} = 1 := by
    rw [← Nat.card_eq_fintype_card, Q.card_fixed_eq, hmod]
  obtain ⟨⟨s, hs⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
  exact ⟨s, hs, fun t ht ↦ congrArg Subtype.val (huniq ⟨t, ht⟩)⟩

/-- The unique singleton `s(Q)` of a quasi-perfect matching when `Fintype.card α` is odd
(Section 3.1, Definition 5). -/
noncomputable def singleton (Q : QuasiPerfectMatching α) (hodd : Odd (Fintype.card α)) : α :=
  (Q.existsUnique_fixed_of_odd hodd).choose

/-- The singleton `s(Q)` is fixed by `Q.perm`. -/
theorem perm_singleton (Q : QuasiPerfectMatching α) (hodd : Odd (Fintype.card α)) :
    Q.perm (Q.singleton hodd) = Q.singleton hodd :=
  (Q.existsUnique_fixed_of_odd hodd).choose_spec.1

/-- An element is fixed by `Q.perm` iff it equals `Q.singleton`. -/
theorem perm_eq_self_iff_eq_singleton (Q : QuasiPerfectMatching α)
    (hodd : Odd (Fintype.card α)) (x : α) :
    Q.perm x = x ↔ x = Q.singleton hodd :=
  ⟨fun hx ↦ (Q.existsUnique_fixed_of_odd hodd).choose_spec.2 x hx,
    fun hx ↦ hx ▸ Q.perm_singleton hodd⟩

section Decidable

variable [DecidableEq α]

instance instDecidableEq : DecidableEq (QuasiPerfectMatching α) :=
  fun Q₁ Q₂ ↦ decidable_of_iff (Q₁.perm = Q₂.perm)
    ⟨fun h ↦ QuasiPerfectMatching.ext h, fun h ↦ by rw [h]⟩

instance instFintype : Fintype (QuasiPerfectMatching α) :=
  let P (f : Equiv.Perm α) : Prop :=
    (∀ x, f (f x) = x) ∧ (Finset.univ.filter fun x : α ↦ f x = x).card = Fintype.card α % 2
  have hcard_eq : ∀ f : Equiv.Perm α,
      (Finset.univ.filter fun x : α ↦ f x = x).card = Nat.card {x : α // f x = x} := fun f ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  Fintype.ofEquiv { f : Equiv.Perm α // P f }
    { toFun := fun ⟨f, h1, h2⟩ ↦ ⟨f, h1, by rw [← hcard_eq f]; exact h2⟩
      invFun := fun Q ↦ ⟨Q.perm, Q.involutive, by rw [hcard_eq Q.perm]; exact Q.card_fixed_eq⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The set `M(Q)` of unordered pairs in a quasi-perfect matching `Q` (Section 3.1). -/
def pairs (Q : QuasiPerfectMatching α) : Finset (Finset α) :=
  (Finset.univ.filter fun i : α ↦ Q.perm i ≠ i).image fun i ↦ {i, Q.perm i}

/-- All orbit blocks of `Q`: pairs `{i, Q.perm i}` plus the singleton `{s(Q)}` when odd. -/
def blocks (Q : QuasiPerfectMatching α) : Finset (Finset α) :=
  Finset.univ.image fun i : α ↦ {i, Q.perm i}

/-- Membership characterization for `Q.pairs`. -/
theorem mem_pairs_iff (Q : QuasiPerfectMatching α) {e : Finset α} :
    e ∈ Q.pairs ↔ ∃ i : α, Q.perm i ≠ i ∧ {i, Q.perm i} = e := by
  simp [pairs]

/-- Membership characterization for `Q.blocks`. -/
theorem mem_blocks_iff (Q : QuasiPerfectMatching α) {b : Finset α} :
    b ∈ Q.blocks ↔ ∃ i : α, {i, Q.perm i} = b := by
  simp [blocks]

/-- Every pair is a block of `Q`. -/
theorem pairs_subset_blocks (Q : QuasiPerfectMatching α) : Q.pairs ⊆ Q.blocks := by
  intro e he
  rcases (mem_pairs_iff Q).mp he with ⟨i, _, rfl⟩
  exact (mem_blocks_iff Q).mpr ⟨i, rfl⟩

/-- Every pair in `Q.pairs` has cardinality `2`. -/
theorem card_eq_two_of_mem_pairs (Q : QuasiPerfectMatching α) {e : Finset α} (he : e ∈ Q.pairs) :
    e.card = 2 := by
  rcases (mem_pairs_iff Q).mp he with ⟨i, hi, rfl⟩
  exact Finset.card_pair hi.symm

/-- Every block in `Q.blocks` is nonempty. -/
theorem nonempty_of_mem_blocks (Q : QuasiPerfectMatching α) {b : Finset α} (hb : b ∈ Q.blocks) :
    b.Nonempty := by
  rcases (mem_blocks_iff Q).mp hb with ⟨i, rfl⟩
  exact ⟨i, Finset.mem_insert_self i _⟩

/-- Every block in `Q.blocks` is closed under `Q.perm`. -/
theorem perm_mem_of_mem_block (Q : QuasiPerfectMatching α) {b : Finset α} (hb : b ∈ Q.blocks)
    {x : α} (hx : x ∈ b) : Q.perm x ∈ b := by
  rcases (mem_blocks_iff Q).mp hb with ⟨i, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (Q.apply_apply i)

/-- Every vertex belongs to its own block `{i, Q.perm i} ∈ Q.blocks`. -/
theorem mem_block_of (Q : QuasiPerfectMatching α) (i : α) :
    ({i, Q.perm i} : Finset α) ∈ Q.blocks ∧ i ∈ ({i, Q.perm i} : Finset α) :=
  ⟨(mem_blocks_iff Q).mpr ⟨i, rfl⟩, Finset.mem_insert_self i _⟩

/-- Distinct blocks in `Q.blocks` are disjoint. -/
theorem pairwiseDisjoint_blocks (Q : QuasiPerfectMatching α) :
    (Q.blocks : Set (Finset α)).PairwiseDisjoint id := by
  intro b₁ hb₁ b₂ hb₂ hne
  rw [Finset.mem_coe, mem_blocks_iff] at hb₁ hb₂
  rcases hb₁ with ⟨i, rfl⟩
  rcases hb₂ with ⟨j, rfl⟩
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
  · rw [h]
  · rw [h]
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton, Q.apply_apply j]
    tauto
  · have hji : Q.perm j = i := by rw [← h, Q.apply_apply i]
    rw [h, hji]
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hij : i = j := Q.perm.injective h
    rw [hij]

/-- Distinct pairs in `Q.pairs` are disjoint. -/
theorem pairwiseDisjoint_pairs (Q : QuasiPerfectMatching α) :
    (Q.pairs : Set (Finset α)).PairwiseDisjoint id :=
  Q.pairwiseDisjoint_blocks.subset (Finset.coe_subset.mpr Q.pairs_subset_blocks)

/-- The blocks of `Q` partition `Finset.univ`. -/
theorem biUnion_blocks (Q : QuasiPerfectMatching α) :
    Q.blocks.biUnion id = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨{i, Q.perm i}, (mem_blocks_iff Q).mpr ⟨i, rfl⟩, Finset.mem_insert_self i _⟩

/-- Every vertex belongs to a unique block of `Q`. -/
theorem existsUnique_block_mem (Q : QuasiPerfectMatching α) (i : α) :
    ∃! b ∈ Q.blocks, i ∈ b := by
  refine ⟨{i, Q.perm i}, ⟨(mem_blocks_iff Q).mpr ⟨i, rfl⟩, Finset.mem_insert_self i _⟩, ?_⟩
  intro b ⟨hb, hib⟩
  by_contra hne
  have hdisj := Q.pairwiseDisjoint_blocks (Finset.mem_coe.mpr hb)
    (Finset.mem_coe.mpr ((mem_blocks_iff Q).mpr ⟨i, rfl⟩)) hne
  exact Finset.disjoint_left.mp hdisj hib (Finset.mem_insert_self i _)

/-- If `{i, j} ∈ Q.pairs`, then `Q.perm i = j` and `i ≠ j`. -/
theorem perm_eq_of_pair_mem_pairs (Q : QuasiPerfectMatching α) {i j : α}
    (h : ({i, j} : Finset α) ∈ Q.pairs) : Q.perm i = j ∧ i ≠ j := by
  rcases (mem_pairs_iff Q).mp h with ⟨k, hk, hkeq⟩
  have hi : i ∈ ({k, Q.perm k} : Finset α) := hkeq ▸ Finset.mem_insert_self i {j}
  have hj : j ∈ ({k, Q.perm k} : Finset α) :=
    hkeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hcard : ({i, j} : Finset α).card = 2 := by
    rw [← hkeq]
    exact Finset.card_pair hk.symm
  have hij : i ≠ j := by
    intro heq; subst heq; simp at hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with h' | h'
  · exact absurd h'.symm hij
  · exact ⟨h'.symm, hij⟩
  · exact ⟨by rw [h', Q.apply_apply k], hij⟩
  · exact absurd h'.symm hij

/-- Two distinct elements `i ≠ j` form a pair in `Q.pairs` iff `Q.perm i = j`. -/
theorem pair_mem_pairs_iff (Q : QuasiPerfectMatching α) {i j : α} (hij : i ≠ j) :
    ({i, j} : Finset α) ∈ Q.pairs ↔ Q.perm i = j := by
  constructor
  · exact fun h ↦ (Q.perm_eq_of_pair_mem_pairs h).1
  · intro h
    exact (mem_pairs_iff Q).mpr ⟨i, by rw [h]; exact hij.symm, by rw [h]⟩

/-- When `Fintype.card α` is even, `Q.blocks = Q.pairs`. -/
theorem blocks_eq_pairs_of_even (Q : QuasiPerfectMatching α) (heven : Even (Fintype.card α)) :
    Q.blocks = Q.pairs := by
  ext b
  rw [mem_blocks_iff, mem_pairs_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, Q.apply_ne_of_even heven i, rfl⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- For odd `Fintype.card α`, `Q.blocks = insert {s(Q)} Q.pairs` and `{s(Q)} ∉ Q.pairs`. -/
theorem blocks_eq_insert_singleton (Q : QuasiPerfectMatching α) (hodd : Odd (Fintype.card α)) :
    Q.blocks = insert {Q.singleton hodd} Q.pairs ∧ {Q.singleton hodd} ∉ Q.pairs := by
  refine ⟨?_, ?_⟩
  · ext b
    simp only [mem_blocks_iff, Finset.mem_insert, mem_pairs_iff]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : Q.perm i = i
      · left
        have his : i = Q.singleton hodd := (Q.perm_eq_self_iff_eq_singleton hodd i).mp hi
        rw [his, Q.perm_singleton hodd]
        simp
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, _, rfl⟩)
      · exact ⟨Q.singleton hodd, by simp [Q.perm_singleton hodd]⟩
      · exact ⟨i, rfl⟩
  · intro hmem
    have hcard := Q.card_eq_two_of_mem_pairs hmem
    simp at hcard

/-- Exact number of pairs: `|M(Q)| = Fintype.card α / 2` (for both even and odd sizes). -/
theorem card_pairs (Q : QuasiPerfectMatching α) :
    Q.pairs.card = Fintype.card α / 2 := by
  have hsum : ∑ b ∈ Q.blocks, b.card = Fintype.card α := by
    have hbu := Finset.card_biUnion (s := Q.blocks) (t := id) Q.pairwiseDisjoint_blocks
    rw [Q.biUnion_blocks, Finset.card_univ] at hbu
    simpa only [id_eq] using hbu.symm
  rcases Nat.even_or_odd (Fintype.card α) with heven | hodd
  · rw [Q.blocks_eq_pairs_of_even heven] at hsum
    have h2 : ∑ b ∈ Q.pairs, b.card = Q.pairs.card * 2 := by
      rw [Finset.sum_congr rfl fun b hb ↦ Q.card_eq_two_of_mem_pairs hb, Finset.sum_const,
        smul_eq_mul]
    omega
  · obtain ⟨hins, hnot⟩ := Q.blocks_eq_insert_singleton hodd
    rw [hins, Finset.sum_insert hnot, Finset.card_singleton] at hsum
    have h2 : ∑ b ∈ Q.pairs, b.card = Q.pairs.card * 2 := by
      rw [Finset.sum_congr rfl fun b hb ↦ Q.card_eq_two_of_mem_pairs hb, Finset.sum_const,
        smul_eq_mul]
    omega

/-- Number of blocks when even: `Fintype.card α / 2`. -/
theorem card_blocks_of_even (Q : QuasiPerfectMatching α) (heven : Even (Fintype.card α)) :
    Q.blocks.card = Fintype.card α / 2 := by
  rw [Q.blocks_eq_pairs_of_even heven, Q.card_pairs]

/-- Number of blocks when odd: `Fintype.card α / 2 + 1`. -/
theorem card_blocks_of_odd (Q : QuasiPerfectMatching α) (hodd : Odd (Fintype.card α)) :
    Q.blocks.card = Fintype.card α / 2 + 1 := by
  obtain ⟨hins, hnot⟩ := Q.blocks_eq_insert_singleton hodd
  rw [hins, Finset.card_insert_of_notMem hnot, Q.card_pairs]

/-- Equivalence between `QuasiPerfectMatching α` and `TauCeti.PerfectMatching α` for even size. -/
def equivPerfectMatching (heven : Even (Fintype.card α)) :
    QuasiPerfectMatching α ≃ PerfectMatching α where
  toFun Q := PerfectMatching.mk Q.perm Q.apply_apply (Q.apply_ne_of_even heven)
  invFun P :=
    { perm := P.val
      involutive := P.apply_apply
      card_fixed_eq := by
        have hmod : Fintype.card α % 2 = 0 := Nat.even_iff.mp heven
        rw [hmod, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨x, hx⟩ ↦ P.apply_ne x hx⟩ }
  left_inv Q := by
    apply QuasiPerfectMatching.ext
    ext x
    simp [PerfectMatching.val_mk]
  right_inv P := by
    apply PerfectMatching.ext
    intro x
    simp [PerfectMatching.val_mk]

/-- Equivalence between `QuasiPerfectMatching α` and `(s : α) × PerfectMatching {x // x ≠ s}`
for odd size. -/
noncomputable def equivSigmaPerfectMatching (hodd : Odd (Fintype.card α)) :
    QuasiPerfectMatching α ≃ (s : α) × PerfectMatching {x : α // x ≠ s} := by
  let toF : QuasiPerfectMatching α → (s : α) × PerfectMatching {x : α // x ≠ s} := fun Q ↦
    let s := Q.singleton hodd
    have hmap : ∀ x : {x : α // x ≠ s}, Q.perm x.1 ≠ s := fun ⟨x, hx⟩ h ↦
      hx (by rw [← Q.apply_apply x, h, Q.perm_singleton hodd])
    ⟨s, mkPM (fun x : {x : α // x ≠ s} ↦ ⟨Q.perm x.1, hmap x⟩)
      (fun ⟨x, _⟩ ↦ Subtype.ext (Q.apply_apply x))
      (fun ⟨x, hx⟩ h ↦ hx ((Q.perm_eq_self_iff_eq_singleton hodd x).mp (congrArg Subtype.val h)))⟩
  let invF : (s : α) × PerfectMatching {x : α // x ≠ s} → QuasiPerfectMatching α := fun p ↦
    let s := p.1
    let P := p.2
    let f : α → α := fun x ↦ if hx : x = s then s else (P.val ⟨x, hx⟩).1
    have hinv : ∀ x, f (f x) = x := by
      intro x
      by_cases hx : x = s
      · simp [f, hx]
      · have hne : (P.val ⟨x, hx⟩).1 ≠ s := (P.val ⟨x, hx⟩).2
        simp only [f, hx, hne, ↓reduceDIte]
        exact congrArg Subtype.val (P.apply_apply ⟨x, hx⟩)
    { perm := mkInvolutivePerm f hinv
      involutive := hinv
      card_fixed_eq := by
        have hmod : Fintype.card α % 2 = 1 := Nat.odd_iff.mp hodd
        rw [hmod, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
        refine ⟨⟨s, by simp [mkInvolutivePerm_apply, f]⟩, ?_⟩
        rintro ⟨x, hx⟩
        apply Subtype.ext
        by_contra hne
        have hfix : P.val ⟨x, hne⟩ = ⟨x, hne⟩ := by
          apply Subtype.ext
          simpa [mkInvolutivePerm_apply, f, hne] using hx
        exact P.apply_ne ⟨x, hne⟩ hfix }
  refine ⟨toF, invF, fun Q ↦ ?_, fun ⟨s, P⟩ ↦ ?_⟩
  · apply QuasiPerfectMatching.ext
    ext x
    change (if hx : x = Q.singleton hodd then Q.singleton hodd else ((toF Q).2.val ⟨x, hx⟩).1) =
      Q.perm x
    by_cases hx : x = Q.singleton hodd
    · rw [dite_eq_left_of_eq_true (eq_true hx), hx, Q.perm_singleton hodd]
    · rw [dite_eq_right_of_eq_false (eq_false hx)]
      dsimp only [toF]
      rw [mkPM_apply]
  · have hsing : (invF ⟨s, P⟩).singleton hodd = s := by
      symm
      exact ((invF ⟨s, P⟩).perm_eq_self_iff_eq_singleton hodd s).mp (by
        change (if hx : s = s then s else _) = s
        rw [dite_eq_left_of_eq_true (eq_true rfl)])
    refine Sigma.ext hsing ?_
    refine perfectMatching_heq_of_val_eq hsing _ P fun x hx₁ hx₂ ↦ ?_
    dsimp only [toF]
    rw [mkPM_apply]
    change (if hx : x = s then s else (P.val ⟨x, hx⟩).1) = (P.val ⟨x, hx₂⟩).1
    rw [dite_eq_right_of_eq_false (eq_false hx₂)]

/-- Exact number of perfect matchings on an even-size type: `(2m - 1)!!` (Section 3.1). -/
theorem card_quasiPerfectMatching_even {m : ℕ} (hcard : Fintype.card α = 2 * m) :
    Fintype.card (QuasiPerfectMatching α) = extDoubleFactorial (2 * (m : ℤ) - 1) := by
  have heven : Even (Fintype.card α) := ⟨m, by omega⟩
  rw [Fintype.card_congr (equivPerfectMatching heven), card_perfectMatching α hcard,
    extDoubleFactorial_two_mul_sub_one]

/-- Exact number of near-perfect matchings on an odd-size type: `n (n - 2)!!` (Section 3.1). -/
theorem card_quasiPerfectMatching_odd {m : ℕ} (hcard : Fintype.card α = 2 * m + 1) :
    Fintype.card (QuasiPerfectMatching α) =
      (2 * m + 1) * extDoubleFactorial (2 * (m : ℤ) - 1) := by
  have hodd : Odd (Fintype.card α) := ⟨m, hcard⟩
  rw [Fintype.card_congr (equivSigmaPerfectMatching hodd), Fintype.card_sigma]
  have hfiber : ∀ s : α, Fintype.card (PerfectMatching {x : α // x ≠ s}) = (2 * m - 1)‼ := by
    intro s
    apply card_perfectMatching
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    omega
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, extDoubleFactorial_two_mul_sub_one]

/-- Positive cardinality of `QuasiPerfectMatching (Fin n)` for every `n : ℕ`. -/
theorem card_quasiPerfectMatching_pos (n : ℕ) :
    0 < Fintype.card (QuasiPerfectMatching (Fin n)) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hc : Fintype.card (Fin n) = 2 * m := by simp; omega
    rw [card_quasiPerfectMatching_even hc]
    exact extDoubleFactorial_pos (by omega)
  · have hc : Fintype.card (Fin n) = 2 * m + 1 := by simp; omega
    rw [card_quasiPerfectMatching_odd hc]
    exact Nat.mul_pos (by omega) (extDoubleFactorial_pos (by omega))

instance instNonemptyFin (n : ℕ) : Nonempty (QuasiPerfectMatching (Fin n)) :=
  Fintype.card_pos_iff.mp (card_quasiPerfectMatching_pos n)

end Decidable

section UniformSampling

/-- Canonical base quasi-perfect matching on `Fin n`: pairs `2k` with `2k + 1` for `2k + 1 < n`
and fixes `n - 1` when `n` is odd (Section 3.2). -/
def baseMatching (n : ℕ) : QuasiPerfectMatching (Fin n) :=
  let f : Fin n → Fin n := fun i ↦
    if h1 : i.1 % 2 = 0 then
      if h2 : i.1 + 1 < n then ⟨i.1 + 1, h2⟩ else i
    else ⟨i.1 - 1, by omega⟩
  have hinv : ∀ x, f (f x) = x := by
    intro ⟨i, hi⟩
    by_cases h1 : i % 2 = 0
    · by_cases h2 : i + 1 < n
      · have hmod : (i + 1) % 2 ≠ 0 := by omega
        ext
        simp [f, h1, h2, hmod]
      · ext
        simp [f, h1, h2]
    · have hmod : (i - 1) % 2 = 0 := by omega
      have hlt : i - 1 + 1 < n := by omega
      ext
      simp only [f, h1, ↓reduceDIte, hmod, hlt]
      omega
  { perm := mkInvolutivePerm f hinv
    involutive := hinv
    card_fixed_eq := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      have hfix : ∀ i : Fin n,
          mkInvolutivePerm f hinv i = i ↔ i.1 % 2 = 0 ∧ ¬(i.1 + 1 < n) := by
        intro ⟨i, hi⟩
        simp only [mkInvolutivePerm_apply, f]
        constructor
        · intro h
          by_cases h1 : i % 2 = 0
          · by_cases h2 : i + 1 < n
            · simp [h1, h2] at h
            · exact ⟨h1, h2⟩
          · simp only [h1, ↓reduceDIte, Fin.ext_iff] at h
            omega
        · rintro ⟨h1, h2⟩
          simp [h1, h2]
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : n % 2 = 0 := by omega
        rw [hmod, Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_⟩
        obtain ⟨h1, h2⟩ := (hfix i).mp hi
        omega
      · have hmod : n % 2 = 1 := by omega
        rw [hmod, Fintype.card_eq_one_iff]
        have hlast_lt : n - 1 < n := by omega
        have hlast_fix : mkInvolutivePerm f hinv ⟨n - 1, hlast_lt⟩ = ⟨n - 1, hlast_lt⟩ :=
          (hfix ⟨n - 1, hlast_lt⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
        refine ⟨⟨⟨n - 1, hlast_lt⟩, hlast_fix⟩, ?_⟩
        rintro ⟨⟨i, hi⟩, h⟩
        obtain ⟨h1, h2⟩ := (hfix ⟨i, hi⟩).mp h
        apply Subtype.ext
        apply Fin.ext
        dsimp at h1 h2 ⊢
        omega }

/-- Quasi-perfect matching obtained by permuting `Fin n` by `σ` and pairing consecutive vertices
(leaving the last vertex as singleton when `n` is odd) (Section 3.2). -/
def ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : QuasiPerfectMatching (Fin n) :=
  congr σ (baseMatching n)

/-- Equivariance of `ofPerm`: `ofPerm (τ * σ) = congr τ (ofPerm σ)`. -/
theorem ofPerm_mul {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    ofPerm (τ * σ) = congr τ (ofPerm σ) := by
  apply QuasiPerfectMatching.ext
  apply Equiv.ext
  intro x
  simp only [ofPerm, congr_perm_apply, Equiv.Perm.mul_apply]
  have hsym : (τ * σ).symm x = σ.symm (τ.symm x) := by
    change (τ * σ)⁻¹ x = σ⁻¹ (τ⁻¹ x)
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
  exact congrArg (fun z ↦ τ (σ ((baseMatching n).perm z))) hsym

private theorem exists_perm_congr_eq {n : ℕ} (Q₁ Q₂ : QuasiPerfectMatching (Fin n)) :
    ∃ τ : Equiv.Perm (Fin n), congr τ Q₁ = Q₂ := by
  have hcard : Q₁.pairs.card = Q₂.pairs.card := by rw [Q₁.card_pairs, Q₂.card_pairs]
  let ePairs : {e // e ∈ Q₁.pairs} ≃ {e // e ∈ Q₂.pairs} :=
    Fintype.equivOfCardEq (by simp [hcard])
  have hmin : ∀ Q : QuasiPerfectMatching (Fin n), ∀ e : {e // e ∈ Q.pairs},
      e.1.Nonempty := fun Q e ↦ Q.nonempty_of_mem_blocks (Q.pairs_subset_blocks e.2)
  let fstOf (Q : QuasiPerfectMatching (Fin n)) (e : {e // e ∈ Q.pairs}) : Fin n :=
    e.1.min' (hmin Q e)
  have hfst_mem : ∀ Q e, fstOf Q e ∈ e.1 := fun Q e ↦ Finset.min'_mem e.1 (hmin Q e)
  have hpair_eq : ∀ (Q : QuasiPerfectMatching (Fin n)) (e : {e // e ∈ Q.pairs}),
      e.1 = {fstOf Q e, Q.perm (fstOf Q e)} := by
    intro Q e
    rcases (Q.mem_pairs_iff).mp e.2 with ⟨i, _, hkeq⟩
    have hm := hfst_mem Q e
    rw [← hkeq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rw [← hkeq, h]
    · rw [← hkeq, h, Q.apply_apply i]
      exact Finset.pair_comm i (Q.perm i)
  have hperm_ne : ∀ (Q : QuasiPerfectMatching (Fin n)) (e : {e // e ∈ Q.pairs}),
      Q.perm (fstOf Q e) ≠ fstOf Q e := by
    intro Q e
    have hc := Q.card_eq_two_of_mem_pairs e.2
    rw [hpair_eq Q e] at hc
    intro heq
    rw [heq] at hc
    simp at hc
  let pairOf (Q : QuasiPerfectMatching (Fin n)) (x : Fin n) (hx : Q.perm x ≠ x) :
      {e // e ∈ Q.pairs} :=
    ⟨{x, Q.perm x}, (Q.mem_pairs_iff).mpr ⟨x, hx, rfl⟩⟩
  have hpairOf_eq : ∀ (Q : QuasiPerfectMatching (Fin n)) (e : {e // e ∈ Q.pairs}) (x : Fin n)
      (hx : Q.perm x ≠ x), x ∈ e.1 → pairOf Q x hx = e := by
    intro Q e x hx hxe
    apply Subtype.ext
    have hb1 : ({x, Q.perm x} : Finset (Fin n)) ∈ Q.blocks := (Q.mem_blocks_iff).mpr ⟨x, rfl⟩
    have hb2 : e.1 ∈ Q.blocks := Q.pairs_subset_blocks e.2
    exact (Q.existsUnique_block_mem x).unique ⟨hb1, Finset.mem_insert_self x _⟩ ⟨hb2, hxe⟩
  let fwd (Q₁ Q₂ : QuasiPerfectMatching (Fin n))
      (eP : {e // e ∈ Q₁.pairs} ≃ {e // e ∈ Q₂.pairs}) (x : Fin n) : Fin n :=
    if hx : Q₁.perm x ≠ x then
      let e₁ := pairOf Q₁ x hx
      let e₂ := eP e₁
      if x = fstOf Q₁ e₁ then fstOf Q₂ e₂ else Q₂.perm (fstOf Q₂ e₂)
    else
      if hodd : Odd (Fintype.card (Fin n)) then Q₂.singleton hodd else x
  have hfwd_fst : ∀ (Q₁ Q₂ : QuasiPerfectMatching (Fin n))
      (eP : {e // e ∈ Q₁.pairs} ≃ {e // e ∈ Q₂.pairs}) (e₁ : {e // e ∈ Q₁.pairs}),
      fwd Q₁ Q₂ eP (fstOf Q₁ e₁) = fstOf Q₂ (eP e₁) := by
    intro Q₁ Q₂ eP e₁
    have hne : Q₁.perm (fstOf Q₁ e₁) ≠ fstOf Q₁ e₁ := hperm_ne Q₁ e₁
    have hp : pairOf Q₁ (fstOf Q₁ e₁) hne = e₁ :=
      hpairOf_eq Q₁ e₁ (fstOf Q₁ e₁) hne (hfst_mem Q₁ e₁)
    dsimp only [fwd]
    rw [dite_eq_left_of_eq_true (eq_true hne), hp]
    simp only [↓reduceIte]
  have hfwd_snd : ∀ (Q₁ Q₂ : QuasiPerfectMatching (Fin n))
      (eP : {e // e ∈ Q₁.pairs} ≃ {e // e ∈ Q₂.pairs}) (e₁ : {e // e ∈ Q₁.pairs}),
      fwd Q₁ Q₂ eP (Q₁.perm (fstOf Q₁ e₁)) = Q₂.perm (fstOf Q₂ (eP e₁)) := by
    intro Q₁ Q₂ eP e₁
    have hne : Q₁.perm (Q₁.perm (fstOf Q₁ e₁)) ≠ Q₁.perm (fstOf Q₁ e₁) := by
      rw [Q₁.apply_apply]; exact (hperm_ne Q₁ e₁).symm
    have hmem : Q₁.perm (fstOf Q₁ e₁) ∈ e₁.1 :=
      Q₁.perm_mem_of_mem_block (Q₁.pairs_subset_blocks e₁.2) (hfst_mem Q₁ e₁)
    have hp : pairOf Q₁ (Q₁.perm (fstOf Q₁ e₁)) hne = e₁ := hpairOf_eq Q₁ e₁ _ hne hmem
    dsimp only [fwd]
    rw [dite_eq_left_of_eq_true (eq_true hne), hp]
    simp only [hperm_ne Q₁ e₁, ↓reduceIte]
  have hfwd_sing : ∀ (Q₁ Q₂ : QuasiPerfectMatching (Fin n))
      (eP : {e // e ∈ Q₁.pairs} ≃ {e // e ∈ Q₂.pairs}) (hodd : Odd (Fintype.card (Fin n))),
      fwd Q₁ Q₂ eP (Q₁.singleton hodd) = Q₂.singleton hodd := by
    intro Q₁ Q₂ eP hodd
    have hfix : ¬(Q₁.perm (Q₁.singleton hodd) ≠ Q₁.singleton hodd) :=
      not_not.mpr (Q₁.perm_singleton hodd)
    dsimp only [fwd]
    rw [dite_eq_right_of_eq_false (eq_false hfix), dite_eq_left_of_eq_true (eq_true hodd)]
  have hfwd_inv : ∀ (Q₁ Q₂ : QuasiPerfectMatching (Fin n))
      (eP : {e // e ∈ Q₁.pairs} ≃ {e // e ∈ Q₂.pairs}) (x : Fin n),
      fwd Q₂ Q₁ eP.symm (fwd Q₁ Q₂ eP x) = x := by
    intro Q₁ Q₂ eP x
    by_cases hx : Q₁.perm x ≠ x
    · set e₁ := pairOf Q₁ x hx
      have hxmem : x ∈ ({fstOf Q₁ e₁, Q₁.perm (fstOf Q₁ e₁)} : Finset (Fin n)) := by
        rw [← hpair_eq Q₁ e₁]; exact Finset.mem_insert_self x _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
      rcases hxmem with h | h
      · rw [h, hfwd_fst, hfwd_fst, Equiv.symm_apply_apply]
      · rw [h, hfwd_snd, hfwd_snd, Equiv.symm_apply_apply]
    · push Not at hx
      have hodd : Odd (Fintype.card (Fin n)) := by
        rcases Nat.even_or_odd (Fintype.card (Fin n)) with heven | hodd
        · exact absurd hx (Q₁.apply_ne_of_even heven x)
        · exact hodd
      rw [(Q₁.perm_eq_self_iff_eq_singleton hodd x).mp hx, hfwd_sing, hfwd_sing]
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fwd Q₁ Q₂ ePairs
      invFun := fwd Q₂ Q₁ ePairs.symm
      left_inv := hfwd_inv Q₁ Q₂ ePairs
      right_inv := hfwd_inv Q₂ Q₁ ePairs.symm }
  refine ⟨τ, ?_⟩
  apply QuasiPerfectMatching.ext
  apply Equiv.ext
  intro y
  rw [congr_perm_apply]
  set x := τ.symm y
  have hy : y = τ x := (τ.apply_symm_apply y).symm
  rw [hy]
  change fwd Q₁ Q₂ ePairs (Q₁.perm x) = Q₂.perm (fwd Q₁ Q₂ ePairs x)
  by_cases hx : Q₁.perm x ≠ x
  · set e₁ := pairOf Q₁ x hx
    have hxmem : x ∈ ({fstOf Q₁ e₁, Q₁.perm (fstOf Q₁ e₁)} : Finset (Fin n)) := by
      rw [← hpair_eq Q₁ e₁]; exact Finset.mem_insert_self x _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with h | h
    · rw [h, hfwd_snd, hfwd_fst]
    · rw [h, Q₁.apply_apply, hfwd_fst, hfwd_snd, Q₂.apply_apply]
  · push Not at hx
    have hodd : Odd (Fintype.card (Fin n)) := by
      rcases Nat.even_or_odd (Fintype.card (Fin n)) with heven | hodd
      · exact absurd hx (Q₁.apply_ne_of_even heven x)
      · exact hodd
    rw [(Q₁.perm_eq_self_iff_eq_singleton hodd x).mp hx, Q₁.perm_singleton hodd,
      hfwd_sing, Q₂.perm_singleton hodd]

/-- **Uniformity of permutation-based sampling (Section 3.2)**:
Every quasi-perfect matching of `Fin n` appears the exact same number of times under `ofPerm`. -/
theorem card_fiber_ofPerm_eq {n : ℕ} (Q₁ Q₂ : QuasiPerfectMatching (Fin n)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ofPerm σ = Q₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ofPerm σ = Q₂).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_congr_eq Q₁ Q₂
  refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [ofPerm_mul, hσ, hτ]
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨τ⁻¹ * σ, ?_, mul_inv_cancel_left τ σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply (congr τ).injective
    rw [← ofPerm_mul, mul_inv_cancel_left, hσ, hτ]

end UniformSampling

section CutAvoidance

variable [DecidableEq α]

/-- A quasi-perfect matching `Q` avoids the cut `(A, Aᶜ)` if every matched pair in `M(Q)` is
contained entirely in `A` or entirely in `Aᶜ` (Section 5). -/
def avoidsCut (Q : QuasiPerfectMatching α) (A : Finset α) : Prop :=
  ∀ e ∈ Q.pairs, e ⊆ A ∨ Disjoint e A

instance instDecidableAvoidsCut (Q : QuasiPerfectMatching α) (A : Finset α) :
    Decidable (Q.avoidsCut A) :=
  inferInstanceAs (Decidable (∀ e ∈ Q.pairs, e ⊆ A ∨ Disjoint e A))

/-- `Q` avoids the cut `(A, Aᶜ)` iff `Q.perm` preserves membership in `A`. -/
theorem avoidsCut_iff_perm_mem (Q : QuasiPerfectMatching α) (A : Finset α) :
    Q.avoidsCut A ↔ ∀ i : α, i ∈ A ↔ Q.perm i ∈ A := by
  constructor
  · intro h i
    by_cases hfix : Q.perm i = i
    · rw [hfix]
    · have hmem : ({i, Q.perm i} : Finset α) ∈ Q.pairs :=
        (Q.mem_pairs_iff).mpr ⟨i, hfix, rfl⟩
      rcases h _ hmem with hsub | hdisj
      · exact ⟨fun _ ↦ hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          fun _ ↦ hsub (Finset.mem_insert_self _ _)⟩
      · exact ⟨fun hi ↦ absurd hi (Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)),
          fun hpi ↦ absurd hpi (Finset.disjoint_left.mp hdisj
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  · intro h e he
    rcases (Q.mem_pairs_iff).mp he with ⟨i, _, rfl⟩
    by_cases hi : i ∈ A
    · left
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact (h i).mp hi
    · right
      rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact fun hpi ↦ hi ((h i).mpr hpi)

/-- Cut avoidance is symmetric between `A` and its complement `Aᶜ`. -/
theorem avoidsCut_compl_iff (Q : QuasiPerfectMatching α) (A : Finset α) :
    Q.avoidsCut Aᶜ ↔ Q.avoidsCut A := by
  simp only [avoidsCut_iff_perm_mem, Finset.mem_compl, not_iff_not]

/-- Equivalent bit-string formulation of cut avoidance (Section 5, Lemma `lem:cut-prob`). -/
theorem avoidsCut_iff_pair_eq (Q : QuasiPerfectMatching α) (a : α → Bool) :
    Q.avoidsCut (Finset.univ.filter fun i ↦ a i = true) ↔
      ∀ e ∈ Q.pairs, ∀ i ∈ e, ∀ j ∈ e, a i = a j := by
  rw [avoidsCut_iff_perm_mem]
  constructor
  · intro h e he i hi j hj
    rcases (Q.mem_pairs_iff).mp he with ⟨k, _, rfl⟩
    have hk : a k = a (Q.perm k) := by
      have hiff := h k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      cases hak : a k <;> cases hapk : a (Q.perm k)
      · rfl
      · exfalso; rw [hak, hapk] at hiff; simp at hiff
      · exfalso; rw [hak, hapk] at hiff; simp at hiff
      · rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · exact hk
    · exact hk.symm
    · rfl
  · intro h i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hfix : Q.perm i = i
    · rw [hfix]
    · have he : ({i, Q.perm i} : Finset α) ∈ Q.pairs := (Q.mem_pairs_iff).mpr ⟨i, hfix, rfl⟩
      have heq := h _ he i (Finset.mem_insert_self _ _) (Q.perm i)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [heq]

/-- Cut-avoidance probability for a uniformly random quasi-perfect matching of `Fin n`
(Section 5, Lemmas `lem:even-count` and `lem:odd-count`). -/
noncomputable def cutAvoidProb (n : ℕ) (A : Finset (Fin n)) : ℝ :=
  ((Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut A).card : ℝ) /
    (Fintype.card (QuasiPerfectMatching (Fin n)) : ℝ)

/-- Cut-avoidance probability is always nonnegative. -/
theorem cutAvoidProb_nonneg (n : ℕ) (A : Finset (Fin n)) : 0 ≤ cutAvoidProb n A := by
  unfold cutAvoidProb
  positivity

/-- Exact counting identity `cutAvoidProb n A * |Q_n| = |{Q ∈ Q_n | Q avoids A}|`. -/
theorem cutAvoidProb_mul_card (n : ℕ) (A : Finset (Fin n)) :
    cutAvoidProb n A * (Fintype.card (QuasiPerfectMatching (Fin n)) : ℝ) =
      ((Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut A).card : ℝ) := by
  unfold cutAvoidProb
  have hpos : (Fintype.card (QuasiPerfectMatching (Fin n)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_quasiPerfectMatching_pos n)).ne'
  exact div_mul_cancel₀ _ hpos

/-- Cut-avoidance probability is at most `1`. -/
theorem cutAvoidProb_le_one (n : ℕ) (A : Finset (Fin n)) : cutAvoidProb n A ≤ 1 := by
  unfold cutAvoidProb
  have hpos : (0 : ℝ) < (Fintype.card (QuasiPerfectMatching (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr (card_quasiPerfectMatching_pos n)
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le Finset.univ _

/-- The empty cut is always avoided: `cutAvoidProb n ∅ = 1`. -/
theorem cutAvoidProb_empty (n : ℕ) : cutAvoidProb n ∅ = 1 := by
  unfold cutAvoidProb
  have hpos : (Fintype.card (QuasiPerfectMatching (Fin n)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_quasiPerfectMatching_pos n)).ne'
  have hfilt : (Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut ∅) =
      Finset.univ := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, avoidsCut_iff_perm_mem,
      Finset.notMem_empty]
    exact fun _ ↦ trivial
  rw [hfilt, Finset.card_univ, div_self hpos]

/-- Closed-form cut-avoidance probability `E_n(k)` for even `n` (Lemma `lem:even-count`). -/
noncomputable def evenCutProb (n k : ℕ) : ℝ :=
  if Even k then
    ((extDoubleFactorial ((k : ℤ) - 1) * extDoubleFactorial ((n : ℤ) - (k : ℤ) - 1) : ℕ) : ℝ) /
      (extDoubleFactorial ((n : ℤ) - 1) : ℝ)
  else 0

/-- Closed-form cut-avoidance probability `O_n(k)` for odd `n` (Lemma `lem:odd-count`). -/
noncomputable def oddCutProb (n k : ℕ) : ℝ :=
  if Odd k then
    ((k * extDoubleFactorial ((k : ℤ) - 2) *
        extDoubleFactorial ((n : ℤ) - (k : ℤ) - 1) : ℕ) : ℝ) /
      ((n * extDoubleFactorial ((n : ℤ) - 2) : ℕ) : ℝ)
  else
    (((n - k) * extDoubleFactorial ((k : ℤ) - 1) *
        extDoubleFactorial ((n : ℤ) - (k : ℤ) - 2) : ℕ) : ℝ) /
      ((n * extDoubleFactorial ((n : ℤ) - 2) : ℕ) : ℝ)

private theorem even_card_of_perfectMatching {β : Type*} [Fintype β]
    (P : PerfectMatching β) : Even (Fintype.card β) := by
  have h := P.prop.two_mul_orbitCount
  rw [Nat.card_eq_fintype_card] at h
  exact ⟨TauCeti.orbitCount P.val, by omega⟩

private theorem card_avoidsCut_even {n : ℕ} (heven : Even n) (A : Finset (Fin n)) :
    (Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut A).card =
      if Even A.card then
        extDoubleFactorial ((A.card : ℤ) - 1) *
          extDoubleFactorial ((n : ℤ) - (A.card : ℤ) - 1)
      else 0 := by
  have heven_card : Even (Fintype.card (Fin n)) := by simpa using heven
  let S := {Q : QuasiPerfectMatching (Fin n) // Q.avoidsCut A}
  have hcardS :
      (Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut A).card =
        Fintype.card S := by
    rw [Fintype.card_subtype]
  rw [hcardS]
  let toF : S → PerfectMatching {x : Fin n // x ∈ A} × PerfectMatching {x : Fin n // x ∉ A} :=
    fun ⟨Q, hQ⟩ ↦
      have hmem := (Q.avoidsCut_iff_perm_mem A).mp hQ
      let pA : PerfectMatching {x : Fin n // x ∈ A} :=
        mkPM (fun x ↦ ⟨Q.perm x.1, (hmem x.1).mp x.2⟩)
          (fun x ↦ Subtype.ext (Q.apply_apply x.1))
          (fun x h ↦ Q.apply_ne_of_even heven_card x.1 (congrArg Subtype.val h))
      let pAc : PerfectMatching {x : Fin n // x ∉ A} :=
        mkPM (fun x ↦ ⟨Q.perm x.1, fun h ↦ x.2 ((hmem x.1).mpr h)⟩)
          (fun x ↦ Subtype.ext (Q.apply_apply x.1))
          (fun x h ↦ Q.apply_ne_of_even heven_card x.1 (congrArg Subtype.val h))
      (pA, pAc)
  let invF : PerfectMatching {x : Fin n // x ∈ A} × PerfectMatching {x : Fin n // x ∉ A} → S :=
    fun ⟨pA, pAc⟩ ↦
      let f : Fin n → Fin n := fun x ↦
        if hx : x ∈ A then (pA.val ⟨x, hx⟩).1 else (pAc.val ⟨x, hx⟩).1
      have hinv : ∀ x, f (f x) = x := by
        intro x
        by_cases hx : x ∈ A
        · have hx' : (pA.val ⟨x, hx⟩).1 ∈ A := (pA.val ⟨x, hx⟩).2
          simp only [f, hx, hx', ↓reduceDIte]
          exact congrArg Subtype.val (pA.apply_apply ⟨x, hx⟩)
        · have hx' : (pAc.val ⟨x, hx⟩).1 ∉ A := (pAc.val ⟨x, hx⟩).2
          simp only [f, hx, hx', ↓reduceDIte]
          exact congrArg Subtype.val (pAc.apply_apply ⟨x, hx⟩)
      have hne : ∀ x, f x ≠ x := by
        intro x h
        by_cases hx : x ∈ A
        · exact pA.apply_ne ⟨x, hx⟩ (Subtype.ext (by simpa [f, hx] using h))
        · exact pAc.apply_ne ⟨x, hx⟩ (Subtype.ext (by simpa [f, hx] using h))
      ⟨{ perm := mkInvolutivePerm f hinv
         involutive := hinv
         card_fixed_eq := by
           have hmod : Fintype.card (Fin n) % 2 = 0 := Nat.even_iff.mp heven_card
           rw [hmod, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
           exact ⟨fun ⟨x, hx⟩ ↦ hne x hx⟩ },
       (avoidsCut_iff_perm_mem _ A).mpr fun x ↦ by
         by_cases hx : x ∈ A
         · simp [mkInvolutivePerm_apply, f, hx, (pA.val ⟨x, hx⟩).2]
         · simp [mkInvolutivePerm_apply, f, hx, (pAc.val ⟨x, hx⟩).2]⟩
  let e : S ≃ PerfectMatching {x : Fin n // x ∈ A} × PerfectMatching {x : Fin n // x ∉ A} :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨Q, hQ⟩ ↦ by
        apply Subtype.ext; apply QuasiPerfectMatching.ext; apply Equiv.ext; intro x
        change (if hx' : x ∈ A then ((toF ⟨Q, hQ⟩).1.val ⟨x, hx'⟩).1
          else ((toF ⟨Q, hQ⟩).2.val ⟨x, hx'⟩).1) = Q.perm x
        by_cases hx : x ∈ A
        · rw [dite_eq_left_of_eq_true (eq_true hx)]
          dsimp only [toF]
          rw [mkPM_apply]
        · rw [dite_eq_right_of_eq_false (eq_false hx)]
          dsimp only [toF]
          rw [mkPM_apply]
      right_inv := fun ⟨pA, pAc⟩ ↦ by
        apply Prod.ext
        · apply PerfectMatching.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          dsimp only [toF]
          rw [mkPM_apply]
          change (if hx' : x ∈ A then (pA.val ⟨x, hx'⟩).1 else (pAc.val ⟨x, hx'⟩).1) =
            (pA.val ⟨x, hx⟩).1
          rw [dite_eq_left_of_eq_true (eq_true hx)]
        · apply PerfectMatching.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          dsimp only [toF]
          rw [mkPM_apply]
          change (if hx' : x ∈ A then (pA.val ⟨x, hx'⟩).1 else (pAc.val ⟨x, hx'⟩).1) =
            (pAc.val ⟨x, hx⟩).1
          rw [dite_eq_right_of_eq_false (eq_false hx)] }
  rw [Fintype.card_congr e, Fintype.card_prod]
  by_cases hk : Even A.card
  · simp only [hk, ↓reduceIte]
    rcases hk with ⟨j, hj⟩
    rcases heven with ⟨m, hm⟩
    have hcA : Fintype.card {x : Fin n // x ∈ A} = 2 * j := by
      rw [Fintype.card_coe]; omega
    have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hcAc : Fintype.card {x : Fin n // x ∉ A} = 2 * (m - j) := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      omega
    rw [card_perfectMatching _ hcA, card_perfectMatching _ hcAc]
    have h1 : (A.card : ℤ) - 1 = 2 * (j : ℤ) - 1 := by omega
    have h2 : (n : ℤ) - (A.card : ℤ) - 1 = 2 * ((m - j : ℕ) : ℤ) - 1 := by omega
    rw [h1, h2, extDoubleFactorial_two_mul_sub_one, extDoubleFactorial_two_mul_sub_one]
  · simp only [hk, ↓reduceIte]
    have hempty : IsEmpty (PerfectMatching {x : Fin n // x ∈ A}) :=
      ⟨fun P ↦ hk (by simpa [Fintype.card_coe] using even_card_of_perfectMatching P)⟩
    rw [Fintype.card_eq_zero, zero_mul]

/-- **Lemma 7 (`lem:even-count`, part 1 — Cut-avoidance probability for even `n`)**:
For even `n`, the probability that a uniformly random perfect matching avoids the cut
`(A, [n] \ A)` equals `evenCutProb n |A|`. -/
theorem cutAvoidProb_even {n : ℕ} (heven : Even n) (A : Finset (Fin n)) :
    cutAvoidProb n A = evenCutProb n A.card := by
  unfold cutAvoidProb evenCutProb
  rcases heven with ⟨m, hm⟩
  have hcard : Fintype.card (Fin n) = 2 * m := by simp; omega
  rw [card_avoidsCut_even ⟨m, hm⟩ A, card_quasiPerfectMatching_even hcard]
  have hn : (n : ℤ) - 1 = 2 * (m : ℤ) - 1 := by omega
  rw [hn]
  split_ifs <;> simp

/-- Upper bound in **Lemma 7 (`lem:even-count`, part 2)**: for even `n ≥ 4` and `1 ≤ k ≤ n - 1`,
`E_n(k) ≤ 1 / (n - 1)`. -/
theorem evenCutProb_le {n k : ℕ} (heven : Even n) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    evenCutProb n k ≤ 1 / ((n : ℝ) - 1) := by
  unfold evenCutProb
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  split_ifs with hke
  · rcases heven with ⟨m, hm⟩
    rcases hke with ⟨j, hj⟩
    have hm2 : 2 ≤ m := by omega
    have hj1 : 1 ≤ j := by omega
    have hjm : j ≤ m - 1 := by omega
    have hnum_le : extDoubleFactorial ((k : ℤ) - 1) *
        extDoubleFactorial ((n : ℤ) - (k : ℤ) - 1) ≤ (2 * m - 3)‼ := by
      have hk1' : (k : ℤ) - 1 = 2 * (j : ℤ) - 1 := by omega
      have hnk1' : (n : ℤ) - (k : ℤ) - 1 = 2 * ((m - j : ℕ) : ℤ) - 1 := by omega
      rw [hk1', hnk1', extDoubleFactorial_two_mul_sub_one, extDoubleFactorial_two_mul_sub_one]
      exact odd_doubleFactorial_mul_le hj1 hjm
    have hden_eq : extDoubleFactorial ((n : ℤ) - 1) = (n - 1) * (2 * m - 3)‼ := by
      have hn1 : (n : ℤ) - 1 = ((2 * m - 3 + 2 : ℕ) : ℤ) := by omega
      rw [hn1, extDoubleFactorial_ofNat, Nat.doubleFactorial_add_two]
      have hcoef : 2 * m - 3 + 2 = n - 1 := by omega
      rw [hcoef]
    have hden_pos : (0 : ℝ) < (extDoubleFactorial ((n : ℤ) - 1) : ℝ) :=
      Nat.cast_pos.mpr (extDoubleFactorial_pos (by omega))
    rw [div_le_div_iff₀ hden_pos hn_pos, one_mul, hden_eq]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hnum_r : (extDoubleFactorial ((k : ℤ) - 1) : ℝ) *
        (extDoubleFactorial ((n : ℤ) - (k : ℤ) - 1) : ℝ) ≤ ((2 * m - 3)‼ : ℝ) := by
      exact_mod_cast hnum_le
    push_cast
    rw [hcast, mul_comm ((n : ℝ) - 1)]
    exact mul_le_mul_of_nonneg_right hnum_r hn_pos.le
  · positivity

/-- Attainment in **Lemma 7 (`lem:even-count`)**: for even `n ≥ 4`, `E_n(2) = 1 / (n - 1)`. -/
theorem evenCutProb_two {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    evenCutProb n 2 = 1 / ((n : ℝ) - 1) := by
  unfold evenCutProb
  have he2 : Even 2 := by decide
  simp only [he2, ↓reduceIte]
  rcases heven with ⟨m, hm⟩
  have h1 : extDoubleFactorial (((2 : ℕ) : ℤ) - 1) = 1 := by decide
  have h2 : extDoubleFactorial ((n : ℤ) - ((2 : ℕ) : ℤ) - 1) = (2 * m - 3)‼ := by
    have heq : (n : ℤ) - ((2 : ℕ) : ℤ) - 1 = ((2 * m - 3 : ℕ) : ℤ) := by omega
    rw [heq, extDoubleFactorial_ofNat]
  have h3 : extDoubleFactorial ((n : ℤ) - 1) = (n - 1) * (2 * m - 3)‼ := by
    have heq : (n : ℤ) - 1 = ((2 * m - 3 + 2 : ℕ) : ℤ) := by omega
    rw [heq, extDoubleFactorial_ofNat, Nat.doubleFactorial_add_two]
    have hcoef : 2 * m - 3 + 2 = n - 1 := by omega
    rw [hcoef]
  rw [h1, h2, h3, one_mul]
  have hdf_ne : ((2 * m - 3)‼ : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)).ne'
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  push_cast
  rw [hcast]
  field_simp [hdf_ne]

/-- **Lemma 7 (`lem:even-count`, part 2 — Maximum for nontrivial cuts)**:
For even `n ≥ 4`, `max_{1 ≤ k ≤ n - 1} E_n(k) = 1 / (n - 1)`. -/
theorem isGreatest_evenCutProb {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    IsGreatest (evenCutProb n '' Set.Icc 1 (n - 1)) (1 / ((n : ℝ) - 1)) := by
  refine ⟨⟨2, ⟨by omega, by omega⟩, evenCutProb_two heven hn⟩, ?_⟩
  rintro _ ⟨k, ⟨hk1, hkn⟩, rfl⟩
  exact evenCutProb_le heven hn hk1 hkn

private theorem card_avoidsCut_odd_of_odd_card {n : ℕ} (hodd : Odd n) (A : Finset (Fin n))
    (hAodd : Odd A.card) :
    (Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut A).card =
      A.card * extDoubleFactorial ((A.card : ℤ) - 2) *
        extDoubleFactorial ((n : ℤ) - (A.card : ℤ) - 1) := by
  have hodd_card : Odd (Fintype.card (Fin n)) := by simpa using hodd
  let S := {Q : QuasiPerfectMatching (Fin n) // Q.avoidsCut A}
  have hcardS :
      (Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut A).card =
        Fintype.card S := by
    rw [Fintype.card_subtype]
  rw [hcardS]
  have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hA_odd_t : Odd (Fintype.card {x : Fin n // x ∈ A}) := by rwa [Fintype.card_coe]
  have hsing_mem : ∀ Q : QuasiPerfectMatching (Fin n), Q.avoidsCut A →
      Q.singleton hodd_card ∈ A := by
    intro Q hQ
    by_contra hnot
    have hmem := (Q.avoidsCut_iff_perm_mem A).mp hQ
    let pA : PerfectMatching {x : Fin n // x ∈ A} :=
      PerfectMatching.ofInvolutive (f := fun x ↦ ⟨Q.perm x.1, (hmem x.1).mp x.2⟩)
        (fun x ↦ Subtype.ext (Q.apply_apply x.1))
        (fun x h ↦ hnot (by
          have hxs := (Q.perm_eq_self_iff_eq_singleton hodd_card x.1).mp (congrArg Subtype.val h)
          exact hxs ▸ x.2))
    have hev := even_card_of_perfectMatching pA
    rw [Fintype.card_coe] at hev
    exact (Nat.not_even_iff_odd.mpr hAodd) hev
  let toF : S → QuasiPerfectMatching {x : Fin n // x ∈ A} ×
      PerfectMatching {x : Fin n // x ∉ A} := fun ⟨Q, hQ⟩ ↦
    have hmem := (Q.avoidsCut_iff_perm_mem A).mp hQ
    have hsA := hsing_mem Q hQ
    let gA : {x : Fin n // x ∈ A} → {x : Fin n // x ∈ A} :=
      fun x ↦ ⟨Q.perm x.1, (hmem x.1).mp x.2⟩
    have hgA : ∀ x, gA (gA x) = x := fun x ↦ Subtype.ext (Q.apply_apply x.1)
    let qA : QuasiPerfectMatching {x : Fin n // x ∈ A} :=
      { perm := mkInvolutivePerm gA hgA
        involutive := hgA
        card_fixed_eq := by
          rw [Nat.odd_iff.mp hA_odd_t, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
          refine ⟨⟨⟨Q.singleton hodd_card, hsA⟩,
            Subtype.ext (Q.perm_singleton hodd_card)⟩, ?_⟩
          rintro ⟨⟨x, hx⟩, hfix⟩
          apply Subtype.ext
          apply Subtype.ext
          exact (Q.perm_eq_self_iff_eq_singleton hodd_card x).mp (congrArg Subtype.val hfix) }
    let pAc : PerfectMatching {x : Fin n // x ∉ A} :=
      mkPM (fun x ↦ ⟨Q.perm x.1, fun h ↦ x.2 ((hmem x.1).mpr h)⟩)
        (fun x ↦ Subtype.ext (Q.apply_apply x.1))
        (fun x h ↦ x.2 (by
          have hxs := (Q.perm_eq_self_iff_eq_singleton hodd_card x.1).mp (congrArg Subtype.val h)
          exact hxs ▸ hsA))
    (qA, pAc)
  let invF : QuasiPerfectMatching {x : Fin n // x ∈ A} ×
      PerfectMatching {x : Fin n // x ∉ A} → S := fun ⟨qA, pAc⟩ ↦
    let f : Fin n → Fin n := fun x ↦
      if hx : x ∈ A then (qA.perm ⟨x, hx⟩).1 else (pAc.val ⟨x, hx⟩).1
    have hinv : ∀ x, f (f x) = x := by
      intro x
      by_cases hx : x ∈ A
      · have hx' : (qA.perm ⟨x, hx⟩).1 ∈ A := (qA.perm ⟨x, hx⟩).2
        simp only [f, hx, hx', ↓reduceDIte]
        exact congrArg Subtype.val (qA.apply_apply ⟨x, hx⟩)
      · have hx' : (pAc.val ⟨x, hx⟩).1 ∉ A := (pAc.val ⟨x, hx⟩).2
        simp only [f, hx, hx', ↓reduceDIte]
        exact congrArg Subtype.val (pAc.apply_apply ⟨x, hx⟩)
    ⟨{ perm := mkInvolutivePerm f hinv
       involutive := hinv
       card_fixed_eq := by
         rw [Nat.odd_iff.mp hodd_card, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
         refine ⟨⟨(qA.singleton hA_odd_t).1, ?_⟩, ?_⟩
         · have hs : (qA.singleton hA_odd_t).1 ∈ A := (qA.singleton hA_odd_t).2
           simp only [mkInvolutivePerm_apply, f, hs, ↓reduceDIte]
           exact congrArg Subtype.val (qA.perm_singleton hA_odd_t)
         · rintro ⟨x, hx⟩
           apply Subtype.ext
           by_cases hxA : x ∈ A
           · have hfix : qA.perm ⟨x, hxA⟩ = ⟨x, hxA⟩ :=
               Subtype.ext (by simpa [mkInvolutivePerm_apply, f, hxA] using hx)
             have hsing_eq : (⟨x, hxA⟩ : {y : Fin n // y ∈ A}) = qA.singleton hA_odd_t :=
               (qA.perm_eq_self_iff_eq_singleton hA_odd_t ⟨x, hxA⟩).mp hfix
             exact congrArg (Subtype.val : {y : Fin n // y ∈ A} → Fin n) hsing_eq
           · have hfix : pAc.val ⟨x, hxA⟩ = ⟨x, hxA⟩ :=
               Subtype.ext (by simpa [mkInvolutivePerm_apply, f, hxA] using hx)
             exact absurd hfix (pAc.apply_ne ⟨x, hxA⟩) },
     (avoidsCut_iff_perm_mem _ A).mpr fun x ↦ by
       by_cases hx : x ∈ A
       · simp [mkInvolutivePerm_apply, f, hx, (qA.perm ⟨x, hx⟩).2]
       · simp [mkInvolutivePerm_apply, f, hx, (pAc.val ⟨x, hx⟩).2]⟩
  let e : S ≃ QuasiPerfectMatching {x : Fin n // x ∈ A} ×
      PerfectMatching {x : Fin n // x ∉ A} :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨Q, hQ⟩ ↦ by
        apply Subtype.ext; apply QuasiPerfectMatching.ext; apply Equiv.ext; intro x
        change (if hx' : x ∈ A then ((toF ⟨Q, hQ⟩).1.perm ⟨x, hx'⟩).1
          else ((toF ⟨Q, hQ⟩).2.val ⟨x, hx'⟩).1) = Q.perm x
        by_cases hx : x ∈ A
        · rw [dite_eq_left_of_eq_true (eq_true hx)]
          rfl
        · rw [dite_eq_right_of_eq_false (eq_false hx)]
          dsimp only [toF]
          rw [mkPM_apply]
      right_inv := fun ⟨qA, pAc⟩ ↦ by
        apply Prod.ext
        · apply QuasiPerfectMatching.ext; apply Equiv.ext; rintro ⟨x, hx⟩
          apply Subtype.ext
          change (if hx' : x ∈ A then (qA.perm ⟨x, hx'⟩).1 else (pAc.val ⟨x, hx'⟩).1) =
            (qA.perm ⟨x, hx⟩).1
          rw [dite_eq_left_of_eq_true (eq_true hx)]
        · apply PerfectMatching.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          dsimp only [toF]
          rw [mkPM_apply]
          change (if hx' : x ∈ A then (qA.perm ⟨x, hx'⟩).1 else (pAc.val ⟨x, hx'⟩).1) =
            (pAc.val ⟨x, hx⟩).1
          rw [dite_eq_right_of_eq_false (eq_false hx)] }
  rw [Fintype.card_congr e, Fintype.card_prod]
  rcases hodd with ⟨m, hm⟩
  rcases hAodd with ⟨j, hj⟩
  have hcA : Fintype.card {x : Fin n // x ∈ A} = 2 * j + 1 := by
    rw [Fintype.card_coe]; omega
  have hcAc : Fintype.card {x : Fin n // x ∉ A} = 2 * (m - j) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]; omega
  rw [card_quasiPerfectMatching_odd hcA, card_perfectMatching _ hcAc]
  have h1 : A.card = 2 * j + 1 := hj
  have h2 : (A.card : ℤ) - 2 = 2 * (j : ℤ) - 1 := by omega
  have h3 : (n : ℤ) - (A.card : ℤ) - 1 = 2 * ((m - j : ℕ) : ℤ) - 1 := by omega
  rw [h2, h3, extDoubleFactorial_two_mul_sub_one, extDoubleFactorial_two_mul_sub_one, h1]

private theorem card_avoidsCut_odd {n : ℕ} (hodd : Odd n) (A : Finset (Fin n)) :
    (Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut A).card =
      if Odd A.card then
        A.card * extDoubleFactorial ((A.card : ℤ) - 2) *
          extDoubleFactorial ((n : ℤ) - (A.card : ℤ) - 1)
      else
        (n - A.card) * extDoubleFactorial ((A.card : ℤ) - 1) *
          extDoubleFactorial ((n : ℤ) - (A.card : ℤ) - 2) := by
  by_cases hAodd : Odd A.card
  · simp only [hAodd, ↓reduceIte]
    exact card_avoidsCut_odd_of_odd_card hodd A hAodd
  · simp only [hAodd, ↓reduceIte]
    have hAeven : Even A.card := Nat.not_odd_iff_even.mp hAodd
    have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hAc_card : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hAc_odd : Odd Aᶜ.card := by
      rw [hAc_card]
      rcases hodd with ⟨m, hm⟩
      rcases hAeven with ⟨j, hj⟩
      exact ⟨m - j, by omega⟩
    have hfilt :
        (Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut A) =
          (Finset.univ.filter fun Q : QuasiPerfectMatching (Fin n) ↦ Q.avoidsCut Aᶜ) := by
      ext Q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Q.avoidsCut_compl_iff A).symm
    rw [hfilt, card_avoidsCut_odd_of_odd_card hodd Aᶜ hAc_odd, hAc_card]
    have hsub1 : ((n - A.card : ℕ) : ℤ) - 2 = (n : ℤ) - (A.card : ℤ) - 2 := by omega
    have hsub2 : (n : ℤ) - ((n - A.card : ℕ) : ℤ) - 1 = (A.card : ℤ) - 1 := by omega
    rw [hsub1, hsub2]
    ring

/-- **Lemma 8 (`lem:odd-count`, part 1 — Cut-avoidance probability for odd `n`)**:
For odd `n`, the probability that a uniformly random near-perfect matching avoids the cut
`(A, [n] \ A)` equals `oddCutProb n |A|`. -/
theorem cutAvoidProb_odd {n : ℕ} (hodd : Odd n) (A : Finset (Fin n)) :
    cutAvoidProb n A = oddCutProb n A.card := by
  unfold cutAvoidProb oddCutProb
  rcases hodd with ⟨m, hm⟩
  have hcard : Fintype.card (Fin n) = 2 * m + 1 := by simp; omega
  rw [card_avoidsCut_odd ⟨m, hm⟩ A, card_quasiPerfectMatching_odd hcard]
  have hn : (n : ℤ) - 2 = 2 * (m : ℤ) - 1 := by omega
  rw [hn, ← hm]
  split_ifs <;> rfl

/-- Reduction relating `oddCutProb n k` to `evenCutProb (n + 1)` on the rounded-up even cut size. -/
theorem oddCutProb_eq_evenCutProb_succ {n k : ℕ} (hodd : Odd n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    oddCutProb n k = evenCutProb (n + 1) (if Odd k then k + 1 else k) := by
  rcases hodd with ⟨m, hm⟩
  unfold oddCutProb evenCutProb
  have hden : extDoubleFactorial ((n + 1 : ℕ) - 1 : ℤ) =
      n * extDoubleFactorial ((n : ℤ) - 2) := by
    have h1 : ((n + 1 : ℕ) : ℤ) - 1 = ((2 * m - 1 + 2 : ℕ) : ℤ) := by omega
    have h2 : (n : ℤ) - 2 = 2 * (m : ℤ) - 1 := by omega
    rw [h1, extDoubleFactorial_ofNat, Nat.doubleFactorial_add_two, h2,
      extDoubleFactorial_two_mul_sub_one]
    have hcoef : 2 * m - 1 + 2 = n := by omega
    rw [hcoef]
  by_cases hko : Odd k
  · have hke : Even (k + 1) := hko.add_odd odd_one
    simp only [hko, hke, ↓reduceIte]
    rcases hko with ⟨j, hj⟩
    have hnum : k * extDoubleFactorial ((k : ℤ) - 2) =
        extDoubleFactorial (((k + 1 : ℕ) : ℤ) - 1) := by
      have h1 : (k : ℤ) - 2 = 2 * (j : ℤ) - 1 := by omega
      have h2 : ((k + 1 : ℕ) : ℤ) - 1 = ((2 * j + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2, extDoubleFactorial_two_mul_sub_one, extDoubleFactorial_ofNat]
      cases j with
      | zero => simp [hj]
      | succ j =>
        have h3 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        have h4 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [h3, h4, Nat.doubleFactorial_add_two]
        have hcoef : k = 2 * j + 1 + 2 := by omega
        rw [hcoef]
    have hnk : ((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = (n : ℤ) - (k : ℤ) - 1 := by omega
    rw [hnum, hnk, hden]
  · have hke : Even k := Nat.not_odd_iff_even.mp hko
    simp only [hko, hke, ↓reduceIte]
    rcases hke with ⟨j, hj⟩
    have hnum : (n - k) * extDoubleFactorial ((n : ℤ) - (k : ℤ) - 2) =
        extDoubleFactorial (((n + 1 : ℕ) : ℤ) - (k : ℤ) - 1) := by
      have h1 : (n : ℤ) - (k : ℤ) - 2 = 2 * ((m - j : ℕ) : ℤ) - 1 := by omega
      have h2 : ((n + 1 : ℕ) : ℤ) - (k : ℤ) - 1 = ((2 * (m - j) + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2, extDoubleFactorial_two_mul_sub_one, extDoubleFactorial_ofNat]
      cases hr : m - j with
      | zero =>
        have hnk1 : n - k = 1 := by omega
        simp [hnk1]
      | succ r =>
        have h3 : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
        have h4 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        rw [h3, h4, Nat.doubleFactorial_add_two]
        have hcoef : n - k = 2 * r + 1 + 2 := by omega
        rw [hcoef]
    have hmul_eq : (n - k) * extDoubleFactorial ((k : ℤ) - 1) *
        extDoubleFactorial ((n : ℤ) - (k : ℤ) - 2) =
        extDoubleFactorial ((k : ℤ) - 1) *
          extDoubleFactorial (((n + 1 : ℕ) : ℤ) - (k : ℤ) - 1) := by
      rw [← hnum]; ring
    rw [hmul_eq, hden]

/-- Upper bound in **Lemma 8 (`lem:odd-count`, part 2)**: for odd `n ≥ 3` and `1 ≤ k ≤ n - 1`,
`O_n(k) ≤ 1 / n`. -/
theorem oddCutProb_le {n k : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    oddCutProb n k ≤ 1 / (n : ℝ) := by
  rw [oddCutProb_eq_evenCutProb_succ hodd hk1 hkn]
  have heven : Even (n + 1) := hodd.add_odd odd_one
  have hn4 : 4 ≤ n + 1 := by omega
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [← hcast]
  split_ifs with hko
  · exact evenCutProb_le heven hn4 (by omega) (by omega)
  · exact evenCutProb_le heven hn4 (by omega) (by omega)

/-- Attainment at `k = 1` in **Lemma 8 (`lem:odd-count`)**: for odd `n ≥ 3`, `O_n(1) = 1 / n`. -/
theorem oddCutProb_one {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    oddCutProb n 1 = 1 / (n : ℝ) := by
  rw [oddCutProb_eq_evenCutProb_succ hodd le_rfl (by omega)]
  have ho1 : Odd 1 := odd_one
  simp only [ho1, ↓reduceIte]
  have heven : Even (n + 1) := hodd.add_odd odd_one
  rw [evenCutProb_two heven (by omega)]
  push_cast
  ring_nf

/-- Attainment at `k = 2` in **Lemma 8 (`lem:odd-count`)**: for odd `n ≥ 3`, `O_n(2) = 1 / n`. -/
theorem oddCutProb_two {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    oddCutProb n 2 = 1 / (n : ℝ) := by
  rw [oddCutProb_eq_evenCutProb_succ hodd (by omega) (by omega)]
  have hno2 : ¬Odd 2 := by decide
  simp only [hno2, ↓reduceIte]
  have heven : Even (n + 1) := hodd.add_odd odd_one
  rw [evenCutProb_two heven (by omega)]
  push_cast
  ring_nf

/-- **Lemma 8 (`lem:odd-count`, part 2 — Maximum for nontrivial cuts)**:
For odd `n ≥ 3`, `max_{1 ≤ k ≤ n - 1} O_n(k) = 1 / n`. -/
theorem isGreatest_oddCutProb {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    IsGreatest (oddCutProb n '' Set.Icc 1 (n - 1)) (1 / (n : ℝ)) := by
  refine ⟨⟨1, ⟨le_rfl, by omega⟩, oddCutProb_one hodd hn⟩, ?_⟩
  rintro _ ⟨k, ⟨hk1, hkn⟩, rfl⟩
  exact oddCutProb_le hodd hn hk1 hkn

end CutAvoidance

end QuasiPerfectMatching

end Papers.arxiv_2606_09947
