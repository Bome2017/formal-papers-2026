module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic Compression and Clements–Lindström Theorem (Section 6.3)

This module formalizes lexicographic initial segments $M_q^n(k)$, their degree-bounded slices
$M_q^n(k)_{\le d}$, and the Clements–Lindström down-set compression theorem used in **Lemma 6.6**
(`main.tex:1483-1489`) of `arXiv:2605.22813`:

## Main definitions

* `lexIndex`: base-`q` lexicographic index of `v : Fin n → Fin q`.
* `lexInitialSegment`: the set $M_q^n(k)$ of the first $k$ elements of $\{0, \dots, q-1\}^n$
  in lexicographic order (`main.tex:1487`).
* `lexInitialSegmentDeg`: the subset $M_q^n(k)_{\le d} := \{x \in M_q^n(k) \mid \sum x_i \le d\}$
  (`main.tex:1487`).
* `IsDownSet`: coordinatewise order-ideal predicate on subsets of $\{0, \dots, q-1\}^n$.

## Main results

* `lexIndex_lt_iff_toLex_lt`, `card_lexInitialSegment`, `lexInitialSegmentDeg_mono`: basic order
  and cardinality API for lexicographic initial segments.
* `downSet_deg_card_ge_lex`: Clements–Lindström down-set compression — every down-set
  $\Delta \subseteq \{0, \dots, q-1\}^n$ satisfies $|M_q^n(|\Delta|)_{\le d}| \le |\Delta_{\le d}|$.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset

section LexDefinitions

/-- Base-`q` lexicographic rank of a tuple `v : Fin n → Fin q` (most significant coordinate `0`). -/
@[expose] def lexIndex (q : ℕ) {n : ℕ} (v : Fin n → Fin q) : ℕ :=
  ∑ i : Fin n, (v i).val * q ^ (n - 1 - i.val)

/-- The set $M_q^n(k)$ of the first `k` elements of `{0, ..., q - 1}^n` in lexicographic order
(`main.tex:1487`). -/
@[expose] def lexInitialSegment (q n k : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun v : Fin n → Fin q ↦ lexIndex q v < k

/-- The subset $M_q^n(k)_{\le d} := \{x \in M_q^n(k) \mid \sum_i x_i \le d\}$ (`main.tex:1487`). -/
@[expose] def lexInitialSegmentDeg (q n k d : ℕ) : Finset (Fin n → Fin q) :=
  (lexInitialSegment q n k).filter fun v : Fin n → Fin q ↦ ∑ i : Fin n, (v i).val ≤ d

/-- A subset `Δ ⊆ {0, ..., q - 1}^n` is a down-set (order ideal) if it is closed under decreasing
any coordinate. -/
@[expose] def IsDownSet {q n : ℕ} (Δ : Finset (Fin n → Fin q)) : Prop :=
  ∀ ⦃v : Fin n → Fin q⦄, v ∈ Δ → ∀ u : Fin n → Fin q, (∀ i, u i ≤ v i) → u ∈ Δ

private theorem lexIndex_succ (q : ℕ) {n : ℕ} (v : Fin (n + 1) → Fin q) :
    lexIndex q v = (v 0).val * q ^ n + lexIndex q (fun i : Fin n ↦ v i.succ) := by
  unfold lexIndex
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : n - (i.1 + 1) = n - 1 - i.1 := by omega
  rw [h]

theorem lexIndex_lt_pow {q n : ℕ} (v : Fin n → Fin q) : lexIndex q v < q ^ n := by
  induction n with
  | zero => simp [lexIndex]
  | succ n ih =>
    rw [lexIndex_succ, pow_succ']
    have h0 : (v 0).val + 1 ≤ q := (v 0).2
    have htail := ih (fun i : Fin n ↦ v i.succ)
    have hmul : (v 0).val * q ^ n + q ^ n ≤ q * q ^ n := by
      have : ((v 0).val + 1) * q ^ n ≤ q * q ^ n := Nat.mul_le_mul_right _ h0
      linarith
    omega

/-- `lexIndex q` strictly preserves and reflects the lexicographic order `Pi.Lex` on
`Fin n → Fin q`. -/
theorem lexIndex_lt_iff_toLex_lt {q n : ℕ} (u v : Fin n → Fin q) :
    lexIndex q u < lexIndex q v ↔ toLex u < toLex v := by
  induction n with
  | zero =>
    have huv : u = v := funext fun i ↦ Fin.elim0 i
    subst huv
    exact iff_of_false (Nat.lt_irrefl _) (lt_irrefl _)
  | succ n ih =>
    rw [lexIndex_succ, lexIndex_succ]
    have hu_lt := lexIndex_lt_pow (fun i : Fin n ↦ u i.succ)
    have hv_lt := lexIndex_lt_pow (fun i : Fin n ↦ v i.succ)
    constructor
    · intro hlt
      by_cases h0 : (u 0).val < (v 0).val
      · exact ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, h0⟩
      · by_cases heq : (u 0).val = (v 0).val
        · rw [heq] at hlt
          have htail : lexIndex q (fun i : Fin n ↦ u i.succ) <
              lexIndex q (fun i : Fin n ↦ v i.succ) := by omega
          obtain ⟨j, hj_eq, hj_lt⟩ := (ih _ _).mp htail
          refine ⟨j.succ, fun k hk ↦ ?_, hj_lt⟩
          cases k using Fin.cases with
          | zero => exact Fin.ext heq
          | succ k' => exact hj_eq k' (Fin.succ_lt_succ_iff.mp hk)
        · have hgt : (v 0).val + 1 ≤ (u 0).val := by omega
          have hmul : (v 0).val * q ^ n + q ^ n ≤ (u 0).val * q ^ n := by
            have := Nat.mul_le_mul_right (q ^ n) hgt
            linarith
          omega
    · rintro ⟨j, hj_eq, hj_lt⟩
      cases j using Fin.cases with
      | zero =>
        have hstep : (u 0).val + 1 ≤ (v 0).val := hj_lt
        have hmul : (u 0).val * q ^ n + q ^ n ≤ (v 0).val * q ^ n := by
          have := Nat.mul_le_mul_right (q ^ n) hstep
          linarith
        omega
      | succ j' =>
        have h0 : u 0 = v 0 := hj_eq 0 (Fin.succ_pos j')
        have htail_lex : toLex (fun i : Fin n ↦ u i.succ) < toLex (fun i : Fin n ↦ v i.succ) :=
          ⟨j', fun k hk ↦ hj_eq k.succ (Fin.succ_lt_succ_iff.mpr hk), hj_lt⟩
        have htail := (ih _ _).mpr htail_lex
        rw [h0]
        omega

private theorem lexIndex_lt_iff_exists {q n : ℕ} (u v : Fin n → Fin q) :
    lexIndex q u < lexIndex q v ↔
      ∃ j : Fin n, (∀ k : Fin n, k < j → u k = v k) ∧ (u j).val < (v j).val := by
  rw [lexIndex_lt_iff_toLex_lt]
  rfl

theorem lexIndex_injective {q n : ℕ} : Function.Injective (lexIndex q (n := n)) := by
  intro u v h
  rcases lt_trichotomy (toLex u) (toLex v) with hlt | heq | hgt
  · exact absurd h (ne_of_lt ((lexIndex_lt_iff_toLex_lt u v).mpr hlt))
  · exact ofLex_inj.mpr heq
  · exact absurd h.symm (ne_of_lt ((lexIndex_lt_iff_toLex_lt v u).mpr hgt))

private theorem lexIndex_bijective {q n : ℕ} :
    Function.Bijective
      (fun v : Fin n → Fin q ↦ (⟨lexIndex q v, lexIndex_lt_pow v⟩ : Fin (q ^ n))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro u v h
    exact lexIndex_injective (congrArg Fin.val h)
  · simp

theorem card_lexInitialSegment {q n k : ℕ} (hk : k ≤ q ^ n) :
    (lexInitialSegment q n k).card = k := by
  let e : (Fin n → Fin q) ≃ Fin (q ^ n) :=
    Equiv.ofBijective _ (lexIndex_bijective (q := q) (n := n))
  have hbij : (lexInitialSegment q n k).card =
      (Finset.univ.filter fun m : Fin (q ^ n) ↦ m.val < k).card := by
    refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun m hm ↦ ⟨e.symm m, ?_, e.apply_symm_apply m⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 := (Finset.mem_filter.mp hm).2
      have h2 : (e (e.symm m)).val = m.val := congrArg Fin.val (e.apply_symm_apply m)
      change lexIndex q (e.symm m) < k
      have h3 : lexIndex q (e.symm m) = (e (e.symm m)).val := rfl
      omega
  rw [hbij]
  have hbij2 : (Finset.univ.filter fun m : Fin (q ^ n) ↦ m.val < k).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun m _ ↦ m.val) (fun m hm ↦ Finset.mem_range.mpr
      (Finset.mem_filter.mp hm).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
    have hrk : r < k := Finset.mem_range.mp hr
    exact ⟨⟨r, lt_of_lt_of_le hrk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
  rw [hbij2, Finset.card_range]

private theorem lexIndex_le_of_coord_le {q n : ℕ} {u v : Fin n → Fin q}
    (hle : ∀ i, u i ≤ v i) : lexIndex q u ≤ lexIndex q v := by
  unfold lexIndex
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hle i)

private theorem lexIndex_lt_of_coord_le_ne {q n : ℕ} {u v : Fin n → Fin q}
    (hle : ∀ i, u i ≤ v i) (hne : u ≠ v) : lexIndex q u < lexIndex q v :=
  lt_of_le_of_ne (lexIndex_le_of_coord_le hle) fun h ↦ hne (lexIndex_injective h)

private theorem isDownSet_lexInitialSegment (q n k : ℕ) :
    IsDownSet (lexInitialSegment q n k) := by
  intro v hv u huv
  rw [lexInitialSegment, Finset.mem_filter] at hv ⊢
  exact ⟨Finset.mem_univ _, lt_of_le_of_lt (lexIndex_le_of_coord_le huv) hv.2⟩

theorem lexInitialSegmentDeg_mono {q n k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) :
    (lexInitialSegmentDeg q n k₁ d).card ≤ (lexInitialSegmentDeg q n k₂ d).card := by
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [lexInitialSegmentDeg, Finset.mem_filter, lexInitialSegment, Finset.mem_filter] at hv ⊢
  exact ⟨⟨Finset.mem_univ _, lt_of_lt_of_le hv.1.2 hk⟩, hv.2⟩

theorem lexIndex_eq {q n : ℕ} (v : Fin n → Fin q) :
    lexIndex q v = ∑ i : Fin n, (v i).val * q ^ (n - 1 - i.val) := rfl

theorem mem_lexInitialSegment_iff {q n k : ℕ} {v : Fin n → Fin q} :
    v ∈ lexInitialSegment q n k ↔ lexIndex q v < k := by
  simp [lexInitialSegment]

theorem mem_lexInitialSegmentDeg_iff {q n k d : ℕ} {v : Fin n → Fin q} :
    v ∈ lexInitialSegmentDeg q n k d ↔ lexIndex q v < k ∧ ∑ i : Fin n, (v i).val ≤ d := by
  simp [lexInitialSegmentDeg, lexInitialSegment]

end LexDefinitions

section TwoDimCompression

/-- 2D initial segment of size `k` in width `W`: pairs `(i, j) ∈ ℕ × ℕ` with `j < W` and
`i * W + j < k`. -/
private def rectLexSet (W k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k / W + 1)) ×ˢ Finset.range W).filter fun p ↦ p.1 * W + p.2 < k

private theorem mem_rectLexSet_iff {W k : ℕ} (hW : 1 ≤ W) (p : ℕ × ℕ) :
    p ∈ rectLexSet W k ↔ p.2 < W ∧ p.1 * W + p.2 < k := by
  unfold rectLexSet
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hlt⟩; exact ⟨h2, hlt⟩
  · rintro ⟨h2, hlt⟩
    refine ⟨⟨?_, h2⟩, hlt⟩
    have h1 : p.1 * W < (k / W + 1) * W := by
      have := Nat.div_add_mod k W
      have := Nat.mod_lt k (by omega : 0 < W)
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right h1

/-- Count of points `(i, j)` in `rectLexSet W k` with `i + j ≤ d`. -/
private def rectLexDeg (W k d : ℕ) : ℕ :=
  ((rectLexSet W k).filter fun p ↦ p.1 + p.2 ≤ d).card

/-- Bijection proof of 1-step width monotonicity: for `1 ≤ X` and `k ≤ X ^ 2`,
`rectLexDeg (X + 1) k d ≤ rectLexDeg X k d`. -/
private theorem rectLexDeg_succ_le {X k d : ℕ} (hX : 1 ≤ X) (hk : k ≤ X * X) :
    rectLexDeg (X + 1) k d ≤ rectLexDeg X k d := by
  unfold rectLexDeg
  let A := rectLexSet X k
  let B := rectLexSet (X + 1) k
  let r := k / (X + 1)
  let t := k % (X + 1)
  have hdiv : r * (X + 1) + t = k := by
    have := Nat.div_add_mod k (X + 1); rw [Nat.mul_comm] at this; exact this
  have ht_le : t ≤ X := by have := Nat.mod_lt k (by omega : 0 < X + 1); omega
  have hr_lt_X : r < X := by
    have : r * (X + 1) < X * (X + 1) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  -- Map `B` injectively into `A` without increasing `p.1 + p.2`:
  -- Identity on `A ∩ B`, and explicit `B \ A → A \ B` matching!
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦
    if p.2 < X ∧ p.1 * X + p.2 < k then p
    else if r + t ≤ X then (r, t + p.1)
    else if p.1 < r + t - X then (r + 1, p.1)
    else (r, X - r + p.1)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    obtain ⟨hpB, hpdeg⟩ := hp
    obtain ⟨hp2, hplt⟩ := (mem_rectLexSet_iff (by omega : 1 ≤ X + 1) p).mp hpB
    have hp1_le_r : p.1 ≤ r := by
      by_contra hgt
      push Not at hgt
      have : (r + 1) * (X + 1) ≤ p.1 * (X + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    by_cases hinA : p.2 < X ∧ p.1 * X + p.2 < k
    · simp only [φ, hinA, and_self, ↓reduceIte]
      exact ⟨(mem_rectLexSet_iff hX p).mpr hinA, hpdeg⟩
    · -- `p ∈ B \ A` forces `p.2 = X` and `p.1 < r`!
      have hp2_eq : p.2 = X := by
        by_contra hne
        have hltX : p.2 < X := by omega
        have h1 : p.1 * X + p.2 ≤ p.1 * (X + 1) + p.2 := by nlinarith
        exact hinA ⟨hltX, lt_of_le_of_lt h1 hplt⟩
      have hp1_lt_r : p.1 < r := by
        by_contra hge
        have hp1_eq : p.1 = r := by omega
        rw [hp1_eq, hp2_eq] at hplt
        omega
      simp only [φ, hinA, ↓reduceIte]
      by_cases hrt : r + t ≤ X
      · simp only [hrt, ↓reduceIte]
        refine ⟨(mem_rectLexSet_iff hX _).mpr ⟨by omega, ?_⟩, ?_⟩
        · nlinarith
        · omega
      · simp only [hrt, ↓reduceIte]
        by_cases hlt_u : p.1 < r + t - X
        · simp only [hlt_u, ↓reduceIte]
          refine ⟨(mem_rectLexSet_iff hX _).mpr ⟨by omega, ?_⟩, ?_⟩
          · dsimp only; have : X + (r + t - X) = r + t := by omega
            nlinarith
          · omega
        · simp only [hlt_u, ↓reduceIte]
          refine ⟨(mem_rectLexSet_iff hX _).mpr ⟨by omega, ?_⟩, ?_⟩
          · dsimp only; have : X - r + p.1 < X := by omega
            nlinarith
          · omega
  · intro p hp q hq hφ
    have hpB := (mem_rectLexSet_iff (by omega : 1 ≤ X + 1) p).mp
      (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
    have hqB := (mem_rectLexSet_iff (by omega : 1 ≤ X + 1) q).mp
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1
    have hp_notA : ¬ (p.2 < X ∧ p.1 * X + p.2 < k) → p.2 = X ∧ p.1 < r := fun h ↦ by
      have hp2 : p.2 = X := by
        by_contra hne
        exact h ⟨by omega, lt_of_le_of_lt (by nlinarith) hpB.2⟩
      have hp1 : p.1 < r := by
        by_contra hge
        have : r * (X + 1) + X ≤ p.1 * (X + 1) + p.2 := by nlinarith
        omega
      exact ⟨hp2, hp1⟩
    have hq_notA : ¬ (q.2 < X ∧ q.1 * X + q.2 < k) → q.2 = X ∧ q.1 < r := fun h ↦ by
      have hq2 : q.2 = X := by
        by_contra hne
        exact h ⟨by omega, lt_of_le_of_lt (by nlinarith) hqB.2⟩
      have hq1 : q.1 < r := by
        by_contra hge
        have : r * (X + 1) + X ≤ q.1 * (X + 1) + q.2 := by nlinarith
        omega
      exact ⟨hq2, hq1⟩
    -- Notice: if `p ∈ A ∩ B`, then `p ∉ A \ B` (`p.1 < r` or (`p.1 = r ∧ p.2 < t`))!
    have hAB_char : ∀ a : ℕ × ℕ, a.2 < X + 1 → a.1 * (X + 1) + a.2 < k →
        a.1 < r ∨ (a.1 = r ∧ a.2 < t) := fun a ha2 halt ↦ by
      by_cases h1 : a.1 < r
      · exact Or.inl h1
      · have h2 : a.1 = r := by
          by_contra hne
          have : (r + 1) * (X + 1) ≤ a.1 * (X + 1) := Nat.mul_le_mul_right _ (by omega)
          nlinarith
        exact Or.inr ⟨h2, by nlinarith⟩
    by_cases hpA : p.2 < X ∧ p.1 * X + p.2 < k <;> by_cases hqA : q.2 < X ∧ q.1 * X + q.2 < k
    · simp only [φ, hpA, hqA, and_self, ↓reduceIte] at hφ; exact hφ
    · obtain ⟨hq2, hq1⟩ := hq_notA hqA
      simp only [φ, hpA, hqA, and_self, ↓reduceIte] at hφ
      rcases hAB_char p hpB.1 hpB.2 with hp1 | ⟨hp1, hp2⟩ <;> split_ifs at hφ <;>
        have hfst := congrArg Prod.fst hφ <;> have hsnd := congrArg Prod.snd hφ <;>
        dsimp only at hfst hsnd <;> omega
    · obtain ⟨hp2, hp1⟩ := hp_notA hpA
      simp only [φ, hpA, hqA, and_self, ↓reduceIte] at hφ
      rcases hAB_char q hqB.1 hqB.2 with hq1 | ⟨hq1, hq2⟩ <;> split_ifs at hφ <;>
        have hfst := congrArg Prod.fst hφ <;> have hsnd := congrArg Prod.snd hφ <;>
        dsimp only at hfst hsnd <;> omega
    · obtain ⟨hp2, hp1⟩ := hp_notA hpA
      obtain ⟨hq2, hq1⟩ := hq_notA hqA
      simp only [φ, hpA, hqA, ↓reduceIte] at hφ
      split_ifs at hφ <;>
        have hfst := congrArg Prod.fst hφ <;> have hsnd := congrArg Prod.snd hφ <;>
        dsimp only at hfst hsnd <;> exact Prod.ext (by omega) (by omega)

/-- Iterated width monotonicity: for `1 ≤ X ≤ W` and `k ≤ X * X`,
`rectLexDeg W k d ≤ rectLexDeg X k d`. -/
private theorem rectLexDeg_mono_width {X W k d : ℕ} (hX : 1 ≤ X) (hXW : X ≤ W)
    (hk : k ≤ X * X) : rectLexDeg W k d ≤ rectLexDeg X k d := by
  induction hXW with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm1 : 1 ≤ m := le_trans hX hm
    have hkm : k ≤ m * m := hk.trans (Nat.mul_le_mul hm hm)
    exact (rectLexDeg_succ_le hm1 hkm).trans ih

/-- Peeling off a full first row of width `W` from `rectLexDeg W k d`. -/
private theorem rectLexDeg_add_width {W k d : ℕ} (hW : 1 ≤ W) :
    rectLexDeg W (W + k) d =
      min W (d + 1) + (if d = 0 then 0 else rectLexDeg W k (d - 1)) := by
  unfold rectLexDeg
  let S := (rectLexSet W (W + k)).filter fun p ↦ p.1 + p.2 ≤ d
  let S0 := S.filter fun p ↦ p.1 = 0
  let S1 := S.filter fun p ↦ p.1 ≠ 0
  have hpart : S.card = S0.card + S1.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p : ℕ × ℕ ↦ p.1 = 0)
    exact this.symm
  have hS0 : S0.card = min W (d + 1) := by
    have hbij : S0.card = (Finset.range (min W (d + 1))).card := by
      refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun a ha b hb h ↦ ?_)
        (fun j hj ↦ ⟨(0, j), ?_, rfl⟩)
      · rw [Finset.mem_filter] at hp
        have h1 := (Finset.mem_filter.mp hp.1).1
        have h2 := (Finset.mem_filter.mp hp.1).2
        have hp2 := ((mem_rectLexSet_iff hW p).mp h1).1
        rw [hp.2, zero_add] at h2
        exact Finset.mem_range.mpr (lt_min hp2 (by omega))
      · have ha0 := (Finset.mem_filter.mp ha).2
        have hb0 := (Finset.mem_filter.mp hb).2
        exact Prod.ext (ha0.trans hb0.symm) h
      · have hjlt := Finset.mem_range.mp hj
        have hjW : j < W := lt_of_lt_of_le hjlt (min_le_left _ _)
        have hjd : j ≤ d := by have := lt_of_lt_of_le hjlt (min_le_right _ _); omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(mem_rectLexSet_iff hW (0, j)).mpr ⟨hjW, by omega⟩, by omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hS1 : S1.card = if d = 0 then 0 else
      ((rectLexSet W k).filter fun p ↦ p.1 + p.2 ≤ d - 1).card := by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter] at hp
      have hdeg := (Finset.mem_filter.mp hp.1).2
      omega
    · simp only [hd0, ↓reduceIte]
      refine Finset.card_bij (fun p _ ↦ (p.1 - 1, p.2)) (fun p hp ↦ ?_)
        (fun a ha b hb h ↦ ?_) (fun p hp ↦ ⟨(p.1 + 1, p.2), ?_, by simp⟩)
      · rw [Finset.mem_filter] at hp
        have h1 := (mem_rectLexSet_iff hW p).mp (Finset.mem_filter.mp hp.1).1
        have h2 := (Finset.mem_filter.mp hp.1).2
        have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp.2
        refine Finset.mem_filter.mpr ⟨(mem_rectLexSet_iff hW _).mpr ⟨h1.1, ?_⟩, by omega⟩
        have : (p.1 - 1) * W + W = p.1 * W := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
        dsimp only
        omega
      · have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp ha).2
        have hb1 : 1 ≤ b.1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hb).2
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        exact Prod.ext (by omega) h2
      · rw [Finset.mem_filter] at hp
        have h1 := (mem_rectLexSet_iff hW p).mp hp.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(mem_rectLexSet_iff hW _).mpr ⟨h1.1, ?_⟩, by omega⟩, by simp⟩
        rw [Nat.add_mul, one_mul]; omega
  rw [hpart, hS0, hS1]

/-- 2D down-set compression on ANY rectangle `[0, H) × [0, W)` with `H ≤ W`: every down-set
`Δ ⊆ [0, H) × [0, W)` satisfies `rectLexDeg W Δ.card d ≤ (Δ.filter (p.1 + p.2 ≤ d)).card`. -/
private theorem twoDim_downSet_compress :
    ∀ (s H W : ℕ), H + W ≤ s → H ≤ W →
      ∀ (Δ : Finset (ℕ × ℕ)),
        (∀ p ∈ Δ, p.1 < H ∧ p.2 < W) →
        (∀ p ∈ Δ, ∀ u : ℕ × ℕ, u.1 ≤ p.1 → u.2 ≤ p.2 → u ∈ Δ) →
        ∀ d : ℕ, rectLexDeg W Δ.card d ≤ (Δ.filter fun p ↦ p.1 + p.2 ≤ d).card := by
  intro s
  induction s with
  | zero =>
    intro H W hs _ Δ hbox _ d
    have hH : H = 0 := by omega
    have hΔ : Δ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have := (hbox p hp).1; omega
    subst hΔ
    simp [rectLexDeg, rectLexSet]
  | succ s ih =>
    intro H W hs hHW Δ hbox hdown d
    by_cases hΔe : Δ = ∅
    · subst hΔe; simp [rectLexDeg, rectLexSet]
    have hΔne : Δ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hΔe
    have hH1 : 1 ≤ H := by
      obtain ⟨p, hp⟩ := hΔne; have := (hbox p hp).1; omega
    have hW1 : 1 ≤ W := by omega
    let row0 := Δ.filter fun p ↦ p.1 = 0
    let c0 := row0.card
    -- Every `p ∈ Δ` has `p.2 < c0` because `Δ` is a down-set!
    have hrow0_eq : ∀ j : ℕ, (0, j) ∈ Δ ↔ j < c0 := by
      intro j
      constructor
      · intro hj
        have hsub : (Finset.range (j + 1)).image (fun m ↦ (0, m)) ⊆ row0 := fun q hq ↦ by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_filter.mpr
            ⟨hdown (0, j) hj (0, m) le_rfl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), rfl⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
          Finset.card_range] at hcard
        omega
      · intro hj
        by_contra hnot
        have hsub : row0 ⊆ (Finset.range j).image (fun m ↦ (0, m)) := fun q hq ↦ by
          rw [Finset.mem_filter] at hq
          have hq2 : q.2 < j := by
            by_contra hge
            exact hnot (hdown q hq.1 (0, j) (by omega) (by omega))
          exact Finset.mem_image.mpr ⟨q.2, Finset.mem_range.mpr hq2, Prod.ext hq.2.symm rfl⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
          Finset.card_range] at hcard
        omega
    have hbox_c0 : ∀ p ∈ Δ, p.1 < H ∧ p.2 < c0 := fun p hp ↦
      ⟨(hbox p hp).1, (hrow0_eq p.2).mp (hdown p hp (0, p.2) (Nat.zero_le _) le_rfl)⟩
    have hc0_le_W : c0 ≤ W := by
      have hsub : row0 ⊆ (Finset.range W).image (fun m ↦ (0, m)) := fun q hq ↦ by
        rw [Finset.mem_filter] at hq
        exact Finset.mem_image.mpr ⟨q.2, Finset.mem_range.mpr (hbox q hq.1).2,
          Prod.ext hq.2.symm rfl⟩
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
        Finset.card_range] at hcard
    have hc0_pos : 1 ≤ c0 := by
      obtain ⟨p, hp⟩ := hΔne
      have := (hbox_c0 p hp).2; omega
    have hcard_le_Hc0 : Δ.card ≤ H * c0 := by
      have hsub : Δ ⊆ Finset.range H ×ˢ Finset.range c0 := fun p hp ↦
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbox_c0 p hp).1,
          Finset.mem_range.mpr (hbox_c0 p hp).2⟩
      simpa [Finset.card_product] using Finset.card_le_card hsub
    by_cases hc0_lt : c0 < W
    · -- Shrink width to `c0` (and transpose if `c0 < H`)
      by_cases hH_le : H ≤ c0
      · have hih := ih H c0 (by omega) hH_le Δ hbox_c0 hdown d
        exact (rectLexDeg_mono_width hc0_pos hc0_lt.le
          (hcard_le_Hc0.trans (Nat.mul_le_mul_right c0 hH_le))).trans hih
      · -- Transpose `Δ` into `[0, c0) × [0, H)` where `c0 ≤ H`!
        let ΔT : Finset (ℕ × ℕ) := Δ.image Prod.swap
        have hT_card : ΔT.card = Δ.card :=
          Finset.card_image_of_injective Δ Prod.swap_injective
        have hT_box : ∀ p ∈ ΔT, p.1 < c0 ∧ p.2 < H := fun p hp ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          exact ⟨(hbox_c0 q hq).2, (hbox_c0 q hq).1⟩
        have hT_down : ∀ p ∈ ΔT, ∀ u : ℕ × ℕ, u.1 ≤ p.1 → u.2 ≤ p.2 → u ∈ ΔT := by
          intro p hp u hu1 hu2
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_image.mpr ⟨(u.2, u.1), hdown q hq (u.2, u.1) hu2 hu1, rfl⟩
        have hT_deg : (ΔT.filter fun p ↦ p.1 + p.2 ≤ d).card =
            (Δ.filter fun p ↦ p.1 + p.2 ≤ d).card := by
          refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
            (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ⟨q.swap, ?_, by simp⟩)
          · rw [Finset.mem_filter] at hp ⊢
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp.1
            exact ⟨hq, by dsimp only [Prod.swap] at hp ⊢; omega⟩
          · rw [Finset.mem_filter] at hq ⊢
            exact ⟨Finset.mem_image.mpr ⟨q, hq.1, rfl⟩, by dsimp only [Prod.swap]; omega⟩
        have hih := ih c0 H (by omega) (by omega) ΔT hT_box hT_down d
        rw [hT_card, hT_deg] at hih
        exact (rectLexDeg_mono_width hH1 hHW
          (hcard_le_Hc0.trans (Nat.mul_le_mul_left H (by omega : c0 ≤ H)))).trans hih
    · -- Full first row `c0 = W`: peel off row 0!
      have hc0_eq : c0 = W := by omega
      let Δ' : Finset (ℕ × ℕ) :=
        (Δ.filter fun p ↦ p.1 ≠ 0).image fun p ↦ (p.1 - 1, p.2)
      have hcard_split : Δ.card = W + Δ'.card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Δ) (p := fun p : ℕ × ℕ ↦ p.1 = 0)
        have h2 : Δ'.card = (Δ.filter fun p ↦ p.1 ≠ 0).card := by
          refine Finset.card_image_of_injOn fun a ha b hb h ↦ ?_
          have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp ha).2
          have hb1 : 1 ≤ b.1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hb).2
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          exact Prod.ext (by omega) h2
        rw [h2, ← hc0_eq]; exact h1.symm
      have hΔ'_box : ∀ p ∈ Δ', p.1 < H - 1 ∧ p.2 < W := fun p hp ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_filter] at hq
        have hqbox := hbox q hq.1
        exact ⟨by omega, hqbox.2⟩
      have hΔ'_down : ∀ p ∈ Δ', ∀ u : ℕ × ℕ, u.1 ≤ p.1 → u.2 ≤ p.2 → u ∈ Δ' := by
        intro p hp u hu1 hu2
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_filter] at hq
        have hq1 : 1 ≤ q.1 := Nat.pos_of_ne_zero hq.2
        have hin : (u.1 + 1, u.2) ∈ Δ := hdown q hq.1 (u.1 + 1, u.2) (by omega) hu2
        exact Finset.mem_image.mpr ⟨(u.1 + 1, u.2),
          Finset.mem_filter.mpr ⟨hin, by simp⟩, by simp⟩
      have hdeg_split : (Δ.filter fun p ↦ p.1 + p.2 ≤ d).card =
          min W (d + 1) + (if d = 0 then 0 else (Δ'.filter fun p ↦ p.1 + p.2 ≤ d - 1).card) := by
        let Dset := Δ.filter fun p ↦ p.1 + p.2 ≤ d
        have hp := Finset.card_filter_add_card_filter_not (s := Dset) (p := fun p : ℕ × ℕ ↦ p.1 = 0)
        have h0 : (Dset.filter fun p ↦ p.1 = 0).card = min W (d + 1) := by
          refine Eq.trans (Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_)
            (fun a ha b hb h ↦ Prod.ext
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
            (fun j hj ↦ ⟨(0, j), ?_, rfl⟩)) (Finset.card_range _)
          · rw [Finset.mem_filter] at hp
            have h1 := Finset.mem_filter.mp hp.1
            have h2 := (hbox p h1.1).2
            rw [hp.2, zero_add] at h1
            exact Finset.mem_range.mpr (lt_min h2 (by omega))
          · have hjlt := Finset.mem_range.mp hj
            have hjW : j < c0 := by rw [hc0_eq]; exact lt_of_lt_of_le hjlt (min_le_left _ _)
            have hjd : j ≤ d := by have := lt_of_lt_of_le hjlt (min_le_right _ _); omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨(hrow0_eq j).mpr hjW, by omega⟩, rfl⟩
        have h1 : (Dset.filter fun p ↦ p.1 ≠ 0).card =
            if d = 0 then 0 else (Δ'.filter fun p ↦ p.1 + p.2 ≤ d - 1).card := by
          by_cases hd0 : d = 0
          · subst hd0
            simp only [↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro p hp
            rw [Finset.mem_filter] at hp
            have := (Finset.mem_filter.mp hp.1).2
            omega
          · simp only [hd0, ↓reduceIte]
            refine Finset.card_bij (fun p _ ↦ (p.1 - 1, p.2)) (fun p hp ↦ ?_)
              (fun a ha b hb h ↦ ?_) (fun p hp ↦ ⟨(p.1 + 1, p.2), ?_, by simp⟩)
            · rw [Finset.mem_filter] at hp
              have hd1 := Finset.mem_filter.mp hp.1
              refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                ⟨p, Finset.mem_filter.mpr ⟨hd1.1, hp.2⟩, rfl⟩, by omega⟩
            · have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp ha).2
              have hb1 : 1 ≤ b.1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hb).2
              have hfst := congrArg Prod.fst h; have hsnd := congrArg Prod.snd h
              dsimp only at hfst hsnd
              exact Prod.ext (by omega) hsnd
            · rw [Finset.mem_filter] at hp
              obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp.1
              rw [Finset.mem_filter] at hq
              have hq1 : 1 ≤ q.1 := Nat.pos_of_ne_zero hq.2
              have hqeq : (p.1 + 1, p.2) = q := by
                have hfst := congrArg Prod.fst hqp; have hsnd := congrArg Prod.snd hqp
                dsimp only at hfst hsnd
                exact Prod.ext (by omega) hsnd.symm
              rw [hqeq]
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq.1, ?_⟩, hq.2⟩
              have hfst := congrArg Prod.fst hqp; have hsnd := congrArg Prod.snd hqp
              dsimp only at hfst hsnd; omega
        rw [← hp, h0, h1]
      rw [hcard_split, rectLexDeg_add_width hW1, hdeg_split]
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp only [hd0, ↓reduceIte]
        exact Nat.add_le_add_left (ih (H - 1) W (by omega) (by omega) Δ' hΔ'_box hΔ'_down (d - 1)) _

/-- 2D specialization of Clements–Lindström on `Fin 2 → Fin q`. -/
private theorem downSet_deg_card_ge_lex_two {q : ℕ} (hq : 2 ≤ q)
    (Δ : Finset (Fin 2 → Fin q)) (hΔ : IsDownSet Δ) (d : ℕ) :
    (lexInitialSegmentDeg q 2 Δ.card d).card ≤
      (Δ.filter fun v ↦ ∑ i : Fin 2, (v i).val ≤ d).card := by
  let Δ2 : Finset (ℕ × ℕ) := Δ.image fun v ↦ ((v 0).val, (v 1).val)
  have hinj : Function.Injective (fun v : Fin 2 → Fin q ↦ ((v 0).val, (v 1).val)) := by
    intro u v h
    have h0 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h
    dsimp only at h0 h1
    ext i; fin_cases i
    · exact h0
    · exact h1
  have hcard : Δ2.card = Δ.card := Finset.card_image_of_injective Δ hinj
  have hbox : ∀ p ∈ Δ2, p.1 < q ∧ p.2 < q := fun p hp ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(v 0).2, (v 1).2⟩
  have hdown : ∀ p ∈ Δ2, ∀ u : ℕ × ℕ, u.1 ≤ p.1 → u.2 ≤ p.2 → u ∈ Δ2 := by
    intro p hp u hu1 hu2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    let w : Fin 2 → Fin q := ![⟨u.1, lt_of_le_of_lt hu1 (v 0).2⟩, ⟨u.2, lt_of_le_of_lt hu2 (v 1).2⟩]
    have hw : w ∈ Δ := hΔ hv w fun i ↦ by fin_cases i <;> simpa [w]
    exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
  have hdeg_eq : (Δ2.filter fun p ↦ p.1 + p.2 ≤ d).card =
      (Δ.filter fun v ↦ ∑ i : Fin 2, (v i).val ≤ d).card := by
    refine Finset.card_bij (fun p hp ↦
      ![⟨p.1, (hbox p (Finset.mem_filter.mp hp).1).1⟩,
        ⟨p.2, (hbox p (Finset.mem_filter.mp hp).1).2⟩])
      (fun p hp ↦ ?_) (fun a _ b _ h ↦ ?_) (fun v hv ↦ ⟨((v 0).val, (v 1).val), ?_, ?_⟩)
    · rw [Finset.mem_filter] at hp ⊢
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp.1
      have hveq : (![v 0, v 1] : Fin 2 → Fin q) = v := by ext i; fin_cases i <;> rfl
      refine ⟨hveq.symm ▸ hv, ?_⟩
      simpa [Fin.sum_univ_two] using hp.2
    · have h0 := congrArg (fun f : Fin 2 → Fin q ↦ (f 0).val) h
      have h1 := congrArg (fun f : Fin 2 → Fin q ↦ (f 1).val) h
      exact Prod.ext h0 h1
    · rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_image.mpr ⟨v, hv.1, rfl⟩, by simpa [Fin.sum_univ_two] using hv.2⟩
    · ext i; fin_cases i <;> rfl
  have hlex_eq : (lexInitialSegmentDeg q 2 Δ.card d).card = rectLexDeg q Δ.card d := by
    unfold lexInitialSegmentDeg lexInitialSegment rectLexDeg
    refine Finset.card_bij (fun v _ ↦ ((v 0).val, (v 1).val))
      (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ hinj h) (fun p hp ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_filter] at hv
      have hidx : lexIndex q v = (v 0).val * q + (v 1).val := by
        simp [lexIndex, Fin.sum_univ_two]
      rw [hidx] at hv
      refine Finset.mem_filter.mpr ⟨(mem_rectLexSet_iff (by omega) _).mpr ⟨(v 1).2, hv.1.2⟩, ?_⟩
      simpa [Fin.sum_univ_two] using hv.2
    · rw [Finset.mem_filter] at hp
      have hp1 := (mem_rectLexSet_iff (by omega) p).mp hp.1
      have hcard_le : Δ.card ≤ q * q := by
        have := Finset.card_le_univ Δ
        simpa [Fintype.card_fun, Fintype.card_fin, sq] using this
      have hp1_lt : p.1 < q := by
        by_contra hge
        have : q * q ≤ p.1 * q := Nat.mul_le_mul_right q (by omega)
        omega
      let v : Fin 2 → Fin q := ![⟨p.1, hp1_lt⟩, ⟨p.2, hp1.1⟩]
      refine ⟨v, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [lexIndex, Fin.sum_univ_two, v] using hp1.2
      · simpa [Fin.sum_univ_two, v] using hp.2
  rw [hlex_eq, ← hdeg_eq, ← hcard]
  exact twoDim_downSet_compress (q + q) q q le_rfl le_rfl Δ2 hbox hdown d

end TwoDimCompression

section ClementsLindstrom

/-- Removing coordinate `i` from a vector `v : Fin (n + 1) → Fin q`. -/
private def dropCoord {q n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → Fin q) : Fin n → Fin q :=
  fun j ↦ v (i.succAbove j)

/-- Inserting value `c` at coordinate `i` into a vector `w : Fin n → Fin q`. -/
private def insertCoord {q n : ℕ} (i : Fin (n + 1)) (c : Fin q) (w : Fin n → Fin q) :
    Fin (n + 1) → Fin q :=
  i.insertNth c w

private theorem dropCoord_insertCoord {q n : ℕ} (i : Fin (n + 1)) (c : Fin q)
    (w : Fin n → Fin q) : dropCoord i (insertCoord i c w) = w := by
  ext j; simp [dropCoord, insertCoord]

private theorem insertCoord_dropCoord {q n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → Fin q) :
    insertCoord i (v i) (dropCoord i v) = v := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [insertCoord]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [insertCoord, dropCoord]

private theorem sum_insertCoord {q n : ℕ} (i : Fin (n + 1)) (c : Fin q) (w : Fin n → Fin q) :
    ∑ j : Fin (n + 1), (insertCoord i c w j).val = c.val + ∑ j : Fin n, (w j).val := by
  unfold insertCoord
  rw [Fin.sum_univ_succAbove _ i]
  simp

/-- `i`-compression of `Δ ⊆ {0, ..., q-1}^{n+1}`: replaces each slice `{w | insertCoord i c w ∈ Δ}`
by the lexicographic initial segment of the same cardinality in `{0, ..., q-1}^n`. -/
private def compressCoord {q n : ℕ} (i : Fin (n + 1)) (Δ : Finset (Fin (n + 1) → Fin q)) :
    Finset (Fin (n + 1) → Fin q) :=
  Finset.univ.filter fun v : Fin (n + 1) → Fin q ↦
    lexIndex q (dropCoord i v) <
      (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i (v i) w ∈ Δ).card

private theorem slice_card_le_pow {q n : ℕ} (i : Fin (n + 1)) (c : Fin q)
    (Δ : Finset (Fin (n + 1) → Fin q)) :
    (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ Δ).card ≤ q ^ n := by
  have := Finset.card_le_univ (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ Δ)
  simpa [Fintype.card_fun, Fintype.card_fin] using this

private theorem card_compressCoord {q n : ℕ} (i : Fin (n + 1)) (Δ : Finset (Fin (n + 1) → Fin q)) :
    (compressCoord i Δ).card = Δ.card := by
  have hsplit : ∀ S : Finset (Fin (n + 1) → Fin q),
      S.card = ∑ c : Fin q,
        (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ S).card := fun S ↦ by
    have hbij : S.card = (Finset.univ.filter fun p : Fin q × (Fin n → Fin q) ↦
        insertCoord i p.1 p.2 ∈ S).card := by
      refine Finset.card_bij (fun v _ ↦ (v i, dropCoord i v))
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rwa [insertCoord_dropCoord]⟩)
        (fun a _ b _ h ↦ by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          rw [← insertCoord_dropCoord i a, ← insertCoord_dropCoord i b, h1, h2])
        (fun p hp ↦ ⟨insertCoord i p.1 p.2, (Finset.mem_filter.mp hp).2, by
          ext <;> simp [insertCoord, dropCoord]⟩)
    rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsplit (compressCoord i Δ), hsplit Δ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hflt : (Finset.univ.filter fun w : Fin n → Fin q ↦
        insertCoord i c w ∈ compressCoord i Δ) =
      lexInitialSegment q n
        (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ Δ).card := by
    ext w
    simp only [compressCoord, lexInitialSegment, Finset.mem_filter, Finset.mem_univ, true_and,
      dropCoord_insertCoord]
    simp only [insertCoord, Fin.insertNth_apply_same]
    rfl
  rw [hflt, card_lexInitialSegment (slice_card_le_pow i c Δ)]

private theorem isDownSet_compressCoord {q n : ℕ} (i : Fin (n + 1))
    {Δ : Finset (Fin (n + 1) → Fin q)} (hΔ : IsDownSet Δ) :
    IsDownSet (compressCoord i Δ) := by
  intro v hv u huv
  rw [compressCoord, Finset.mem_filter] at hv ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hdrop : lexIndex q (dropCoord i u) ≤ lexIndex q (dropCoord i v) :=
    lexIndex_le_of_coord_le fun j ↦ huv (i.succAbove j)
  have hslice_sub : (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i (v i) w ∈ Δ) ⊆
      (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i (u i) w ∈ Δ) := fun w hw ↦ by
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, hΔ hw.2 (insertCoord i (u i) w) fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa [insertCoord] using huv j
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [insertCoord]
  exact lt_of_le_of_lt hdrop (lt_of_lt_of_le hv.2 (Finset.card_le_card hslice_sub))

/-- `lexIndex` ordering on a fixed `i`-slice matches `lexIndex` on `dropCoord i`. -/
private theorem lexIndex_lt_iff_dropCoord_lt {q n : ℕ} (i : Fin (n + 1))
    {u v : Fin (n + 1) → Fin q} (hi : u i = v i) :
    lexIndex q u < lexIndex q v ↔ lexIndex q (dropCoord i u) < lexIndex q (dropCoord i v) := by
  rw [lexIndex_lt_iff_toLex_lt, lexIndex_lt_iff_toLex_lt]
  constructor
  · rintro ⟨j, hj_eq, hj_lt⟩
    have hji : j ≠ i := fun h ↦ by subst h; exact ne_of_lt hj_lt hi
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    refine ⟨k, fun l hl ↦ hj_eq (i.succAbove l) (Fin.succAbove_lt_succAbove_iff.mpr hl), hj_lt⟩
  · rintro ⟨k, hk_eq, hk_lt⟩
    refine ⟨i.succAbove k, fun j hj ↦ ?_, hk_lt⟩
    by_cases hji : j = i
    · subst hji; exact hi
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
      exact hk_eq l (Fin.succAbove_lt_succAbove_iff.mp hj)

/-- Potential `∑_{v ∈ Δ} lexIndex q v` strictly decreases under `compressCoord i` whenever
`compressCoord i Δ ≠ Δ`. -/
private theorem sum_lexIndex_compressCoord_lt {q n : ℕ} (i : Fin (n + 1))
    {Δ : Finset (Fin (n + 1) → Fin q)} (hne : compressCoord i Δ ≠ Δ) :
    ∑ v ∈ compressCoord i Δ, lexIndex q v < ∑ v ∈ Δ, lexIndex q v := by
  -- Helper: on any fixed slice `c`, replacing a set `S` of size `k` by `lexInitialSegment q n k`
  -- decreases (strictly if `S ≠ lexInitialSegment q n k`) the sum of `lexIndex q (insertCoord i c
  -- w)`.
  have hslice_le : ∀ (c : Fin q) (S : Finset (Fin n → Fin q)),
      ∑ w ∈ lexInitialSegment q n S.card, lexIndex q (insertCoord i c w) ≤
        ∑ w ∈ S, lexIndex q (insertCoord i c w) ∧
      (S ≠ lexInitialSegment q n S.card →
        ∑ w ∈ lexInitialSegment q n S.card, lexIndex q (insertCoord i c w) <
          ∑ w ∈ S, lexIndex q (insertCoord i c w)) := by
    intro c S
    let L := lexInitialSegment q n S.card
    have hL_card : L.card = S.card := card_lexInitialSegment (by
      have := Finset.card_le_univ S; simpa [Fintype.card_fun, Fintype.card_fin] using this)
    have hdiff_card : (L \ S).card = (S \ L).card := by
      have h1 := Finset.card_sdiff_add_card_inter L S
      have h2 := Finset.card_sdiff_add_card_inter S L
      rw [Finset.inter_comm] at h2
      omega
    have hL_split : ∑ w ∈ L, lexIndex q (insertCoord i c w) =
        (∑ w ∈ L \ S, lexIndex q (insertCoord i c w)) +
          ∑ w ∈ L ∩ S, lexIndex q (insertCoord i c w) := by
      rw [← Finset.sdiff_inter_self_left L S,
        Finset.sum_sdiff (Finset.inter_subset_left (s₁ := L) (s₂ := S))]
    have hS_split : ∑ w ∈ S, lexIndex q (insertCoord i c w) =
        (∑ w ∈ S \ L, lexIndex q (insertCoord i c w)) +
          ∑ w ∈ L ∩ S, lexIndex q (insertCoord i c w) := by
      rw [Finset.inter_comm L S, ← Finset.sdiff_inter_self_left S L,
        Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := L))]
    have hlt_all : ∀ a ∈ L \ S, ∀ b ∈ S \ L,
        lexIndex q (insertCoord i c a) < lexIndex q (insertCoord i c b) := by
      intro a ha b hb
      rw [lexIndex_lt_iff_dropCoord_lt i (by simp [insertCoord]),
        dropCoord_insertCoord, dropCoord_insertCoord]
      have haL : lexIndex q a < S.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
      have hbL : ¬ lexIndex q b < S.card := fun h ↦
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hdiff_le : ∑ a ∈ L \ S, lexIndex q (insertCoord i c a) ≤
        ∑ b ∈ S \ L, lexIndex q (insertCoord i c b) := by
      by_cases hne_diff : (L \ S).Nonempty
      · have hne2 : (S \ L).Nonempty :=
        Finset.card_pos.mp (by rw [← hdiff_card]; exact hne_diff.card_pos)
        let img := (L \ S).image fun a ↦ lexIndex q (insertCoord i c a)
        let M := img.max' (hne_diff.image _)
        obtain ⟨a₀, ha₀, hMa₀⟩ := Finset.mem_image.mp (Finset.max'_mem img (hne_diff.image _))
        have h1 : ∑ a ∈ L \ S, lexIndex q (insertCoord i c a) ≤ (L \ S).card * M := by
          calc ∑ a ∈ L \ S, lexIndex q (insertCoord i c a)
              ≤ ∑ _a ∈ L \ S, M := Finset.sum_le_sum fun a ha ↦
                Finset.le_max' img _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
            _ = (L \ S).card * M := by rw [Finset.sum_const, smul_eq_mul]
        have h2 : (S \ L).card * M < ∑ b ∈ S \ L, lexIndex q (insertCoord i c b) := by
          calc (S \ L).card * M = ∑ _b ∈ S \ L, M := by rw [Finset.sum_const, smul_eq_mul]
            _ < ∑ b ∈ S \ L, lexIndex q (insertCoord i c b) :=
              Finset.sum_lt_sum_of_nonempty hne2 fun b hb ↦ by
                change img.max' (hne_diff.image _) < lexIndex q (insertCoord i c b)
                rw [← hMa₀]; exact hlt_all a₀ ha₀ b hb
        rw [hdiff_card] at h1; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_diff
        have h2 : S \ L = ∅ := Finset.card_eq_zero.mp (by rw [← hdiff_card, hne_diff]; rfl)
        simp [hne_diff, h2]
    refine ⟨by change ∑ w ∈ L, _ ≤ _; omega, fun hSne ↦ ?_⟩
    have hne_diff : (L \ S).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hsub : L ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h
      exact hSne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hne2 : (S \ L).Nonempty :=
      Finset.card_pos.mp (by rw [← hdiff_card]; exact hne_diff.card_pos)
    let img := (L \ S).image fun a ↦ lexIndex q (insertCoord i c a)
    let M := img.max' (hne_diff.image _)
    obtain ⟨a₀, ha₀, hMa₀⟩ := Finset.mem_image.mp (Finset.max'_mem img (hne_diff.image _))
    have h1 : ∑ a ∈ L \ S, lexIndex q (insertCoord i c a) ≤ (L \ S).card * M := by
      calc ∑ a ∈ L \ S, lexIndex q (insertCoord i c a)
          ≤ ∑ _a ∈ L \ S, M := Finset.sum_le_sum fun a ha ↦
            Finset.le_max' img _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        _ = (L \ S).card * M := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (S \ L).card * M < ∑ b ∈ S \ L, lexIndex q (insertCoord i c b) := by
      calc (S \ L).card * M = ∑ _b ∈ S \ L, M := by rw [Finset.sum_const, smul_eq_mul]
        _ < ∑ b ∈ S \ L, lexIndex q (insertCoord i c b) :=
          Finset.sum_lt_sum_of_nonempty hne2 fun b hb ↦ by
            change img.max' (hne_diff.image _) < lexIndex q (insertCoord i c b)
            rw [← hMa₀]; exact hlt_all a₀ ha₀ b hb
    rw [hdiff_card] at h1
    change ∑ w ∈ L, _ < _
    omega
  -- Partition both sums by `v i : Fin q`
  have hpart : ∀ T : Finset (Fin (n + 1) → Fin q),
      ∑ v ∈ T, lexIndex q v = ∑ c : Fin q,
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin q ↦ insertCoord i c w ∈ T),
          lexIndex q (insertCoord i c w) := fun T ↦ by
    have hbij : ∑ v ∈ T, lexIndex q v =
        ∑ p ∈ Finset.univ.filter (fun p : Fin q × (Fin n → Fin q) ↦ insertCoord i p.1 p.2 ∈ T),
          lexIndex q (insertCoord i p.1 p.2) := by
      refine Finset.sum_bij (fun v _ ↦ (v i, dropCoord i v))
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [insertCoord_dropCoord]⟩)
        (fun a _ b _ h ↦ by
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          rw [← insertCoord_dropCoord i a, ← insertCoord_dropCoord i b, h1, h2])
        (fun p hp ↦ ⟨insertCoord i p.1 p.2, (Finset.mem_filter.mp hp).2, by
          ext <;> simp [insertCoord, dropCoord]⟩)
        (fun v _ ↦ by rw [insertCoord_dropCoord])
    rw [hbij, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [← Finset.sum_filter]
  rw [hpart (compressCoord i Δ), hpart Δ]
  have hflt : ∀ c : Fin q,
      (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ compressCoord i Δ) =
        lexInitialSegment q n
          (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ Δ).card := fun c ↦ by
    ext w
    simp only [compressCoord, lexInitialSegment, Finset.mem_filter, Finset.mem_univ, true_and,
      dropCoord_insertCoord]
    simp only [insertCoord, Fin.insertNth_apply_same]
    rfl
  simp_rw [hflt]
  have hex_diff : ∃ c : Fin q,
      (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ Δ) ≠
        lexInitialSegment q n
          (Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ Δ).card := by
    by_contra hall
    push Not at hall
    apply hne
    ext v
    have h1 := hall (v i)
    have hmem := congrArg (fun S : Finset (Fin n → Fin q) ↦ dropCoord i v ∈ S) h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertCoord_dropCoord,
      lexInitialSegment] at hmem
    simp only [compressCoord, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_eq hmem.symm
  obtain ⟨c₀, hc₀⟩ := hex_diff
  exact Finset.sum_lt_sum (fun c _ ↦ (hslice_le c _).1)
    ⟨c₀, Finset.mem_univ _, (hslice_le c₀ _).2 hc₀⟩

/-- Key 2-test-vector lemma for `n ≥ 3`: if `Δ ⊆ {0, ..., q-1}^n` is `i`-compressed in every
coordinate `i : Fin n` and `Δ ≠ lexInitialSegment q n Δ.card`, then for the lex-first
`u ∉ Δ` and lex-last `v ∈ Δ`, we have `∑ j, (v j).val < ∑ j, (u j).val`! -/
private theorem allCompressed_minOut_gt_maxIn {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n)
    {Δ : Finset (Fin n → Fin q)}
    (hcomp : ∀ i : Fin n, ∀ ⦃a b : Fin n → Fin q⦄,
      a i = b i → lexIndex q a < lexIndex q b → b ∈ Δ → a ∈ Δ)
    {u v : Fin n → Fin q} (hu : u ∉ Δ) (hv : v ∈ Δ) (huv : lexIndex q u < lexIndex q v) :
    ∑ j : Fin n, (v j).val < ∑ j : Fin n, (u j).val := by
  have : NeZero n := ⟨by omega⟩
  -- Step 1: `u j ≠ v j` for EVERY `j : Fin n` (otherwise `j`-compression forces `u ∈ Δ`).
  have hne_all : ∀ j : Fin n, u j ≠ v j := fun j heq ↦ hu (hcomp j heq huv hv)
  -- Step 2: `u 0 < v 0` (since `u <_{lex} v` and `u 0 ≠ v 0`).
  have h0_lt : (u 0).val < (v 0).val := by
    obtain ⟨j, hj_eq, hj_lt⟩ := (lexIndex_lt_iff_exists u v).mp huv
    by_cases hj0 : j = 0
    · subst hj0; exact hj_lt
    · have hj_pos : (0 : Fin n) < j := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      exact absurd (hj_eq 0 hj_pos) (hne_all 0)
  let last : Fin n := ⟨n - 1, by omega⟩
  let qm1 : Fin q := ⟨q - 1, by omega⟩
  have hlast_ne_0 : last ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp [last] at this; omega
  -- Step 3: Test vector `w := (u 0, q - 1, ..., q - 1, v last)` lies in `Δ` by `last`-compression,
  -- so `0`-compression forces `w <_{lex} u`, giving `u j = q - 1` for `0 < j < last` and
  -- `v last < u last`!
  let w : Fin n → Fin q := fun j ↦ if j = 0 then u 0 else if j = last then v last else qm1
  have hw_lt_v : lexIndex q w < lexIndex q v := by
    rw [lexIndex_lt_iff_exists]
    refine ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
    simpa [w] using h0_lt
  have hw_in : w ∈ Δ := hcomp last (by simp [w, hlast_ne_0]) hw_lt_v hv
  have hw_lt_u : lexIndex q w < lexIndex q u := by
    by_contra hge
    have hle : lexIndex q u ≤ lexIndex q w := not_lt.mp hge
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hu (hcomp 0 (by simp [w]) hlt hw_in)
    · exact hu (lexIndex_injective heq ▸ hw_in)
  have hu_mid : ∀ j : Fin n, 0 < j.val → j.val < n - 1 → u j = qm1 := by
    intro j hj0 hjlast
    obtain ⟨k, hk_eq, hk_lt⟩ := (lexIndex_lt_iff_exists w u).mp hw_lt_u
    by_contra hne
    have hlt_q : (u j).val < q - 1 := by
      have := (u j).2; have : (u j).val ≠ q - 1 := fun h ↦ hne (Fin.ext h); omega
    have hwj : w j = qm1 := by
      have h1 : j ≠ 0 := fun h ↦ by subst h; simp at hj0
      have h2 : j ≠ last := fun h ↦ by subst h; simp [last] at hjlast
      simp [w, h1, h2]
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hk_not0 : k ≠ 0 := fun h ↦ by subst h; simp [w] at hk_lt
      have hk_notlast : k ≠ last := fun h ↦ by
        subst h; have : last.val < j.val := hkj; simp [last] at this; omega
      have hwk : w k = qm1 := by simp [w, hk_not0, hk_notlast]
      rw [hwk] at hk_lt
      have := (u k).2; simp [qm1] at hk_lt; omega
    · rw [hwj] at hk_lt; simp [qm1] at hk_lt; omega
    · have := hk_eq j hjk; rw [hwj] at this; exact hne this.symm
  have hv_last_lt : (v last).val < (u last).val := by
    obtain ⟨k, hk_eq, hk_lt⟩ := (lexIndex_lt_iff_exists w u).mp hw_lt_u
    by_cases hkl : k = last
    · subst hkl
      have hwlast : w last = v last := by simp [w, hlast_ne_0]
      rwa [hwlast] at hk_lt
    · have hk0 : k ≠ 0 := fun h ↦ by subst h; simp [w] at hk_lt
      have hwk : w k = qm1 := by simp [w, hk0, hkl]
      rw [hwk] at hk_lt
      have := (u k).2; simp [qm1] at hk_lt; omega
  have hv_mid_lt : ∀ j : Fin n, 0 < j.val → j.val < n - 1 → (v j).val < (u j).val :=
    fun j hj0 hjl ↦ by
    rw [hu_mid j hj0 hjl]
    have hne : (v j).val ≠ q - 1 :=
      fun h ↦ hne_all j (by rw [hu_mid j hj0 hjl]; exact Fin.ext h.symm)
    have := (v j).2; simp [qm1]; omega
  -- Step 4: Test vector `y := (u 0 + 1, u 1, 0, ..., 0, v last)` is NOT in `Δ` by `1`-compression,
  -- so `last`-compression forces `v <_{lex} y`, giving `v 0 = u 0 + 1`!
  let i1 : Fin n := ⟨1, by omega⟩
  have hu0_succ : (u 0).val + 1 < q := lt_of_le_of_lt h0_lt (v 0).2
  let y : Fin n → Fin q := fun j ↦
    if j = 0 then ⟨(u 0).val + 1, hu0_succ⟩
    else if j = i1 then u i1
    else if j = last then v last
    else ⟨0, by omega⟩
  have hu_lt_y : lexIndex q u < lexIndex q y := by
    rw [lexIndex_lt_iff_exists]
    refine ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
    simp [y]
  have hi1_ne_0 : i1 ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp [i1] at this
  have hy_not : y ∉ Δ := fun hy ↦
    hu (hcomp i1 (by simp [y, hi1_ne_0]) hu_lt_y hy)
  have hv0_eq : (v 0).val = (u 0).val + 1 := by
    by_contra hne
    have hv0_gt : (u 0).val + 1 < (v 0).val := by omega
    have hy_lt_v : lexIndex q y < lexIndex q v := by
      rw [lexIndex_lt_iff_exists]
      refine ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
      simpa [y] using hv0_gt
    have hylast : y last = v last := by
      have h1 : last ≠ 0 := by intro h; have := congrArg Fin.val h; simp [last] at this; omega
      have h2 : last ≠ i1 := by intro h; have := congrArg Fin.val h; simp [last, i1] at this; omega
      simp [y, h1, h2]
    exact hy_not (hcomp last hylast hy_lt_v hv)
  -- Step 5: Sum coordinate differences: `v 0 = u 0 + 1`, while `v j + 1 ≤ u j` for ALL `j ≠ 0`
  -- (at least `n - 1 ≥ 2` coordinates)!
  have hsum_v : ∑ j : Fin n, (v j).val = (v 0).val + ∑ j ∈ Finset.univ.erase 0, (v j).val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
  have hsum_u : ∑ j : Fin n, (u j).val = (u 0).val + ∑ j ∈ Finset.univ.erase 0, (u j).val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
  have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin n), ((v j).val + 1) ≤
      ∑ j ∈ Finset.univ.erase (0 : Fin n), (u j).val := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj0 : 0 < j.val := by
      have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
    by_cases hjl : j = last
    · subst hjl; omega
    · have hlt : j.val < n - 1 := by
        have := j.2
        have : j.val ≠ n - 1 := fun h ↦ hjl (Fin.ext h)
        omega
      have := hv_mid_lt j hj0 hlt; omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hrest
  omega

/-- **Clements–Lindström Down-Set Compression Theorem**:
For every `q ≥ 2`, `n : ℕ`, down-set `Δ ⊆ {0, ..., q-1}^n`, and degree `d : ℕ`,
`|M_q^n(|Δ|)_{\le d}| ≤ |Δ_{\le d}|`. -/
theorem downSet_deg_card_ge_lex {q : ℕ} (hq : 2 ≤ q) :
    ∀ (n : ℕ) (Δ : Finset (Fin n → Fin q)), IsDownSet Δ → ∀ d : ℕ,
      (lexInitialSegmentDeg q n Δ.card d).card ≤
        (Δ.filter fun v ↦ ∑ i : Fin n, (v i).val ≤ d).card := by
  intro n
  induction n with
  | zero =>
    intro Δ _ d
    by_cases h : Δ = ∅
    · subst h; simp [lexInitialSegmentDeg, lexInitialSegment]
    · have hne : Δ.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
      have hΔ : Δ = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true]
        obtain ⟨w, hw⟩ := hne
        have : v = w := funext fun i ↦ Fin.elim0 i
        rwa [this]
      subst hΔ
      have hcard : (Finset.univ : Finset (Fin 0 → Fin q)).card = 1 := by simp
      rw [hcard]
      refine Finset.card_le_card fun v hv ↦ ?_
      rw [lexInitialSegmentDeg, Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩
  | succ n ih =>
    by_cases hn0 : n = 0
    · -- `n + 1 = 1`: every down-set in `Fin 1 → Fin q` IS a lex initial segment!
      subst hn0
      intro Δ hΔ d
      have hEq : Δ = lexInitialSegment q 1 Δ.card := by
        ext v
        simp only [lexInitialSegment, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv_idx : lexIndex q v = (v 0).val := by simp [lexIndex]
        rw [hv_idx]
        constructor
        · intro hv
          have hsub : (Finset.range ((v 0).val + 1)).image
              (fun m ↦ fun _ : Fin 1 ↦ (⟨min m (q - 1), by omega⟩ : Fin q)) ⊆ Δ := by
            intro w hw
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
            have hm_le : m ≤ (v 0).val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact hΔ hv _ fun i ↦ by
              fin_cases i
              change min m (q - 1) ≤ (v 0).val
              have := (v 0).2; omega
          have hcard := Finset.card_le_card hsub
          have hinj : Set.InjOn (fun m : ℕ ↦ fun _ : Fin 1 ↦ (⟨min m (q - 1), by omega⟩ : Fin q))
              (Finset.range ((v 0).val + 1) : Set ℕ) := by
            intro a ha b hb h
            have ha' : a < q := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) (v 0).2
            have hb' : b < q := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) (v 0).2
            have hval := congrArg (fun f : Fin 1 → Fin q ↦ (f 0).val) h
            dsimp only at hval
            omega
          rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
          omega
        · intro hlt
          by_contra hnot
          have hsub : Δ ⊆ (Finset.range (v 0).val).image
              (fun m ↦ fun _ : Fin 1 ↦ (⟨min m (q - 1), by omega⟩ : Fin q)) := by
            intro w hw
            have hwlt : (w 0).val < (v 0).val := by
              by_contra hge
              exact hnot (hΔ hw v fun i ↦ by fin_cases i; exact not_lt.mp hge)
            refine Finset.mem_image.mpr ⟨(w 0).val, Finset.mem_range.mpr hwlt, ?_⟩
            ext i; fin_cases i
            have := (w 0).2; simp; omega
          have hcard := Finset.card_le_card hsub
          have hle := hcard.trans Finset.card_image_le
          rw [Finset.card_range] at hle
          omega
      rw [lexInitialSegmentDeg, ← hEq]
    by_cases hn1 : n = 1
    · subst hn1; exact downSet_deg_card_ge_lex_two hq
    -- General case `n + 1 ≥ 3`: strong induction on potential `∑ v ∈ Δ, lexIndex q v`!
    have hn3 : 3 ≤ n + 1 := by omega
    suffices hpot : ∀ (P : ℕ) (Δ : Finset (Fin (n + 1) → Fin q)),
        ∑ v ∈ Δ, lexIndex q v ≤ P → IsDownSet Δ → ∀ d : ℕ,
          (lexInitialSegmentDeg q (n + 1) Δ.card d).card ≤
            (Δ.filter fun v ↦ ∑ i : Fin (n + 1), (v i).val ≤ d).card by
      intro Δ hΔ d
      exact hpot (∑ v ∈ Δ, lexIndex q v) Δ le_rfl hΔ d
    intro P
    induction P using Nat.strong_induction_on with
    | ind P ihP =>
      intro Δ hP hΔ d
      -- Check if `Δ` is already `i`-compressed in every coordinate `i : Fin (n + 1)`
      by_cases hex_i : ∃ i : Fin (n + 1), compressCoord i Δ ≠ Δ
      · obtain ⟨i, hi_ne⟩ := hex_i
        have hpot_lt : ∑ v ∈ compressCoord i Δ, lexIndex q v < P :=
          lt_of_lt_of_le (sum_lexIndex_compressCoord_lt i hi_ne) hP
        have hih_comp := ihP (∑ v ∈ compressCoord i Δ, lexIndex q v) hpot_lt
          (compressCoord i Δ) le_rfl (isDownSet_compressCoord i hΔ) d
        rw [card_compressCoord] at hih_comp
        -- Show `|(compressCoord i Δ)_{\le d}| ≤ |Δ_{\le d}|` by IH `ih` on each slice `c : Fin q`!
        have hdeg_le : ((compressCoord i Δ).filter fun v ↦ ∑ j, (v j).val ≤ d).card ≤
            (Δ.filter fun v ↦ ∑ j, (v j).val ≤ d).card := by
          have hsplit : ∀ T : Finset (Fin (n + 1) → Fin q),
              (T.filter fun v ↦ ∑ j, (v j).val ≤ d).card =
                ∑ c : Fin q,
                  ((Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ T).filter
                    fun w ↦ c.val + ∑ j : Fin n, (w j).val ≤ d).card := fun T ↦ by
            have hbij : (T.filter fun v ↦ ∑ j, (v j).val ≤ d).card =
                (Finset.univ.filter fun p : Fin q × (Fin n → Fin q) ↦
                  insertCoord i p.1 p.2 ∈ T ∧ p.1.val + ∑ j : Fin n, (p.2 j).val ≤ d).card := by
              refine Finset.card_bij (fun v _ ↦ (v i, dropCoord i v))
                (fun v hv ↦ ?_) (fun a _ b _ h ↦ by
                  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
                  dsimp only at h1 h2
                  rw [← insertCoord_dropCoord i a, ← insertCoord_dropCoord i b, h1, h2])
                (fun p hp ↦ ⟨insertCoord i p.1 p.2, ?_, by ext <;> simp [insertCoord, dropCoord]⟩)
              · rw [Finset.mem_filter] at hv ⊢
                refine ⟨Finset.mem_univ _, ?_, ?_⟩
                · rw [insertCoord_dropCoord]; exact hv.1
                · rw [← sum_insertCoord, insertCoord_dropCoord]; exact hv.2
              · rw [Finset.mem_filter] at hp ⊢
                exact ⟨hp.2.1, by rw [sum_insertCoord]; exact hp.2.2⟩
            rw [hbij, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext w; simp [and_comm]
          rw [hsplit (compressCoord i Δ), hsplit Δ]
          refine Finset.sum_le_sum fun c _ ↦ ?_
          let Sc := Finset.univ.filter fun w : Fin n → Fin q ↦ insertCoord i c w ∈ Δ
          have hflt : (Finset.univ.filter fun w : Fin n → Fin q ↦
                insertCoord i c w ∈ compressCoord i Δ) = lexInitialSegment q n Sc.card := by
            ext w
            simp only [compressCoord, lexInitialSegment, Sc, Finset.mem_filter, Finset.mem_univ,
              true_and, dropCoord_insertCoord]
            simp only [insertCoord, Fin.insertNth_apply_same]
            rfl
          rw [hflt]
          by_cases hcd : c.val ≤ d
          · have hSc_down : IsDownSet Sc := by
              intro w hw u huw
              rw [Finset.mem_filter] at hw ⊢
              refine ⟨Finset.mem_univ _, hΔ hw.2 (insertCoord i c u) fun j ↦ ?_⟩
              by_cases hji : j = i
              · subst hji; simp [insertCoord]
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
                simpa [insertCoord] using huw k
            have heq1 : ((lexInitialSegment q n Sc.card).filter fun w ↦
                  c.val + ∑ j : Fin n, (w j).val ≤ d) =
                lexInitialSegmentDeg q n Sc.card (d - c.val) := by
              ext w; simp only [lexInitialSegmentDeg, Finset.mem_filter]
              exact and_congr_right fun _ ↦ by omega
            have heq2 : (Sc.filter fun w ↦ c.val + ∑ j : Fin n, (w j).val ≤ d) =
                Sc.filter fun w ↦ ∑ j : Fin n, (w j).val ≤ d - c.val := by
              ext w; simp only [Finset.mem_filter]
              exact and_congr_right fun _ ↦ by omega
            rw [heq1, heq2]
            exact ih Sc hSc_down (d - c.val)
          · have he1 : ((lexInitialSegment q n Sc.card).filter fun w ↦
                c.val + ∑ j : Fin n, (w j).val ≤ d) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
                have := (Finset.mem_filter.mp hw).2; omega
            rw [he1]; simp
        exact hih_comp.trans hdeg_le
      · -- `Δ` is `i`-compressed in EVERY coordinate `i : Fin (n + 1)`!
        push Not at hex_i
        by_cases hdone : Δ = lexInitialSegment q (n + 1) Δ.card
        · rw [lexInitialSegmentDeg, ← hdone]
        · -- Extract `u = min_{lex}(Δ^c)` and `v = max_{lex}(Δ)`!
          have hcomp : ∀ i : Fin (n + 1), ∀ ⦃a b : Fin (n + 1) → Fin q⦄,
              a i = b i → lexIndex q a < lexIndex q b → b ∈ Δ → a ∈ Δ := by
            intro i a b hab hlt hb
            have hmem : b ∈ compressCoord i Δ := (hex_i i).symm ▸ hb
            rw [compressCoord, Finset.mem_filter] at hmem
            have hdrop : lexIndex q (dropCoord i a) < lexIndex q (dropCoord i b) :=
              (lexIndex_lt_iff_dropCoord_lt i hab).mp hlt
            have ha_in : a ∈ compressCoord i Δ := by
              rw [compressCoord, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [hab]
              exact lt_trans hdrop hmem.2
            exact hex_i i ▸ ha_in
          let Out := Finset.univ \ Δ
          have hOut_ne : Out.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
            have hΔu : Δ = Finset.univ :=
              Finset.eq_univ_iff_forall.mpr fun x ↦ h (Finset.mem_univ x)
            apply hdone
            ext x
            simp only [hΔu, Finset.mem_univ, lexInitialSegment, Finset.mem_filter, true_and,
              Finset.card_univ, Fintype.card_fun, Fintype.card_fin, true_iff]
            exact lexIndex_lt_pow x
          have hΔ_ne : Δ.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            apply hdone; subst h; simp [lexInitialSegment]
          obtain ⟨u_idx, hu_img⟩ :=
            Finset.mem_image.mp (Finset.min'_mem _ (hOut_ne.image (lexIndex q)))
          obtain ⟨v_idx, hv_img⟩ :=
            Finset.mem_image.mp (Finset.max'_mem _ (hΔ_ne.image (lexIndex q)))
          -- Actually use `u` = element achieving min lexIndex in `Out`, `v` = max lexIndex in `Δ`:
          let minOutIdx := (Out.image (lexIndex q)).min' (hOut_ne.image _)
          let maxInIdx := (Δ.image (lexIndex q)).max' (hΔ_ne.image _)
          obtain ⟨u, huOut, hu_eq⟩ :=
            Finset.mem_image.mp (Finset.min'_mem _ (hOut_ne.image (lexIndex q)))
          obtain ⟨v, hvIn, hv_eq⟩ :=
            Finset.mem_image.mp (Finset.max'_mem _ (hΔ_ne.image (lexIndex q)))
          have hu_not : u ∉ Δ := (Finset.mem_sdiff.mp huOut).2
          have hu_min : ∀ x : Fin (n + 1) → Fin q, lexIndex q x < lexIndex q u → x ∈ Δ := by
            intro x hlt
            by_contra hx
            have hle := Finset.min'_le (Out.image (lexIndex q)) (lexIndex q x)
              (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
            omega
          have hv_max : ∀ x ∈ Δ, lexIndex q x ≤ lexIndex q v := fun x hx ↦ by
            have := Finset.le_max' (Δ.image (lexIndex q)) (lexIndex q x)
              (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
            omega
          have huv : lexIndex q u < lexIndex q v := by
            by_contra hge
            have hvu : lexIndex q v < lexIndex q u :=
              lt_of_le_of_ne (not_lt.mp hge) fun h ↦ hu_not (lexIndex_injective h ▸ hvIn)
            -- Then EVERY `x` with `lexIndex q x < lexIndex q u` is in `Δ`, and EVERY `x ∈ Δ`
            -- has `lexIndex q x ≤ lexIndex q v < lexIndex q u`, so `Δ = lexInitialSegment`!
            have hEq : Δ = lexInitialSegment q (n + 1) (lexIndex q u) := by
              ext x
              simp only [lexInitialSegment, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun hx ↦ lt_of_le_of_lt (hv_max x hx) hvu, hu_min x⟩
            have hcard : Δ.card = lexIndex q u := by
              rw [hEq, card_lexInitialSegment (lexIndex_lt_pow u).le]
            exact hdone (by rw [hcard]; exact hEq)
          have hsum_lt : ∑ j : Fin (n + 1), (v j).val < ∑ j : Fin (n + 1), (u j).val :=
            allCompressed_minOut_gt_maxIn hq hn3 hcomp hu_not hvIn huv
          -- Swap `v` out and `u` in: `Δ' := insert u (Δ.erase v)`
          let Δ' : Finset (Fin (n + 1) → Fin q) := insert u (Δ.erase v)
          have hu_not_er : u ∉ Δ.erase v := fun h ↦ hu_not (Finset.mem_of_mem_erase h)
          have hΔ'_card : Δ'.card = Δ.card := by
            rw [Finset.card_insert_of_notMem hu_not_er, Finset.card_erase_of_mem hvIn]
            have := hΔ_ne.card_pos; omega
          have hΔ'_down : IsDownSet Δ' := by
            intro x hx y hyx
            by_cases hxy : y = x
            · subst hxy; exact hx
            · have hlt : lexIndex q y < lexIndex q x := lexIndex_lt_of_coord_le_ne hyx hxy
              have hne_v : y ≠ v := fun heq ↦ by
                subst heq
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · omega
                · have := hv_max x (Finset.mem_of_mem_erase hx'); omega
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_v, hu_min y hlt⟩)
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hne_v, hΔ (Finset.mem_of_mem_erase hx') y hyx⟩)
          have hΔ'_pot : ∑ x ∈ Δ', lexIndex q x < P := by
            have h1 : ∑ x ∈ Δ', lexIndex q x = lexIndex q u + ∑ x ∈ Δ.erase v, lexIndex q x :=
              Finset.sum_insert hu_not_er
            have h2 : lexIndex q v + ∑ x ∈ Δ.erase v, lexIndex q x = ∑ x ∈ Δ, lexIndex q x :=
              Finset.add_sum_erase Δ (lexIndex q) hvIn
            omega
          have hih' := ihP (∑ x ∈ Δ', lexIndex q x) hΔ'_pot Δ' le_rfl hΔ'_down d
          rw [hΔ'_card] at hih'
          -- Show `|Δ'_{\le d}| ≤ |Δ_{\le d}|` because `deg(v) < deg(u)`!
          have hdeg_le : (Δ'.filter fun x ↦ ∑ j, (x j).val ≤ d).card ≤
              (Δ.filter fun x ↦ ∑ j, (x j).val ≤ d).card := by
            let Er := (Δ.erase v).filter fun x ↦ ∑ j, (x j).val ≤ d
            have h1 : (Δ'.filter fun x ↦ ∑ j, (x j).val ≤ d).card =
                Er.card + if ∑ j, (u j).val ≤ d then 1 else 0 := by
              rw [Finset.filter_insert]
              split_ifs with hdu
              · rw [Finset.card_insert_of_notMem (fun h ↦ hu_not_er (Finset.mem_filter.mp h).1)]
              · rfl
            have h2 : (Δ.filter fun x ↦ ∑ j, (x j).val ≤ d).card =
                Er.card + if ∑ j, (v j).val ≤ d then 1 else 0 := by
              have hEq : Δ = insert v (Δ.erase v) := (Finset.insert_erase hvIn).symm
              conv_lhs => rw [hEq]
              rw [Finset.filter_insert]
              split_ifs with hdv
              · rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.notMem_erase v Δ)
                  (Finset.mem_filter.mp h).1)]
              · rfl
            rw [h1, h2]
            split_ifs <;> omega
          exact hih'.trans hdeg_le

end ClementsLindstrom

end Papers.arxiv_2605_22813
