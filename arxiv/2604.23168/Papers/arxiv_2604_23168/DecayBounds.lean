module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Suzuki, Yutaro Yamaguchi, "Approximate
   Maintenance of Maximum Subarray Sum in the Sliding Window Model", arXiv:2604.23168,
   https://arxiv.org/abs/2604.23168. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric-Decay, Logarithmic, and List-Encoding Bounds

Reusable combinatorial, logarithmic, and finite-encoding lemmas used across the Smooth Histogram
(Section 3), refined Smooth Histogram (Section 4.4), and nonempty-subarray extension (Section 4.5)
of Ryo Suzuki and Yutaro Yamaguchi, *Approximate Maintenance of Maximum Subarray Sum in the
Sliding Window Model* (`arXiv:2604.23168`).

## Main definitions

* `Papers.arxiv_2604_23168.decayCount`: count of strict `(1 - β)`-decay steps in a list of
  natural numbers.
* `Papers.arxiv_2604_23168.evenSubseq`: even-indexed subsequence `[L[0], L[2], …]`.
* `Papers.arxiv_2604_23168.listAppendSingletonT`: `TimeM ℕ`-instrumented append of one element.

## Main results

* `Papers.arxiv_2604_23168.decayCount_le`: at most `1 + ⌊β⁻¹ log(max 1 B)⌋₊` strict
  `(1 - β)`-decays in a nonincreasing list bounded by `B`.
* `Papers.arxiv_2604_23168.length_le_of_step_two_decay`: single-sequence length bound
  `L.length ≤ 4 + 2 * ⌊β⁻¹ log(max 1 B)⌋₊`.
* `Papers.arxiv_2604_23168.length_le_of_dual_step_two_decay`: dual-sequence length bound
  `L₁.length ≤ 6 + 4 * ⌊β⁻¹ log(max 1 B)⌋₊`.
* `Papers.arxiv_2604_23168.clog_two_le_real_log`, `Papers.arxiv_2604_23168.real_log_poly_le`:
  explicit natural-log upper bounds on `Nat.clog 2 m` and polynomially bounded quantities.
* `Papers.arxiv_2604_23168.exists_finset_lists_card_le`: `2 ^ (Q * (w + 1))` finite encoding
  of lists of length at most `Q` over a `w`-bit element universe.
-/

public section

namespace Papers.arxiv_2604_23168

open Cslib.Algorithms.Lean

/-- Number of adjacent strict `(1 - β)`-decay transitions `(a, b)` with `b < (1 - β) * a`
in a list `L` of natural numbers. -/
noncomputable def decayCount (β : ℝ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (by classical exact if (b : ℝ) < (1 - β) * (a : ℝ) then 1 else 0) +
      decayCount β (b :: rest)

private theorem decayCount_pos_bound {β : ℝ} (hβ1 : β < 1) :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) →
      ∀ (hne : L ≠ []),
        (L.getLast hne : ℝ) ≤ (1 - β) ^ decayCount β L * (L.head hne : ℝ)
  | [], _, hne => absurd rfl hne
  | [a], _, _ => by simp [decayCount]
  | a :: b :: rest, hpair, _ => by
    have h1β : 0 ≤ 1 - β := by linarith
    have hba : b ≤ a := List.rel_of_pairwise_cons hpair (by simp)
    have ih := decayCount_pos_bound hβ1 (List.Pairwise.of_cons hpair) (List.cons_ne_nil b rest)
    simp only [List.getLast_cons (List.cons_ne_nil b rest), List.head_cons] at ih ⊢
    unfold decayCount
    classical
    split_ifs with hlt
    · rw [pow_add, pow_one]
      calc ((b :: rest).getLast (List.cons_ne_nil b rest) : ℝ)
          ≤ (1 - β) ^ decayCount β (b :: rest) * (b : ℝ) := ih
        _ ≤ (1 - β) ^ decayCount β (b :: rest) * ((1 - β) * (a : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hlt) (pow_nonneg h1β _)
        _ = (1 - β) * (1 - β) ^ decayCount β (b :: rest) * (a : ℝ) := by ring
    · rw [zero_add]
      calc ((b :: rest).getLast (List.cons_ne_nil b rest) : ℝ)
          ≤ (1 - β) ^ decayCount β (b :: rest) * (b : ℝ) := ih
        _ ≤ (1 - β) ^ decayCount β (b :: rest) * (a : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hba) (pow_nonneg h1β _)

private theorem decayCount_eq_zero_of_all_zero {β : ℝ} (hβ1 : β < 1) :
    ∀ {L : List ℕ}, (∀ x ∈ L, x = 0) → decayCount β L = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h0 => by
    have ha : a = 0 := h0 a (by simp)
    have hb : b = 0 := h0 b (by simp)
    have ih := decayCount_eq_zero_of_all_zero hβ1 (L := b :: rest) (fun x hx ↦ h0 x (by simp [hx]))
    unfold decayCount
    rw [ih, ha, hb]
    classical
    simp

private theorem decayCount_le_filter_pos_add_one {β : ℝ} (hβ1 : β < 1) :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) →
      decayCount β L ≤ decayCount β (L.filter (fun x ↦ decide (1 ≤ x))) + 1
  | [], _ => by simp [decayCount]
  | [_], _ => by simp [decayCount]
  | a :: b :: rest, hpair => by
    by_cases ha : 1 ≤ a
    · by_cases hb : 1 ≤ b
      · have ih := decayCount_le_filter_pos_add_one hβ1 (List.Pairwise.of_cons hpair)
        have hf : (a :: b :: rest).filter (fun x ↦ decide (1 ≤ x)) =
            a :: b :: rest.filter (fun x ↦ decide (1 ≤ x)) := by
          simp [ha, hb]
        have hf2 : (b :: rest).filter (fun x ↦ decide (1 ≤ x)) =
            b :: rest.filter (fun x ↦ decide (1 ≤ x)) := by
          simp [hb]
        rw [hf]
        rw [hf2] at ih
        unfold decayCount
        omega
      · have hb0 : b = 0 := by omega
        have hall : ∀ x ∈ b :: rest, x = 0 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hb0
          · have hle : x ≤ b := List.rel_of_pairwise_cons (List.Pairwise.of_cons hpair) hx'
            omega
        have hzero := decayCount_eq_zero_of_all_zero hβ1 hall
        unfold decayCount
        rw [hzero]
        classical
        split_ifs <;> omega
    · have ha0 : a = 0 := by omega
      have hall : ∀ x ∈ a :: b :: rest, x = 0 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha0
        · have hle : x ≤ a := List.rel_of_pairwise_cons hpair hx'
          omega
      rw [decayCount_eq_zero_of_all_zero hβ1 hall]
      omega

/-- Geometric decay counting bound: in any nonincreasing list `L` of natural numbers bounded above
by `B`, at most `1 + ⌊β⁻¹ * log (max 1 B)⌋₊` adjacent transitions can drop strictly below
`(1 - β)` times the preceding value. -/
theorem decayCount_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {B : ℕ} {L : List ℕ}
    (hpair : L.Pairwise (· ≥ ·)) (hB : ∀ x ∈ L, x ≤ B) :
    decayCount β L ≤ 1 + ⌊β⁻¹ * Real.log (max 1 (B : ℝ))⌋₊ := by
  have h1 := decayCount_le_filter_pos_add_one hβ1 hpair
  set P := L.filter (fun x ↦ decide (1 ≤ x))
  have hP_le : decayCount β P ≤ ⌊β⁻¹ * Real.log (max 1 (B : ℝ))⌋₊ := by
    by_cases hne : P = []
    · simp [hne, decayCount]
    · have hpairP : P.Pairwise (· ≥ ·) := hpair.filter _
      have hbound := decayCount_pos_bound hβ1 hpairP hne
      have hlast_mem : P.getLast hne ∈ P := List.getLast_mem hne
      have hlast_pos : 1 ≤ P.getLast hne := by
        simpa [P] using (List.mem_filter.mp hlast_mem).2
      have hhead_mem : P.head hne ∈ L := (List.mem_filter.mp (List.head_mem hne)).1
      have hhead_le : (P.head hne : ℝ) ≤ max 1 (B : ℝ) :=
        (Nat.cast_le.mpr (hB _ hhead_mem)).trans (le_max_right _ _)
      have h1β_exp : 1 - β ≤ Real.exp (-β) := by
        have h := Real.add_one_le_exp (-β)
        linarith
      have hpow_le : (1 - β) ^ decayCount β P ≤ Real.exp (-(decayCount β P : ℝ) * β) := by
        calc (1 - β) ^ decayCount β P
            ≤ (Real.exp (-β)) ^ decayCount β P :=
              pow_le_pow_left₀ (by linarith) h1β_exp _
          _ = Real.exp ((decayCount β P : ℝ) * (-β)) := (Real.exp_nat_mul (-β) _).symm
          _ = Real.exp (-(decayCount β P : ℝ) * β) := by ring_nf
      have hprod : (1 : ℝ) ≤ Real.exp (-(decayCount β P : ℝ) * β) * max 1 (B : ℝ) := by
        calc (1 : ℝ)
            ≤ (P.getLast hne : ℝ) := by exact_mod_cast hlast_pos
          _ ≤ (1 - β) ^ decayCount β P * (P.head hne : ℝ) := hbound
          _ ≤ Real.exp (-(decayCount β P : ℝ) * β) * max 1 (B : ℝ) :=
              mul_le_mul hpow_le hhead_le (Nat.cast_nonneg _) (Real.exp_nonneg _)
      have hexp_le : Real.exp ((decayCount β P : ℝ) * β) ≤ max 1 (B : ℝ) := by
        have hpos : 0 < Real.exp ((decayCount β P : ℝ) * β) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_left hprod (le_of_lt hpos)
        rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul
        have hsum : (decayCount β P : ℝ) * β + -(decayCount β P : ℝ) * β = 0 := by ring
        rwa [hsum, Real.exp_zero, one_mul] at hmul
      have hlog : (decayCount β P : ℝ) * β ≤ Real.log (max 1 (B : ℝ)) := by
        calc (decayCount β P : ℝ) * β
            = Real.log (Real.exp ((decayCount β P : ℝ) * β)) := (Real.log_exp _).symm
          _ ≤ Real.log (max 1 (B : ℝ)) := Real.log_le_log (Real.exp_pos _) hexp_le
      have hdiv : (decayCount β P : ℝ) ≤ β⁻¹ * Real.log (max 1 (B : ℝ)) := by
        rw [inv_mul_eq_div, le_div_iff₀ hβ0]
        exact hlog
      exact Nat.le_floor hdiv
  omega

/-- The even-indexed subsequence `[L[0], L[2], L[4], …]` of a list `L`. -/
@[expose] def evenSubseq {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evenSubseq rest

/-- `L.length ≤ 2 * (evenSubseq L).length`. -/
theorem length_le_two_mul_evenSubseq {α : Type*} :
    ∀ L : List α, L.length ≤ 2 * (evenSubseq L).length
  | [] => by simp [evenSubseq]
  | [_] => by simp [evenSubseq]
  | _ :: _ :: rest => by
    have ih := length_le_two_mul_evenSubseq rest
    simp only [evenSubseq, List.length_cons]
    omega

/-- `evenSubseq` commutes with `List.map`. -/
theorem evenSubseq_map {α β : Type*} (f : α → β) :
    ∀ L : List α, evenSubseq (L.map f) = (evenSubseq L).map f
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by simp [evenSubseq, evenSubseq_map f rest]

/-- Every element of `evenSubseq L` belongs to `L`. -/
theorem mem_of_mem_evenSubseq {α : Type*} :
    ∀ {L : List α} {x : α}, x ∈ evenSubseq L → x ∈ L
  | [], _, h => h
  | [_], _, h => h
  | _ :: _ :: rest, _, h => by
    simp only [evenSubseq, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (mem_of_mem_evenSubseq h'))

/-- `evenSubseq` preserves `List.Pairwise`. -/
theorem pairwise_evenSubseq {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α}, L.Pairwise R → (evenSubseq L).Pairwise R
  | [], h => h
  | [_], h => h
  | a :: _ :: rest, h => by
    simp only [evenSubseq, List.pairwise_cons] at h ⊢
    refine ⟨fun y hy ↦ h.1 y (List.mem_cons_of_mem _ (mem_of_mem_evenSubseq hy)), ?_⟩
    exact pairwise_evenSubseq h.2.2

private theorem evenSubseq_decayCount_eq (β : ℝ) :
    ∀ L : List ℕ,
      (∀ i (hi : i + 2 < L.length), (L[i + 2] : ℝ) < (1 - β) * (L[i] : ℝ)) →
      decayCount β (evenSubseq L) = (evenSubseq L).length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | a :: b :: c :: rest, hstep => by
    have h0 : (c : ℝ) < (1 - β) * (a : ℝ) := hstep 0 (by simp)
    have hrest : ∀ i (hi : i + 2 < (c :: rest).length),
        ((c :: rest)[i + 2] : ℝ) < (1 - β) * ((c :: rest)[i] : ℝ) := by
      intro i hi
      have h := hstep (i + 2) (by simp only [List.length_cons] at hi ⊢; omega)
      have h1 : (a :: b :: c :: rest)[i + 2 + 2]'(by simp only [List.length_cons] at hi ⊢; omega) =
          (c :: rest)[i + 2]'hi := by rfl
      have h2 : (a :: b :: c :: rest)[i + 2]'(by simp only [List.length_cons] at hi ⊢; omega) =
          (c :: rest)[i]'(by omega) := by rfl
      rwa [h1, h2] at h
    have ih := evenSubseq_decayCount_eq β (c :: rest) hrest
    cases rest with
    | nil =>
      simp only [evenSubseq, decayCount, List.length_cons, List.length_nil]
      classical
      simp [h0]
    | cons d rest' =>
      simp only [evenSubseq] at ih ⊢
      unfold decayCount
      rw [ih]
      classical
      simp only [h0, ↓reduceIte, List.length_cons]
      omega

/-- Single-function geometric length bound (used for standard Smooth Histogram, Theorem 3.2):
if `L` is nonincreasing, bounded above by `B`, and decays by `< (1 - β)` over every step of
length `2`, then `L.length ≤ 4 + 2 * ⌊β⁻¹ * log (max 1 B)⌋₊`. -/
theorem length_le_of_step_two_decay {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {B : ℕ} {L : List ℕ}
    (hpair : L.Pairwise (· ≥ ·)) (hB : ∀ x ∈ L, x ≤ B)
    (hstep : ∀ i (hi : i + 2 < L.length), (L[i + 2] : ℝ) < (1 - β) * (L[i] : ℝ)) :
    L.length ≤ 4 + 2 * ⌊β⁻¹ * Real.log (max 1 (B : ℝ))⌋₊ := by
  have hdec := decayCount_le hβ0 hβ1 (pairwise_evenSubseq hpair)
    (fun x hx ↦ hB x (mem_of_mem_evenSubseq hx))
  have heq := evenSubseq_decayCount_eq β L hstep
  have hlen := length_le_two_mul_evenSubseq L
  omega

private theorem evenSubseq_dual_decayCount_ge (β : ℝ) :
    ∀ (L₁ L₂ : List ℕ) (hlen : L₁.length = L₂.length),
      (∀ i (hi : i + 2 < L₁.length),
        (L₁[i + 2] : ℝ) < (1 - β) * (L₁[i] : ℝ) ∨
          (L₂[i + 2]'(by omega) : ℝ) < (1 - β) * (L₂[i]'(by omega) : ℝ)) →
      (evenSubseq L₁).length - 1 ≤
        decayCount β (evenSubseq L₁) + decayCount β (evenSubseq L₂)
  | [], [], _, _ => by simp [evenSubseq, decayCount]
  | [_], [_], _, _ => by simp [evenSubseq, decayCount]
  | [_, _], [_, _], _, _ => by simp [evenSubseq, decayCount]
  | a₁ :: b₁ :: c₁ :: r₁, a₂ :: b₂ :: c₂ :: r₂, hlen, hstep => by
    have h0 : (c₁ : ℝ) < (1 - β) * (a₁ : ℝ) ∨ (c₂ : ℝ) < (1 - β) * (a₂ : ℝ) := by
      simpa using hstep 0 (by simp)
    have hlen' : (c₁ :: r₁).length = (c₂ :: r₂).length := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hrest : ∀ i (hi : i + 2 < (c₁ :: r₁).length),
        ((c₁ :: r₁)[i + 2] : ℝ) < (1 - β) * ((c₁ :: r₁)[i] : ℝ) ∨
          ((c₂ :: r₂)[i + 2]'(by omega) : ℝ) < (1 - β) * ((c₂ :: r₂)[i]'(by omega) : ℝ) := by
      intro i hi
      have h := hstep (i + 2) (by simp only [List.length_cons] at hi ⊢; omega)
      have h1 : (a₁ :: b₁ :: c₁ :: r₁)[i + 2 + 2]'(by simp only [List.length_cons] at hi ⊢; omega) =
          (c₁ :: r₁)[i + 2]'hi := rfl
      have h2 : (a₁ :: b₁ :: c₁ :: r₁)[i + 2]'(by simp only [List.length_cons] at hi ⊢; omega) =
          (c₁ :: r₁)[i]'(by omega) := rfl
      have h3 : (a₂ :: b₂ :: c₂ :: r₂)[i + 2 + 2]'(by
          simp only [List.length_cons] at hi hlen ⊢; omega) =
          (c₂ :: r₂)[i + 2]'(by omega) := rfl
      have h4 : (a₂ :: b₂ :: c₂ :: r₂)[i + 2]'(by
          simp only [List.length_cons] at hi hlen ⊢; omega) =
          (c₂ :: r₂)[i]'(by omega) := rfl
      rwa [h1, h2, h3, h4] at h
    have ih := evenSubseq_dual_decayCount_ge β (c₁ :: r₁) (c₂ :: r₂) hlen' hrest
    cases r₁ with
    | nil =>
      cases r₂ with
      | nil =>
        simp only [evenSubseq, decayCount, List.length_cons, List.length_nil]
        classical
        rcases h0 with h0 | h0 <;> simp [h0]
      | cons _ _ => simp at hlen'
    | cons d₁ r₁' =>
      cases r₂ with
      | nil => simp at hlen'
      | cons d₂ r₂' =>
        simp only [evenSubseq] at ih ⊢
        unfold decayCount
        classical
        simp only [List.length_cons] at ih ⊢
        rcases h0 with h0 | h0
        · simp only [h0, ↓reduceIte]; omega
        · simp only [h0, ↓reduceIte]; omega
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | [_], _ :: _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [_], h, _ => by simp at h
  | [_, _], _ :: _ :: _ :: _, h, _ => by simp at h
  | _ :: _ :: _ :: _, [_, _], h, _ => by simp at h

/-- Dual-function geometric length bound (used for the refined Smooth Histogram, Section 4.4):
if two nonincreasing lists `L₁, L₂` of equal length are bounded above by `B` and at every
step of length `2` at least one strictly decays by `< (1 - β)`, then
`L₁.length ≤ 6 + 4 * ⌊β⁻¹ * log (max 1 B)⌋₊`. -/
theorem length_le_of_dual_step_two_decay {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {B : ℕ}
    {L₁ L₂ : List ℕ} (hlen : L₁.length = L₂.length)
    (hpair₁ : L₁.Pairwise (· ≥ ·)) (hpair₂ : L₂.Pairwise (· ≥ ·))
    (hB₁ : ∀ x ∈ L₁, x ≤ B) (hB₂ : ∀ x ∈ L₂, x ≤ B)
    (hstep : ∀ i (hi : i + 2 < L₁.length),
      (L₁[i + 2] : ℝ) < (1 - β) * (L₁[i] : ℝ) ∨
        (L₂[i + 2]'(by omega) : ℝ) < (1 - β) * (L₂[i]'(by omega) : ℝ)) :
    L₁.length ≤ 6 + 4 * ⌊β⁻¹ * Real.log (max 1 (B : ℝ))⌋₊ := by
  have hdec₁ := decayCount_le hβ0 hβ1 (pairwise_evenSubseq hpair₁)
    (fun x hx ↦ hB₁ x (mem_of_mem_evenSubseq hx))
  have hdec₂ := decayCount_le hβ0 hβ1 (pairwise_evenSubseq hpair₂)
    (fun x hx ↦ hB₂ x (mem_of_mem_evenSubseq hx))
  have hge := evenSubseq_dual_decayCount_ge β L₁ L₂ hlen hstep
  have hl := length_le_two_mul_evenSubseq L₁
  omega

/-- Upper bound on base-2 ceiling logarithm in terms of the natural logarithm:
for all `m ≥ 1`, `Nat.clog 2 m ≤ 1 + Real.log m / Real.log 2`. -/
theorem clog_two_le_real_log {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 1 + Real.log (m : ℝ) / Real.log 2 := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    have hc : 1 ≤ Nat.clog 2 m := by
      by_contra h0
      have h0' : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) m
      rw [h0', pow_zero] at hle
      omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : Real.log ((2 : ℝ) ^ (Nat.clog 2 m - 1)) ≤ Real.log (m : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast le_of_lt hlt
    rw [Real.log_pow, Nat.cast_sub hc, Nat.cast_one] at hlog_le
    have hdiv : ((Nat.clog 2 m : ℝ) - 1) ≤ Real.log (m : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hlog_le
    linarith

/-- Helper logarithmic growth bound for polynomially bounded `⌈K * C * (n + 1)^d⌉₊`. -/
theorem real_log_poly_le {C d : ℕ} (hC : 1 ≤ C) {K : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    Real.log (max 1 ((Nat.ceil (K * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℕ) : ℝ)) ≤
      (Real.log (K * C + 1) / Real.log 2 + 2 * d + 1) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog_n
  have hceil_le : ((Nat.ceil (K * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℕ) : ℝ) ≤
      (K * C + 1) * ((n + 1 : ℝ) ^ d) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K * ((C * (n + 1) ^ d : ℕ) : ℝ))).le
    have hpow : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ d) := one_le_pow₀ (by linarith)
    push_cast at h1 ⊢
    nlinarith
  have hn1_le : (n + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hmax_le : max 1 ((Nat.ceil (K * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℕ) : ℝ) ≤
      (K * C + 1) * (n : ℝ) ^ (2 * d) := by
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ K * C + 1 := by
        have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
        nlinarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * d) := one_le_pow₀ hn1
      nlinarith
    · calc ((Nat.ceil (K * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℕ) : ℝ)
          ≤ (K * C + 1) * (n + 1 : ℝ) ^ d := hceil_le
        _ ≤ (K * C + 1) * ((n : ℝ) ^ 2) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn1_le d) (by positivity)
        _ = (K * C + 1) * (n : ℝ) ^ (2 * d) := by rw [← pow_mul]
  have hlog_bound :
      Real.log (max 1 ((Nat.ceil (K * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℕ) : ℝ)) ≤
        Real.log (K * C + 1) + (2 * d : ℝ) * Real.log (n : ℝ) := by
    calc Real.log (max 1 ((Nat.ceil (K * ((C * (n + 1) ^ d : ℕ) : ℝ)) : ℕ) : ℝ))
        ≤ Real.log ((K * C + 1) * (n : ℝ) ^ (2 * d)) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
      _ = Real.log (K * C + 1) + Real.log ((n : ℝ) ^ (2 * d)) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log (K * C + 1) + ((2 * d : ℕ) : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]
      _ = Real.log (K * C + 1) + (2 * d : ℝ) * Real.log (n : ℝ) := by push_cast; rfl
  have hlog_KC :
      Real.log (K * C + 1) ≤ (Real.log (K * C + 1) / Real.log 2) * Real.log (n : ℝ) := by
    have hnn : 0 ≤ Real.log (K * C + 1) := Real.log_nonneg (by
      have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      nlinarith)
    have hdiv_ge : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_n
    calc Real.log (K * C + 1)
        = Real.log (K * C + 1) * 1 := (mul_one _).symm
      _ ≤ Real.log (K * C + 1) * (Real.log (n : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hdiv_ge hnn
      _ = (Real.log (K * C + 1) / Real.log 2) * Real.log (n : ℝ) := by ring
  linarith

private def ofSlots {α : Type*} {T : Finset α} : ∀ {Q : ℕ}, (Fin Q → Option T) → List α
  | 0, _ => []
  | _ + 1, v =>
    match v 0 with
    | none => ofSlots (fun i ↦ v i.succ)
    | some x => x.1 :: ofSlots (fun i ↦ v i.succ)

private theorem exists_ofSlots_eq {α : Type*} {T : Finset α} :
    ∀ {Q : ℕ} (L : List α), L.length ≤ Q → (∀ x ∈ L, x ∈ T) →
      ∃ v : Fin Q → Option T, ofSlots v = L
  | 0, L, hlen, _ => by
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨Fin.elim0, by simp [ofSlots, hnil]⟩
  | Q + 1, [], _, _ => by
    obtain ⟨v, hv⟩ := exists_ofSlots_eq (T := T) (Q := Q) [] (Nat.zero_le _) (by simp)
    exact ⟨Fin.cons none v, by simp [ofSlots, hv]⟩
  | Q + 1, a :: rest, hlen, hmem => by
    have ha : a ∈ T := hmem a (by simp)
    have hrest : ∀ x ∈ rest, x ∈ T := fun x hx ↦ hmem x (by simp [hx])
    obtain ⟨v, hv⟩ := exists_ofSlots_eq (T := T) (Q := Q) rest (by simp at hlen; omega) hrest
    exact ⟨Fin.cons (some ⟨a, ha⟩) v, by simp [ofSlots, hv]⟩

/-- Finite encoding of bounded-length lists over a `w`-bit element universe:
lists of length at most `Q` with elements in `T` (`|T| ≤ 2^w`) lie in a `Finset` of size
at most `2 ^ (Q * (w + 1))`. -/
theorem exists_finset_lists_card_le {α : Type*} (T : Finset α) {w : ℕ}
    (hT : T.card ≤ 2 ^ w) (Q : ℕ) :
    ∃ S : Finset (List α),
      (∀ L : List α, L.length ≤ Q → (∀ x ∈ L, x ∈ T) → L ∈ S) ∧
      S.card ≤ 2 ^ (Q * (w + 1)) := by
  classical
  refine ⟨(Finset.univ : Finset (Fin Q → Option T)).image (ofSlots (T := T)), ?_, ?_⟩
  · intro L hlen hmem
    obtain ⟨v, hv⟩ := exists_ofSlots_eq (T := T) L hlen hmem
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩
  · calc ((Finset.univ : Finset (Fin Q → Option T)).image (ofSlots (T := T))).card
        ≤ (Finset.univ : Finset (Fin Q → Option T)).card := Finset.card_image_le
      _ = (T.card + 1) ^ Q := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_coe,
            Fintype.card_fin]
      _ ≤ (2 ^ w + 1) ^ Q := Nat.pow_le_pow_left (Nat.add_le_add_right hT 1) Q
      _ ≤ (2 ^ (w + 1)) ^ Q := by
          refine Nat.pow_le_pow_left ?_ Q
          have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
          rw [pow_succ]
          omega
      _ = 2 ^ (Q * (w + 1)) := by rw [← pow_mul, mul_comm]

/-- `TimeM ℕ`-instrumented append of one element at the end of a list (`L.length + 1` steps). -/
def listAppendSingletonT {α : Type*} (a : α) : List α → TimeM ℕ (List α)
  | [] => do
    TimeM.tick 1
    return [a]
  | x :: rest => do
    TimeM.tick 1
    let rest' ← listAppendSingletonT a rest
    return x :: rest'

/-- Return value of `listAppendSingletonT`. -/
theorem listAppendSingletonT_ret {α : Type*} (a : α) :
    ∀ L : List α, (listAppendSingletonT a L).ret = L ++ [a]
  | [] => rfl
  | x :: rest => by simp [listAppendSingletonT, listAppendSingletonT_ret a rest]

/-- Operation count of `listAppendSingletonT`. -/
theorem listAppendSingletonT_time {α : Type*} (a : α) :
    ∀ L : List α, (listAppendSingletonT a L).time = L.length + 1
  | [] => by simp [listAppendSingletonT]
  | x :: rest => by
    have ih := listAppendSingletonT_time a rest
    simp only [listAppendSingletonT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      List.length_cons]
    omega

end Papers.arxiv_2604_23168
