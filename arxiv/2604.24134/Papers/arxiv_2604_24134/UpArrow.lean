module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Knuth's Up-Arrow Notation and Inverse-Ackermann Equivalence

Formalizes Definition 8 (`def:up_arrow`, `main.tex:453-459`) of arXiv:2604.24134:
Knuth's up-arrow function `a ↑^k b` for positive integers `a, b, k ≥ 1`, its nesting
identities for base `3` used in the index-tree construction, and the additive-constant
equivalence between `min {k ≥ 1 | 3 ↑^k 2 > m}` and `Nat.inverseAckermann m` from
`CslibFrontier.Foundations.Data.Nat.InverseAckermann`.

## Main definitions

* `Papers.arxiv_2604_24134.upArrow`: Knuth's up-arrow notation `a ↑^k b`.
* `Papers.arxiv_2604_24134.upArrowInv`: least `k ≥ 1` with `m < upArrow 3 k 2`.

## Main results

* `Papers.arxiv_2604_24134.upArrow_three_succ_two`: `3 ↑^(k+1) 2 = 3 ↑^k 3`.
* `Papers.arxiv_2604_24134.upArrow_three_nesting`: `3 ↑^(k+1) (j+1) = 3 ↑^k (3 ↑^(k+1) j)`.
* `Papers.arxiv_2604_24134.upArrowInv_le_inverseAckermann_add`:
  `upArrowInv m ≤ Nat.inverseAckermann m + 4`.
* `Papers.arxiv_2604_24134.inverseAckermann_le_upArrowInv_add`:
  `Nat.inverseAckermann m ≤ upArrowInv m + 3`.
-/

public section

namespace Papers.arxiv_2604_24134

/-! ### Knuth's up-arrow notation (Definition 8, `def:up_arrow`) -/

/-- Auxiliary 0-indexed Knuth up-arrow by structural recursion on the level:
`upArrowAux a 0 b = a ^ b`, `upArrowAux a (k + 1) 0 = 1`, and
`upArrowAux a (k + 1) (b + 1) = (upArrowAux a k)^[b] a`. -/
@[expose] def upArrowAux (a : ℕ) : ℕ → ℕ → ℕ
  | 0, b => a ^ b
  | k + 1, b =>
    match b with
    | 0 => 1
    | b' + 1 => (upArrowAux a k)^[b'] a

/-- Knuth's up-arrow notation `a ↑^k b` (Definition 8, `def:up_arrow`, `main.tex:453-459`).
For `a, b, k ≥ 1`:
* `upArrow a 1 b = a ^ b`,
* `upArrow a k 1 = a` for `k ≥ 2`,
* `upArrow a k b = upArrow a (k - 1) (upArrow a k (b - 1))` for `b, k ≥ 2`.
At `k = 0`, totalized to `a * b`. -/
@[expose] def upArrow (a k b : ℕ) : ℕ :=
  match k with
  | 0 => a * b
  | k' + 1 => upArrowAux a k' b

/-- At `k = 1`, Knuth's up-arrow is exponentiation `a ^ b`. -/
@[simp] theorem upArrow_one (a b : ℕ) : upArrow a 1 b = a ^ b := rfl

/-- At `b = 1` and `k ≥ 2`, `a ↑^k 1 = a`. -/
theorem upArrow_base_one (a : ℕ) {k : ℕ} (hk : 2 ≤ k) : upArrow a k 1 = a := by
  rcases k with _ | _ | k'
  · omega
  · omega
  · rfl

/-- At `b = 1` and `k ≥ 1`, `a ↑^k 1 = a`. -/
theorem upArrow_right_one (a : ℕ) {k : ℕ} (hk : 1 ≤ k) : upArrow a k 1 = a := by
  rcases k with _ | _ | k'
  · omega
  · simp [upArrow, upArrowAux]
  · rfl

/-- Nesting identity in successor form:
`a ↑^(k + 2) (b + 1) = a ↑^(k + 1) (a ↑^(k + 2) b)` for `b ≥ 1`. -/
theorem upArrow_step (a k : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    upArrow a (k + 2) (b + 1) = upArrow a (k + 1) (upArrow a (k + 2) b) := by
  rcases b with _ | b'
  · omega
  · change (upArrowAux a k)^[b' + 1] a = upArrowAux a k ((upArrowAux a k)^[b'] a)
    exact Function.iterate_succ_apply' (upArrowAux a k) b' a

/-- Recursive step of Knuth's up-arrow for `k ≥ 2` and `b ≥ 2`. -/
theorem upArrow_succ_succ (a : ℕ) {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) :
    upArrow a k b = upArrow a (k - 1) (upArrow a k (b - 1)) := by
  rcases k with _ | _ | k'
  · omega
  · omega
  · rcases b with _ | _ | b'
    · omega
    · omega
    · simpa using upArrow_step a k' (b := b' + 1) (by omega)

/-- Base-level connection: `a ↑^(k + 2) 2 = a ↑^(k + 1) a`. -/
theorem upArrow_two (a k : ℕ) : upArrow a (k + 2) 2 = upArrow a (k + 1) a := by
  rw [upArrow_step a k (by omega), upArrow_right_one a (by omega)]

/-- Iterated representation of `upArrow`: for `k ≥ 1` and `b ≥ 1`,
`a ↑^(k + 1) b = (upArrow a k)^[b - 1] a`. -/
theorem upArrow_eq_iterate (a : ℕ) {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    upArrow a (k + 1) b = (upArrow a k)^[b - 1] a := by
  rcases k with _ | k'
  · omega
  · rcases b with _ | b'
    · omega
    · rfl

/-! ### Growth and monotonicity for base `3` -/

private theorem pow_three_add_two (b : ℕ) (hb : 1 ≤ b) : b + 2 ≤ 3 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [Nat.pow_succ]
    omega

/-- For `k ≥ 1` and `b ≥ 1`, `b + 2 ≤ upArrow 3 k b`. -/
theorem add_two_le_upArrow_three : ∀ {k b : ℕ}, 1 ≤ k → 1 ≤ b → b + 2 ≤ upArrow 3 k b
  | 0, _, hk, _ => by omega
  | 1, b, _, hb => by simpa using pow_three_add_two b hb
  | k + 2, 0, _, hb => by omega
  | k + 2, 1, _, _ => by
    rw [upArrow_right_one 3 (by omega)]
  | k + 2, b + 2, _, _ => by
    rw [upArrow_step 3 k (b := b + 1) (by omega)]
    have ih1 : b + 3 ≤ upArrow 3 (k + 2) (b + 1) :=
      add_two_le_upArrow_three (k := k + 2) (b := b + 1) (by omega) (by omega)
    have ih2 : upArrow 3 (k + 2) (b + 1) + 2 ≤ upArrow 3 (k + 1) (upArrow 3 (k + 2) (b + 1)) :=
      add_two_le_upArrow_three (k := k + 1) (b := upArrow 3 (k + 2) (b + 1))
        (by omega) (by omega)
    omega

/-- For `k ≥ 1` and `b ≥ 1`, `b < upArrow 3 k b`. -/
theorem lt_upArrow_three {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) : b < upArrow 3 k b := by
  have h := add_two_le_upArrow_three hk hb
  omega

/-- Strict monotonicity of `upArrow 3 k` in the right argument on `b ≥ 1`. -/
theorem upArrow_three_strictMono_right :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {b₁ b₂ : ℕ}, 1 ≤ b₁ → b₁ < b₂ → upArrow 3 k b₁ < upArrow 3 k b₂
  | 0, hk, _, _, _, _ => by omega
  | 1, _, _, _, _, hlt => Nat.pow_lt_pow_right (by omega) hlt
  | k + 2, _, b₁, b₂, hb₁, hlt => by
    have hsucc : ∀ b, 1 ≤ b → upArrow 3 (k + 2) b < upArrow 3 (k + 2) (b + 1) := by
      intro b hb
      rw [upArrow_step 3 k hb]
      have hpos : 1 ≤ upArrow 3 (k + 2) b := by
        have := lt_upArrow_three (k := k + 2) (by omega) hb
        omega
      exact lt_upArrow_three (k := k + 1) (by omega) hpos
    induction b₂, hlt using Nat.le_induction with
    | base => exact hsucc b₁ hb₁
    | succ m hm ih => exact ih.trans (hsucc m (by omega))

/-- Monotonicity of `upArrow 3 k` in the right argument on `b ≥ 1`. -/
theorem upArrow_three_mono_right {k b₁ b₂ : ℕ} (hk : 1 ≤ k) (hb₁ : 1 ≤ b₁) (hle : b₁ ≤ b₂) :
    upArrow 3 k b₁ ≤ upArrow 3 k b₂ := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt (upArrow_three_strictMono_right hk hb₁ hlt)

/-- Weak monotonicity of `upArrow 3 k b` in the level `k ≥ 1` for `b ≥ 1`. -/
theorem upArrow_three_le_succ_left {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    upArrow 3 k b ≤ upArrow 3 (k + 1) b := by
  rcases k with _ | k'
  · omega
  · induction b, hb using Nat.le_induction with
    | base =>
      rw [upArrow_right_one 3 (by omega), upArrow_right_one 3 (by omega)]
    | succ m hm _ =>
      rw [upArrow_step 3 k' hm]
      have h1 : m + 1 ≤ upArrow 3 (k' + 2) m := by
        have := add_two_le_upArrow_three (k := k' + 2) (b := m) (by omega) hm
        omega
      exact upArrow_three_mono_right (k := k' + 1) (by omega) (by omega) h1

/-- Monotonicity of `upArrow 3 k b` in `k ≥ 1` for `b ≥ 1`. -/
theorem upArrow_three_mono_left {k₁ k₂ b : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) (hb : 1 ≤ b) :
    upArrow 3 k₁ b ≤ upArrow 3 k₂ b := by
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (upArrow_three_le_succ_left (by omega) hb)

/-- Strict growth in `k` at `b ≥ 2`: `upArrow 3 k b < upArrow 3 (k + 1) b`. -/
theorem upArrow_three_lt_succ_left {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b) :
    upArrow 3 k b < upArrow 3 (k + 1) b := by
  rcases k with _ | k'
  · omega
  · rcases b with _ | _ | b'
    · omega
    · omega
    · rw [upArrow_step 3 k' (b := b' + 1) (by omega)]
      have h1 : b' + 2 < upArrow 3 (k' + 2) (b' + 1) := by
        have := add_two_le_upArrow_three (k := k' + 2) (b := b' + 1) (by omega) (by omega)
        omega
      exact upArrow_three_strictMono_right (k := k' + 1) (by omega) (by omega) h1

/-- Strict growth along the diagonal `k ↦ upArrow 3 k 2`: `k + 2 < upArrow 3 k 2` for `k ≥ 1`. -/
theorem add_two_lt_upArrow_three_two : ∀ {k : ℕ}, 1 ≤ k → k + 2 < upArrow 3 k 2
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih : k + 1 + 2 < upArrow 3 (k + 1) 2 :=
      add_two_lt_upArrow_three_two (k := k + 1) (by omega)
    have hlt : upArrow 3 (k + 1) 2 < upArrow 3 (k + 2) 2 :=
      upArrow_three_lt_succ_left (k := k + 1) (b := 2) (by omega) (by omega)
    omega

/-- Concrete value `upArrow 3 1 2 = 9`. -/
theorem upArrow_three_one_two : upArrow 3 1 2 = 9 := by decide

/-- Concrete value `upArrow 3 2 2 = 27`. -/
theorem upArrow_three_two_two : upArrow 3 2 2 = 27 := by decide

/-- Nesting identity for base `3`: `3 ↑^(k + 1) 2 = 3 ↑^k 3` for `k ≥ 1`. -/
theorem upArrow_three_succ_two {k : ℕ} (hk : 1 ≤ k) :
    upArrow 3 (k + 1) 2 = upArrow 3 k 3 := by
  rcases k with _ | k'
  · omega
  · exact upArrow_two 3 k'

/-- Nesting identity for base `3`: `3 ↑^(k + 1) (j + 1) = 3 ↑^k (3 ↑^(k + 1) j)` for `k, j ≥ 1`. -/
theorem upArrow_three_nesting {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    upArrow 3 (k + 1) (j + 1) = upArrow 3 k (upArrow 3 (k + 1) j) := by
  rcases k with _ | k'
  · omega
  · exact upArrow_step 3 k' hj

/-! ### Up-arrow inverse `min {k ≥ 1 | m < 3 ↑^k 2}` -/

/-- Bounded upward search for `upArrowInv`. -/
@[expose] def upArrowInvAux (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k =>
    if m < upArrow 3 k 2 then k else upArrowInvAux m fuel (k + 1)

/-- The least `k ≥ 1` such that `m < 3 ↑^k 2` (`main.tex:458`). -/
@[expose] def upArrowInv (m : ℕ) : ℕ :=
  upArrowInvAux m (m + 1) 1

private theorem upArrowInvAux_spec (m : ℕ) :
    ∀ (fuel k : ℕ), 1 ≤ k → m < upArrow 3 (k + fuel) 2 →
      k ≤ upArrowInvAux m fuel k ∧
      m < upArrow 3 (upArrowInvAux m fuel k) 2 ∧
      ∀ r, k ≤ r → m < upArrow 3 r 2 → upArrowInvAux m fuel k ≤ r
  | 0, k, _, h => ⟨le_rfl, h, fun _ hr _ => hr⟩
  | fuel + 1, k, hk, h => by
    rw [upArrowInvAux]
    split_ifs with hlt
    · exact ⟨le_rfl, hlt, fun _ hr _ => hr⟩
    · obtain ⟨hk1, hgt, hmin⟩ :=
        upArrowInvAux_spec m fuel (k + 1) (by omega) (by rwa [Nat.add_right_comm k 1 fuel])
      refine ⟨by omega, hgt, fun r hr hrm => ?_⟩
      rcases Nat.eq_or_lt_of_le hr with rfl | hkr
      · exact absurd hrm hlt
      · exact hmin r hkr hrm

private theorem upArrowInv_spec (m : ℕ) :
    1 ≤ upArrowInv m ∧
    m < upArrow 3 (upArrowInv m) 2 ∧
    ∀ r, 1 ≤ r → m < upArrow 3 r 2 → upArrowInv m ≤ r := by
  refine upArrowInvAux_spec m (m + 1) 1 (by omega) ?_
  have h := add_two_lt_upArrow_three_two (k := 1 + (m + 1)) (by omega)
  omega

/-- `upArrowInv m ≥ 1` for all `m`. -/
theorem one_le_upArrowInv (m : ℕ) : 1 ≤ upArrowInv m :=
  (upArrowInv_spec m).1

/-- Defining strict inequality: `m < 3 ↑^(upArrowInv m) 2`. -/
theorem lt_upArrow_three_upArrowInv (m : ℕ) : m < upArrow 3 (upArrowInv m) 2 :=
  (upArrowInv_spec m).2.1

/-- Equivalence characterization: for `k ≥ 1`, `upArrowInv m ≤ k ↔ m < 3 ↑^k 2`. -/
theorem upArrowInv_le_iff {m k : ℕ} (hk : 1 ≤ k) :
    upArrowInv m ≤ k ↔ m < upArrow 3 k 2 :=
  ⟨fun h => (lt_upArrow_three_upArrowInv m).trans_le
      (upArrow_three_mono_left (one_le_upArrowInv m) h (by omega)),
    (upArrowInv_spec m).2.2 k hk⟩

/-- Monotonicity of `upArrowInv`. -/
theorem upArrowInv_mono : Monotone upArrowInv := fun _ m₂ hle =>
  (upArrowInv_le_iff (one_le_upArrowInv m₂)).2
    (lt_of_le_of_lt hle (lt_upArrow_three_upArrowInv m₂))

/-- For `k ≥ 1` and `3 ↑^k 2 ≤ m`, we have `k < upArrowInv m`. -/
theorem lt_upArrowInv_of_le {m k : ℕ} (hk : 1 ≤ k) (h : upArrow 3 k 2 ≤ m) :
    k < upArrowInv m := by
  by_contra hle
  push Not at hle
  have hlt := (upArrowInv_le_iff hk).1 hle
  omega

/-! ### Equivalence with `Nat.inverseAckermann` (`α(m) ± O(1)`) -/

private theorem ackermann_zero_right : ∀ k : ℕ, Nat.ackermann k 0 = 1
  | 0 => rfl
  | k + 1 => by rw [Nat.ackermann_succ, Function.iterate_one, ackermann_zero_right k]

private theorem iterate_le_of_le_double {f g : ℕ → ℕ}
    (hf : ∀ {a b}, 1 ≤ a → a ≤ b → f a ≤ f b)
    (hf1 : ∀ {a}, 1 ≤ a → 1 ≤ f a)
    (hstep : ∀ {a}, 1 ≤ a → g a ≤ f (f a))
    (hg1 : ∀ {a}, 1 ≤ a → 1 ≤ g a) :
    ∀ t a, 1 ≤ a → g^[t] a ≤ f^[2 * t] a
  | 0, a, _ => le_rfl
  | t + 1, a, ha => by
    have hgt1 : 1 ≤ g^[t] a := by
      clear hstep hf hf1
      induction t with
      | zero => exact ha
      | succ n ih => rw [Function.iterate_succ_apply']; exact hg1 ih
    have ih := iterate_le_of_le_double hf hf1 hstep hg1 t a ha
    rw [Function.iterate_succ_apply', show 2 * (t + 1) = 2 * t + 2 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hstep hgt1).trans (hf (hf1 hgt1) (hf hgt1 ih))

private theorem ackermann_two_add_one_le (x : ℕ) (hx : 1 ≤ x) :
    Nat.ackermann 2 x + 1 ≤ 3 ^ (x + 2) := by
  have hmul : ∀ n, 1 ≤ n → 2 ^ (n + 1) * (n + 1) ≤ 3 ^ (n + 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hpow : 2 ^ (m + 1 + 1) * (m + 1 + 1) ≤ 3 * (2 ^ (m + 1) * (m + 1)) := by
        rw [Nat.pow_succ]
        have : 2 * (m + 2) ≤ 3 * (m + 1) := by omega
        calc
          2 ^ (m + 1) * 2 * (m + 2) = 2 ^ (m + 1) * (2 * (m + 2)) := by ring
          _ ≤ 2 ^ (m + 1) * (3 * (m + 1)) := Nat.mul_le_mul_left _ this
          _ = 3 * (2 ^ (m + 1) * (m + 1)) := by ring
      calc
        2 ^ (m + 1 + 1) * (m + 1 + 1) ≤ 3 * (2 ^ (m + 1) * (m + 1)) := hpow
        _ ≤ 3 * 3 ^ (m + 2) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (m + 1 + 2) := by ring
  rw [Nat.ackermann_two]
  have hpos : 1 ≤ 2 ^ (x + 1) * (x + 1) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel hpos]
  exact hmul x hx

private theorem three_mul_add_three_le_pow_three (x : ℕ) (hx : 1 ≤ x) :
    3 * x + 3 ≤ 3 ^ (x + 1) := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, Nat.pow_succ]
    omega

/-- Upper bound on `Nat.ackermann (k + 1)` in terms of `upArrow 3 k`. -/
private theorem ackermann_succ_add_one_le_upArrow :
    ∀ {k x : ℕ}, 1 ≤ k → 1 ≤ x →
      Nat.ackermann (k + 1) x + 1 ≤ upArrow 3 k (upArrow 3 k (x + 1))
  | 0, _, hk, _ => by omega
  | 1, x, _, hx => by
    have h1 : Nat.ackermann 2 x + 1 ≤ 3 ^ (x + 2) := ackermann_two_add_one_le x hx
    have h2 : x + 2 ≤ 3 ^ (x + 1) := by
      have := pow_three_add_two (x + 1) (by omega)
      omega
    simpa [upArrow_one] using h1.trans (Nat.pow_le_pow_right (by omega) h2)
  | k + 2, x, _, hx => by
    let f : ℕ → ℕ := upArrow 3 (k + 1)
    let g : ℕ → ℕ := fun y => Nat.ackermann (k + 2) (y - 1) + 1
    have hf : ∀ {a b}, 1 ≤ a → a ≤ b → f a ≤ f b :=
      fun ha hab => upArrow_three_mono_right (k := k + 1) (by omega) ha hab
    have hf1 : ∀ {a}, 1 ≤ a → 1 ≤ f a := fun {a} ha => by
      have hlt : a < upArrow 3 (k + 1) a := lt_upArrow_three (k := k + 1) (by omega) ha
      change 1 ≤ upArrow 3 (k + 1) a
      omega
    have hstep : ∀ {a}, 1 ≤ a → g a ≤ f (f a) := by
      intro a ha
      rcases a with _ | a'
      · omega
      · rcases a' with _ | a''
        · have h0 : Nat.ackermann (k + 2) 0 = 1 := ackermann_zero_right (k + 2)
          have h1 : 3 ≤ upArrow 3 (k + 1) 1 :=
            add_two_le_upArrow_three (k := k + 1) (b := 1) (by omega) (by omega)
          have h2 : upArrow 3 (k + 1) 1 + 2 ≤ upArrow 3 (k + 1) (upArrow 3 (k + 1) 1) :=
            add_two_le_upArrow_three (k := k + 1) (b := upArrow 3 (k + 1) 1) (by omega) (by omega)
          change Nat.ackermann (k + 2) 0 + 1 ≤ upArrow 3 (k + 1) (upArrow 3 (k + 1) 1)
          omega
        · simpa [g] using ackermann_succ_add_one_le_upArrow (k := k + 1) (x := a'' + 1)
            (by omega) (by omega)
    have hg1 : ∀ {a}, 1 ≤ a → 1 ≤ g a := fun _ => by simp [g]
    have hiter : ∀ t y, 1 ≤ y → (Nat.ackermann (k + 2))^[t] y + 1 ≤ g^[t] (y + 1) := by
      intro t
      induction t with
      | zero => intro y _; simp
      | succ t iht =>
        intro y hy
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have ih := iht y hy
        have hpos : 1 ≤ g^[t] (y + 1) := by
          clear hstep hf hf1 iht ih
          induction t with
          | zero => simp
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hg1 ihm
        have hsub : (Nat.ackermann (k + 2))^[t] y ≤ g^[t] (y + 1) - 1 := by omega
        exact Nat.add_le_add_right (Nat.ackermann_monotone_right (k + 2) hsub) 1
    have hmain : Nat.ackermann (k + 3) x + 1 ≤ f^[2 * (x + 1)] (x + 1) := by
      rw [Nat.ackermann_succ]
      exact (hiter (x + 1) x hx).trans
        (iterate_le_of_le_double hf hf1 hstep hg1 (x + 1) (x + 1) (by omega))
    have hbase : x + 1 ≤ f^[x] 3 := by
      clear hmain hiter hstep hg1
      induction x with
      | zero => omega
      | succ m ihm =>
        rcases m with _ | m'
        · have h1 : 5 ≤ upArrow 3 (k + 1) 3 :=
            add_two_le_upArrow_three (k := k + 1) (b := 3) (by omega) (by omega)
          change 2 ≤ upArrow 3 (k + 1) 3
          omega
        · rw [Function.iterate_succ_apply']
          have h1 := ihm (by omega)
          have h2 : f^[m' + 1] 3 + 2 ≤ f (f^[m' + 1] 3) :=
            add_two_le_upArrow_three (k := k + 1) (b := f^[m' + 1] 3) (by omega) (by omega)
          omega
    have hmono : ∀ n {a b}, 1 ≤ a → a ≤ b → f^[n] a ≤ f^[n] b := by
      intro n
      induction n with
      | zero => intro _ _ _ h; exact h
      | succ n ihn =>
        intro a b ha hab
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hfa : 1 ≤ f^[n] a := by
          clear ihn hab
          induction n with
          | zero => exact ha
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hf1 ihm
        exact hf hfa (ihn ha hab)
    have hcombine : f^[2 * (x + 1)] (x + 1) ≤ upArrow 3 (k + 2) (3 * x + 3) := by
      have h1 := hmono (2 * (x + 1)) (by omega) hbase
      rw [← Function.iterate_add_apply] at h1
      have h2 : f^[2 * (x + 1) + x] 3 = upArrow 3 (k + 2) (3 * x + 3) := by
        rw [upArrow_eq_iterate 3 (k := k + 1) (b := 3 * x + 3) (by omega) (by omega)]
        congr 1
        omega
      rwa [h2] at h1
    have h3 : 3 * x + 3 ≤ upArrow 3 (k + 2) (x + 1) := by
      have hpow : 3 * x + 3 ≤ upArrow 3 1 (x + 1) := by
        rw [upArrow_one]
        exact three_mul_add_three_le_pow_three x hx
      exact hpow.trans (upArrow_three_mono_left (k₁ := 1) (k₂ := k + 2) (b := x + 1)
        (by omega) (by omega) (by omega))
    exact hmain.trans (hcombine.trans
      (upArrow_three_mono_right (k := k + 2) (by omega) (by omega) h3))

private theorem three_pow_le_ackermann_two_double (x : ℕ) (hx : 1 ≤ x) :
    3 ^ x ≤ Nat.ackermann 2 (2 * x) := by
  rw [Nat.ackermann_two]
  have h4 : 3 ^ x ≤ 4 ^ x := Nat.pow_le_pow_left (by omega) x
  have h2 : 4 ^ x = 2 ^ (2 * x) := by
    rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul]
  have hmul : 2 ^ (2 * x) + 1 ≤ 2 ^ (2 * x + 1) * (2 * x + 1) := by
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ (2 * x) := Nat.two_pow_pos _
    have : 2 * 3 ≤ 2 * (2 * x + 1) := by omega
    nlinarith
  omega

/-- Upper bound on `upArrow 3 k` in terms of `Nat.ackermann (k + 1)`. -/
private theorem upArrow_three_le_ackermann_double :
    ∀ {k x : ℕ}, 1 ≤ k → 1 ≤ x →
      upArrow 3 k x ≤ Nat.ackermann (k + 1) (Nat.ackermann (k + 1) x)
  | 0, _, hk, _ => by omega
  | 1, x, _, hx => by
    rw [upArrow_one]
    have h1 := three_pow_le_ackermann_two_double x hx
    have h2 : 2 * x ≤ Nat.ackermann 2 x := by
      have hge : Nat.ackermann 1 x ≤ Nat.ackermann 2 x :=
        Nat.ackermann_monotone_left x (show 1 ≤ 2 by omega)
      rw [Nat.ackermann_one] at hge
      omega
    exact h1.trans (Nat.ackermann_monotone_right 2 h2)
  | k + 2, x, _, hx => by
    rw [upArrow_eq_iterate 3 (k := k + 1) (b := x) (by omega) hx]
    let f : ℕ → ℕ := Nat.ackermann (k + 2)
    let g : ℕ → ℕ := upArrow 3 (k + 1)
    have hf : ∀ {a b}, 1 ≤ a → a ≤ b → f a ≤ f b :=
      fun _ hab => Nat.ackermann_monotone_right (k + 2) hab
    have hf1 : ∀ {a}, 1 ≤ a → 1 ≤ f a := fun {a} ha => by
      have hlt := Nat.lt_ackermann (k + 2) a
      change 1 ≤ Nat.ackermann (k + 2) a
      omega
    have hstep : ∀ {a}, 1 ≤ a → g a ≤ f (f a) :=
      fun ha => upArrow_three_le_ackermann_double (k := k + 1) (by omega) ha
    have hg1 : ∀ {a}, 1 ≤ a → 1 ≤ g a := fun {a} ha => by
      have hlt : a < upArrow 3 (k + 1) a := lt_upArrow_three (k := k + 1) (by omega) ha
      change 1 ≤ upArrow 3 (k + 1) a
      omega
    have h1 : g^[x - 1] 3 ≤ f^[2 * (x - 1)] 3 :=
      iterate_le_of_le_double hf hf1 hstep hg1 (x - 1) 3 (by omega)
    let y : ℕ := Nat.ackermann (k + 3) x
    have hy3 : 3 ≤ y := by
      have hge1 : Nat.ackermann 3 x ≤ Nat.ackermann (k + 3) x :=
        Nat.ackermann_monotone_left x (show 3 ≤ k + 3 by omega)
      have hge2 : Nat.ackermann 3 1 ≤ Nat.ackermann 3 x :=
        Nat.ackermann_monotone_right 3 hx
      rw [Nat.ackermann_three_one] at hge2
      exact le_trans (by omega : 3 ≤ 2047) (hge2.trans hge1)
    have hy2x : 2 * (x - 1) ≤ y + 1 := by
      have hge : Nat.ackermann 1 x ≤ Nat.ackermann (k + 3) x :=
        Nat.ackermann_monotone_left x (show 1 ≤ k + 3 by omega)
      rw [Nat.ackermann_one] at hge
      change 2 * x + 1 ≤ y at hge
      omega
    have hmono_iter : ∀ m {a b}, a ≤ b → f^[m] a ≤ f^[m] b := by
      intro m
      induction m with
      | zero => intro _ _ h; exact h
      | succ m ihm =>
        intro a b hab
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact Nat.ackermann_monotone_right (k + 2) (ihm hab)
    have hstep_iter : ∀ {m n} (z : ℕ), m ≤ n → f^[m] z ≤ f^[n] z := by
      intro m n z hmn
      induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ihn =>
        rw [Function.iterate_succ_apply']
        exact ihn.trans (Nat.le_of_lt (Nat.lt_ackermann (k + 2) _))
    calc
      g^[x - 1] 3 ≤ f^[2 * (x - 1)] 3 := h1
      _ ≤ f^[2 * (x - 1)] y := hmono_iter _ hy3
      _ ≤ f^[y + 1] y := hstep_iter y hy2x
      _ = Nat.ackermann (k + 3) y := (Nat.ackermann_succ (k + 2) y).symm

/-- `upArrowInv m ≤ Nat.inverseAckermann m + 4` for all `m` (`main.tex:458`). -/
theorem upArrowInv_le_inverseAckermann_add (m : ℕ) :
    upArrowInv m ≤ Nat.inverseAckermann m + 4 := by
  set k := Nat.inverseAckermann m
  have hk : 1 ≤ k := Nat.one_le_inverseAckermann m
  rw [upArrowInv_le_iff (by omega)]
  have hlog : Nat.log 2 m + 1 < Nat.ackermann k 1 :=
    Nat.log_add_one_lt_ackermann_inverseAckermann m
  have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · decide
    · exact Nat.lt_pow_succ_log_self (by omega) m
  have hack_le : Nat.ackermann k 1 ≤ upArrow 3 (k + 2) 2 := by
    have h1 : Nat.ackermann k 1 ≤ Nat.ackermann (k + 1) 1 :=
      Nat.ackermann_monotone_left 1 (show k ≤ k + 1 by omega)
    have h2 : Nat.ackermann (k + 1) 1 + 1 ≤ upArrow 3 k (upArrow 3 k 2) :=
      ackermann_succ_add_one_le_upArrow (k := k) (x := 1) hk (by omega)
    have h3 : upArrow 3 k (upArrow 3 k 2) ≤ upArrow 3 (k + 1) 3 := by
      rw [upArrow_three_nesting hk (by omega), upArrow_three_succ_two hk]
      have hpos2 : 1 ≤ upArrow 3 k 2 := by
        have := add_two_lt_upArrow_three_two hk; omega
      exact upArrow_three_mono_right hk hpos2
        (upArrow_three_mono_right hk (by omega) (by omega))
    have h4 : upArrow 3 (k + 1) 3 = upArrow 3 (k + 2) 2 := (upArrow_three_succ_two (by omega)).symm
    omega
  have hpow : 2 ^ (Nat.log 2 m + 1) < upArrow 3 (k + 4) 2 := by
    have h1 : 2 ^ (Nat.log 2 m + 1) ≤ upArrow 3 1 (upArrow 3 (k + 2) 2) := by
      rw [upArrow_one]
      exact (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have hpos : 1 ≤ upArrow 3 (k + 2) 2 := by
      have := add_two_lt_upArrow_three_two (k := k + 2) (by omega)
      omega
    have h2 : upArrow 3 1 (upArrow 3 (k + 2) 2) ≤ upArrow 3 (k + 2) (upArrow 3 (k + 2) 2) :=
      upArrow_three_mono_left (k₁ := 1) (k₂ := k + 2) (by omega) (by omega) hpos
    have h3 : upArrow 3 (k + 2) (upArrow 3 (k + 2) 2) <
        upArrow 3 (k + 2) (upArrow 3 (k + 3) 2) := by
      have hlt := upArrow_three_lt_succ_left (k := k + 2) (b := 2) (by omega) (by omega)
      exact upArrow_three_strictMono_right (k := k + 2) (by omega) hpos hlt
    have h4 : upArrow 3 (k + 2) (upArrow 3 (k + 3) 2) = upArrow 3 (k + 3) 3 :=
      (upArrow_three_nesting (k := k + 2) (j := 2) (by omega) (by omega)).symm
    have h5 : upArrow 3 (k + 3) 3 = upArrow 3 (k + 4) 2 :=
      (upArrow_three_succ_two (k := k + 3) (by omega)).symm
    omega
  exact hm_lt.trans hpow

/-- `Nat.inverseAckermann m ≤ upArrowInv m + 3` for all `m` (`main.tex:458`). -/
theorem inverseAckermann_le_upArrowInv_add (m : ℕ) :
    Nat.inverseAckermann m ≤ upArrowInv m + 3 := by
  set k := upArrowInv m
  have hk : 1 ≤ k := one_le_upArrowInv m
  rw [Nat.inverseAckermann_le_iff (by omega)]
  have hm : m < upArrow 3 k 2 := lt_upArrow_three_upArrowInv m
  have hlog : Nat.log 2 m ≤ m := Nat.log_le_self 2 m
  have hup : upArrow 3 k 2 ≤ Nat.ackermann (k + 2) 2 := by
    have h1 := upArrow_three_le_ackermann_double hk (x := 2) (by omega)
    have h2 : Nat.ackermann (k + 1) (Nat.ackermann (k + 1) 2) ≤
        (Nat.ackermann (k + 1))^[3] 2 := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      exact Nat.le_of_lt (Nat.lt_ackermann (k + 1) _)
    exact h1.trans (by simpa [Nat.ackermann_succ] using h2)
  have hlt : Nat.ackermann (k + 2) 2 < Nat.ackermann (k + 3) 1 := by
    have h2lt : 2 < Nat.ackermann (k + 2) 1 := by
      have hge : Nat.ackermann 3 1 ≤ Nat.ackermann (k + 2) 1 :=
        Nat.ackermann_monotone_left 1 (show 3 ≤ k + 2 by omega)
      rw [Nat.ackermann_three_one] at hge
      omega
    have hstep : Nat.ackermann (k + 3) 1 = Nat.ackermann (k + 2) (Nat.ackermann (k + 2) 1) := by
      rw [Nat.ackermann_succ, Function.iterate_succ_apply', Function.iterate_one]
    rw [hstep]
    exact Nat.ackermann_strictMono_right (k + 2) h2lt
  omega

end Papers.arxiv_2604_24134
