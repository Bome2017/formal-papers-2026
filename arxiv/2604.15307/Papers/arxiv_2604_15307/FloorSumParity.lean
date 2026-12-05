module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307 (v1),
   https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Euclidean Floor-Sum Parity for `2`-Adic APM Doubling Certificates

Fast `O(\log m)` Euclidean computation of the mod-`2` parity of integer floor sums
`\sum_{t=0}^{n-1} \lfloor (a t + b) / m \rfloor` and its equivalence with the naive sum over
`Fin n` in `ZMod 2`, supporting Kenta Kasai, *Heuristic Search for Minimum-Distance Upper-Bound
Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`).

## Main declarations

* `floorSumParityAux`, `floorSumParity`:
  fueled Euclidean recursion computing `(\sum_{t=0}^{n-1} \lfloor (a t + b)/m \rfloor) % 2 = 1`.
* `floorSumParity_eq`, `floorSumParity_zmod2`:
  exact equivalence with `decide ((∑ t ∈ Finset.range n, (a * t + b) / m) % 2 = 1)` and the
  corresponding sum in `ZMod 2`.

## Source correspondence

* Computational support for Section 7 and Table 1 rank-propagation certificates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

/-- Fueled Euclidean recursion computing the mod-`2` parity of
`\sum_{t=0}^{n-1} \lfloor (a t + b) / m \rfloor`. -/
@[expose] def floorSumParityAux : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | _ + 1, 0, _, _, _ => false
  | fuel + 1, n, m, a, b =>
    let qa := a / m
    let a' := a % m
    let qb := b / m
    let b' := b % m
    let acc1 := (qa % 2 == 1) && ((n * (n - 1) / 2) % 2 == 1)
    let acc2 := (qb % 2 == 1) && (n % 2 == 1)
    let y := (a' * n + b') / m
    let r := (a' * n + b') % m
    let recParity := if y == 0 then false else floorSumParityAux fuel y a' m r
    xor (xor acc1 acc2) recParity

/-- Mod-`2` parity of `\sum_{t=0}^{n-1} \lfloor (a t + b) / m \rfloor` via Euclidean reduction. -/
@[expose] def floorSumParity (n m a b : ℕ) : Bool :=
  floorSumParityAux m n m a b

/-- Defining equation for `floorSumParity`. -/
theorem floorSumParity_def (n m a b : ℕ) :
    floorSumParity n m a b = floorSumParityAux m n m a b := by
  unfold floorSumParity
  rfl

private lemma sum_range_floor_flip {n m a b : ℕ} (hm : 0 < m) (hb : b < m)
    (ha0 : 0 < a) :
    let y := (a * n + b) / m
    let r := (a * n + b) % m
    (∑ t ∈ Finset.range n, (a * t + b) / m) = ∑ k ∈ Finset.range y, (m * k + r) / a := by
  intro y r
  have hyr : m * y + r = a * n + b := Nat.div_add_mod (a * n + b) m
  let f : ℕ → ℕ → ℕ := fun t k ↦ if (y - k) * m ≤ a * t + b then 1 else 0
  have hL : (∑ t ∈ Finset.range n, ∑ k ∈ Finset.range y, f t k) =
      ∑ t ∈ Finset.range n, (a * t + b) / m := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t < n := Finset.mem_range.mp ht
    let q := (a * t + b) / m
    have hqy : q ≤ y := Nat.div_le_div_right (by
      calc a * t + b ≤ a * n + b := Nat.add_le_add_right (Nat.mul_le_mul_left a (le_of_lt htn)) b)
    have hfilt : (Finset.range y).filter (fun k ↦ (y - k) * m ≤ a * t + b) =
        Finset.Ico (y - q) y := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hky, hle⟩
        have hle' : y - k ≤ q := (Nat.le_div_iff_mul_le hm).mpr hle
        exact ⟨by omega, hky⟩
      · rintro ⟨hle, hky⟩
        exact ⟨hky, Nat.le_trans (Nat.mul_le_mul_right m (by omega))
          (Nat.div_mul_le_self (a * t + b) m)⟩
    dsimp only [f]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
      Nat.sub_sub_self hqy]
  have hR : (∑ k ∈ Finset.range y, ∑ t ∈ Finset.range n, f t k) =
      ∑ k ∈ Finset.range y, (m * k + r) / a := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hky : k < y := Finset.mem_range.mp hk
    let sB := (m * k + r) / a
    have hmul_le : m * k + r < a * n := by
      have hk1 : k + 1 ≤ y := hky
      have hmle : m * (k + 1) ≤ m * y := Nat.mul_le_mul_left m hk1
      rw [mul_add, mul_one] at hmle
      omega
    have hsBn : sB < n := by
      have hsle : a * sB ≤ m * k + r := Nat.mul_div_le (m * k + r) a
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hsle hmul_le)
    have hfilt : (Finset.range n).filter (fun t ↦ (y - k) * m ≤ a * t + b) =
        Finset.Ico (n - sB) n := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have hykm : (y - k) * m + m * k = m * y := by
        rw [mul_comm (y - k) m, ← mul_add, Nat.sub_add_cancel (le_of_lt hky)]
      constructor
      · rintro ⟨htn, hle⟩
        have hnt_le : (n - t) * a ≤ m * k + r := by
          have h1 : a * (n - t) + a * t = a * n := by
            rw [← mul_add, Nat.sub_add_cancel (le_of_lt htn)]
          rw [mul_comm]
          omega
        have hsle : n - t ≤ sB := (Nat.le_div_iff_mul_le ha0).mpr hnt_le
        exact ⟨by omega, htn⟩
      · rintro ⟨hle, htn⟩
        have hsle : n - t ≤ sB := by omega
        have hnt_le : (n - t) * a ≤ m * k + r := (Nat.le_div_iff_mul_le ha0).mp hsle
        rw [mul_comm] at hnt_le
        have h1 : a * (n - t) + a * t = a * n := by
          rw [← mul_add, Nat.sub_add_cancel (le_of_lt htn)]
        omega
    dsimp only [f]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
      Nat.sub_sub_self (le_of_lt hsBn)]
  rw [← hL, Finset.sum_comm, hR]

private lemma decide_add_mod2_eq_xor (x y : ℕ) :
    decide ((x + y) % 2 = 1) = xor (decide (x % 2 = 1)) (decide (y % 2 = 1)) := by
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp [hx, hy]

private lemma decide_mul_mod2_eq_and (x y : ℕ) :
    decide ((x * y) % 2 = 1) = ((x % 2 == 1) && (y % 2 == 1)) := by
  rw [Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp [hx, hy]

private lemma floorSumParityAux_eq :
    ∀ (fuel n m a b : ℕ), m ≤ fuel → 0 < m →
      floorSumParityAux fuel n m a b =
        decide ((∑ t ∈ Finset.range n, (a * t + b) / m) % 2 = 1) := by
  intro fuel
  induction fuel with
  | zero => intro n m a b hle hm; omega
  | succ fuel ih =>
    intro n m a b hle hm
    cases n with
    | zero => simp [floorSumParityAux]
    | succ n' =>
      set n := n' + 1
      have hdiv : ∀ t : ℕ, (a * t + b) / m =
          (a / m) * t + (b / m) + ((a % m) * t + (b % m)) / m := fun t ↦ by
        have ha : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
        have hb : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
        have hrew : a * t + b = m * ((a / m) * t + (b / m)) + ((a % m) * t + (b % m)) := by
          conv_lhs => rw [ha, hb]
          ring
        rw [hrew, Nat.mul_add_div hm]
      have hsum_split : (∑ t ∈ Finset.range n, (a * t + b) / m) =
          (a / m) * (n * (n - 1) / 2) + n * (b / m) +
            ∑ t ∈ Finset.range n, ((a % m) * t + (b % m)) / m := by
        simp_rw [hdiv, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
          smul_eq_mul]
      have hpar : decide ((∑ t ∈ Finset.range n, (a * t + b) / m) % 2 = 1) =
          xor (xor (((a / m) % 2 == 1) && ((n * (n - 1) / 2) % 2 == 1))
            (((b / m) % 2 == 1) && (n % 2 == 1)))
            (decide ((∑ t ∈ Finset.range n, ((a % m) * t + (b % m)) / m) % 2 = 1)) := by
        rw [hsum_split, decide_add_mod2_eq_xor, decide_add_mod2_eq_xor,
          decide_mul_mod2_eq_and, decide_mul_mod2_eq_and, Bool.and_comm (n % 2 == 1)]
      rw [hpar, show floorSumParityAux (fuel + 1) n m a b =
        xor (xor (((a / m) % 2 == 1) && ((n * (n - 1) / 2) % 2 == 1))
          (((b / m) % 2 == 1) && (n % 2 == 1)))
          (if (a % m * n + b % m) / m == 0 then false
           else floorSumParityAux fuel ((a % m * n + b % m) / m) (a % m) m
             ((a % m * n + b % m) % m)) from rfl]
      congr 1
      set a' := a % m
      set b' := b % m
      set y := (a' * n + b') / m
      set r := (a' * n + b') % m
      have ha'_lt : a' < m := Nat.mod_lt a hm
      have hb'_lt : b' < m := Nat.mod_lt b hm
      by_cases hy0 : y = 0
      · have hlt_m : a' * n + b' < m := (Nat.div_eq_zero_iff_lt hm).mp hy0
        have h0 : ∀ t ∈ Finset.range n, (a' * t + b') / m = 0 := fun t ht ↦ by
          have htn : t < n := Finset.mem_range.mp ht
          have hle_an : a' * t + b' < m := by
            have := Nat.mul_le_mul_left a' (le_of_lt htn)
            omega
          exact (Nat.div_eq_zero_iff_lt hm).mpr hle_an
        rw [Finset.sum_eq_zero h0]
        simp [hy0]
      · have ha'0 : 0 < a' := by
          by_contra h0
          have haeq0 : a' = 0 := by omega
          have hle0 : (a' * n + b') / m = 0 := by
            rw [haeq0, zero_mul, zero_add]
            exact Nat.div_eq_of_lt hb'_lt
          exact hy0 hle0
        have hrec := ih y a' m r (by omega) ha'0
        have hflip := sum_range_floor_flip (n := n) hm hb'_lt ha'0
        dsimp only at hflip
        rw [hflip]
        have hyb : (y == 0) = false := beq_false_of_ne hy0
        rw [hyb]
        exact hrec

/-- Exact parity equivalence for `floorSumParity`. -/
theorem floorSumParity_eq (n m a b : ℕ) (hm : 0 < m) :
    floorSumParity n m a b = decide ((∑ t ∈ Finset.range n, (a * t + b) / m) % 2 = 1) :=
  floorSumParityAux_eq m n m a b le_rfl hm

/-- Equivalence between `floorSumParity n m a b` and the corresponding `ZMod 2` sum over `Fin n`. -/
theorem floorSumParity_zmod2 (n m a b : ℕ) (hm : 0 < m) :
    (if floorSumParity n m a b then (1 : ZMod 2) else 0) =
      ∑ t : Fin n, if ((a * t.val + b) / m) % 2 = 1 then (1 : ZMod 2) else 0 := by
  have hz : ∀ k : ℕ, (if k % 2 = 1 then (1 : ZMod 2) else 0) = (k : ZMod 2) := fun k ↦ by
    rw [← ZMod.natCast_mod k 2]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  simp_rw [hz]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ (((a * t + b) / m : ℕ) : ZMod 2)), ← Nat.cast_sum,
    ← hz, floorSumParity_eq n m a b hm]
  rcases Nat.mod_two_eq_zero_or_one (∑ t ∈ Finset.range n, (a * t + b) / m) with h | h <;>
    simp [h]

end Papers.arxiv_2604_15307

end
