module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.Interval
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Scaled-Interval Transcendental Arithmetic and Adaptive Bisection

Computable, verified extensions of `ScaledInterval` (from `PaperLib.Data.Rat.Interval`) used
by numerical interval certificates in this formalization, proved under standard Lean axioms:

- **Scaling, fractions, and `π`**: `divNat`, `mulNat`, `ofFrac`, endpoint comparison helpers,
  and the 20-digit enclosure `piIv` (`Real.pi_gt_d20`, `Real.pi_lt_d20`).
- **Exponentials**: `expUnitIv` on `[0, 1]`, range-reduced `expNonnegIv` via `sqIter`, negative
  exponentials `expNegNonnegIv` / `expNegIv` / `expNegNatMulIv`, and `expNegPiIv`.
- **Horner, monotonicity, and bisection**: `hornerIv` / `hornerReal`, `mem_of_monotone`,
  `mem_of_antitone`, and integer-grid adaptive checkers `bisect1D` and `bisect2D`.
- **Concrete bounds**: verified bounds on `Real.pi * Real.exp x` at `x = 0.5932, 0.8, 1, 4`.

Computable `ScaledInterval` functions intended for downstream `by decide` calls are `@[expose]`.
-/

public section

namespace Papers.arxiv_2608_19160

/-! ### Outward-rounded scaling, rational fractions, and comparison helpers -/

/-- Outward-rounded division of a scaled interval by a natural number `d`. -/
@[expose] def divNat (I : ScaledInterval) (d : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv I.lo d, ScaledInterval.ceilDiv I.hi d⟩

/-- Exact multiplication of a scaled interval by a natural number `c`. -/
@[expose] def mulNat (I : ScaledInterval) (c : ℕ) : ScaledInterval :=
  ⟨I.lo * (c : ℤ), I.hi * (c : ℤ)⟩

/-- Outward-rounded scaled interval enclosing the fraction `p / q` at scale `S`. -/
@[expose] def ofFrac (S : ℕ) (p : ℤ) (q : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv (p * (S : ℤ)) q, ScaledInterval.ceilDiv (p * (S : ℤ)) q⟩

private lemma ceilDiv_le_of_le_mul {a m : ℤ} {d : ℕ} (hd : 0 < d) (h : a ≤ m * (d : ℤ)) :
    ScaledInterval.ceilDiv a d ≤ m :=
  neg_le.mp ((Int.le_ediv_iff_mul_le (Int.natCast_pos.mpr hd)).mpr (by linarith))

private lemma lo_le_hi_of_mem {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hx : I.mem S x) : I.lo ≤ I.hi :=
  Int.cast_le.mp ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hS)).mp (le_trans hx.1 hx.2))

/-- Soundness of `divNat` for any positive natural divisor `d`. -/
theorem mem_divNat {S d : ℕ} (hd : 0 < d) {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) :
    (divNat I d).mem S (x / d) := by
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  exact ⟨le_trans (div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div hd) hS0)
      (by rw [div_right_comm]; exact div_le_div_of_nonneg_right hx.1 (by positivity)),
    le_trans (by rw [div_right_comm]; exact div_le_div_of_nonneg_right hx.2 (by positivity))
      (div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hd) hS0)⟩

/-- Soundness of `mulNat` for any natural multiplier `c`. -/
theorem mem_mulNat {S : ℕ} {I : ScaledInterval} {x : ℝ} (c : ℕ) (hx : I.mem S x) :
    (mulNat I c).mem S (x * c) := by
  have h1 (z : ℤ) : ((z * (c : ℤ) : ℤ) : ℝ) / S = ((z : ℝ) / S) * c := by
    push_cast; rw [mul_div_right_comm]
  exact ⟨h1 _ ▸ mul_le_mul_of_nonneg_right hx.1 (Nat.cast_nonneg c),
    h1 _ ▸ mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg c)⟩

/-- Soundness of `ofFrac` for positive scale `S` and denominator `q`. -/
theorem mem_ofFrac {S : ℕ} (hS : 0 < S) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (ofFrac S p q).mem S ((p : ℝ) / q) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hc : (((p * (S : ℤ) : ℤ) : ℝ) / q) / S = (p : ℝ) / q := by push_cast; field_simp
  exact ⟨hc ▸ div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div hq) hS'.le,
    hc ▸ div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hq) hS'.le⟩

/-- Derive `(p : ℝ) / q ≤ x` from an integer lower-endpoint check `p * S ≤ I.lo * q`. -/
theorem le_of_mem_le {S q : ℕ} {I : ScaledInterval} {x : ℝ} {p : ℤ}
    (hS : 0 < S) (hq : 0 < q) (h : p * (S : ℤ) ≤ I.lo * (q : ℤ)) (hx : I.mem S x) :
    (p : ℝ) / q ≤ x :=
  le_trans ((div_le_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hS)).mpr
    (by exact_mod_cast h)) hx.1

/-- Derive `(p : ℝ) / q < x` from a strict integer lower-endpoint check `p * S < I.lo * q`. -/
theorem lt_of_mem_lt {S q : ℕ} {I : ScaledInterval} {x : ℝ} {p : ℤ}
    (hS : 0 < S) (hq : 0 < q) (h : p * (S : ℤ) < I.lo * (q : ℤ)) (hx : I.mem S x) :
    (p : ℝ) / q < x :=
  lt_of_lt_of_le ((div_lt_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hS)).mpr
    (by exact_mod_cast h)) hx.1

/-- Derive `x ≤ (p : ℝ) / q` from an integer upper-endpoint check `I.hi * q ≤ p * S`. -/
theorem mem_le_of_le {S q : ℕ} {I : ScaledInterval} {x : ℝ} {p : ℤ}
    (hS : 0 < S) (hq : 0 < q) (h : I.hi * (q : ℤ) ≤ p * (S : ℤ)) (hx : I.mem S x) :
    x ≤ (p : ℝ) / q :=
  le_trans hx.2 ((div_le_div_iff₀ (Nat.cast_pos.mpr hS) (Nat.cast_pos.mpr hq)).mpr
    (by exact_mod_cast h))

/-- Derive `x < (p : ℝ) / q` from a strict integer upper-endpoint check `I.hi * q < p * S`. -/
theorem mem_lt_of_lt {S q : ℕ} {I : ScaledInterval} {x : ℝ} {p : ℤ}
    (hS : 0 < S) (hq : 0 < q) (h : I.hi * (q : ℤ) < p * (S : ℤ)) (hx : I.mem S x) :
    x < (p : ℝ) / q :=
  lt_of_le_of_lt hx.2 ((div_lt_div_iff₀ (Nat.cast_pos.mpr hS) (Nat.cast_pos.mpr hq)).mpr
    (by exact_mod_cast h))

/-! ### 20-digit scaled enclosure of `π` -/

/-- Certified scaled interval enclosing `Real.pi` using 20-digit rational bounds. -/
@[expose] def piIv (S : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv (314159265358979323846 * (S : ℤ)) (10 ^ 20),
   ScaledInterval.ceilDiv (314159265358979323847 * (S : ℤ)) (10 ^ 20)⟩

/-- Soundness of `piIv` at any positive scale `S`. -/
theorem mem_piIv {S : ℕ} (hS : 0 < S) : (piIv S).mem S Real.pi := by
  have hden : (0 : ℕ) < 10 ^ 20 := by positivity
  have h1 := mem_ofFrac hS 314159265358979323846 (10 ^ 20) hden
  have h2 := mem_ofFrac hS 314159265358979323847 (10 ^ 20) hden
  have hgt : ((314159265358979323846 : ℤ) : ℝ) / ((10 ^ 20 : ℕ) : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; exact h
  have hlt : Real.pi < ((314159265358979323847 : ℤ) : ℝ) / ((10 ^ 20 : ℕ) : ℝ) := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; exact h
  exact ⟨le_trans h1.1 hgt.le, le_trans hlt.le h2.2⟩

/-! ### Certified exponential enclosures via Taylor bounds and range reduction -/

/-- Lower-bound Taylor series accumulator for `exp(a / S)` using outward floor division. -/
@[expose] def expTaylorLoAux (S : ℕ) (a : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | rem + 1, k, term, acc =>
    expTaylorLoAux S a rem (k + 1) (ScaledInterval.floorDiv (term * a) ((k + 1) * S)) (acc + term)

/-- Upper-bound Taylor series accumulator for `exp(b / S)`, returning `(u_n, ∑ u_k)`. -/
@[expose] def expTaylorHiAux (S : ℕ) (b : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, _, term, acc => (term, acc)
  | rem + 1, k, term, acc =>
    expTaylorHiAux S b rem (k + 1) (ScaledInterval.ceilDiv (term * b) ((k + 1) * S)) (acc + term)

/-- Certified enclosure of `Real.exp` on a subinterval `I ⊆ [0, 1]` using `n` Taylor terms. -/
@[expose] def expUnitIv (S n : ℕ) (I : ScaledInterval) : ScaledInterval :=
  let lo := expTaylorLoAux S I.lo n 0 (S : ℤ) 0
  let p := expTaylorHiAux S I.hi n 0 (S : ℤ) 0
  ⟨lo, p.2 + ScaledInterval.ceilDiv (p.1 * ((n + 1 : ℕ) : ℤ)) n⟩

private lemma range_sum_shift (f : ℕ → ℝ) (k rem : ℕ) :
    ∑ i ∈ Finset.range (rem + 1), f (k + i) =
      (∑ i ∈ Finset.range rem, f (k + 1 + i)) + f k := by
  rw [Finset.sum_range_succ', Nat.add_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; omega

private lemma taylor_step_eq (x : ℝ) (k : ℕ) :
    (x ^ k / (k.factorial : ℝ)) * x / ((k + 1 : ℕ) : ℝ) =
      x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; field_simp

private lemma scaled_mul_div_eq {S : ℕ} (hS : 0 < S) (u v : ℤ) (k : ℕ) :
    (((u * v : ℤ) : ℝ) / (((k + 1) * S : ℕ) : ℝ)) / S =
      ((u : ℝ) / S) * ((v : ℝ) / S) / ((k + 1 : ℕ) : ℝ) := by
  have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  push_cast; field_simp

private lemma expTaylorLoAux_ge {S : ℕ} {a : ℤ} (hS : 0 < S) (ha : 0 ≤ a) :
    ∀ (rem k : ℕ) (term acc : ℤ), 0 ≤ term → acc ≤ expTaylorLoAux S a rem k term acc
  | 0, _, _, _, _ => le_refl _
  | rem + 1, k, term, acc, hterm => by
    simp only [expTaylorLoAux]
    have hnext : 0 ≤ ScaledInterval.floorDiv (term * a) ((k + 1) * S) :=
      Int.ediv_nonneg (mul_nonneg hterm ha) (by positivity)
    exact le_trans (by linarith) (expTaylorLoAux_ge hS ha rem (k + 1) _ (acc + term) hnext)

private lemma expTaylorLoAux_le {S : ℕ} {a : ℤ} (hS : 0 < S) (ha : 0 ≤ a) :
    ∀ (rem k : ℕ) (term acc : ℤ),
      0 ≤ term →
      (term : ℝ) / S ≤ ((a : ℝ) / S) ^ k / (k.factorial : ℝ) →
      (expTaylorLoAux S a rem k term acc : ℝ) / S ≤
        (acc : ℝ) / S +
          ∑ i ∈ Finset.range rem, ((a : ℝ) / S) ^ (k + i) / ((k + i).factorial : ℝ)
  | 0, _, _, acc, _, _ => by simp [expTaylorLoAux]
  | rem + 1, k, term, acc, hterm, hbound => by
    have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have ha' : (0 : ℝ) ≤ (a : ℝ) / S := div_nonneg (by exact_mod_cast ha) hS'.le
    have hnext0 : 0 ≤ ScaledInterval.floorDiv (term * a) ((k + 1) * S) :=
      Int.ediv_nonneg (mul_nonneg hterm ha) (by positivity)
    have hnextB : (ScaledInterval.floorDiv (term * a) ((k + 1) * S) : ℝ) / S ≤
        ((a : ℝ) / S) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have h1 := div_le_div_of_nonneg_right
        (ScaledInterval.floorDiv_le_div (a := term * a) (Nat.mul_pos (Nat.succ_pos k) hS)) hS'.le
      rw [← taylor_step_eq]
      exact le_trans (scaled_mul_div_eq hS term a k ▸ h1) (by gcongr)
    have ih := expTaylorLoAux_le hS ha rem (k + 1) _ (acc + term) hnext0 hnextB
    have hacc : ((acc + term : ℤ) : ℝ) / S = (acc : ℝ) / S + (term : ℝ) / S := by
      push_cast; rw [add_div]
    rw [expTaylorLoAux, range_sum_shift (fun m ↦ ((a : ℝ) / S) ^ m / (m.factorial : ℝ)) k rem]
    linarith [hacc ▸ ih]

private lemma expTaylorHiAux_ge {S : ℕ} {b : ℤ} (hS : 0 < S) (hb : 0 ≤ b) :
    ∀ (rem k : ℕ) (term acc : ℤ),
      ((b : ℝ) / S) ^ k / (k.factorial : ℝ) ≤ (term : ℝ) / S →
      ((b : ℝ) / S) ^ (k + rem) / ((k + rem).factorial : ℝ) ≤
          ((expTaylorHiAux S b rem k term acc).1 : ℝ) / S ∧
        (acc : ℝ) / S +
            ∑ i ∈ Finset.range rem, ((b : ℝ) / S) ^ (k + i) / ((k + i).factorial : ℝ) ≤
          ((expTaylorHiAux S b rem k term acc).2 : ℝ) / S
  | 0, k, term, acc, hbound => by simpa [expTaylorHiAux] using hbound
  | rem + 1, k, term, acc, hbound => by
    have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hb' : (0 : ℝ) ≤ (b : ℝ) / S := div_nonneg (by exact_mod_cast hb) hS'.le
    have hnextB : ((b : ℝ) / S) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        (ScaledInterval.ceilDiv (term * b) ((k + 1) * S) : ℝ) / S := by
      have h1 := div_le_div_of_nonneg_right
        (ScaledInterval.div_le_ceilDiv (a := term * b) (Nat.mul_pos (Nat.succ_pos k) hS)) hS'.le
      rw [← taylor_step_eq]
      exact le_trans (by gcongr) (scaled_mul_div_eq hS term b k ▸ h1)
    have ih := expTaylorHiAux_ge hS hb rem (k + 1) _ (acc + term) hnextB
    have hidx : k + 1 + rem = k + (rem + 1) := by omega
    have hacc : ((acc + term : ℤ) : ℝ) / S = (acc : ℝ) / S + (term : ℝ) / S := by
      push_cast; rw [add_div]
    rw [expTaylorHiAux]
    refine ⟨hidx ▸ ih.1, ?_⟩
    rw [range_sum_shift (fun m ↦ ((b : ℝ) / S) ^ m / (m.factorial : ℝ)) k rem]
    linarith [hacc ▸ ih.2]

private lemma lo_ge_scale_expUnitIv {S n : ℕ} (hS : 0 < S) (hn : 0 < n) {I : ScaledInterval}
    (hlo : 0 ≤ I.lo) : (S : ℤ) ≤ (expUnitIv S n I).lo := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [expUnitIv, expTaylorLoAux, zero_add]
  exact expTaylorLoAux_ge hS hlo m 1 _ (S : ℤ)
    (Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg S) hlo) (by positivity))

/-- Soundness of `expUnitIv` on any subinterval `I ⊆ [0, 1]` at positive scale `S` and `n > 0`. -/
theorem mem_expUnitIv {S n : ℕ} (hS : 0 < S) (hn : 0 < n) {I : ScaledInterval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hhi : I.hi ≤ (S : ℤ)) (hx : I.mem S x) :
    (expUnitIv S n I).mem S (Real.exp x) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have ha0 : (0 : ℝ) ≤ (I.lo : ℝ) / S := div_nonneg (by exact_mod_cast hlo) hS'.le
  have hb0 : (0 : ℝ) ≤ (I.hi : ℝ) / S := le_trans ha0 (le_trans hx.1 hx.2)
  have hhi0 : (0 : ℤ) ≤ I.hi := le_trans hlo (lo_le_hi_of_mem hS hx)
  have hb1 : (I.hi : ℝ) / S ≤ 1 := (div_le_one hS').mpr (by exact_mod_cast hhi)
  rw [expUnitIv, ScaledInterval.mem_mk]
  constructor
  · have hlo1 := expTaylorLoAux_le hS hlo n 0 (S : ℤ) 0 (Int.natCast_nonneg S) (by simp [hS'.ne'])
    simp only [Int.cast_zero, zero_div, zero_add] at hlo1
    exact le_trans hlo1 (le_trans (Real.sum_le_exp_of_nonneg ha0 n) (Real.exp_le_exp.mpr hx.1))
  · have hhi1 := expTaylorHiAux_ge hS hhi0 n 0 (S : ℤ) 0 (by simp [hS'.ne'])
    simp only [Int.cast_zero, zero_div, zero_add] at hhi1
    set p := expTaylorHiAux S I.hi n 0 (S : ℤ) 0
    have hrem1 : ((I.hi : ℝ) / S) ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) ≤
        (ScaledInterval.ceilDiv (p.1 * ((n + 1 : ℕ) : ℤ)) n : ℝ) / S := by
      have h1 := div_le_div_of_nonneg_right
        (ScaledInterval.div_le_ceilDiv (a := p.1 * ((n + 1 : ℕ) : ℤ)) hn) hS'.le
      have h2 : (((p.1 * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (n : ℝ)) / S =
          ((p.1 : ℝ) / S) * ((n : ℝ) + 1) / n := by push_cast; field_simp
      have h4 : (((I.hi : ℝ) / S) ^ n / (n.factorial : ℝ)) * ((n : ℝ) + 1) / n =
          ((I.hi : ℝ) / S) ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * n) := by field_simp
      exact le_trans (h4 ▸ (by simpa only [mul_div_assoc] using
        mul_le_mul_of_nonneg_right hhi1.1 (by positivity))) (h2 ▸ h1)
    rw [Int.cast_add, add_div]
    exact le_trans (Real.exp_le_exp.mpr hx.2)
      (le_trans (Real.exp_bound' hb0 hb1 hn) (add_le_add hhi1.2 hrem1))

/-- Iterated squaring of a scaled interval: `k` applications of `ScaledInterval.sq`. -/
@[expose] def sqIter (S : ℕ) (I : ScaledInterval) : ℕ → ScaledInterval
  | 0 => I
  | k + 1 => sqIter S (I.sq S) k

/-- Soundness of `sqIter`: encloses `x ^ (2 ^ k)`. -/
theorem mem_sqIter {S : ℕ} (hS : 0 < S) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) : ∀ k : ℕ, (sqIter S I k).mem S (x ^ (2 ^ k))
  | 0 => by simpa [sqIter] using hx
  | k + 1 => by
    rw [sqIter, pow_succ', pow_mul]
    exact mem_sqIter hS (ScaledInterval.mem_sq hS hx) k

private lemma lo_ge_scale_sqIter {S : ℕ} (hS : 0 < S) :
    ∀ (k : ℕ) (I : ScaledInterval) {x : ℝ},
      I.mem S x → (S : ℤ) ≤ I.lo → (S : ℤ) ≤ (sqIter S I k).lo
  | 0, _, _, _, hlo => hlo
  | k + 1, I, _, hx, hlo => by
    have hSpos : (0 : ℤ) < S := Int.natCast_pos.mpr hS
    have hhi : (S : ℤ) ≤ I.hi := le_trans hlo (lo_le_hi_of_mem hS hx)
    have hsq : (I.sq S).lo = ScaledInterval.floorDiv (Min.min (I.lo * I.lo) (I.hi * I.hi)) S :=
      ite_eq_right_iff.mpr fun h ↦ by omega
    refine lo_ge_scale_sqIter hS k (I.sq S) (ScaledInterval.mem_sq hS hx) (hsq ▸ ?_)
    exact (Int.le_ediv_iff_mul_le hSpos).mpr (le_min (mul_le_mul hlo hlo hSpos.le (by omega))
      (mul_le_mul hhi hhi hSpos.le (by omega)))

private lemma divNat_pow_two_bounds {S k : ℕ} {I : ScaledInterval}
    (hlo : 0 ≤ I.lo) (hhi : I.hi ≤ (2 : ℤ) ^ k * (S : ℤ)) :
    0 ≤ (divNat I (2 ^ k)).lo ∧ (divNat I (2 ^ k)).hi ≤ (S : ℤ) := by
  refine ⟨Int.ediv_nonneg hlo (by positivity), ceilDiv_le_of_le_mul (by positivity) ?_⟩
  have hmul : (S : ℤ) * ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k * (S : ℤ) := by push_cast; ring
  linarith

/-- Range-reduced enclosure of `Real.exp x` on `I ⊆ [0, 2^k]` via `exp(x / 2^k)^(2^k)`. -/
@[expose] def expNonnegIv (S n k : ℕ) (I : ScaledInterval) : ScaledInterval :=
  sqIter S (expUnitIv S n (divNat I (2 ^ k))) k

/-- Soundness of `expNonnegIv` for `I ⊆ [0, 2^k]`, `0 < S`, and `0 < n`. -/
theorem mem_expNonnegIv {S n k : ℕ} (hS : 0 < S) (hn : 0 < n) {I : ScaledInterval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hhi : I.hi ≤ (2 : ℤ) ^ k * (S : ℤ)) (hx : I.mem S x) :
    (expNonnegIv S n k I).mem S (Real.exp x) := by
  have h2k : (0 : ℕ) < 2 ^ k := by positivity
  obtain ⟨hJlo, hJhi⟩ := divNat_pow_two_bounds hlo hhi
  have hpow := mem_sqIter hS (mem_expUnitIv hS hn hJlo hJhi (mem_divNat h2k hx)) k
  have heq : (Real.exp (x / ((2 ^ k : ℕ) : ℝ))) ^ (2 ^ k) = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; exact mul_div_cancel₀ x (Nat.cast_ne_zero.mpr h2k.ne')
  exact heq ▸ hpow

/-- Partial certified enclosure of `Real.exp (-x)` on `I ⊆ [0, 2^k]` via reciprocal. -/
@[expose] def expNegNonnegIv (S n k : ℕ) (I : ScaledInterval) : Option ScaledInterval :=
  (expNonnegIv S n k I).inv? S

/-- Soundness of `expNegNonnegIv` when it returns `some K`. -/
theorem mem_expNegNonnegIv {S n k : ℕ} (hS : 0 < S) (hn : 0 < n)
    {I K : ScaledInterval} {x : ℝ} (hK : expNegNonnegIv S n k I = some K) (hlo : 0 ≤ I.lo)
    (hhi : I.hi ≤ (2 : ℤ) ^ k * (S : ℤ)) (hx : I.mem S x) :
    K.mem S (Real.exp (-x)) :=
  Real.exp_neg x ▸ ScaledInterval.mem_inv? hS hK (mem_expNonnegIv hS hn hlo hhi hx)

/-- Total certified enclosure of `Real.exp (-x)` on `I ⊆ [0, 2^k]`. -/
@[expose] def expNegIv (S n k : ℕ) (I : ScaledInterval) : ScaledInterval :=
  let E := expNonnegIv S n k I
  ⟨ScaledInterval.floorDiv ((S : ℤ) * S) E.hi.toNat,
   ScaledInterval.ceilDiv ((S : ℤ) * S) E.lo.toNat⟩

/-- Soundness of `expNegIv` for `I ⊆ [0, 2^k]`, `0 < S`, and `0 < n`. -/
theorem mem_expNegIv {S n k : ℕ} (hS : 0 < S) (hn : 0 < n) {I : ScaledInterval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hhi : I.hi ≤ (2 : ℤ) ^ k * (S : ℤ)) (hx : I.mem S x) :
    (expNegIv S n k I).mem S (Real.exp (-x)) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  obtain ⟨hJlo, hJhi⟩ := divNat_pow_two_bounds hlo hhi
  have hUmem := mem_expUnitIv hS hn hJlo hJhi (mem_divNat (by positivity : (0 : ℕ) < 2 ^ k) hx)
  set E := expNonnegIv S n k I
  have hE : E.mem S (Real.exp x) := mem_expNonnegIv hS hn hlo hhi hx
  have hElo : (0 : ℤ) < E.lo := lt_of_lt_of_le (Int.natCast_pos.mpr hS)
    (lo_ge_scale_sqIter hS k _ hUmem (lo_ge_scale_expUnitIv hS hn hJlo))
  have hEhi : (0 : ℤ) < E.hi := lt_of_lt_of_le hElo (lo_le_hi_of_mem hS hE)
  have hloR : (0 : ℝ) < (E.lo : ℝ) / S := div_pos (by exact_mod_cast hElo) hS'
  have hinv (z : ℤ) (hz : 0 < z) :
      (((S : ℤ) * S : ℤ) : ℝ) / (z.toNat : ℝ) / S = ((z : ℝ) / S)⁻¹ := by
    have hzC : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz.le
    rw [hzC]; push_cast; field_simp
  rw [expNegIv, Real.exp_neg, ScaledInterval.mem_mk]
  exact ⟨le_trans (hinv E.hi hEhi ▸ div_le_div_of_nonneg_right
      (ScaledInterval.floorDiv_le_div (a := (S : ℤ) * S) (by omega : 0 < E.hi.toNat)) hS'.le)
      (inv_anti₀ (lt_of_lt_of_le hloR hE.1) hE.2),
    le_trans (inv_anti₀ hloR hE.1) (hinv E.lo hElo ▸ div_le_div_of_nonneg_right
      (ScaledInterval.div_le_ceilDiv (a := (S : ℤ) * S) (by omega : 0 < E.lo.toNat)) hS'.le)⟩

/-- Certified enclosure of `Real.exp (-m * x)` for a natural multiplier `m` and `I ⊆ [0, 2^k]`. -/
@[expose] def expNegNatMulIv (S n k m : ℕ) (I : ScaledInterval) : ScaledInterval :=
  (expNegIv S n k I).pow S m

/-- Soundness of `expNegNatMulIv` enclosing `Real.exp (-((m : ℝ) * x))`. -/
theorem mem_expNegNatMulIv {S n k m : ℕ} (hS : 0 < S) (hn : 0 < n) {I : ScaledInterval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hhi : I.hi ≤ (2 : ℤ) ^ k * (S : ℤ)) (hx : I.mem S x) :
    (expNegNatMulIv S n k m I).mem S (Real.exp (-((m : ℝ) * x))) := by
  have heq : (Real.exp (-x)) ^ m = Real.exp (-((m : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  exact heq ▸ ScaledInterval.mem_pow hS (mem_expNegIv hS hn hlo hhi hx) m

/-- Dedicated high-precision scaled enclosure of `Real.exp (-Real.pi)`. -/
@[expose] def expNegPiIv (S : ℕ) : ScaledInterval := expNegIv S 20 3 (piIv S)

/-- Soundness of `expNegPiIv` at any positive scale `S`. -/
theorem mem_expNegPiIv {S : ℕ} (hS : 0 < S) : (expNegPiIv S).mem S (Real.exp (-Real.pi)) := by
  have hlo : 0 ≤ (piIv S).lo := Int.ediv_nonneg (by positivity) (by positivity)
  have hhi : (piIv S).hi ≤ (2 : ℤ) ^ 3 * (S : ℤ) := by
    apply ceilDiv_le_of_le_mul (by positivity : (0 : ℕ) < 10 ^ 20)
    have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg S; push_cast; linarith
  exact mem_expNegIv hS (by decide) hlo hhi (mem_piIv hS)

/-- Power enclosure of `Real.exp (-Real.pi * m)` via `expNegPiIv`. -/
theorem mem_expNegPiIv_pow {S : ℕ} (hS : 0 < S) (m : ℕ) :
    ((expNegPiIv S).pow S m).mem S (Real.exp (-Real.pi * (m : ℝ))) := by
  have heq : (Real.exp (-Real.pi)) ^ m = Real.exp (-Real.pi * (m : ℝ)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  exact heq ▸ ScaledInterval.mem_pow hS (mem_expNegPiIv hS) m

/-- Squared-index power enclosure of `Real.exp (-Real.pi * m ^ 2)` via `expNegPiIv`. -/
theorem mem_expNegPiIv_pow_sq {S : ℕ} (hS : 0 < S) (m : ℕ) :
    ((expNegPiIv S).pow S (m ^ 2)).mem S (Real.exp (-Real.pi * (m : ℝ) ^ 2)) := by
  have h := mem_expNegPiIv_pow hS (m ^ 2); rwa [Nat.cast_pow] at h

/-! ### Certified Horner polynomial evaluation -/

/-- Exact real Horner evaluation for ascending-degree coefficients `[c₀, c₁, ...]`. -/
def hornerReal : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * hornerReal cs x

/-- Evaluating `hornerReal` on the empty list yields `0`. -/
@[simp] theorem hornerReal_nil (x : ℝ) : hornerReal [] x = 0 := by rw [hornerReal]

/-- Unfolding `hornerReal` on a cons list. -/
@[simp] theorem hornerReal_cons (c : ℝ) (cs : List ℝ) (x : ℝ) :
    hornerReal (c :: cs) x = c + x * hornerReal cs x := by rw [hornerReal]

/-- Appending a top-degree coefficient adds `a * x ^ rs.length` to `hornerReal`. -/
theorem hornerReal_append_singleton (rs : List ℝ) (a x : ℝ) :
    hornerReal (rs ++ [a]) x = hornerReal rs x + a * x ^ rs.length := by
  induction rs with
  | nil => simp
  | cons c cs ih => simp only [List.cons_append, hornerReal_cons, List.length_cons, ih]; ring

/-- Horner evaluation of `(List.range n).map f` equals `∑ i ∈ Finset.range n, f i * x ^ i`. -/
theorem hornerReal_map_range (f : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    hornerReal ((List.range n).map f) x = ∑ i ∈ Finset.range n, f i * x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, hornerReal_append_singleton,
      List.length_map, List.length_range, ih, Finset.sum_range_succ]

/-- Scaled-interval Horner evaluation for ascending-degree coefficient intervals. -/
@[expose] def hornerIv (S : ℕ) : List ScaledInterval → ScaledInterval → ScaledInterval
  | [], _ => ⟨0, 0⟩
  | [c], _ => c
  | c :: c' :: cs, x => c.add (x.mul S (hornerIv S (c' :: cs) x))

/-- Soundness of `hornerIv` against `hornerReal` for pointwise-enclosed coefficient lists. -/
theorem mem_hornerIv {S : ℕ} (hS : 0 < S) {cs : List ScaledInterval} {rs : List ℝ}
    {xIv : ScaledInterval} {x : ℝ}
    (hcs : List.Forall₂ (ScaledInterval.mem S) cs rs) (hx : xIv.mem S x) :
    (hornerIv S cs xIv).mem S (hornerReal rs x) := by
  induction hcs with
  | nil => simp [hornerIv, ScaledInterval.mem_mk]
  | @cons c r cs' rs' hc htail ih =>
    cases htail with
    | nil => simpa [hornerIv] using hc
    | cons _ _ =>
      rw [hornerIv, hornerReal_cons]
      exact ScaledInterval.mem_add hc (ScaledInterval.mem_mul hS hx ih)

/-- Soundness of `hornerIv` applied to `(List.range n).map cIv` against a finite power sum. -/
theorem mem_hornerIv_range {S n : ℕ} (hS : 0 < S) {cIv : ℕ → ScaledInterval} {c : ℕ → ℝ}
    {xIv : ScaledInterval} {x : ℝ}
    (hc : ∀ i < n, (cIv i).mem S (c i)) (hx : xIv.mem S x) :
    (hornerIv S ((List.range n).map cIv) xIv).mem S (∑ i ∈ Finset.range n, c i * x ^ i) := by
  rw [← hornerReal_map_range]
  refine mem_hornerIv hS ?_ hx
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun i hi ↦ hc i (List.mem_range.mp hi)

/-! ### Endpoint monotonicity enclosures and adaptive 1D / 2D bisection -/

/-- Endpoint enclosure for a function monotone on `[a, b]`. -/
theorem mem_of_monotone {S : ℕ} {f : ℝ → ℝ} {a b x : ℝ} {Ia Ib : ScaledInterval}
    (hf : MonotoneOn f (Set.Icc a b)) (ha : Ia.mem S (f a)) (hb : Ib.mem S (f b))
    (hx : x ∈ Set.Icc a b) : (ScaledInterval.mk Ia.lo Ib.hi).mem S (f x) := by
  have hab : a ≤ b := le_trans hx.1 hx.2
  rw [ScaledInterval.mem_mk]
  exact ⟨le_trans ha.1 (hf (Set.left_mem_Icc.mpr hab) hx hx.1),
    le_trans (hf hx (Set.right_mem_Icc.mpr hab) hx.2) hb.2⟩

/-- Endpoint enclosure for a function antitone on `[a, b]`. -/
theorem mem_of_antitone {S : ℕ} {f : ℝ → ℝ} {a b x : ℝ} {Ia Ib : ScaledInterval}
    (hf : AntitoneOn f (Set.Icc a b)) (ha : Ia.mem S (f a)) (hb : Ib.mem S (f b))
    (hx : x ∈ Set.Icc a b) : (ScaledInterval.mk Ib.lo Ia.hi).mem S (f x) := by
  have hab : a ≤ b := le_trans hx.1 hx.2
  rw [ScaledInterval.mem_mk]
  exact ⟨le_trans hb.1 (hf hx (Set.right_mem_Icc.mpr hab) hx.2),
    le_trans (hf (Set.left_mem_Icc.mpr hab) hx hx.1) ha.2⟩

/-- Adaptive 1D integer-grid bisection checker over `[lo / S, hi / S]`. -/
@[expose] def bisect1D (fuel : ℕ) (check : ScaledInterval → Bool) (lo hi : ℤ) : Bool :=
  if check ⟨lo, hi⟩ then true
  else match fuel with
    | 0 => false
    | fuel' + 1 =>
      if hi ≤ lo + 1 then false
      else
        let mid := (lo + hi) / 2
        bisect1D fuel' check lo mid && bisect1D fuel' check mid hi

/-- Soundness of `bisect1D`: if the checker returns `true`, `P x` holds on `[lo / S, hi / S]`. -/
theorem bisect1D_sound {S : ℕ} {P : ℝ → Prop} {check : ScaledInterval → Bool}
    (hcheck : ∀ I : ScaledInterval, check I = true → ∀ x, I.mem S x → P x)
    {fuel : ℕ} {lo hi : ℤ} (hrun : bisect1D fuel check lo hi = true)
    {x : ℝ} (hlo : (lo : ℝ) / S ≤ x) (hhi : x ≤ (hi : ℝ) / S) : P x := by
  induction fuel generalizing lo hi with
  | zero =>
    cases hc : check ⟨lo, hi⟩
    · simp [bisect1D, hc] at hrun
    · exact hcheck ⟨lo, hi⟩ hc x ((ScaledInterval.mem_mk S lo hi x).mpr ⟨hlo, hhi⟩)
  | succ fuel' ih =>
    cases hc : check ⟨lo, hi⟩
    · simp only [bisect1D, hc, Bool.false_eq_true, ↓reduceIte] at hrun
      split at hrun
      · contradiction
      · rw [Bool.and_eq_true] at hrun
        rcases le_total x ((((lo + hi) / 2 : ℤ) : ℝ) / S) with hmid | hmid
        · exact ih hrun.1 hlo hmid
        · exact ih hrun.2 hmid hhi
    · exact hcheck ⟨lo, hi⟩ hc x ((ScaledInterval.mem_mk S lo hi x).mpr ⟨hlo, hhi⟩)

/-- Adaptive 2D integer-grid bisection checker on `[xlo/Sx, xhi/Sx] × [ylo/Sy, yhi/Sy]`. -/
@[expose] def bisect2D (fuel : ℕ) (check : ScaledInterval → ScaledInterval → Bool)
    (xlo xhi ylo yhi : ℤ) : Bool :=
  if check ⟨xlo, xhi⟩ ⟨ylo, yhi⟩ then true
  else match fuel with
    | 0 => false
    | fuel' + 1 =>
      if yhi - ylo ≤ xhi - xlo then
        if xhi ≤ xlo + 1 then false
        else bisect2D fuel' check xlo ((xlo + xhi) / 2) ylo yhi &&
          bisect2D fuel' check ((xlo + xhi) / 2) xhi ylo yhi
      else
        if yhi ≤ ylo + 1 then false
        else bisect2D fuel' check xlo xhi ylo ((ylo + yhi) / 2) &&
          bisect2D fuel' check xlo xhi ((ylo + yhi) / 2) yhi

/-- Soundness of `bisect2D` on a 2D integer-scaled box. -/
theorem bisect2D_sound {Sx Sy : ℕ} {P : ℝ → ℝ → Prop}
    {check : ScaledInterval → ScaledInterval → Bool}
    (hcheck : ∀ Ix Iy, check Ix Iy = true → ∀ x y, Ix.mem Sx x → Iy.mem Sy y → P x y)
    {fuel : ℕ} {xlo xhi ylo yhi : ℤ}
    (hrun : bisect2D fuel check xlo xhi ylo yhi = true)
    {x y : ℝ} (hx1 : (xlo : ℝ) / Sx ≤ x) (hx2 : x ≤ (xhi : ℝ) / Sx)
    (hy1 : (ylo : ℝ) / Sy ≤ y) (hy2 : y ≤ (yhi : ℝ) / Sy) : P x y := by
  induction fuel generalizing xlo xhi ylo yhi with
  | zero =>
    cases hc : check ⟨xlo, xhi⟩ ⟨ylo, yhi⟩
    · simp [bisect2D, hc] at hrun
    · exact hcheck _ _ hc x y ((ScaledInterval.mem_mk _ _ _ _).mpr ⟨hx1, hx2⟩)
        ((ScaledInterval.mem_mk _ _ _ _).mpr ⟨hy1, hy2⟩)
  | succ fuel' ih =>
    cases hc : check ⟨xlo, xhi⟩ ⟨ylo, yhi⟩
    · simp only [bisect2D, hc, Bool.false_eq_true, ↓reduceIte] at hrun
      split at hrun <;> (split at hrun; · contradiction)
      · rw [Bool.and_eq_true] at hrun
        rcases le_total x ((((xlo + xhi) / 2 : ℤ) : ℝ) / Sx) with h | h
        · exact ih hrun.1 hx1 h hy1 hy2
        · exact ih hrun.2 h hx2 hy1 hy2
      · rw [Bool.and_eq_true] at hrun
        rcases le_total y ((((ylo + yhi) / 2 : ℤ) : ℝ) / Sy) with h | h
        · exact ih hrun.1 hx1 hx2 hy1 h
        · exact ih hrun.2 hx1 hx2 h hy2
    · exact hcheck _ _ hc x y ((ScaledInterval.mem_mk _ _ _ _).mpr ⟨hx1, hx2⟩)
        ((ScaledInterval.mem_mk _ _ _ _).mpr ⟨hy1, hy2⟩)

/-! ### Concrete transcendental bounds for handoff and anchor points -/

private lemma pi_mul_exp_080_mem :
    ((piIv (10 ^ 8)).mul (10 ^ 8) (expUnitIv (10 ^ 8) 16 (ofFrac (10 ^ 8) 8 10))).mem (10 ^ 8)
      (Real.pi * Real.exp (8 / 10)) := by
  have hS : (0 : ℕ) < 10 ^ 8 := by decide
  have hexp := mem_expUnitIv hS (n := 16) (by decide) (by decide) (by decide)
    (mem_ofFrac hS 8 10 (by decide))
  simpa using ScaledInterval.mem_mul hS (mem_piIv hS) hexp

/-- Certified lower bound `5.68 ≤ π * exp(0.5932)` at the handoff point. -/
theorem pi_mul_exp_handoff_ge : (568 / 100 : ℝ) ≤ Real.pi * Real.exp (5932 / 10000) := by
  have hS : (0 : ℕ) < 10 ^ 8 := by decide
  have hexp := mem_expUnitIv hS (n := 14) (by decide) (by decide) (by decide)
    (mem_ofFrac hS 5932 10000 (by decide))
  simpa using le_of_mem_le hS (p := 568) (q := 100) (by decide) (by decide)
    (ScaledInterval.mem_mul hS (mem_piIv hS) hexp)

/-- Certified strict lower bound `6.9917 < π * exp(0.8)` at the barrier anchor. -/
theorem pi_mul_exp_080_gt : (69917 / 10000 : ℝ) < Real.pi * Real.exp (8 / 10) := by
  simpa using lt_of_mem_lt (by decide) (p := 69917) (q := 10000) (by decide) (by decide)
    pi_mul_exp_080_mem

/-- Certified strict upper bound `π * exp(0.8) < 6.9918` at the barrier anchor. -/
theorem pi_mul_exp_080_lt : Real.pi * Real.exp (8 / 10) < (69918 / 10000 : ℝ) := by
  simpa using mem_lt_of_lt (by decide) (p := 69918) (q := 10000) (by decide) (by decide)
    pi_mul_exp_080_mem

/-- Certified lower bound `8 ≤ π * exp(1)`. -/
theorem pi_mul_exp_one_ge : (8 : ℝ) ≤ Real.pi * Real.exp 1 := by
  have hS : (0 : ℕ) < 10 ^ 6 := by decide
  have hexp := mem_expUnitIv hS (n := 12) (by decide) (by decide) (by decide)
    (ScaledInterval.mem_ofInt hS 1)
  simpa using le_of_mem_le hS (p := 8) (q := 1) (by decide) (by decide)
    (ScaledInterval.mem_mul hS (mem_piIv hS) hexp)

/-- Certified lower bound `170 ≤ π * exp(4)`. -/
theorem pi_mul_exp_four_ge : (170 : ℝ) ≤ Real.pi * Real.exp 4 := by
  have hS : (0 : ℕ) < 10 ^ 6 := by decide
  have hexp := mem_expNonnegIv hS (n := 12) (k := 2) (by decide) (by decide) (by decide)
    (ScaledInterval.mem_ofInt hS 4)
  simpa using le_of_mem_le hS (p := 170) (q := 1) (by decide) (by decide)
    (ScaledInterval.mem_mul hS (mem_piIv hS) hexp)

end Papers.arxiv_2608_19160
