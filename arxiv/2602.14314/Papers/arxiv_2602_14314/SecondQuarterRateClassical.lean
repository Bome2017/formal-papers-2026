module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14314.Foundations

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Classical `q → 1` Section 4.3 WZ Theorem and Examples 24--34 Ramanujan-Type Series

This module proves under standard Lean axioms the classical (`q → 1`) WZ transformation
underlying Section 4.3 of John M.
Campbell's paper *"The construction of $q$-analogues via $_3\phi_2$-series and $q$-difference
equations"* (`arXiv:2602.14314v1`), together with all eleven accelerated `+1/4` Ramanujan-type
series evaluations in Examples 24--34:

1. **General classical Section 4.3 `+1/4` WZ identity (`theoremsecondquarter_classical`)**:
   for real parameters `a, b, c, d : ℝ` with `a + b + 1 < c + d` and non-pole denominators
   `c + m ≠ 0`, `d + m ≠ 0`, expresses `d * (c + d - a - b - 1) * ₃F₂(a, b, 1; c, d | 1)` as an
   accelerated `1 / 4`-rate hypergeometric series with quadratic factor
   `secondQuarterClassicalPoly a b c d n`.
2. **All eleven Section 4.3 Ramanujan-type evaluations (`ramanujan_type_ex24_sum` ..
   `ramanujan_type_ex34_sum`)**, proved unconditionally via `theoremsecondquarter_classical` and
   Gauss's `₂F₁(1)` summation theorem (`hasSum_gauss_hypergeom` / `hasSum_gauss_hypergeom_symm`).

## Main declarations

* `Papers.arxiv_2602_14314.secondQuarterClassicalPoly`,
  `Papers.arxiv_2602_14314.theoremsecondquarter_classical`.
* `Papers.arxiv_2602_14314.ramanujan_type_ex24_sum` ..
  `Papers.arxiv_2602_14314.ramanujan_type_ex34_sum`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{suqqqqbqqquqqaqrqtqer}`, `\label{Fsecondquarter}` (lines 1276--1303):
    `secondQuarterClassicalPoly`, `theoremsecondquarter_classical`.
  - Section 4.3 Examples 24--34 (lines 1311--1418):
    `ramanujan_type_ex24_sum` .. `ramanujan_type_ex34_sum`.

## Formalization Notes

* Section 4.3 Example 25 (`arXiv:2602.14314v1`, lines 1321--1328): the prose states
  `Setting (a, b, c, d) = (-1/2, 1/3, 1, 1/6)` (duplicating Example 34), whereas the displayed
  Ramanujan-type identity `8 √3 / 3 = ∑_{n ≥ 0} (1/4)^n [-1/2, 1/6, 5/6; 2/3, 1, 5/3]_n (18n + 5)`
  is true as printed and arises from `(a, b, c, d) = (-1/2, 1/6, 1, 1/3)`; proved unconditionally
  in `ramanujan_type_ex25_sum`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Classical `q → 1` WZ Theorem for Section 4.3 -/

section TheoremSecondQuarterClassical

private def secondQuarterPolyAux (x y u v k : ℝ) : ℝ :=
  k ^ 2 + (u + v - 1) * k + v * (u + v - x - y - 1) + x * y

/-- Classical `q → 1` quadratic polynomial factor `p_cl(n)` for the Section 4.3 WZ seed. -/
def secondQuarterClassicalPoly (a b c d : ℝ) (n : ℕ) : ℝ :=
  (d + 2 * n) * (c + d - a - b - 1 + n) + (a + n) * (b + n)

theorem secondQuarterClassicalPoly_def (a b c d : ℝ) (n : ℕ) :
    secondQuarterClassicalPoly a b c d n =
      (d + 2 * n) * (c + d - a - b - 1 + n) + (a + n) * (b + n) := by
  rfl

private noncomputable def secondQuarterClassicalFbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  (pochhammer (a + n) k * pochhammer (b + n) k /
    (pochhammer (c + n) k * pochhammer (d + 2 * n) k)) *
    (pochhammer a n * pochhammer b n * pochhammer (d - a) n * pochhammer (d - b) n /
      (pochhammer c n * pochhammer d (2 * n) * pochhammer (c + d - a - b - 1) n))

private noncomputable def secondQuarterClassicalRbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  secondQuarterPolyAux (a + n) (b + n) (c + n) (d + 2 * n) k /
    ((c + d - a - b - 1 + n) * (d + 2 * n + k))

private noncomputable def secondQuarterClassicalGbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  secondQuarterClassicalRbar a b c d n k * secondQuarterClassicalFbar a b c d n k

private lemma pochhammer_mul_shift_succ (x : ℝ) (n k : ℕ) :
    pochhammer x (n + 1) * pochhammer (x + ((n + 1 : ℕ) : ℝ)) k =
      pochhammer x n * pochhammer (x + n) k * (x + n + k) := by
  rw [← pochhammer_add x (n + 1) k, ← pochhammer_add x n k,
    show n + 1 + k = (n + k) + 1 by omega, pochhammer_succ]
  push_cast
  ring

private lemma pochhammer_two_mul_shift_succ (x : ℝ) (n k : ℕ) :
    pochhammer x (2 * (n + 1)) * pochhammer (x + 2 * ((n + 1 : ℕ) : ℝ)) k =
      pochhammer x (2 * n) * pochhammer (x + 2 * (n : ℝ)) k *
        (x + 2 * (n : ℝ) + k) * (x + 2 * (n : ℝ) + k + 1) := by
  have hc1 : x + 2 * ((n + 1 : ℕ) : ℝ) = x + ((2 * (n + 1) : ℕ) : ℝ) := by push_cast; ring
  have hc0 : x + 2 * (n : ℝ) = x + ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [hc1, hc0, ← pochhammer_add x (2 * (n + 1)) k, ← pochhammer_add x (2 * n) k,
    show 2 * (n + 1) + k = ((2 * n + k) + 1) + 1 by omega,
    pochhammer_succ, pochhammer_succ]
  push_cast
  ring

private lemma secondQuarterClassicalFbar_succ (a b c d : ℝ) (n k : ℕ) :
    secondQuarterClassicalFbar a b c d (n + 1) k =
      ((a + n + k) * (b + n + k) * (d - a + n) * (d - b + n) /
        ((c + n + k) * (d + 2 * n + k) * (d + 2 * n + k + 1) *
          (c + d - a - b - 1 + n))) *
        secondQuarterClassicalFbar a b c d n k := by
  have hrew : ∀ m : ℕ, secondQuarterClassicalFbar a b c d m k =
      ((pochhammer a m * pochhammer (a + m) k) *
        (pochhammer b m * pochhammer (b + m) k) *
        pochhammer (d - a) m * pochhammer (d - b) m) /
      ((pochhammer c m * pochhammer (c + m) k) *
        (pochhammer d (2 * m) * pochhammer (d + 2 * m) k) *
        pochhammer (c + d - a - b - 1) m) := fun m ↦ by
    dsimp only [secondQuarterClassicalFbar]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrew (n + 1), hrew n,
    pochhammer_mul_shift_succ a n k, pochhammer_mul_shift_succ b n k,
    pochhammer_mul_shift_succ c n k, pochhammer_two_mul_shift_succ d n k,
    pochhammer_succ (d - a) n, pochhammer_succ (d - b) n,
    pochhammer_succ (c + d - a - b - 1) n]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma secondQuarterClassicalFbar_k_succ (a b c d : ℝ) (n k : ℕ) :
    secondQuarterClassicalFbar a b c d n (k + 1) =
      ((a + n + k) * (b + n + k) / ((c + n + k) * (d + 2 * n + k))) *
        secondQuarterClassicalFbar a b c d n k := by
  dsimp only [secondQuarterClassicalFbar]
  rw [pochhammer_succ (a + n) k, pochhammer_succ (b + n) k,
    pochhammer_succ (c + n) k, pochhammer_succ (d + 2 * n) k]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma secondQuarterClassical_wz_alg {x y u v kr : ℝ}
    (huk : u + kr ≠ 0) (hvk : v + kr ≠ 0) (hvk1 : v + kr + 1 ≠ 0)
    (hsub : u + v - x - y - 1 ≠ 0) :
    ((x + kr) * (y + kr) * (v - x) * (v - y) /
        ((u + kr) * (v + kr) * (v + kr + 1) * (u + v - x - y - 1))) - 1 =
      (secondQuarterPolyAux x y u v (kr + 1) / ((u + v - x - y - 1) * (v + kr + 1)) *
          ((x + kr) * (y + kr) / ((u + kr) * (v + kr))) -
        secondQuarterPolyAux x y u v kr / ((u + v - x - y - 1) * (v + kr))) := by
  dsimp only [secondQuarterPolyAux]
  field_simp [huk, hvk, hvk1, hsub]
  ring

private lemma isWZPair_secondQuarterClassicalFbar {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    IsWZPair (secondQuarterClassicalFbar a b c d) (secondQuarterClassicalGbar a b c d) := by
  rw [isWZPair_iff]
  intro n k
  have hcnk : c + n + k ≠ 0 := fun hh ↦ hc (n + k) (by push_cast; linear_combination hh)
  have hdnk : d + 2 * (n : ℝ) + k ≠ 0 :=
    fun hh ↦ hd (2 * n + k) (by push_cast; linear_combination hh)
  have hdnk1 : d + 2 * (n : ℝ) + k + 1 ≠ 0 :=
    fun hh ↦ hd (2 * n + k + 1) (by push_cast; linear_combination hh)
  have hsub : (c + n) + (d + 2 * (n : ℝ)) - (a + n) - (b + n) - 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have halg := secondQuarterClassical_wz_alg (x := a + n) (y := b + n) (u := c + n)
    (v := d + 2 * n) (kr := k) hcnk hdnk hdnk1 hsub
  have hvx : d + 2 * (n : ℝ) - (a + n) = d - a + n := by ring
  have hvy : d + 2 * (n : ℝ) - (b + n) = d - b + n := by ring
  have huv : c + n + (d + 2 * (n : ℝ)) - (a + n) - (b + n) - 1 =
      c + d - a - b - 1 + n := by ring
  rw [hvx, hvy, huv] at halg
  dsimp only [secondQuarterClassicalGbar, secondQuarterClassicalRbar]
  rw [secondQuarterClassicalFbar_succ, secondQuarterClassicalFbar_k_succ]
  push_cast
  rw [show d + 2 * (n : ℝ) + ((k : ℝ) + 1) = d + 2 * (n : ℝ) + (k : ℝ) + 1 by ring]
  linear_combination halg * secondQuarterClassicalFbar a b c d n k

private noncomputable def secondQuarterCseq (a b c d : ℝ) (n : ℕ) : ℝ :=
  pochhammer a n * pochhammer b n * pochhammer (d - a) n * pochhammer (d - b) n /
    (pochhammer c n * pochhammer d (2 * n) * pochhammer (c + d - a - b - 1) n)

private lemma secondQuarterCseq_succ {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    secondQuarterCseq a b c d (n + 1) =
      ((a + n) * (b + n) * (d - a + n) * (d - b + n) /
        ((c + n) * (d + 2 * n) * (d + (2 * n + 1)) *
          (c + d - a - b - 1 + n))) * secondQuarterCseq a b c d n := by
  have _ := hconv
  have _ := hc
  have _ := hd
  dsimp only [secondQuarterCseq]
  rw [pochhammer_succ a n, pochhammer_succ b n,
    pochhammer_succ (d - a) n, pochhammer_succ (d - b) n,
    pochhammer_succ c n, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    pochhammer_succ d (2 * n + 1), pochhammer_succ d (2 * n),
    pochhammer_succ (c + d - a - b - 1) n]
  push_cast
  rw [div_mul_div_comm]
  congr 1 <;> ring

private lemma secondQuarterPolyAux_decomp (x y u v k : ℝ) :
    secondQuarterPolyAux x y u v k = (v + k) * (k + u - 1) + (v - x) * (v - y) := by
  dsimp only [secondQuarterPolyAux]
  ring

/-- **Classical `q → 1` WZ Theorem (Section 4.3)**:
for real parameters `a, b, c, d : ℝ` with `a + b + 1 < c + d` and non-pole denominators
`∀ m : ℕ, c + m ≠ 0` and `∀ m : ℕ, d + m ≠ 0`, equates
`d * (c + d - a - b - 1) * ₃F₂(a, b, 1; c, d | 1)` with the accelerated `1 / 4`-rate series
involving `secondQuarterClassicalPoly a b c d n`. -/
theorem theoremsecondquarter_classical {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer a n * pochhammer b n * pochhammer (d - a) n * pochhammer (d - b) n /
          (pochhammer c n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n *
            pochhammer (c + d - a - b) n)) *
        secondQuarterClassicalPoly a b c d n)
      (d * (c + d - a - b - 1) *
        ∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) := by
  let Cseq : ℕ → ℝ := secondQuarterCseq a b c d
  have hC_sum_poly : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * |Cseq n|) := by
    let fac : ℕ → ℝ := fun n ↦
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 2 *
        |(a + n) * (b + n) * (d - a + n) * (d - b + n) /
          ((c + n) * (d + 2 * n) * (d + (2 * n + 1)) * (c + d - a - b - 1 + n))|
    have hfac_lim : Tendsto fac atTop (𝓝 (1 / 4 : ℝ)) := by
      have hlin : ∀ α : ℝ, Tendsto (fun n : ℕ ↦ (α + (n : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
        fun α ↦ by
          have h : Tendsto (fun n : ℕ ↦ 1 + (α - 1) / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [add_zero] at h
          exact h.congr fun n ↦ by
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn]; ring
      have hlin2 : ∀ α : ℝ, Tendsto (fun n : ℕ ↦ (α + 2 * (n : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 2) :=
        fun α ↦ by
          have h : Tendsto (fun n : ℕ ↦ 2 + (α - 2) / ((n : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          rw [add_zero] at h
          exact h.congr fun n ↦ by
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn]; ring
      have hn1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
        (hlin 2).congr fun n ↦ by rw [add_comm 2 (n : ℝ)]
      have hnum := (((hlin a).mul (hlin b)).mul (hlin (d - a))).mul (hlin (d - b))
      have hden := (((hlin c).mul (hlin2 d)).mul (hlin2 (d + 1))).mul (hlin (c + d - a - b - 1))
      have hq := (hnum.div hden (by norm_num)).abs
      have htot := (hn1.pow 2).mul hq
      rw [one_pow, one_mul,
        show |(1 * 1 * 1 * 1 / (1 * 2 * 2 * 1) : ℝ)| = 1 / 4 by norm_num] at htot
      refine htot.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n _
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [fac, Pi.div_apply]
      congr 2
      rw [show d + (2 * (n : ℝ) + 1) = d + 1 + 2 * (n : ℝ) by ring]
      field_simp [hn]
    have hstep : ∀ᶠ n : ℕ in atTop,
        (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * |Cseq (n + 1)| =
          fac n * (((n : ℝ) + 1) ^ 2 * |Cseq n|) := by
      refine Eventually.of_forall fun n ↦ ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [fac, Cseq]
      rw [secondQuarterCseq_succ hconv hc hd n, abs_mul]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      field_simp [hn1]
    have hsn := summable_norm_of_tendsto_factor_lt_one
      (f := fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * |Cseq n|)
      (by rw [Real.norm_eq_abs]; norm_num : ‖(1 / 4 : ℝ)‖ < 1) hfac_lim hstep
    exact hsn.congr fun n ↦
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) 2) (abs_nonneg _))
  have hC_zero : Tendsto Cseq atTop (𝓝 0) := by
    have hlim := hC_sum_poly.tendsto_atTop_zero
    have h0 : Tendsto (fun n : ℕ ↦ |Cseq n|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦
        le_mul_of_one_le_left (abs_nonneg _)
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))) hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h0)
  have hF_col : ∀ k : ℕ,
      Tendsto (fun N : ℕ ↦ secondQuarterClassicalFbar a b c d N k) atTop (𝓝 0) := by
    intro k
    have hrat_bdd : ∀ᶠ N : ℕ in atTop,
        |pochhammer (a + N) k * pochhammer (b + N) k /
          (pochhammer (c + N) k * pochhammer (d + 2 * N) k)| ≤ 4 ^ k := by
      let N₁ : ℕ := Nat.ceil (max (|a| + 2 * |c| + 1) (|b| + |d| + 1))
      refine eventually_atTop.mpr ⟨N₁, fun N hN ↦ ?_⟩
      have hN' : (N₁ : ℝ) ≤ N := Nat.cast_le.mpr hN
      have hNa : |a| + 2 * |c| + 1 ≤ N :=
        ((le_max_left _ _).trans (Nat.le_ceil _)).trans hN'
      have hNb : |b| + |d| + 1 ≤ N :=
        ((le_max_right _ _).trans (Nat.le_ceil _)).trans hN'
      clear hN hN'
      induction k with
      | zero => simp
      | succ m ih =>
        have hcm : 0 < c + (N : ℝ) + m := by
          linarith [neg_le_abs c, abs_nonneg a, Nat.cast_nonneg (α := ℝ) m]
        have hdm : 0 < d + 2 * (N : ℝ) + m := by
          linarith [neg_le_abs d, abs_nonneg b, Nat.cast_nonneg (α := ℝ) m]
        have ham : |a + (N : ℝ) + m| ≤ 2 * (c + (N : ℝ) + m) := by
          rw [abs_le]
          constructor <;> linarith [neg_le_abs a, le_abs_self a, neg_le_abs c,
            Nat.cast_nonneg (α := ℝ) m]
        have hbm : |b + (N : ℝ) + m| ≤ 2 * (d + 2 * (N : ℝ) + m) := by
          rw [abs_le]
          constructor <;> linarith [neg_le_abs b, le_abs_self b, neg_le_abs d,
            Nat.cast_nonneg (α := ℝ) m]
        have hstep_le : |(a + (N : ℝ) + m) * (b + (N : ℝ) + m) /
            ((c + (N : ℝ) + m) * (d + 2 * (N : ℝ) + m))| ≤ 4 := by
          rw [abs_div, abs_mul, abs_of_pos (mul_pos hcm hdm), div_le_iff₀ (mul_pos hcm hdm)]
          have hm12 := mul_le_mul ham hbm (abs_nonneg _) (by positivity)
          linarith
        have hrew : pochhammer (a + N) (m + 1) * pochhammer (b + N) (m + 1) /
            (pochhammer (c + N) (m + 1) * pochhammer (d + 2 * N) (m + 1)) =
            (pochhammer (a + N) m * pochhammer (b + N) m /
              (pochhammer (c + N) m * pochhammer (d + 2 * N) m)) *
              ((a + N + m) * (b + N + m) / ((c + N + m) * (d + 2 * N + m))) := by
          simp only [pochhammer_succ, div_eq_mul_inv, mul_inv]; ring
        rw [hrew, abs_mul, pow_succ]
        exact mul_le_mul ih hstep_le (abs_nonneg _) (by positivity)
    have hlim : Tendsto (fun N : ℕ ↦ (4 : ℝ) ^ k * |Cseq N|) atTop (𝓝 0) := by
      simpa only [mul_zero, abs_zero] using hC_zero.abs.const_mul ((4 : ℝ) ^ k)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (by
        filter_upwards [hrat_bdd] with N hN
        dsimp only [secondQuarterClassicalFbar, Cseq]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)) hlim
  have hF0_sum : Summable (fun k : ℕ ↦ secondQuarterClassicalFbar a b c d 0 k) := by
    refine (summable_abs_pochhammer_ratio hc hd hconv).of_abs.congr fun k ↦ ?_
    simp only [secondQuarterClassicalFbar, Nat.cast_zero, add_zero, mul_zero, pochhammer_zero,
      div_one, mul_one]
  have hG_lim : ∀ n : ℕ,
      Tendsto (fun k : ℕ ↦ secondQuarterClassicalGbar a b c d n k) atTop (𝓝 0) := by
    intro n
    have hcn_k : ∀ k : ℕ, c + n + k ≠ 0 := fun k ↦ by
      simpa [Nat.cast_add, add_assoc] using hc (n + k)
    have hdn_k : ∀ k : ℕ, d + 2 * (n : ℝ) + k ≠ 0 := fun k ↦ by
      have hk := hd (2 * n + k)
      intro h0
      apply hk
      push_cast
      linear_combination h0
    have hab_n : (a + n) + (b + n) + 1 < (c + n) + (d + 2 * (n : ℝ)) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsub_n : c + d - a - b - 1 + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp_zero := tendsto_pochhammer_ratio_zero (a := a + n) (b := b + n)
      hcn_k hdn_k (by linarith)
    have hp_lin := tendsto_add_one_mul_pochhammer_ratio_zero hcn_k hdn_k hab_n
    have hinv_zero : Tendsto (fun k : ℕ ↦
        ((d - a + n) * (d - b + n)) / (d + 2 * (n : ℝ) + k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    have htot := (((hp_lin.add (hp_zero.const_mul (c + (n : ℝ) - 2))).add
      (hinv_zero.mul hp_zero)).const_mul (Cseq n / (c + d - a - b - 1 + n)))
    simp only [mul_zero, add_zero] at htot
    refine htot.congr fun k ↦ ?_
    have hvk_ne : d + 2 * (n : ℝ) + k ≠ 0 := hdn_k k
    dsimp only [secondQuarterClassicalGbar, secondQuarterClassicalRbar,
      secondQuarterClassicalFbar, Cseq, secondQuarterCseq]
    rw [secondQuarterPolyAux_decomp]
    have hr_decomp : ((d + 2 * (n : ℝ) + k) * ((k : ℝ) + (c + n) - 1) +
        (d + 2 * (n : ℝ) - (a + n)) * (d + 2 * (n : ℝ) - (b + n))) /
        ((c + d - a - b - 1 + n) * (d + 2 * (n : ℝ) + k)) =
        (((k : ℝ) + 1) + (c + n - 2) +
          ((d - a + n) * (d - b + n)) / (d + 2 * (n : ℝ) + k)) /
          (c + d - a - b - 1 + n) := by
      field_simp [hsub_n, hvk_ne]
      ring
    rw [hr_decomp]
    generalize pochhammer (a + n) k * pochhammer (b + n) k /
      (pochhammer (c + n) k * pochhammer (d + 2 * n) k) = Pratio
    generalize pochhammer a n * pochhammer b n * pochhammer (d - a) n * pochhammer (d - b) n /
      (pochhammer c n * pochhammer d (2 * n) * pochhammer (c + d - a - b - 1) n) = Cn
    simp only [div_eq_mul_inv]
    ring
  let x₀ : ℝ := max (max (max (-a) (-b)) (max (2 - c) ((1 - d) / 2)))
    (max (3 * a - 4 * c + 4) (3 * b - 2 * d))
  let N₀ : ℕ := max 1 (Nat.ceil x₀)
  have hN₀_ge1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast le_max_left 1 (Nat.ceil x₀)
  have hN₀_x : x₀ ≤ N₀ := (Nat.le_ceil x₀).trans (by exact_mod_cast le_max_right 1 (Nat.ceil x₀))
  have hN₀_a : 0 ≤ a + N₀ := by
    have h := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN₀_x))
    linarith
  have hN₀_b : 0 ≤ b + N₀ := by
    have h := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN₀_x))
    linarith
  have hN₀_c : 2 ≤ c + N₀ := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN₀_x))
    linarith
  have hN₀_d : 1 ≤ d + 2 * (N₀ : ℝ) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN₀_x))
    linarith
  have hN₀_ac : 3 * (a + N₀) ≤ 4 * (c - 1 + N₀) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hN₀_x)
    linarith
  have hN₀_bd : 3 * (b + N₀) ≤ 2 * (d + 2 * (N₀ : ℝ)) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hN₀_x)
    linarith
  let M₀ : ℝ := 2 * |c| + 4 + (|d - a| + 1) * (|d - b| + 1)
  let B : ℕ → ℝ := fun n ↦ M₀ * (((n : ℝ) + 1) ^ 2 * |Cseq n|)
  have hB_sum : Summable B := hC_sum_poly.mul_left M₀
  have hdom : ∀ n ≥ N₀, ∀ k : ℕ, ‖secondQuarterClassicalGbar a b c d n k‖ ≤ B n := by
    intro n hn k
    have hn' : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    have han : 0 ≤ a + n := by linarith
    have hbn : 0 ≤ b + n := by linarith
    have hcn2 : 2 ≤ c + n := by linarith
    have hdn1 : 1 ≤ d + 2 * (n : ℝ) := by linarith
    have hsub1 : 1 ≤ c + d - a - b - 1 + (n : ℝ) := by linarith
    have hac_n : 3 * (a + n) ≤ 4 * (c - 1 + n) := by linarith
    have hbd_n : 3 * (b + n) ≤ 2 * (d + 2 * (n : ℝ)) := by linarith
    have hnn : ∀ j < k, 0 ≤ (a + (n : ℝ) + j) * (b + (n : ℝ) + j) := fun j _ ↦
      mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hstep_j : ∀ j < k, (a + (n : ℝ) + j) * (b + (n : ℝ) + j) ≤
        (c + (n : ℝ) - 1 + j) * (d + 2 * (n : ℝ) + j) := fun j _ ↦ by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hmul0 : 8 * ((a + (n : ℝ)) * (b + (n : ℝ))) ≤
          8 * ((c - 1 + (n : ℝ)) * (d + 2 * (n : ℝ))) := by
        have hp := mul_le_mul hac_n hbd_n (by linarith) (by linarith)
        nlinarith
      have hlin_j : 0 ≤ (c + d - a - b - 1 + (n : ℝ)) * (j : ℝ) := by positivity
      nlinarith
    obtain ⟨hrat_nn, hrat_le⟩ := pochhammer_ratio_le_div_add (u := c + n) (v := d + 2 * n)
      (by linarith) (by linarith) k hnn hstep_j
    have hrat_le1 : pochhammer (a + n) k * pochhammer (b + n) k /
        (pochhammer (c + n) k * pochhammer (d + 2 * n) k) ≤ 1 := by
      refine hrat_le.trans ?_
      rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrat_lin := add_one_mul_pochhammer_ratio_le (u := c + n) (v := d + 2 * n)
      (by linarith) (by linarith) k hnn hstep_j
    have hvk_ge1 : 1 ≤ d + 2 * (n : ℝ) + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hR_le : |secondQuarterClassicalRbar a b c d n k| ≤
        ((k : ℝ) + 1) + (c + n - 2) + |(d - a + n) * (d - b + n)| := by
      dsimp only [secondQuarterClassicalRbar]
      rw [secondQuarterPolyAux_decomp]
      have hsub_pos : 0 < c + d - a - b - 1 + (n : ℝ) := by linarith
      have hvk_pos : 0 < d + 2 * (n : ℝ) + k := by linarith
      have hk_nn : 0 ≤ ((k : ℝ) + 1) + (c + n - 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrew : ((d + 2 * (n : ℝ) + k) * ((k : ℝ) + (c + n) - 1) +
          (d + 2 * (n : ℝ) - (a + n)) * (d + 2 * (n : ℝ) - (b + n))) /
          ((c + d - a - b - 1 + n) * (d + 2 * (n : ℝ) + k)) =
          (((k : ℝ) + 1) + (c + n - 2) +
            ((d - a + n) * (d - b + n)) / (d + 2 * (n : ℝ) + k)) /
            (c + d - a - b - 1 + n) := by
        field_simp [hsub_pos.ne', hvk_pos.ne']
        ring
      rw [hrew, abs_div, abs_of_pos hsub_pos]
      refine (div_le_self (abs_nonneg _) hsub1).trans ?_
      have s1 := abs_add_le (((k : ℝ) + 1) + (c + n - 2))
        (((d - a + n) * (d - b + n)) / (d + 2 * (n : ℝ) + k))
      have s1a : |((k : ℝ) + 1) + (c + n - 2)| = ((k : ℝ) + 1) + (c + n - 2) :=
        abs_of_nonneg hk_nn
      have s1b : |((d - a + (n : ℝ)) * (d - b + n)) / (d + 2 * (n : ℝ) + k)| =
          |(d - a + (n : ℝ)) * (d - b + n)| / (d + 2 * (n : ℝ) + k) := by
        rw [abs_div, abs_of_pos hvk_pos]
      rw [s1a, s1b] at s1
      have s2 : |(d - a + (n : ℝ)) * (d - b + n)| / (d + 2 * (n : ℝ) + k) ≤
          |(d - a + (n : ℝ)) * (d - b + n)| := div_le_self (abs_nonneg _) hvk_ge1
      linarith
    have hprod_le : |secondQuarterClassicalRbar a b c d n k| *
        |pochhammer (a + n) k * pochhammer (b + n) k /
          (pochhammer (c + n) k * pochhammer (d + 2 * n) k)| ≤
        M₀ * ((n : ℝ) + 1) ^ 2 := by
      rw [abs_of_nonneg hrat_nn]
      have hm1 := mul_le_mul_of_nonneg_right hR_le hrat_nn
      have hm2 : (c + (n : ℝ) - 2 + |(d - a + n) * (d - b + n)|) *
          (pochhammer (a + n) k * pochhammer (b + n) k /
            (pochhammer (c + n) k * pochhammer (d + 2 * n) k)) ≤
          c + (n : ℝ) - 2 + |(d - a + n) * (d - b + n)| :=
        mul_le_of_le_one_right (by linarith [abs_nonneg ((d - a + n) * (d - b + n))]) hrat_le1
      have hn_abs : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
      have hda : |d - a + (n : ℝ)| ≤ (|d - a| + 1) * ((n : ℝ) + 1) := by
        have ht := abs_add_le (d - a) (n : ℝ)
        rw [hn_abs] at ht
        have hn_le : (n : ℝ) ≤ (|d - a| + 1) * n :=
          le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith [abs_nonneg (d - a)])
        linarith
      have hdb : |d - b + (n : ℝ)| ≤ (|d - b| + 1) * ((n : ℝ) + 1) := by
        have ht := abs_add_le (d - b) (n : ℝ)
        rw [hn_abs] at ht
        have hn_le : (n : ℝ) ≤ (|d - b| + 1) * n :=
          le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith [abs_nonneg (d - b)])
        linarith
      have hdab : |(d - a + (n : ℝ)) * (d - b + n)| ≤
          (|d - a| + 1) * (|d - b| + 1) * ((n : ℝ) + 1) ^ 2 := by
        rw [abs_mul]
        calc
          |d - a + (n : ℝ)| * |d - b + n|
              ≤ ((|d - a| + 1) * ((n : ℝ) + 1)) * ((|d - b| + 1) * ((n : ℝ) + 1)) :=
            mul_le_mul hda hdb (abs_nonneg _) (by positivity)
          _ = (|d - a| + 1) * (|d - b| + 1) * ((n : ℝ) + 1) ^ 2 := by ring
      have hcn_sq : 2 * (c + (n : ℝ)) - 2 ≤ (2 * |c| + 4) * ((n : ℝ) + 1) ^ 2 := by
        have hn1_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
          rw [sq]
          exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hlin_c : 2 * (c + (n : ℝ)) - 2 ≤ (2 * |c| + 4) * ((n : ℝ) + 1) := by
          have hn_le : 2 * (n : ℝ) ≤ (2 * |c| + 4) * n :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) (Nat.cast_nonneg n)
          linarith [le_abs_self c]
        exact hlin_c.trans (mul_le_mul_of_nonneg_left hn1_sq (by positivity))
      dsimp only [M₀]
      linarith
    dsimp only [secondQuarterClassicalGbar, secondQuarterClassicalFbar, B, Cseq, secondQuarterCseq]
    rw [Real.norm_eq_abs, abs_mul, abs_mul (pochhammer (a + n) k * pochhammer (b + n) k / _),
      ← mul_assoc]
    calc
      |secondQuarterClassicalRbar a b c d n k| *
          |pochhammer (a + n) k * pochhammer (b + n) k /
            (pochhammer (c + n) k * pochhammer (d + 2 * n) k)| *
          |pochhammer a n * pochhammer b n * pochhammer (d - a) n * pochhammer (d - b) n /
            (pochhammer c n * pochhammer d (2 * n) * pochhammer (c + d - a - b - 1) n)|
          ≤ (M₀ * ((n : ℝ) + 1) ^ 2) *
              |pochhammer a n * pochhammer b n * pochhammer (d - a) n * pochhammer (d - b) n /
                (pochhammer c n * pochhammer d (2 * n) * pochhammer (c + d - a - b - 1) n)| :=
        mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
      _ = _ := by ring
  obtain ⟨hcol_sum, hGK⟩ := tendsto_tsum_zero_of_eventually_dominated hG_lim hB_sum hdom
  have hwz := hasSum_wz_of_tendsto_zero (isWZPair_secondQuarterClassicalFbar hconv hc hd)
    hF0_sum hF_col hcol_sum hGK
  have hwz' : HasSum
      (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k))
      (∑' n : ℕ, secondQuarterClassicalGbar a b c d n 0) := by
    refine hwz.congr_fun fun k ↦ ?_
    simp only [secondQuarterClassicalFbar, Nat.cast_zero, add_zero, mul_zero, pochhammer_zero,
      div_one, mul_one]
  have hG0_sum : HasSum (fun n : ℕ ↦ secondQuarterClassicalGbar a b c d n 0)
      (∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) :=
    hwz'.tsum_eq ▸ (hcol_sum 0).hasSum
  refine (hG0_sum.mul_left (d * (c + d - a - b - 1))).congr_fun fun n ↦ Eq.symm ?_
  dsimp only [secondQuarterClassicalGbar, secondQuarterClassicalRbar,
    secondQuarterClassicalFbar, secondQuarterClassicalPoly, secondQuarterPolyAux]
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hsub0 : c + d - a - b - 1 ≠ 0 := by linarith
  have hcn_ne : pochhammer c n ≠ 0 := pochhammer_ne_zero fun j _ ↦ hc j
  have hd2n_ne : pochhammer d (2 * n) ≠ 0 := pochhammer_ne_zero fun j _ ↦ hd j
  have hdn0 : d + 2 * (n : ℝ) ≠ 0 := by simpa [Nat.cast_mul] using hd (2 * n)
  have hsub_n : c + d - a - b - 1 + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu_ne : pochhammer (c + d - a - b - 1) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hu1_ne : pochhammer (c + d - a - b) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hd_half1 : pochhammer ((d + 1) / 2) n ≠ 0 := by
    refine pochhammer_ne_zero fun j _ hj ↦ hd (2 * j + 1) ?_
    push_cast
    linear_combination 2 * hj
  have hd_half2 : pochhammer ((d + 2) / 2) n ≠ 0 := by
    refine pochhammer_ne_zero fun j _ hj ↦ hd (2 * j + 2) ?_
    push_cast
    linear_combination 2 * hj
  have hd_shift : pochhammer d (2 * n) * (d + 2 * (n : ℝ)) =
      d * (4 ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n) := by
    have h1 : pochhammer d (2 * n + 1) = pochhammer d (2 * n) * (d + 2 * (n : ℝ)) := by
      simpa [Nat.cast_mul] using pochhammer_succ d (2 * n)
    have h2 : pochhammer d (2 * n + 1) = d * pochhammer (d + 1) (2 * n) :=
      pochhammer_succ_left d (2 * n)
    have hdup := pochhammer_two_mul (d + 1) n
    rw [show (d + 1 + 1) / 2 = (d + 2) / 2 by ring] at hdup
    rw [← h1, h2, hdup]
  have hu_shift : pochhammer (c + d - a - b - 1) n * (c + d - a - b - 1 + (n : ℝ)) =
      (c + d - a - b - 1) * pochhammer (c + d - a - b) n := by
    have h1 := pochhammer_succ (c + d - a - b - 1) n
    have h2 := pochhammer_succ_left (c + d - a - b - 1) n
    rw [show c + d - a - b - 1 + 1 = c + d - a - b by ring] at h2
    exact h1.symm.trans h2
  simp only [Nat.cast_zero, add_zero, mul_zero, zero_pow two_ne_zero, zero_add, pochhammer_zero,
    div_one, one_mul]
  have hp0 : (d + 2 * (n : ℝ)) * (c + n + (d + 2 * (n : ℝ)) - (a + n) - (b + n) - 1) +
      (a + n) * (b + n) =
      (d + 2 * (n : ℝ)) * (c + d - a - b - 1 + n) + (a + n) * (b + n) := by ring
  rw [hp0]
  generalize pochhammer a n * pochhammer b n * pochhammer (d - a) n * pochhammer (d - b) n = Pnum
  generalize (d + 2 * (n : ℝ)) * (c + d - a - b - 1 + n) + (a + n) * (b + n) = Ppoly
  calc
    d * (c + d - a - b - 1) *
        (Ppoly / ((c + d - a - b - 1 + (n : ℝ)) * (d + 2 * (n : ℝ))) *
          (Pnum / (pochhammer c n * pochhammer d (2 * n) *
            pochhammer (c + d - a - b - 1) n)))
        = d * (c + d - a - b - 1) * Pnum * Ppoly /
            (pochhammer c n * (pochhammer d (2 * n) * (d + 2 * (n : ℝ))) *
              (pochhammer (c + d - a - b - 1) n * (c + d - a - b - 1 + (n : ℝ)))) := by
          field_simp [hcn_ne, hd2n_ne, hu_ne, hdn0, hsub_n]
    _ = d * (c + d - a - b - 1) * Pnum * Ppoly /
          (pochhammer c n *
            (d * (4 ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n)) *
            ((c + d - a - b - 1) * pochhammer (c + d - a - b) n)) := by
          rw [hd_shift, hu_shift]
    _ = (1 / 4 : ℝ) ^ n *
          (Pnum / (pochhammer c n * pochhammer ((d + 1) / 2) n *
            pochhammer ((d + 2) / 2) n * pochhammer (c + d - a - b) n)) * Ppoly := by
          rw [one_div, inv_pow]
          field_simp [hd0, hsub0, hcn_ne, hd_half1, hd_half2, hu1_ne]

end TheoremSecondQuarterClassical

/-! ### Part 2: Section 4.3 Examples 24--34 Classical Ramanujan-Type Evaluations -/

section SecondQuarterClassicalExamples

private lemma pochhammer_ratio_succ_step' {a : ℝ} (ha0 : a ≠ 0) (ha : ∀ j : ℕ, a + 1 + j ≠ 0)
    (n : ℕ) :
    pochhammer a n / pochhammer (a + 1) n = a / (a + n) := by
  have hden : pochhammer (a + 1) n ≠ 0 := pochhammer_ne_zero fun j _ ↦ ha j
  have han : a + n ≠ 0 := by
    cases n with
    | zero => simpa using ha0
    | succ m => simpa [Nat.cast_succ, add_assoc, add_comm, add_left_comm] using ha m
  rw [div_eq_div_iff hden han]
  exact (pochhammer_succ a n).symm.trans (pochhammer_succ_left a n)

private lemma secondQuarter_classical_cancel_step
    (a b c d da db d1 d2 cdab cdab1 p₀ p₁ k₀ scale S V : ℝ)
    {Pnum3 Pden3 L : ℕ → ℝ}
    (hcond : a + b + 1 < c + d ∧ 0 < c ∧ 0 < d ∧ 0 < cdab ∧ 0 < p₀ ∧ 0 < k₀ ∧
      p₀ * k₀ = 1 ∧ p₀ + 1 = p₁ ∧ scale ≠ 0 ∧ d - a = da ∧ d - b = db ∧
      (d + 1) / 2 = d1 ∧ (d + 2) / 2 = d2 ∧ c + d - a - b = cdab ∧
      c + d - a - b - 1 = cdab1)
    (hsum : HasSum (fun k : ℕ ↦ pochhammer a k * pochhammer b k /
      (pochhammer c k * pochhammer d k)) S)
    (hval : scale * (d * cdab1 * S) = V)
    (hnum : ∀ n : ℕ, pochhammer a n * pochhammer b n * pochhammer da n * pochhammer db n =
      Pnum3 n * pochhammer p₀ n)
    (hden : ∀ n : ℕ, pochhammer c n * pochhammer d1 n * pochhammer d2 n * pochhammer cdab n =
      Pden3 n * pochhammer p₁ n)
    (hpoly : ∀ n : ℕ, secondQuarterClassicalPoly a b c d n =
      (k₀ * (n : ℝ) + 1) * L n / scale) :
    HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * (Pnum3 n / Pden3 n) * L n) V := by
  rcases hcond with ⟨hconv, hc, hd, hcdab_pos, hp₀, hk₀, hpk, hp₁, hscale, hda, hdb,
    hd1, hd2, hcdab, hcdab1⟩
  subst hda hdb hd1 hd2 hcdab hcdab1 hp₁ hval
  have hcl := theoremsecondquarter_classical hconv (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hsum.tsum_eq] at hcl
  refine (hcl.mul_left scale).congr_fun fun n ↦ ?_
  have hden_pos : 0 < pochhammer c n * pochhammer ((d + 1) / 2) n *
      pochhammer ((d + 2) / 2) n * pochhammer (c + d - a - b) n :=
    mul_pos (mul_pos (mul_pos (pochhammer_pos hc n) (pochhammer_pos (by linarith) n))
      (pochhammer_pos (by linarith) n)) (pochhammer_pos hcdab_pos n)
  have hden_eq := hden n
  have hden_ne : Pden3 n * pochhammer (p₀ + 1) n ≠ 0 := hden_eq ▸ hden_pos.ne'
  have hpden3_ne : Pden3 n ≠ 0 := left_ne_zero_of_mul hden_ne
  have hp1_ne : pochhammer (p₀ + 1) n ≠ 0 := right_ne_zero_of_mul hden_ne
  have hkn1 : k₀ * (n : ℝ) + 1 ≠ 0 := by positivity
  have hrat : pochhammer p₀ n / pochhammer (p₀ + 1) n = 1 / (k₀ * (n : ℝ) + 1) := by
    rw [pochhammer_ratio_succ_step' hp₀.ne' (fun j ↦ by positivity) n,
      div_eq_div_iff (by positivity) hkn1, one_mul]
    calc
      p₀ * (k₀ * (n : ℝ) + 1) = (p₀ * k₀) * (n : ℝ) + p₀ := by ring
      _ = 1 * (n : ℝ) + p₀ := by rw [hpk]
      _ = p₀ + (n : ℝ) := by ring
  rw [hnum n, hden_eq, hpoly n,
    show Pnum3 n * pochhammer p₀ n / (Pden3 n * pochhammer (p₀ + 1) n) =
      (Pnum3 n / Pden3 n) * (pochhammer p₀ n / pochhammer (p₀ + 1) n) by
      field_simp [hpden3_ne, hp1_ne],
    hrat]
  field_simp [hscale, hkn1]

private lemma two_rpow_neg_third :
    (2 : ℝ) ^ (-1 / 3 : ℝ) = 1 / (2 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div]

/-- **Section 4.3 Example 24**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (1 / 4) n * pochhammer (1 / 2) n ^ 2 /`
` (pochhammer (7 / 8) n * pochhammer 1 n * pochhammer (11 / 8) n)) * (3 * n + 1))`
`(3 * √2 / 4)`. -/
theorem ramanujan_type_ex24_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 4 : ℝ) n * pochhammer (1 / 2 : ℝ) n ^ 2 /
          (pochhammer (7 / 8 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (11 / 8 : ℝ) n)) *
        (3 * (n : ℝ) + 1))
      (3 * Real.sqrt 2 / 4) := by
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 4) (b := 1 / 4) (d := 3 / 4)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (3 / 4) * Real.Gamma (3 / 4 - 1 / 4 - 1 / 4) /
      (Real.Gamma (3 / 4 - 1 / 4) * Real.Gamma (3 / 4 - 1 / 4)) = Real.sqrt 2 := by
    rw [show (3 / 4 : ℝ) - 1 / 4 - 1 / 4 = 1 / 4 by norm_num,
      show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num, gamma_three_quarters, Real.Gamma_one_half_eq,
      Real.mul_self_sqrt Real.pi_pos.le]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG4, Real.pi_ne_zero]
  rw [hgauss_val] at hgauss
  exact secondQuarter_classical_cancel_step (1 / 4) (1 / 4) 1 (3 / 4)
    (1 / 2) (1 / 2) (7 / 8) (11 / 8) (5 / 4) (1 / 4) (1 / 4) (5 / 4) 4 4
    (Real.sqrt 2) (3 * Real.sqrt 2 / 4) (by norm_num) hgauss (by ring)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 25**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (-1 / 2) n * pochhammer (1 / 6) n *`
` pochhammer (5 / 6) n / (pochhammer (2 / 3) n * pochhammer 1 n * pochhammer (5 / 3) n))`
` * (18 * n + 5)) (8 * √3 / 3)`. -/
theorem ramanujan_type_ex25_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (-1 / 2 : ℝ) n * pochhammer (1 / 6 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          (pochhammer (2 / 3 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        (18 * (n : ℝ) + 5))
      (8 * Real.sqrt 3 / 3) := by
  have hgauss := hasSum_gauss_hypergeom (a := -1 / 2) (b := 1 / 6) (d := 1 / 3)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (1 / 3) * Real.Gamma (1 / 3 - (-1 / 2) - 1 / 6) /
      (Real.Gamma (1 / 3 - (-1 / 2)) * Real.Gamma (1 / 3 - 1 / 6)) = Real.sqrt 3 / 3 := by
    rw [show (1 / 3 : ℝ) - (-1 / 2) - 1 / 6 = 2 / 3 by norm_num,
      show (1 / 3 : ℝ) - (-1 / 2) = 5 / 6 by norm_num,
      show (1 / 3 : ℝ) - 1 / 6 = 1 / 6 by norm_num, gamma_two_thirds, gamma_five_sixths]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG6 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hG3, hG6, hs3, Real.pi_ne_zero]
    rw [Real.sq_sqrt (by norm_num)]
  rw [hgauss_val] at hgauss
  exact secondQuarter_classical_cancel_step (-1 / 2) (1 / 6) 1 (1 / 3)
    (5 / 6) (1 / 6) (2 / 3) (7 / 6) (5 / 3) (2 / 3) (1 / 6) (7 / 6) 6 36
    (Real.sqrt 3 / 3) (8 * Real.sqrt 3 / 3) (by norm_num) hgauss (by ring)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 26**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (1 / 3) n * pochhammer (1 / 2) n *`
` pochhammer (2 / 3) n / (pochhammer (11 / 12) n * pochhammer 1 n * pochhammer (17 / 12) n))`
` * (9 * n + 4)) (5 * √3 / 2)`. -/
theorem ramanujan_type_ex26_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 3 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (2 / 3 : ℝ) n /
          (pochhammer (11 / 12 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (17 / 12 : ℝ) n)) *
        (9 * (n : ℝ) + 4))
      (5 * Real.sqrt 3 / 2) := by
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 6) (b := 1 / 2) (d := 5 / 6)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (5 / 6) * Real.Gamma (5 / 6 - 1 / 6 - 1 / 2) /
      (Real.Gamma (5 / 6 - 1 / 6) * Real.Gamma (5 / 6 - 1 / 2)) = Real.sqrt 3 := by
    rw [show (5 / 6 : ℝ) - 1 / 6 - 1 / 2 = 1 / 6 by norm_num,
      show (5 / 6 : ℝ) - 1 / 6 = 2 / 3 by norm_num,
      show (5 / 6 : ℝ) - 1 / 2 = 1 / 3 by norm_num, gamma_five_sixths, gamma_two_thirds]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG6 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hG3, hG6, hs3, Real.pi_ne_zero]
  rw [hgauss_val] at hgauss
  exact secondQuarter_classical_cancel_step (1 / 6) (1 / 2) 1 (5 / 6)
    (2 / 3) (1 / 3) (11 / 12) (17 / 12) (7 / 6) (1 / 6) (1 / 6) (7 / 6) 6 18
    (Real.sqrt 3) (5 * Real.sqrt 3 / 2) (by norm_num) hgauss (by ring)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

private lemma gauss_val_third_five_sixths_three_halves :
    Real.Gamma (3 / 2) * Real.Gamma (3 / 2 - 1 / 3 - 5 / 6) /
      (Real.Gamma (3 / 2 - 1 / 3) * Real.Gamma (3 / 2 - 5 / 6)) =
      (3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [show (3 / 2 : ℝ) - 1 / 3 - 5 / 6 = 1 / 3 by norm_num,
    show (3 / 2 : ℝ) - 1 / 3 = 7 / 6 by norm_num,
    show (3 / 2 : ℝ) - 5 / 6 = 2 / 3 by norm_num,
    show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves, gamma_two_thirds, gamma_one_sixth_eq_gamma_one_third, two_rpow_neg_third]
  have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have ht : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hG3, hs3, hspi, Real.pi_ne_zero, ht]
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

/-- **Section 4.3 Example 27**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (2 / 3) n * pochhammer (5 / 6) n *`
` pochhammer (7 / 6) n / (pochhammer 1 n * pochhammer (5 / 4) n * pochhammer (7 / 4) n))`
` * (9 * n + 7)) (27 * 2 ^ (1 / 3) / 4)`. -/
theorem ramanujan_type_ex27_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (2 / 3 : ℝ) n * pochhammer (5 / 6 : ℝ) n * pochhammer (7 / 6 : ℝ) n /
          (pochhammer (1 : ℝ) n * pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (9 * (n : ℝ) + 7))
      (27 * (2 : ℝ) ^ (1 / 3 : ℝ) / 4) := by
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 3) (b := 5 / 6) (d := 3 / 2)
    (fun m ↦ by positivity) (by norm_num)
  rw [gauss_val_third_five_sixths_three_halves] at hgauss
  exact secondQuarter_classical_cancel_step (1 / 3) (5 / 6) 1 (3 / 2)
    (7 / 6) (2 / 3) (5 / 4) (7 / 4) (4 / 3) (1 / 3) (1 / 3) (4 / 3) 3 9
    ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) (27 * (2 : ℝ) ^ (1 / 3 : ℝ) / 4)
    (by norm_num) hgauss (by ring)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 28**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (1 / 6) n * pochhammer (2 / 3) n *`
` pochhammer (5 / 6) n / (pochhammer 1 n * pochhammer (3 / 2) n ^ 2)) * (18 * n + 11))`
`(9 * 2 ^ (1 / 3))`. -/
theorem ramanujan_type_ex28_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 6 : ℝ) n * pochhammer (2 / 3 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n ^ 2)) *
        (18 * (n : ℝ) + 11))
      (9 * (2 : ℝ) ^ (1 / 3 : ℝ)) := by
  have hgauss := hasSum_gauss_hypergeom_symm (a := 1 / 3) (b := 5 / 6) (c := 3 / 2)
    (fun m ↦ by positivity) (by norm_num)
  rw [gauss_val_third_five_sixths_three_halves] at hgauss
  exact secondQuarter_classical_cancel_step (1 / 3) (5 / 6) (3 / 2) 1
    (2 / 3) (1 / 6) 1 (3 / 2) (4 / 3) (1 / 3) (1 / 3) (4 / 3) 3 18
    ((3 / 2 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) (9 * (2 : ℝ) ^ (1 / 3 : ℝ))
    (by norm_num) hgauss (by ring)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 29**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (1 / 6) n * pochhammer (1 / 2) n *`
` pochhammer (2 / 3) n / (pochhammer (11 / 12) n * pochhammer 1 n * pochhammer (17 / 12) n))`
` * (3 * n + 1)) (5 * 2 ^ (1 / 3) / 6)`. -/
theorem ramanujan_type_ex29_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 6 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (2 / 3 : ℝ) n /
          (pochhammer (11 / 12 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (17 / 12 : ℝ) n)) *
        (3 * (n : ℝ) + 1))
      (5 * (2 : ℝ) ^ (1 / 3 : ℝ) / 6) := by
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 6) (b := 1 / 3) (d := 5 / 6)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (5 / 6) * Real.Gamma (5 / 6 - 1 / 6 - 1 / 3) /
      (Real.Gamma (5 / 6 - 1 / 6) * Real.Gamma (5 / 6 - 1 / 3)) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (5 / 6 : ℝ) - 1 / 6 - 1 / 3 = 1 / 3 by norm_num,
      show (5 / 6 : ℝ) - 1 / 6 = 2 / 3 by norm_num,
      show (5 / 6 : ℝ) - 1 / 3 = 1 / 2 by norm_num,
      gamma_five_sixths_eq_gamma_one_third, gamma_two_thirds, Real.Gamma_one_half_eq]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2]
    field_simp [hG3, hs3, hspi, Real.pi_ne_zero]
  rw [hgauss_val] at hgauss
  exact secondQuarter_classical_cancel_step (1 / 6) (1 / 3) 1 (5 / 6)
    (2 / 3) (1 / 2) (11 / 12) (17 / 12) (4 / 3) (1 / 3) (1 / 3) (4 / 3) 3 3
    ((2 : ℝ) ^ (1 / 3 : ℝ)) (5 * (2 : ℝ) ^ (1 / 3 : ℝ) / 6)
    (by norm_num) hgauss (by ring)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 30**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (-1 / 2) n * pochhammer (1 / 2) n *`
` pochhammer (3 / 2) n / (pochhammer (3 / 4) n * pochhammer 1 n * pochhammer (7 / 4) n))`
` * (3 * n + 1)) (12 * π ^ 2 / Γ(1 / 4) ^ 4)`. -/
theorem ramanujan_type_ex30_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (-1 / 2 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
          (pochhammer (3 / 4 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (3 * (n : ℝ) + 1))
      (12 * Real.pi ^ 2 / Real.Gamma (1 / 4) ^ 4) := by
  have hgauss := hasSum_gauss_hypergeom_symm (a := 1 / 2) (b := -1 / 2) (c := 3 / 4)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (3 / 4) * Real.Gamma (3 / 4 - 1 / 2 - (-1 / 2)) /
      (Real.Gamma (3 / 4 - 1 / 2) * Real.Gamma (3 / 4 - (-1 / 2))) =
      8 * Real.pi ^ 2 / Real.Gamma (1 / 4) ^ 4 := by
    rw [show (3 / 4 : ℝ) - 1 / 2 - (-1 / 2) = 3 / 4 by norm_num,
      show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
      show (3 / 4 : ℝ) - (-1 / 2) = 1 / 4 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), gamma_three_quarters]
    have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG4]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [hgauss_val] at hgauss
  exact secondQuarter_classical_cancel_step (1 / 2) (-1 / 2) (3 / 4) 1
    (1 / 2) (3 / 2) 1 (3 / 2) (7 / 4) (3 / 4) (1 / 2) (3 / 2) 2 2
    (8 * Real.pi ^ 2 / Real.Gamma (1 / 4) ^ 4) (12 * Real.pi ^ 2 / Real.Gamma (1 / 4) ^ 4)
    (by norm_num) hgauss (by ring)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 31**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (-1 / 2) n * pochhammer (1 / 2) n *`
` pochhammer (3 / 2) n / (pochhammer (5 / 6) n * pochhammer 1 n * pochhammer (11 / 6) n))`
` * (18 * n + 7)) (5 * 2 ^ (11 / 3) * π ^ 3 / Γ(1 / 3) ^ 6)`. -/
theorem ramanujan_type_ex31_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (-1 / 2 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
          (pochhammer (5 / 6 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (11 / 6 : ℝ) n)) *
        (18 * (n : ℝ) + 7))
      (5 * (2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3 / Real.Gamma (1 / 3) ^ 6) := by
  have hgauss := hasSum_gauss_hypergeom_symm (a := 1 / 2) (b := -1 / 2) (c := 5 / 6)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (5 / 6) * Real.Gamma (5 / 6 - 1 / 2 - (-1 / 2)) /
      (Real.Gamma (5 / 6 - 1 / 2) * Real.Gamma (5 / 6 - (-1 / 2))) =
      (2 : ℝ) ^ (8 / 3 : ℝ) * Real.pi ^ 3 / Real.Gamma (1 / 3) ^ 6 := by
    have h2_83 : (2 : ℝ) ^ (8 / 3 : ℝ) = ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [show (5 / 6 : ℝ) - 1 / 2 - (-1 / 2) = 5 / 6 by norm_num,
      show (5 / 6 : ℝ) - 1 / 2 = 1 / 3 by norm_num,
      show (5 / 6 : ℝ) - (-1 / 2) = 1 / 3 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), gamma_five_sixths_eq_gamma_one_third, h2_83]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hG3, hs3]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hgauss_val] at hgauss
  have hval : (12 : ℝ) * ((1 : ℝ) * (5 / 6) *
      ((2 : ℝ) ^ (8 / 3 : ℝ) * Real.pi ^ 3 / Real.Gamma (1 / 3) ^ 6)) =
      5 * (2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3 / Real.Gamma (1 / 3) ^ 6 := by
    have h2 : (2 : ℝ) ^ (11 / 3 : ℝ) = 2 * (2 : ℝ) ^ (8 / 3 : ℝ) := by
      rw [show (11 / 3 : ℝ) = 1 + 8 / 3 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2]; ring
  exact secondQuarter_classical_cancel_step (1 / 2) (-1 / 2) (5 / 6) 1
    (1 / 2) (3 / 2) 1 (3 / 2) (11 / 6) (5 / 6) (1 / 2) (3 / 2) 2 12
    ((2 : ℝ) ^ (8 / 3 : ℝ) * Real.pi ^ 3 / Real.Gamma (1 / 3) ^ 6)
    (5 * (2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3 / Real.Gamma (1 / 3) ^ 6)
    (by norm_num) hgauss hval
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 32**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (1 / 6) n * pochhammer (1 / 2) n *`
` pochhammer (5 / 6) n / (pochhammer 1 n * pochhammer (5 / 3) n * pochhammer 2 n))`
` * (18 * n + 13)) (2 ^ (19 / 3) * π / Γ(1 / 3) ^ 3)`. -/
theorem ramanujan_type_ex32_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 6 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          (pochhammer (1 : ℝ) n * pochhammer (5 / 3 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (18 * (n : ℝ) + 13))
      ((2 : ℝ) ^ (19 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3) := by
  have hgauss := hasSum_gauss_hypergeom_symm (a := 1 / 2) (b := 5 / 6) (c := 2)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma 2 * Real.Gamma (2 - 1 / 2 - 5 / 6) /
      (Real.Gamma (2 - 1 / 2) * Real.Gamma (2 - 5 / 6)) =
      (2 : ℝ) ^ (10 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3 := by
    have h2_10 : (2 : ℝ) ^ (10 / 3 : ℝ) = 8 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (10 / 3 : ℝ) = 3 + 1 / 3 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [show (2 : ℝ) - 1 / 2 - 5 / 6 = 2 / 3 by norm_num,
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      show (2 : ℝ) - 5 / 6 = 1 / 6 + 1 by norm_num,
      Real.Gamma_two, Real.Gamma_add_one (by norm_num),
      gamma_two_thirds, gamma_three_halves, gamma_one_sixth_eq_gamma_one_third,
      two_rpow_neg_third, h2_10]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have ht : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hG3, hs3, hspi, ht]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [hgauss_val] at hgauss
  have hval : (12 : ℝ) * ((1 : ℝ) * (2 / 3) *
      ((2 : ℝ) ^ (10 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3)) =
      (2 : ℝ) ^ (19 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3 := by
    have h2 : (2 : ℝ) ^ (19 / 3 : ℝ) = 8 * (2 : ℝ) ^ (10 / 3 : ℝ) := by
      rw [show (19 / 3 : ℝ) = 3 + 10 / 3 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [h2]; ring
  exact secondQuarter_classical_cancel_step (1 / 2) (5 / 6) 2 1
    (1 / 2) (1 / 6) 1 (3 / 2) (5 / 3) (2 / 3) (1 / 2) (3 / 2) 2 12
    ((2 : ℝ) ^ (10 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3)
    ((2 : ℝ) ^ (19 / 3 : ℝ) * Real.pi / Real.Gamma (1 / 3) ^ 3)
    (by norm_num) hgauss hval
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 33**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (-1 / 2) n * pochhammer (1 / 2) n *`
` pochhammer (3 / 2) n / (pochhammer (1 / 3) n * pochhammer 1 n * pochhammer (4 / 3) n))`
` * (18 * n + 1)) (-Γ(1 / 3) ^ 6 / (2 ^ (5 / 3) * π ^ 3))`. -/
theorem ramanujan_type_ex33_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (-1 / 2 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (3 / 2 : ℝ) n /
          (pochhammer (1 / 3 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (4 / 3 : ℝ) n)) *
        (18 * (n : ℝ) + 1))
      (-Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (5 / 3 : ℝ) * Real.pi ^ 3)) := by
  have hgauss := hasSum_gauss_hypergeom_symm (a := -1 / 2) (b := 1 / 2) (c := 1 / 3)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (1 / 3) * Real.Gamma (1 / 3 - (-1 / 2) - 1 / 2) /
      (Real.Gamma (1 / 3 - (-1 / 2)) * Real.Gamma (1 / 3 - 1 / 2)) =
      -Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3) := by
    have hGm : Real.Gamma (-1 / 6) = -6 * Real.Gamma (5 / 6) := by
      have hg := Real.Gamma_add_one (show (-1 / 6 : ℝ) ≠ 0 by norm_num)
      rw [show (-1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at hg
      linarith
    have h2_11 : (2 : ℝ) ^ (11 / 3 : ℝ) = 2 * ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (11 / 3 : ℝ) = 1 + 4 / 3 * (2 : ℕ) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [show (1 / 3 : ℝ) - (-1 / 2) - 1 / 2 = 1 / 3 by norm_num,
      show (1 / 3 : ℝ) - (-1 / 2) = 5 / 6 by norm_num,
      show (1 / 3 : ℝ) - 1 / 2 = -1 / 6 by norm_num,
      hGm, gamma_five_sixths_eq_gamma_one_third, h2_11]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2a : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hG3, hs3, hspi, Real.pi_ne_zero, h2a]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hgauss_val] at hgauss
  have hval : (12 : ℝ) * ((1 : ℝ) * (1 / 3) *
      (-Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3))) =
      -Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (5 / 3 : ℝ) * Real.pi ^ 3) := by
    have h2 : (2 : ℝ) ^ (11 / 3 : ℝ) = 4 * (2 : ℝ) ^ (5 / 3 : ℝ) := by
      rw [show (11 / 3 : ℝ) = 2 + 5 / 3 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [h2, show 4 * (2 : ℝ) ^ (5 / 3 : ℝ) * Real.pi ^ 3 =
      4 * ((2 : ℝ) ^ (5 / 3 : ℝ) * Real.pi ^ 3) by ring, ← div_div]
    ring
  exact secondQuarter_classical_cancel_step (-1 / 2) (1 / 2) (1 / 3) 1
    (3 / 2) (1 / 2) 1 (3 / 2) (4 / 3) (1 / 3) (1 / 2) (3 / 2) 2 12
    (-Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3))
    (-Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (5 / 3 : ℝ) * Real.pi ^ 3))
    (by norm_num) hgauss hval
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

/-- **Section 4.3 Example 34**:
`HasSum (fun n ↦ (1 / 4) ^ n * (pochhammer (-1 / 2) n * pochhammer (-1 / 6) n *`
` pochhammer (2 / 3) n / (pochhammer (7 / 12) n * pochhammer 1 n * pochhammer (13 / 12) n))`
` * (9 * n - 1)) (-√3 * Γ(1 / 3) ^ 6 / (2 ^ (14 / 3) * π ^ 3))`. -/
theorem ramanujan_type_ex34_sum :
    HasSum (fun n : ℕ ↦
      (1 / 4 : ℝ) ^ n *
        (pochhammer (-1 / 2 : ℝ) n * pochhammer (-1 / 6 : ℝ) n * pochhammer (2 / 3 : ℝ) n /
          (pochhammer (7 / 12 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (13 / 12 : ℝ) n)) *
        (9 * (n : ℝ) - 1))
      (-Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.pi ^ 3)) := by
  have hgauss := hasSum_gauss_hypergeom (a := -1 / 2) (b := 1 / 3) (d := 1 / 6)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (1 / 6) * Real.Gamma (1 / 6 - (-1 / 2) - 1 / 3) /
      (Real.Gamma (1 / 6 - (-1 / 2)) * Real.Gamma (1 / 6 - 1 / 3)) =
      -Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3) := by
    have hGm : Real.Gamma (-1 / 6) = -12 * Real.pi / Real.Gamma (1 / 6) := by
      have hg := Real.Gamma_add_one (show (-1 / 6 : ℝ) ≠ 0 by norm_num)
      rw [show (-1 / 6 : ℝ) + 1 = 5 / 6 by norm_num, gamma_five_sixths] at hg
      have hG6 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      rw [div_eq_iff hG6] at hg
      rw [eq_div_iff hG6]
      linarith
    have h2_11 : (2 : ℝ) ^ (11 / 3 : ℝ) = 8 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (11 / 3 : ℝ) = 3 + 1 / 3 * (2 : ℕ) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [show (1 / 6 : ℝ) - (-1 / 2) - 1 / 3 = 1 / 3 by norm_num,
      show (1 / 6 : ℝ) - (-1 / 2) = 2 / 3 by norm_num,
      show (1 / 6 : ℝ) - 1 / 3 = -1 / 6 by norm_num,
      hGm, gamma_two_thirds, gamma_one_sixth_eq_gamma_one_third, two_rpow_neg_third, h2_11]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have ht : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hG3, hs3, hspi, Real.pi_ne_zero, ht]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hgauss_val] at hgauss
  have hval : (9 : ℝ) * ((1 / 6 : ℝ) * (1 / 3) *
      (-Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3))) =
      -Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.pi ^ 3) := by
    have h2 : (2 : ℝ) ^ (14 / 3 : ℝ) = 2 * (2 : ℝ) ^ (11 / 3 : ℝ) := by
      rw [show (14 / 3 : ℝ) = 1 + 11 / 3 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2, show 2 * (2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3 =
      2 * ((2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3) by ring, ← div_div]
    ring
  exact secondQuarter_classical_cancel_step (-1 / 2) (1 / 3) 1 (1 / 6)
    (2 / 3) (-1 / 6) (7 / 12) (13 / 12) (4 / 3) (1 / 3) (1 / 3) (4 / 3) 3 9
    (-Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (11 / 3 : ℝ) * Real.pi ^ 3))
    (-Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6 / ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.pi ^ 3))
    (by norm_num) hgauss hval
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun _ ↦ by dsimp only [secondQuarterClassicalPoly]; ring)

end SecondQuarterClassicalExamples

end Papers.arxiv_2602_14314
