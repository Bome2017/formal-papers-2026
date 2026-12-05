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
public import Papers.arxiv_2602_14314.HypergeometricSums

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Classical `q → 1` `-1/4` WZ Theorem, BBP Formula, and Examples 9--10 (Sections 3.5 & 4.2)

This module proves in Lean with standard Lean axioms the classical (`q → 1`) WZ theorem
underlying Section 4.2 of John M. Campbell's paper *"The construction of $q$-analogues via
$_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`), together with the
Section 3.5 Adamchik--Wagon BBP-type series for `π` and Examples 9--10 of Section 4.2
(Examples 11--22 are proved in `Papers/arxiv_2602_14314/NegQuarterRateExamplesClassical.lean`):

1. **General classical `-1/4` WZ identity**: `theoremnegquart_classical` for arbitrary real
   parameters `a + b + 1 < c + d` with non-pole denominators `c + m ≠ 0`, `d + m ≠ 0`.
2. **Section 3.5 BBP-type evaluation and Section 4.2 Examples 9--10**:
   - `adamchik_wagon_bbp_sum` (Section 3.5: Adamchik--Wagon BBP-type formula for `π`).
   - `chu_zhang_ex85_sum` (Example 9: `18 G`).
   - `chu_ex10_sum` (Example 10: `2 π^2 / 3`).

## Main declarations

* `Papers.arxiv_2602_14314.negQuarterClassicalPoly`,
  `Papers.arxiv_2602_14314.theoremnegquart_classical`.
* `Papers.arxiv_2602_14314.adamchik_wagon_bbp_sum`,
  `Papers.arxiv_2602_14314.chu_zhang_ex85_sum`,
  `Papers.arxiv_2602_14314.chu_ex10_sum`.

## Source correspondence

* `qaccelerateV238.tex`:
  - Section 3.5 (Adamchik--Wagon BBP-type formula): `adamchik_wagon_bbp_sum`.
  - `\label{theoremnegquart}`, `\label{inputnegquart}` (classical `q → 1` limit):
    `negQuarterClassicalPoly`, `theoremnegquart_classical`.
  - Section 4.2 Examples 9--10:
    `chu_zhang_ex85_sum`, `chu_ex10_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Classical `q → 1` WZ Theorem for Convergence Rate `-1/4` -/

private noncomputable def negQuarterPolyAux (x y u v k : ℝ) : ℝ :=
  (-v ^ 2 + v ^ 3 - u * v + 2 * u * v ^ 2 + u ^ 2 * v + y * v - y * v ^ 2 -
    2 * y * u * v + x * v - 2 * x * v ^ 2 - 2 * x * u * v + 2 * x * y * v +
    x * y * u + x ^ 2 * v - x ^ 2 * y) +
  (-v + 2 * v ^ 2 - u + 2 * u * v + u ^ 2 + y - 2 * y * v - y * u +
    x - 2 * x * v - x * u + x * y) * k +
  (v + u - y - x) * k ^ 2

private lemma negQuarterPolyAux_wz_alg (x y u v k : ℝ) :
    -(v - x) * (v - x + 1) * (u - x) * (v - y) * (y + k) -
        (u + v - x - y - 1) * (u + v - x - y) * (u + k) * (v + k) * (v + 1 + k) =
      negQuarterPolyAux x y u v (k + 1) * (x + k) * (y + k) -
        negQuarterPolyAux x y u v k * (u + k) * (v + 1 + k) := by
  dsimp only [negQuarterPolyAux]
  ring

/-- Classical `q → 1` WZ polynomial factor for Theorem 2 (convergence rate `-1 / 4`). -/
noncomputable def negQuarterClassicalPoly (a b c d : ℝ) (n : ℕ) : ℝ :=
  -(d + 2 * n) ^ 2 + (d + 2 * n) ^ 3 - (c + n) * (d + 2 * n) +
    2 * (c + n) * (d + 2 * n) ^ 2 + (c + n) ^ 2 * (d + 2 * n) +
    (b + n) * (d + 2 * n) - (b + n) * (d + 2 * n) ^ 2 -
    2 * (b + n) * (c + n) * (d + 2 * n) + a * (d + 2 * n) -
    2 * a * (d + 2 * n) ^ 2 - 2 * a * (c + n) * (d + 2 * n) +
    2 * a * (b + n) * (d + 2 * n) + a * (b + n) * (c + n) +
    a ^ 2 * (d + 2 * n) - a ^ 2 * (b + n)

theorem negQuarterClassicalPoly_def (a b c d : ℝ) :
    negQuarterClassicalPoly a b c d = fun n : ℕ ↦
      -(d + 2 * n) ^ 2 + (d + 2 * n) ^ 3 - (c + n) * (d + 2 * n) +
        2 * (c + n) * (d + 2 * n) ^ 2 + (c + n) ^ 2 * (d + 2 * n) +
        (b + n) * (d + 2 * n) - (b + n) * (d + 2 * n) ^ 2 -
        2 * (b + n) * (c + n) * (d + 2 * n) + a * (d + 2 * n) -
        2 * a * (d + 2 * n) ^ 2 - 2 * a * (c + n) * (d + 2 * n) +
        2 * a * (b + n) * (d + 2 * n) + a * (b + n) * (c + n) +
        a ^ 2 * (d + 2 * n) - a ^ 2 * (b + n) := by
  rfl

@[simp, grind =]
theorem negQuarterClassicalPoly_apply (a b c d : ℝ) (n : ℕ) :
    negQuarterClassicalPoly a b c d n =
      -(d + 2 * n) ^ 2 + (d + 2 * n) ^ 3 - (c + n) * (d + 2 * n) +
        2 * (c + n) * (d + 2 * n) ^ 2 + (c + n) ^ 2 * (d + 2 * n) +
        (b + n) * (d + 2 * n) - (b + n) * (d + 2 * n) ^ 2 -
        2 * (b + n) * (c + n) * (d + 2 * n) + a * (d + 2 * n) -
        2 * a * (d + 2 * n) ^ 2 - 2 * a * (c + n) * (d + 2 * n) +
        2 * a * (b + n) * (d + 2 * n) + a * (b + n) * (c + n) +
        a ^ 2 * (d + 2 * n) - a ^ 2 * (b + n) := by
  rfl

private lemma negQuarterPolyAux_zero (a b c d : ℝ) (n : ℕ) :
    negQuarterPolyAux a (b + n) (c + n) (d + 2 * n) 0 = negQuarterClassicalPoly a b c d n := by
  rw [negQuarterClassicalPoly_apply]
  dsimp only [negQuarterPolyAux]
  ring

private noncomputable def negQuarterCseq (a b c d : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n *
    (pochhammer b n * pochhammer (c - a) n * pochhammer (d - b) n *
      pochhammer (d - a) (2 * n) /
      (pochhammer c n * pochhammer d (2 * n) * pochhammer (c + d - a - b - 1) (2 * n)))

private noncomputable def negQuarterClassicalFbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  (pochhammer a k * pochhammer (b + n) k /
    (pochhammer (c + n) k * pochhammer (d + 2 * n) k)) *
    negQuarterCseq a b c d n

private noncomputable def negQuarterClassicalRbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  negQuarterPolyAux a (b + n) (c + n) (d + 2 * n) k /
    ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n) * (d + 2 * n + k))

private noncomputable def negQuarterClassicalGbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  negQuarterClassicalRbar a b c d n k * negQuarterClassicalFbar a b c d n k

private lemma negQuarterClassicalFbar_combined (a b c d : ℝ) (n k : ℕ) :
    negQuarterClassicalFbar a b c d n k =
      (-1 : ℝ) ^ n *
        (pochhammer a k * pochhammer b (n + k) * pochhammer (c - a) n *
          pochhammer (d - b) n * pochhammer (d - a) (2 * n)) /
        (pochhammer c (n + k) * pochhammer d (2 * n + k) *
          pochhammer (c + d - a - b - 1) (2 * n)) := by
  dsimp only [negQuarterClassicalFbar, negQuarterCseq]
  have hb : pochhammer b (n + k) = pochhammer b n * pochhammer (b + n) k := pochhammer_add b n k
  have hc : pochhammer c (n + k) = pochhammer c n * pochhammer (c + n) k := pochhammer_add c n k
  have hd : pochhammer d (2 * n + k) = pochhammer d (2 * n) * pochhammer (d + 2 * n) k := by
    simpa [Nat.cast_mul] using pochhammer_add d (2 * n) k
  rw [hb, hc, hd]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma isWZPair_negQuarterClassicalFbar {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    IsWZPair (negQuarterClassicalFbar a b c d) (negQuarterClassicalGbar a b c d) := by
  rw [isWZPair_iff]
  intro n k
  set x : ℝ := a
  set y : ℝ := b + n
  set u : ℝ := c + n
  set v : ℝ := d + 2 * (n : ℝ)
  have huk : u + k ≠ 0 := by
    dsimp only [u]; simpa [Nat.cast_add, add_assoc] using hc (n + k)
  have hvk : v + k ≠ 0 := by
    dsimp only [v]
    have h := hd (2 * n + k)
    push_cast at h
    exact fun hh ↦ h (by linear_combination hh)
  have hv1k : v + 1 + k ≠ 0 := by
    dsimp only [v]
    have h := hd (2 * n + 1 + k)
    push_cast at h
    exact fun hh ↦ h (by linear_combination hh)
  have hu0 : u + v - x - y - 1 ≠ 0 := by
    dsimp only [x, y, u, v]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu1 : u + v - x - y ≠ 0 := by
    dsimp only [x, y, u, v]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcn_k : pochhammer (c + n) k ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hc (n + j) (by push_cast; linear_combination hj)
  have hdn_k : pochhammer (d + 2 * n) k ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hd (2 * n + j) (by push_cast; linear_combination hj)
  have hF_step : negQuarterClassicalFbar a b c d (n + 1) k =
      (-(v - x) * (v - x + 1) * (u - x) * (v - y) * (y + k) /
        ((u + v - x - y - 1) * (u + v - x - y) * (u + k) * (v + k) * (v + 1 + k))) *
        negQuarterClassicalFbar a b c d n k := by
    rw [negQuarterClassicalFbar_combined a b c d (n + 1) k,
      negQuarterClassicalFbar_combined a b c d n k, pow_succ,
      show n + 1 + k = (n + k) + 1 by omega,
      show 2 * (n + 1) + k = ((2 * n + k) + 1) + 1 by omega,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      pochhammer_succ b (n + k), pochhammer_succ (c - a) n, pochhammer_succ (d - b) n,
      pochhammer_succ (d - a) (2 * n + 1), pochhammer_succ (d - a) (2 * n),
      pochhammer_succ c (n + k), pochhammer_succ d ((2 * n + k) + 1),
      pochhammer_succ d (2 * n + k),
      pochhammer_succ (c + d - a - b - 1) (2 * n + 1),
      pochhammer_succ (c + d - a - b - 1) (2 * n)]
    dsimp only [x, y, u, v]
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring
  have hF_k1 : negQuarterClassicalFbar a b c d n (k + 1) =
      ((x + k) * (y + k) / ((u + k) * (v + k))) *
        negQuarterClassicalFbar a b c d n k := by
    dsimp only [negQuarterClassicalFbar, x, y, u, v]
    rw [pochhammer_succ a k, pochhammer_succ (b + n) k,
      pochhammer_succ (c + n) k, pochhammer_succ (d + 2 * n) k]
    generalize pochhammer a k = pa
    generalize pochhammer (b + n) k = pb
    generalize pochhammer (c + n) k = pc at hcn_k
    generalize pochhammer (d + 2 * n) k = pd at hdn_k
    generalize negQuarterCseq a b c d n = cn
    field_simp [hcn_k, hdn_k, huk, hvk]
  have hfrac : (-(v - x) * (v - x + 1) * (u - x) * (v - y) * (y + k) /
      ((u + v - x - y - 1) * (u + v - x - y) * (u + k) * (v + k) * (v + 1 + k))) - 1 =
      negQuarterClassicalRbar a b c d n (k + 1) *
          ((x + k) * (y + k) / ((u + k) * (v + k))) -
        negQuarterClassicalRbar a b c d n k := by
    have hR1 : negQuarterClassicalRbar a b c d n (k + 1) =
        negQuarterPolyAux x y u v (k + 1) /
          ((u + v - x - y - 1) * (u + v - x - y) * (v + 1 + k)) := by
      dsimp only [negQuarterClassicalRbar, x, y, u, v]
      push_cast
      congr 1
      ring
    have hR0 : negQuarterClassicalRbar a b c d n k =
        negQuarterPolyAux x y u v k /
          ((u + v - x - y - 1) * (u + v - x - y) * (v + k)) := by
      dsimp only [negQuarterClassicalRbar, x, y, u, v]
      congr 1
      ring
    rw [hR1, hR0]
    have hD0 : (u + v - x - y - 1) * (u + v - x - y) ≠ 0 := mul_ne_zero hu0 hu1
    have hden_all : (u + v - x - y - 1) * (u + v - x - y) * (u + k) * (v + k) * (v + 1 + k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 huk) hvk) hv1k
    have hL := div_sub_one (a := -(v - x) * (v - x + 1) * (u - x) * (v - y) * (y + k)) hden_all
    rw [hL]
    have hR : negQuarterPolyAux x y u v (k + 1) /
          ((u + v - x - y - 1) * (u + v - x - y) * (v + 1 + k)) *
          ((x + k) * (y + k) / ((u + k) * (v + k))) -
        negQuarterPolyAux x y u v k /
          ((u + v - x - y - 1) * (u + v - x - y) * (v + k)) =
        (negQuarterPolyAux x y u v (k + 1) * (x + k) * (y + k) -
          negQuarterPolyAux x y u v k * (u + k) * (v + 1 + k)) /
          ((u + v - x - y - 1) * (u + v - x - y) * (u + k) * (v + k) * (v + 1 + k)) := by
      generalize negQuarterPolyAux x y u v (k + 1) = P1
      generalize negQuarterPolyAux x y u v k = P0
      generalize (u + v - x - y - 1) * (u + v - x - y) = D0 at hD0 ⊢
      field_simp [hD0, huk, hvk, hv1k]
    rw [hR, negQuarterPolyAux_wz_alg x y u v k]
  dsimp only [negQuarterClassicalGbar]
  rw [hF_step, hF_k1]
  have hfact := congrArg (· * negQuarterClassicalFbar a b c d n k) hfrac
  linear_combination hfact

private lemma pochhammer_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ pochhammer x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma abs_pochhammer_le_abs (a : ℝ) (k : ℕ) : |pochhammer a k| ≤ pochhammer |a| k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ, pochhammer_succ, abs_mul]
    have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)
    have hk : |a + (k : ℝ)| ≤ |a| + (k : ℝ) := by
      calc |a + (k : ℝ)| ≤ |a| + |(k : ℝ)| := abs_add_le a (k : ℝ)
        _ = |a| + (k : ℝ) := by rw [hk_abs]
    exact mul_le_mul ih hk (abs_nonneg _) (pochhammer_nonneg (abs_nonneg a) k)

private lemma negQuarterCseq_succ {a b c d : ℝ} (n : ℕ) :
    negQuarterCseq a b c d (n + 1) =
      (-(b + n) * (c - a + n) * (d - b + n) * (d - a + 2 * n) * (d - a + 2 * n + 1) /
        ((c + n) * (d + 2 * n) * (d + 2 * n + 1) *
          (c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n))) *
        negQuarterCseq a b c d n := by
  dsimp only [negQuarterCseq]
  rw [pow_succ, pochhammer_succ b n, pochhammer_succ (c - a) n, pochhammer_succ (d - b) n,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    pochhammer_succ (d - a) (2 * n + 1), pochhammer_succ (d - a) (2 * n),
    pochhammer_succ c n, pochhammer_succ d (2 * n + 1), pochhammer_succ d (2 * n),
    pochhammer_succ (c + d - a - b - 1) (2 * n + 1),
    pochhammer_succ (c + d - a - b - 1) (2 * n)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma summable_pow_four_mul_abs_negQuarterCseq (a b c d : ℝ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 4 * |negQuarterCseq a b c d n|) := by
  let fac : ℕ → ℝ := fun n ↦
    (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 4 *
      |-(b + n) * (c - a + n) * (d - b + n) * (d - a + 2 * n) * (d - a + 2 * n + 1) /
        ((c + n) * (d + 2 * n) * (d + 2 * n + 1) *
          (c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n))|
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
  have hfac_lim : Tendsto fac atTop (𝓝 (1 / 4 : ℝ)) := by
    have hn1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa [add_comm] using hlin 2
    have hnum := (((((hlin b).neg).mul (hlin (c - a))).mul (hlin (d - b))).mul
      (hlin2 (d - a))).mul (hlin2 (d - a + 1))
    have hden := ((((hlin c).mul (hlin2 d)).mul (hlin2 (d + 1))).mul
      (hlin2 (c + d - a - b - 1))).mul (hlin2 (c + d - a - b))
    have hq := (hnum.div hden (by norm_num)).abs
    have htot := (hn1.pow 4).mul hq
    rw [one_pow, one_mul,
      show |(-1 * 1 * 1 * 2 * 2 / (1 * 2 * 2 * 2 * 2) : ℝ)| = 1 / 4 by norm_num] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n _
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [fac, Pi.div_apply]
    congr 2
    rw [show d - a + 2 * (n : ℝ) + 1 = d - a + 1 + 2 * (n : ℝ) by ring,
      show d + 2 * (n : ℝ) + 1 = d + 1 + 2 * (n : ℝ) by ring,
      show -(b + (n : ℝ)) = -b - (n : ℝ) by ring]
    field_simp [hn]
    ring
  have hstep : ∀ᶠ n : ℕ in atTop,
      (((n + 1 : ℕ) : ℝ) + 1) ^ 4 * |negQuarterCseq a b c d (n + 1)| =
        fac n * (((n : ℝ) + 1) ^ 4 * |negQuarterCseq a b c d n|) := by
    refine Eventually.of_forall fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [fac]
    rw [negQuarterCseq_succ n, abs_mul]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    field_simp [hn1]
  have hsn := summable_norm_of_tendsto_factor_lt_one
    (f := fun n : ℕ ↦ ((n : ℝ) + 1) ^ 4 * |negQuarterCseq a b c d n|)
    (by rw [Real.norm_eq_abs]; norm_num : ‖(1 / 4 : ℝ)‖ < 1) hfac_lim hstep
  exact hsn.congr fun n ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) 4) (abs_nonneg _))]

private lemma tendsto_negQuarterClassicalFbar_zero (a b c d : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ negQuarterClassicalFbar a b c d N k) atTop (𝓝 0) := by
  have hC_sum := summable_pow_four_mul_abs_negQuarterCseq a b c d
  have hC_zero : Tendsto (fun N : ℕ ↦ |negQuarterCseq a b c d N|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact le_mul_of_one_le_left (abs_nonneg _) h1) hC_sum.tendsto_atTop_zero
  obtain ⟨N₁, hN₁_c, hN₁_bd⟩ : ∃ N₁ : ℕ, |c| + 1 ≤ N₁ ∧ |b| + |d| + 1 ≤ N₁ :=
    ⟨Nat.ceil (max (|c| + 1) (|b| + |d| + 1)),
      (le_max_left _ _).trans (Nat.le_ceil _),
      (le_max_right _ _).trans (Nat.le_ceil _)⟩
  have hrat_le1 : ∀ᶠ N : ℕ in atTop,
      |pochhammer (b + N) k / (pochhammer (c + N) k * pochhammer (d + 2 * N) k)| ≤ 1 := by
    refine eventually_atTop.mpr ⟨N₁, fun N hN ↦ ?_⟩
    have hN' : (N₁ : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hc1 : 1 ≤ c + N := by linarith [neg_le_abs c]
    have hd1 : 1 ≤ d + 2 * (N : ℝ) := by linarith [neg_le_abs d, abs_nonneg b]
    have hpc1 : 1 ≤ pochhammer (c + N) k := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pochhammer_succ]
        exact one_le_mul_of_one_le_of_one_le ih (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hpb_le : |pochhammer (b + N) k| ≤ pochhammer (d + 2 * (N : ℝ)) k := by
      clear hpc1
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pochhammer_succ, pochhammer_succ, abs_mul]
        have hfac : |b + (N : ℝ) + (m : ℝ)| ≤ d + 2 * (N : ℝ) + (m : ℝ) := by
          have s1 := abs_add_le (b + (N : ℝ)) (m : ℝ)
          have s2 := abs_add_le b (N : ℝ)
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at s1
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at s2
          linarith [neg_le_abs d]
        exact mul_le_mul ih hfac (abs_nonneg _) (pochhammer_nonneg (by linarith) m)
    have hpd_pos : 0 < pochhammer (d + 2 * (N : ℝ)) k := pochhammer_pos (by linarith) k
    have hpc_pos : 0 < pochhammer (c + N) k := by linarith
    rw [abs_div, abs_of_pos (mul_pos hpc_pos hpd_pos), div_le_one (mul_pos hpc_pos hpd_pos)]
    exact hpb_le.trans (le_mul_of_one_le_left hpd_pos.le hpc1)
  have hlim : Tendsto (fun N : ℕ ↦ |pochhammer a k| * |negQuarterCseq a b c d N|) atTop (𝓝 0) := by
    simpa only [mul_zero] using hC_zero.const_mul |pochhammer a k|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.norm_eq_abs] using
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (by
      filter_upwards [hrat_le1] with N hN
      dsimp only [negQuarterClassicalFbar]
      rw [mul_div_assoc, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) hN) (abs_nonneg _)) hlim

private lemma tendsto_negQuarterClassicalGbar_zero {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    Tendsto (fun k : ℕ ↦ negQuarterClassicalGbar a b c d n k) atTop (𝓝 0) := by
  set y : ℝ := b + n
  set u : ℝ := c + n
  set v : ℝ := d + 2 * (n : ℝ)
  have huk : ∀ k : ℕ, u + k ≠ 0 := fun k ↦ by
    dsimp only [u]; simpa [Nat.cast_add, add_assoc] using hc (n + k)
  have hvk : ∀ k : ℕ, v + k ≠ 0 := fun k ↦ by
    dsimp only [v]
    have h := hd (2 * n + k)
    push_cast at h
    exact fun hh ↦ h (by linear_combination hh)
  have hab_n : a + y + 1 < u + v := by
    dsimp only [y, u, v]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrat0 := tendsto_pochhammer_ratio_zero (a := a) (b := y) huk hvk (by linarith)
  have hrat1 := tendsto_add_one_mul_pochhammer_ratio_zero (a := a) (b := y) huk hvk hab_n
  have hinv_vk : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (v + k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  set P₀ : ℝ := -v ^ 2 + v ^ 3 - u * v + 2 * u * v ^ 2 + u ^ 2 * v + y * v - y * v ^ 2 -
    2 * y * u * v + a * v - 2 * a * v ^ 2 - 2 * a * u * v + 2 * a * y * v +
    a * y * u + a ^ 2 * v - a ^ 2 * y
  set P₁ : ℝ := -v + 2 * v ^ 2 - u + 2 * u * v + u ^ 2 + y - 2 * y * v - y * u +
    a - 2 * a * v - a * u + a * y
  set P₂ : ℝ := v + u - y - a
  set den0 : ℝ := (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ))
  set cn : ℝ := negQuarterCseq a b c d n
  have h0 := (hinv_vk.mul hrat0).const_mul ((P₀ - P₁ * v + P₂ * v ^ 2) * cn / den0)
  have h1 := hrat0.const_mul (((P₁ - P₂ * v - P₂) * cn) / den0)
  have h2 := hrat1.const_mul ((P₂ * cn) / den0)
  have htot := (h0.add h1).add h2
  simp only [mul_zero, add_zero] at htot
  refine htot.congr fun k ↦ Eq.symm ?_
  have hvk0 : v + (k : ℝ) ≠ 0 := hvk k
  have hdiv : negQuarterPolyAux a y u v k / (v + k) =
      (P₀ - P₁ * v + P₂ * v ^ 2) * (1 / (v + k)) + (P₁ - P₂ * v - P₂) + P₂ * ((k : ℝ) + 1) := by
    change (P₀ + P₁ * (k : ℝ) + P₂ * (k : ℝ) ^ 2) / (v + k) = _
    field_simp [hvk0]
    ring
  dsimp only [negQuarterClassicalGbar, negQuarterClassicalRbar, negQuarterClassicalFbar]
  change (negQuarterPolyAux a y u v k / (den0 * (v + k))) *
    ((pochhammer a k * pochhammer y k / (pochhammer u k * pochhammer v k)) * cn) = _
  rw [div_mul_eq_div_div_swap, hdiv]
  ring

private lemma abs_add_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le a b).trans (add_le_add ha hb)

private lemma abs_sub_le' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

private lemma deg1_le_cube {t M : ℝ} (hM1 : 1 ≤ M) (ht : |t| ≤ M) : |t| ≤ M ^ 3 := by
  have hM2 : M ≤ M * M := le_mul_of_one_le_right (by linarith) hM1
  have hM3 : M * M ≤ M * M * M := le_mul_of_one_le_right (by positivity) hM1
  linarith [show M * M * M = M ^ 3 by ring]

private lemma deg2_le_cube {t₁ t₂ M : ℝ} (hM1 : 1 ≤ M) (h1 : |t₁| ≤ M) (h2 : |t₂| ≤ M) :
    |t₁ * t₂| ≤ M ^ 3 := by
  rw [abs_mul]
  have h12 : |t₁| * |t₂| ≤ M * M := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  have hM3 : M * M ≤ M * M * M := le_mul_of_one_le_right (by positivity) hM1
  linarith [show M * M * M = M ^ 3 by ring]

private lemma deg3_le_cube {t₁ t₂ t₃ M : ℝ} (hM1 : 1 ≤ M)
    (h1 : |t₁| ≤ M) (h2 : |t₂| ≤ M) (h3 : |t₃| ≤ M) :
    |t₁ * t₂ * t₃| ≤ M ^ 3 := by
  rw [abs_mul, abs_mul]
  have h12 : |t₁| * |t₂| ≤ M * M := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  have hM_nn : 0 ≤ M * M := by positivity
  have h123 : |t₁| * |t₂| * |t₃| ≤ M * M * M := mul_le_mul h12 h3 (abs_nonneg _) hM_nn
  linarith [show M * M * M = M ^ 3 by ring]

private lemma negQuarterPolyAux_div_le {x y u v M : ℝ} (hM1 : 1 ≤ M) (hv1 : 1 ≤ v)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hu : |u| ≤ M) (hv : |v| ≤ M) (k : ℕ) :
    |negQuarterPolyAux x y u v k| / (v + k) ≤ 40 * M ^ 3 * ((k : ℝ) + 1) := by
  set P₀ : ℝ := -v ^ 2 + v ^ 3 - u * v + 2 * u * v ^ 2 + u ^ 2 * v + y * v - y * v ^ 2 -
    2 * y * u * v + x * v - 2 * x * v ^ 2 - 2 * x * u * v + 2 * x * y * v +
    x * y * u + x ^ 2 * v - x ^ 2 * y
  set P₁ : ℝ := -v + 2 * v ^ 2 - u + 2 * u * v + u ^ 2 + y - 2 * y * v - y * u +
    x - 2 * x * v - x * u + x * y
  set P₂ : ℝ := v + u - y - x
  have hsq : ∀ {t : ℝ}, |t| ≤ M → |t ^ 2| ≤ M ^ 3 := fun {t} ht ↦ by
    simpa only [sq] using deg2_le_cube hM1 ht ht
  have hcb : ∀ {t : ℝ}, |t| ≤ M → |t ^ 3| ≤ M ^ 3 := fun {t} ht ↦ by
    simpa only [show t ^ 3 = t * t * t by ring] using deg3_le_cube hM1 ht ht ht
  have htwo : ∀ {t : ℝ}, |t| ≤ M ^ 3 → |2 * t| ≤ 2 * M ^ 3 := fun {t} ht ↦ by
    rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have hP0 : |P₀| ≤ 20 * M ^ 3 := by
    dsimp only [P₀]
    have b1 : |-v ^ 2| ≤ M ^ 3 := by rw [abs_neg]; exact hsq hv
    have b2 : |v ^ 3| ≤ M ^ 3 := hcb hv
    have b3 : |u * v| ≤ M ^ 3 := deg2_le_cube hM1 hu hv
    have b4 : |2 * u * v ^ 2| ≤ 2 * M ^ 3 := by
      rw [mul_assoc]; exact htwo (by simpa only [sq, ← mul_assoc] using deg3_le_cube hM1 hu hv hv)
    have b5 : |u ^ 2 * v| ≤ M ^ 3 := by simpa only [sq] using deg3_le_cube hM1 hu hu hv
    have b6 : |y * v| ≤ M ^ 3 := deg2_le_cube hM1 hy hv
    have b7 : |y * v ^ 2| ≤ M ^ 3 := by
      simpa only [sq, ← mul_assoc] using deg3_le_cube hM1 hy hv hv
    have b8 : |2 * y * u * v| ≤ 2 * M ^ 3 := by
      rw [show 2 * y * u * v = 2 * (y * u * v) by ring]; exact htwo (deg3_le_cube hM1 hy hu hv)
    have b9 : |x * v| ≤ M ^ 3 := deg2_le_cube hM1 hx hv
    have b10 : |2 * x * v ^ 2| ≤ 2 * M ^ 3 := by
      rw [mul_assoc]; exact htwo (by simpa only [sq, ← mul_assoc] using deg3_le_cube hM1 hx hv hv)
    have b11 : |2 * x * u * v| ≤ 2 * M ^ 3 := by
      rw [show 2 * x * u * v = 2 * (x * u * v) by ring]; exact htwo (deg3_le_cube hM1 hx hu hv)
    have b12 : |2 * x * y * v| ≤ 2 * M ^ 3 := by
      rw [show 2 * x * y * v = 2 * (x * y * v) by ring]; exact htwo (deg3_le_cube hM1 hx hy hv)
    have b13 : |x * y * u| ≤ M ^ 3 := deg3_le_cube hM1 hx hy hu
    have b14 : |x ^ 2 * v| ≤ M ^ 3 := by simpa only [sq] using deg3_le_cube hM1 hx hx hv
    have b15 : |x ^ 2 * y| ≤ M ^ 3 := by simpa only [sq] using deg3_le_cube hM1 hx hx hy
    exact (abs_sub_le' (abs_add_le' (abs_add_le' (abs_add_le' (abs_sub_le' (abs_sub_le'
      (abs_add_le' (abs_sub_le' (abs_sub_le' (abs_add_le' (abs_add_le' (abs_add_le'
      (abs_sub_le' (abs_add_le' b1 b2) b3) b4) b5) b6) b7) b8) b9) b10) b11) b12)
      b13) b14) b15).trans_eq (by ring)
  have hP1 : |P₁| ≤ 16 * M ^ 3 := by
    dsimp only [P₁]
    have c1 : |-v| ≤ M ^ 3 := by rw [abs_neg]; exact deg1_le_cube hM1 hv
    have c2 : |2 * v ^ 2| ≤ 2 * M ^ 3 := htwo (hsq hv)
    have c3 : |u| ≤ M ^ 3 := deg1_le_cube hM1 hu
    have c4 : |2 * u * v| ≤ 2 * M ^ 3 := by rw [mul_assoc]; exact htwo (deg2_le_cube hM1 hu hv)
    have c5 : |u ^ 2| ≤ M ^ 3 := hsq hu
    have c6 : |y| ≤ M ^ 3 := deg1_le_cube hM1 hy
    have c7 : |2 * y * v| ≤ 2 * M ^ 3 := by rw [mul_assoc]; exact htwo (deg2_le_cube hM1 hy hv)
    have c8 : |y * u| ≤ M ^ 3 := deg2_le_cube hM1 hy hu
    have c9 : |x| ≤ M ^ 3 := deg1_le_cube hM1 hx
    have c10 : |2 * x * v| ≤ 2 * M ^ 3 := by rw [mul_assoc]; exact htwo (deg2_le_cube hM1 hx hv)
    have c11 : |x * u| ≤ M ^ 3 := deg2_le_cube hM1 hx hu
    have c12 : |x * y| ≤ M ^ 3 := deg2_le_cube hM1 hx hy
    exact (abs_add_le' (abs_sub_le' (abs_sub_le' (abs_add_le' (abs_sub_le' (abs_sub_le'
      (abs_add_le' (abs_add_le' (abs_add_le' (abs_sub_le' (abs_add_le' c1 c2) c3) c4) c5)
      c6) c7) c8) c9) c10) c11) c12).trans_eq (by ring)
  have hP2 : |P₂| ≤ 4 * M ^ 3 := by
    dsimp only [P₂]
    exact (abs_sub_le' (abs_sub_le' (abs_add_le' (deg1_le_cube hM1 hv) (deg1_le_cube hM1 hu))
      (deg1_le_cube hM1 hy)) (deg1_le_cube hM1 hx)).trans_eq (by ring)
  have hvk_pos : 0 < v + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [div_le_iff₀ hvk_pos]
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg (α := ℝ) k
  have hk1_le : (k : ℝ) + 1 ≤ v + (k : ℝ) := by linarith
  have h1_le : (1 : ℝ) ≤ ((k : ℝ) + 1) * (v + (k : ℝ)) := by nlinarith
  have hk_le : (k : ℝ) ≤ ((k : ℝ) + 1) * (v + (k : ℝ)) := by nlinarith
  have hk2_le : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) * (v + (k : ℝ)) := by nlinarith
  have htri : |negQuarterPolyAux x y u v k| ≤ |P₀| + |P₁| * (k : ℝ) + |P₂| * (k : ℝ) ^ 2 := by
    change |P₀ + P₁ * (k : ℝ) + P₂ * (k : ℝ) ^ 2| ≤ _
    have s1 := abs_add_le (P₀ + P₁ * (k : ℝ)) (P₂ * (k : ℝ) ^ 2)
    have s2 := abs_add_le P₀ (P₁ * (k : ℝ))
    rw [abs_mul, abs_of_nonneg hk_nn] at s2
    rw [abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ))] at s1
    linarith
  have t0 : |P₀| ≤ |P₀| * (((k : ℝ) + 1) * (v + (k : ℝ))) :=
    le_mul_of_one_le_right (abs_nonneg _) h1_le
  have t1 : |P₁| * (k : ℝ) ≤ |P₁| * (((k : ℝ) + 1) * (v + (k : ℝ))) :=
    mul_le_mul_of_nonneg_left hk_le (abs_nonneg _)
  have t2 : |P₂| * (k : ℝ) ^ 2 ≤ |P₂| * (((k : ℝ) + 1) * (v + (k : ℝ))) :=
    mul_le_mul_of_nonneg_left hk2_le (abs_nonneg _)
  have hsum_P : |P₀| + |P₁| + |P₂| ≤ 40 * M ^ 3 := by linarith
  have hprod_nn : 0 ≤ ((k : ℝ) + 1) * (v + (k : ℝ)) := by positivity
  calc
    |negQuarterPolyAux x y u v k|
        ≤ (|P₀| + |P₁| + |P₂|) * (((k : ℝ) + 1) * (v + (k : ℝ))) := by linarith
    _ ≤ (40 * M ^ 3) * (((k : ℝ) + 1) * (v + (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum_P hprod_nn
    _ = 40 * M ^ 3 * ((k : ℝ) + 1) * (v + (k : ℝ)) := by ring

/-- **Classical `q → 1` WZ Theorem (Section 4.2, convergence rate `-1 / 4`)**:
for real parameters `a, b, c, d : ℝ` with `a + b + 1 < c + d`, `∀ m : ℕ, c + m ≠ 0`, and
`∀ m : ℕ, d + m ≠ 0`, expresses `d * (c + d - a - b - 1) * (c + d - a - b) *
₃F₂(a, b, 1; c, d | 1)` as the accelerated `-1 / 4`-rate classical series with polynomial factor
`negQuarterClassicalPoly a b c d n`. -/
theorem theoremnegquart_classical {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer ((d - a) / 2) n * pochhammer ((d - a + 1) / 2) n /
          (pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n *
            pochhammer ((c + d - a - b + 1) / 2) n *
            pochhammer ((c + d - a - b + 2) / 2) n)) *
        (pochhammer b n * pochhammer (c - a) n * pochhammer (d - b) n / pochhammer c n) *
        negQuarterClassicalPoly a b c d n)
      (d * (c + d - a - b - 1) * (c + d - a - b) *
        ∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) := by
  have hC_sum_poly := summable_pow_four_mul_abs_negQuarterCseq a b c d
  have hF0_sum : Summable (fun k : ℕ ↦ negQuarterClassicalFbar a b c d 0 k) := by
    refine (summable_abs_pochhammer_ratio hc hd hconv).of_abs.congr fun k ↦ ?_
    simp only [negQuarterClassicalFbar, negQuarterCseq, Nat.cast_zero, add_zero, mul_zero,
      pow_zero, pochhammer_zero, div_one, mul_one]
  obtain ⟨N₀, hN₀_c, hN₀_d, hN₀_b, hN₀_den⟩ :
      ∃ N₀ : ℕ, |a| + 2 ≤ c + N₀ ∧ |b| + 1 ≤ d + N₀ ∧ |b| ≤ N₀ ∧
        1 ≤ c + d - a - b - 1 + 2 * (N₀ : ℝ) := by
    let x₀ : ℝ := max (max (|a| + 2 - c) (|b| + 1 - d)) (max |b| ((a + b + 2 - c - d) / 2))
    refine ⟨Nat.ceil x₀, ?_, ?_, ?_, ?_⟩
    · linarith [(le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_ceil x₀))]
    · linarith [(le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_ceil x₀))]
    · linarith [(le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_ceil x₀))]
    · linarith [(le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_ceil x₀))]
  set S : ℝ := |a| + |b| + |c| + |d| + 2
  set M₀ : ℝ := 40 * S ^ 3
  let B : ℕ → ℝ := fun n ↦
    ((n : ℝ) + 1) ^ 3 * (|c| + (n : ℝ) + 1) * M₀ * |negQuarterCseq a b c d n|
  have hB_sum : Summable B := by
    have hconst : Summable
        (fun n : ℕ ↦ ((|c| + 1) * M₀) * (((n : ℝ) + 1) ^ 4 * |negQuarterCseq a b c d n|)) :=
      hC_sum_poly.mul_left ((|c| + 1) * M₀)
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [B, M₀, S]; positivity)
      (fun n ↦ ?_) hconst
    dsimp only [B]
    have hc1 : |c| + (n : ℝ) + 1 ≤ (|c| + 1) * ((n : ℝ) + 1) := by
      have h_n : (n : ℝ) ≤ (|c| + 1) * (n : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) n) (by linarith [abs_nonneg c])
      linarith
    have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀, S]; positivity
    calc
      ((n : ℝ) + 1) ^ 3 * (|c| + (n : ℝ) + 1) * M₀ * |negQuarterCseq a b c d n|
          ≤ ((n : ℝ) + 1) ^ 3 * ((|c| + 1) * ((n : ℝ) + 1)) * M₀ *
              |negQuarterCseq a b c d n| := by gcongr
      _ = ((|c| + 1) * M₀) * (((n : ℝ) + 1) ^ 4 * |negQuarterCseq a b c d n|) := by ring
  have hdom : ∀ n ≥ N₀, ∀ k : ℕ, ‖negQuarterClassicalGbar a b c d n k‖ ≤ B n := by
    intro n hn k
    have hn' : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg (α := ℝ) n
    have hbn_nn : 0 ≤ b + n := by linarith [neg_le_abs b]
    have hcu : 1 < c + n := by linarith [abs_nonneg a]
    have hdv1 : 1 ≤ d + 2 * (n : ℝ) := by linarith [abs_nonneg b]
    have hdv : 0 < d + 2 * (n : ℝ) := by linarith
    have hstep : ∀ j < k, (|a| + (j : ℝ)) * (b + (n : ℝ) + (j : ℝ)) ≤
        (c + (n : ℝ) - 1 + (j : ℝ)) * (d + 2 * (n : ℝ) + (j : ℝ)) := fun j _ ↦ by
      have h1 : |a| + (j : ℝ) ≤ c + (n : ℝ) - 1 + (j : ℝ) := by linarith
      have h2 : b + (n : ℝ) + (j : ℝ) ≤ d + 2 * (n : ℝ) + (j : ℝ) := by linarith [le_abs_self b]
      exact mul_le_mul h1 h2 (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hbound := add_one_mul_pochhammer_ratio_le hcu hdv k
      (fun j _ ↦ mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])) hstep
    have hc_pos : 0 < pochhammer (c + n) k := pochhammer_pos (by linarith) k
    have hd_pos : 0 < pochhammer (d + 2 * (n : ℝ)) k := pochhammer_pos hdv k
    have hpb_nn : 0 ≤ pochhammer (b + n) k := pochhammer_nonneg hbn_nn k
    have hratio_abs : ((k : ℝ) + 1) * |pochhammer a k * pochhammer (b + n) k /
        (pochhammer (c + n) k * pochhammer (d + 2 * (n : ℝ)) k)| ≤ c + n := by
      rw [abs_div, abs_mul, abs_of_nonneg hpb_nn, abs_of_pos (mul_pos hc_pos hd_pos)]
      have hnum_abs : |pochhammer a k| * pochhammer (b + n) k ≤
          pochhammer |a| k * pochhammer (b + n) k :=
        mul_le_mul_of_nonneg_right (abs_pochhammer_le_abs a k) hpb_nn
      exact (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hnum_abs (mul_pos hc_pos hd_pos).le)
        (by positivity)).trans hbound
    set M : ℝ := S * ((n : ℝ) + 1)
    have hS2 : 2 ≤ S := by
      dsimp only [S]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
    have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith
    have hx_M : |a| ≤ M := by
      dsimp only [M, S]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
    have hy_M : |b + n| ≤ M := by
      have s1 := abs_add_le b (n : ℝ)
      rw [abs_of_nonneg hn0] at s1
      dsimp only [M, S]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
    have hu_M : |c + n| ≤ M := by
      have s1 := abs_add_le c (n : ℝ)
      rw [abs_of_nonneg hn0] at s1
      dsimp only [M, S]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
    have hv_M : |d + 2 * (n : ℝ)| ≤ M := by
      have s1 := abs_add_le d (2 * (n : ℝ))
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))] at s1
      dsimp only [M, S]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
    have hpoly_div := negQuarterPolyAux_div_le hM1 hdv1 hx_M hy_M hu_M hv_M k
    have hden0_ge1 : 1 ≤ (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hvk_pos : 0 < d + 2 * (n : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hR_le : |negQuarterClassicalRbar a b c d n k| ≤
        M₀ * ((n : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) := by
      dsimp only [negQuarterClassicalRbar]
      rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < (c + d - a - b - 1 + 2 * (n : ℝ)) *
        (c + d - a - b + 2 * (n : ℝ))), abs_of_pos hvk_pos, ← div_div]
      have h1 : |negQuarterPolyAux a (b + n) (c + n) (d + 2 * n) k| /
          ((c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ))) ≤
          |negQuarterPolyAux a (b + n) (c + n) (d + 2 * n) k| :=
        div_le_self (abs_nonneg _) hden0_ge1
      have h2 := (div_le_div_of_nonneg_right h1 hvk_pos.le).trans hpoly_div
      exact h2.trans_eq (by dsimp only [M, M₀]; ring)
    dsimp only [negQuarterClassicalGbar, negQuarterClassicalFbar, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hcn_abs : c + (n : ℝ) ≤ |c| + (n : ℝ) + 1 := by linarith [le_abs_self c]
    have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀, S]; positivity
    calc
      |negQuarterClassicalRbar a b c d n k| *
          |pochhammer a k * pochhammer (b + n) k /
            (pochhammer (c + n) k * pochhammer (d + 2 * (n : ℝ)) k)|
          ≤ (M₀ * ((n : ℝ) + 1) ^ 3 * ((k : ℝ) + 1)) *
              |pochhammer a k * pochhammer (b + n) k /
                (pochhammer (c + n) k * pochhammer (d + 2 * (n : ℝ)) k)| :=
            mul_le_mul_of_nonneg_right hR_le (abs_nonneg _)
      _ = M₀ * ((n : ℝ) + 1) ^ 3 *
            (((k : ℝ) + 1) * |pochhammer a k * pochhammer (b + n) k /
              (pochhammer (c + n) k * pochhammer (d + 2 * (n : ℝ)) k)|) := by ring
      _ ≤ M₀ * ((n : ℝ) + 1) ^ 3 * (c + (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio_abs (by positivity)
      _ ≤ M₀ * ((n : ℝ) + 1) ^ 3 * (|c| + (n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hcn_abs (by positivity)
      _ = ((n : ℝ) + 1) ^ 3 * (|c| + (n : ℝ) + 1) * M₀ := by ring
  obtain ⟨hcol_sum, hGK⟩ := tendsto_tsum_zero_of_eventually_dominated
    (tendsto_negQuarterClassicalGbar_zero hconv hc hd) hB_sum hdom
  have hwz := hasSum_wz_of_tendsto_zero (isWZPair_negQuarterClassicalFbar hconv hc hd)
    hF0_sum (tendsto_negQuarterClassicalFbar_zero a b c d) hcol_sum hGK
  have hwz' : HasSum
      (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k))
      (∑' n : ℕ, negQuarterClassicalGbar a b c d n 0) := by
    refine hwz.congr_fun fun k ↦ ?_
    simp only [negQuarterClassicalFbar, negQuarterCseq, Nat.cast_zero, add_zero, mul_zero,
      pow_zero, pochhammer_zero, div_one, mul_one]
  have hG0_sum : HasSum (fun n : ℕ ↦ negQuarterClassicalGbar a b c d n 0)
      (∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) :=
    hwz'.tsum_eq ▸ (hcol_sum 0).hasSum
  refine (hG0_sum.mul_left (d * (c + d - a - b - 1) * (c + d - a - b))).congr_fun fun n ↦
    Eq.symm ?_
  dsimp only [negQuarterClassicalGbar, negQuarterClassicalRbar, negQuarterClassicalFbar,
    negQuarterCseq]
  simp only [Nat.cast_zero, add_zero, pochhammer_zero, mul_one, one_mul, div_one,
    negQuarterPolyAux_zero]
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hu0 : c + d - a - b - 1 ≠ 0 := by linarith
  have hu1 : c + d - a - b ≠ 0 := by linarith
  have hcn_ne : pochhammer c n ≠ 0 := pochhammer_ne_zero fun j _ ↦ hc j
  have hd1_ne : pochhammer ((d + 1) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hd (2 * j + 1) (by push_cast; linear_combination 2 * hj)
  have hd2_ne : pochhammer ((d + 2) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hd (2 * j + 2) (by push_cast; linear_combination 2 * hj)
  have hq1_ne : pochhammer ((c + d - a - b + 1) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq2_ne : pochhammer ((c + d - a - b + 2) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hda_dup : pochhammer (d - a) (2 * n) =
      (4 : ℝ) ^ n * pochhammer ((d - a) / 2) n * pochhammer ((d - a + 1) / 2) n :=
    pochhammer_two_mul (d - a) n
  have hd_shift : pochhammer d (2 * n) * (d + 2 * (n : ℝ)) =
      d * ((4 : ℝ) ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n) := by
    have hs1 : pochhammer d (2 * n + 1) = pochhammer d (2 * n) * (d + 2 * (n : ℝ)) := by
      simpa [Nat.cast_mul] using pochhammer_succ d (2 * n)
    have hs2 : pochhammer d (2 * n + 1) = d * pochhammer (d + 1) (2 * n) :=
      pochhammer_succ_left d (2 * n)
    have hdup := pochhammer_two_mul (d + 1) n
    rw [show (d + 1 + 1) / 2 = (d + 2) / 2 by ring] at hdup
    rw [← hs1, hs2, hdup]
  have hu_shift : pochhammer (c + d - a - b - 1) (2 * n) *
      ((c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ))) =
      (c + d - a - b - 1) * (c + d - a - b) *
        ((4 : ℝ) ^ n * pochhammer ((c + d - a - b + 1) / 2) n *
          pochhammer ((c + d - a - b + 2) / 2) n) := by
    have hu2 : pochhammer (c + d - a - b - 1) (2 * n + 2) =
        pochhammer (c + d - a - b - 1) (2 * n) *
          ((c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ))) := by
      rw [pochhammer_succ, pochhammer_succ, mul_assoc]
      push_cast
      congr 2
      ring
    have hu2' : pochhammer (c + d - a - b - 1) (2 * n + 2) =
        (c + d - a - b - 1) * (c + d - a - b) *
          pochhammer (c + d - a - b + 1) (2 * n) := by
      rw [show 2 * n + 2 = 2 + 2 * n by omega, pochhammer_add, pochhammer_succ, pochhammer_one]
      push_cast
      rw [show c + d - a - b - 1 + 1 = c + d - a - b by ring,
        show c + d - a - b - 1 + 2 = c + d - a - b + 1 by ring]
    have hdup := pochhammer_two_mul (c + d - a - b + 1) n
    rw [show (c + d - a - b + 1 + 1) / 2 = (c + d - a - b + 2) / 2 by ring] at hdup
    rw [← hu2, hu2', hdup]
  generalize negQuarterClassicalPoly a b c d n = Ppoly
  generalize pochhammer b n * pochhammer (c - a) n * pochhammer (d - b) n = Pnum
  calc
    d * (c + d - a - b - 1) * (c + d - a - b) *
        ((Ppoly / ((c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ)) *
          (d + 2 * (n : ℝ)))) *
          ((-1 : ℝ) ^ n * (Pnum * pochhammer (d - a) (2 * n) /
            (pochhammer c n * pochhammer d (2 * n) *
              pochhammer (c + d - a - b - 1) (2 * n)))))
        = d * (c + d - a - b - 1) * (c + d - a - b) * (-1 : ℝ) ^ n *
            pochhammer (d - a) (2 * n) * Pnum * Ppoly /
            (pochhammer c n * (pochhammer d (2 * n) * (d + 2 * (n : ℝ))) *
              (pochhammer (c + d - a - b - 1) (2 * n) *
                ((c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ))))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    _ = d * (c + d - a - b - 1) * (c + d - a - b) * (-1 : ℝ) ^ n *
          ((4 : ℝ) ^ n * pochhammer ((d - a) / 2) n * pochhammer ((d - a + 1) / 2) n) *
          Pnum * Ppoly /
          (pochhammer c n *
            (d * ((4 : ℝ) ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n)) *
            ((c + d - a - b - 1) * (c + d - a - b) *
              ((4 : ℝ) ^ n * pochhammer ((c + d - a - b + 1) / 2) n *
                pochhammer ((c + d - a - b + 2) / 2) n))) := by
          rw [hda_dup, hd_shift, hu_shift]
    _ = (-1 / 4 : ℝ) ^ n *
          (pochhammer ((d - a) / 2) n * pochhammer ((d - a + 1) / 2) n /
            (pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n *
              pochhammer ((c + d - a - b + 1) / 2) n *
              pochhammer ((c + d - a - b + 2) / 2) n)) *
          (Pnum / pochhammer c n) * Ppoly := by
          have h4n : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
          rw [show (-1 / 4 : ℝ) ^ n = (-1 : ℝ) ^ n / (4 : ℝ) ^ n by rw [div_pow]]
          field_simp [hd0, hu0, hu1, hcn_ne, hd1_ne, hd2_ne, hq1_ne, hq2_ne, h4n]

/-! ### Part 2: Section 3.5 Adamchik--Wagon BBP Formula and Section 4.2 Examples 9--10 -/

private lemma pochhammer_div_add_one {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (n : ℕ) :
    pochhammer x n / pochhammer (x + 1) n = x / (x + n) := by
  have hden : pochhammer (x + 1) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hx (j + 1) (by push_cast; linear_combination hj)
  have hxn : x + n ≠ 0 := hx n
  rw [div_eq_div_iff hden hxn]
  exact (pochhammer_succ x n).symm.trans (pochhammer_succ_left x n)

/-- **Section 3.5 (Adamchik--Wagon BBP-type formula for `π`)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (2 / (4 * n + 1) + 2 / (4 * n + 2) + 1 / (4 * n + 3))) π`. -/
theorem adamchik_wagon_bbp_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (2 / (4 * (n : ℝ) + 1) + 2 / (4 * (n : ℝ) + 2) + 1 / (4 * (n : ℝ) + 3)))
      Real.pi := by
  have hcl := theoremnegquart_classical (a := 1 / 2) (b := 1 / 2) (c := 3 / 2) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hgauss := hasSum_gauss_hypergeom_symm (a := 1 / 2) (b := 1 / 2) (c := 3 / 2)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (3 / 2) * Real.Gamma (3 / 2 - 1 / 2 - 1 / 2) /
      (Real.Gamma (3 / 2 - 1 / 2) * Real.Gamma (3 / 2 - 1 / 2)) = Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) - 1 / 2 - 1 / 2 = 1 / 2 by norm_num,
      show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, gamma_three_halves, Real.Gamma_one_half_eq,
      Real.Gamma_one]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc
      Real.sqrt Real.pi / 2 * Real.sqrt Real.pi / (1 * 1)
          = (Real.sqrt Real.pi * Real.sqrt Real.pi) / 2 := by ring
      _ = Real.pi / 2 := by rw [hsq]
  rw [hgauss_val] at hgauss
  rw [hgauss.tsum_eq] at hcl
  have hscale := hcl.mul_left (8 / 3 : ℝ)
  have hval : (8 / 3 : ℝ) *
      (1 * (3 / 2 + 1 - 1 / 2 - 1 / 2 - 1) * (3 / 2 + 1 - 1 / 2 - 1 / 2) * (Real.pi / 2)) =
      Real.pi := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((1 : ℝ) - 1 / 2) / 2 = 1 / 4 ∧ ((1 : ℝ) - 1 / 2 + 1) / 2 = 3 / 4 ∧
      ((1 : ℝ) + 1) / 2 = 1 ∧ ((1 : ℝ) + 2) / 2 = 3 / 2 ∧
      ((3 / 2 : ℝ) + 1 - 1 / 2 - 1 / 2 + 1) / 2 = 5 / 4 ∧
      ((3 / 2 : ℝ) + 1 - 1 / 2 - 1 / 2 + 2) / 2 = 7 / 4 ∧
      (3 / 2 : ℝ) - 1 / 2 = 1 ∧ (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hpoly : negQuarterClassicalPoly (1 / 2) (1 / 2) (3 / 2) 1 n =
      (40 * (n : ℝ) ^ 3 + 62 * (n : ℝ) ^ 2 + 31 * (n : ℝ) + 5) / 4 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr14 := pochhammer_div_add_one (x := 1 / 4) (fun m ↦ by positivity) n
  have hr34 := pochhammer_div_add_one (x := 3 / 4) (fun m ↦ by positivity) n
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hr14
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hr34
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n /
        (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
          pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n /
          pochhammer (3 / 2 : ℝ) n) =
      (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) *
        (pochhammer (3 / 4 : ℝ) n / pochhammer (7 / 4 : ℝ) n) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) ^ 2 := by
    field_simp [h1, h32, h54, h74]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr14, hr34, hr12]
  have d1 : (1 / 4 : ℝ) + n ≠ 0 := by positivity
  have d2 : (3 / 4 : ℝ) + n ≠ 0 := by positivity
  have d3 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  have d4 : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
  have d5 : 4 * (n : ℝ) + 2 ≠ 0 := by positivity
  have d6 : 4 * (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp [d1, d2, d3, d4, d5, d6]
  ring

/-- **Section 4.2 Example 9 (Chu--Zhang Example 85, `18 G`)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer (1 / 2) n * pochhammer 1 n ^ 3 /`
` (pochhammer (5 / 4) n ^ 2 * pochhammer (7 / 4) n ^ 2)) * (40 * n ^ 2 + 56 * n + 19))`
`(18 * Real.catalanConstant)`. -/
theorem chu_zhang_ex85_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n ^ 3 /
          (pochhammer (5 / 4 : ℝ) n ^ 2 * pochhammer (7 / 4 : ℝ) n ^ 2)) *
        (40 * (n : ℝ) ^ 2 + 56 * (n : ℝ) + 19))
      (18 * Real.catalanConstant) := by
  have hcl := theoremnegquart_classical (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 3 / 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_catalan_hypergeom.tsum_eq] at hcl
  have hscale := hcl.mul_left 8
  have hval : 8 * ((3 / 2 : ℝ) * (3 / 2 + 3 / 2 - 1 / 2 - 1 - 1) *
      (3 / 2 + 3 / 2 - 1 / 2 - 1) * (2 * Real.catalanConstant)) = 18 * Real.catalanConstant := by
    ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((3 / 2 : ℝ) - 1 / 2) / 2 = 1 / 2 ∧ ((3 / 2 : ℝ) - 1 / 2 + 1) / 2 = 1 ∧
      ((3 / 2 : ℝ) + 1) / 2 = 5 / 4 ∧ ((3 / 2 : ℝ) + 2) / 2 = 7 / 4 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 / 2 - 1 + 1) / 2 = 5 / 4 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 / 2 - 1 + 2) / 2 = 7 / 4 ∧
      (3 / 2 : ℝ) - 1 / 2 = 1 ∧ (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  have hpoly : negQuarterClassicalPoly (1 / 2) 1 (3 / 2) (3 / 2) n =
      (2 * (n : ℝ) + 1) * (40 * (n : ℝ) ^ 2 + 56 * (n : ℝ) + 19) / 8 := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n /
        (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
          pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        (pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n /
          pochhammer (3 / 2 : ℝ) n) =
      (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n ^ 3 /
        (pochhammer (5 / 4 : ℝ) n ^ 2 * pochhammer (7 / 4 : ℝ) n ^ 2)) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) := by
    field_simp [h32, h54, h74]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr12]
  have d1 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  field_simp [d1]
  ring

/-- **Section 4.2 Example 10 (Chu Example 33, `2 π^2 / 3`)**:
`HasSum (fun n ↦ (-1 / 4) ^ n * (pochhammer 1 n / pochhammer (3 / 2) n) *`
` ((10 * n + 7) / ((n + 1) * (2 * n + 1)))) (2 * π ^ 2 / 3)`. -/
theorem chu_ex10_sum :
    HasSum (fun n : ℕ ↦
      (-1 / 4 : ℝ) ^ n * (pochhammer (1 : ℝ) n / pochhammer (3 / 2 : ℝ) n) *
        ((10 * (n : ℝ) + 7) / (((n : ℝ) + 1) * (2 * (n : ℝ) + 1))))
      (2 * Real.pi ^ 2 / 3) := by
  have hcl := theoremnegquart_classical (a := 1) (b := 1) (c := 2) (d := 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_basel_hypergeom.tsum_eq] at hcl
  have hval : (2 : ℝ) * (2 + 2 - 1 - 1 - 1) * (2 + 2 - 1 - 1) * (Real.pi ^ 2 / 6) =
      2 * Real.pi ^ 2 / 3 := by ring
  rw [hval] at hcl
  refine hcl.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((2 : ℝ) - 1) / 2 = 1 / 2 ∧ ((2 : ℝ) - 1 + 1) / 2 = 1 ∧
      ((2 : ℝ) + 1) / 2 = 3 / 2 ∧ ((2 : ℝ) + 2) / 2 = 2 ∧
      ((2 : ℝ) + 2 - 1 - 1 + 1) / 2 = 3 / 2 ∧ ((2 : ℝ) + 2 - 1 - 1 + 2) / 2 = 2 ∧
      (2 : ℝ) - 1 = 1 := by norm_num
  have hpoly : negQuarterClassicalPoly 1 1 2 2 n =
      ((n : ℝ) + 1) ^ 2 * (10 * (n : ℝ) + 7) := by
    rw [negQuarterClassicalPoly_apply]; ring
  have hr12 := pochhammer_div_add_one (x := 1 / 2) (fun m ↦ by positivity) n
  have hr1 := pochhammer_div_add_one (x := 1) (fun m ↦ by positivity) n
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hr1
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2 : pochhammer (2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2, hpoly]
  have hrew : (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n /
        (pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n *
          pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n /
          pochhammer (2 : ℝ) n) =
      (pochhammer (1 : ℝ) n / pochhammer (3 / 2 : ℝ) n) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) *
        (pochhammer (1 : ℝ) n / pochhammer (2 : ℝ) n) ^ 3 := by
    field_simp [h32, h2]
  rw [mul_assoc ((-1 / 4 : ℝ) ^ n), hrew, hr12, hr1]
  have d1 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
  have d2 : (1 : ℝ) + n ≠ 0 := by positivity
  have d3 : (n : ℝ) + 1 ≠ 0 := by positivity
  have d4 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [d1, d2, d3, d4]
  ring

end Papers.arxiv_2602_14314
