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
# Classical `q → 1` Section 4.5 `-1/27` WZ Theorem and Examples 38--40 Series

This module proves under standard Lean axioms the classical (`q → 1`) WZ transformation
underlying Section 4.5 of John M. Campbell's paper *"The construction of
$q$-analogues via $_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`),
together with all three accelerated `-1/27` hypergeometric series evaluations in Examples 38--40:

1. **General classical Section 4.5 `-1/27` WZ identity (`theoremnegtwentyseventh_classical`)**:
   for real parameters `a, b, c, d : ℝ` with `a + b + 1 < c + d` and non-pole denominators
   `c + m ≠ 0`, `d + m ≠ 0`, expresses
   `c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1) * ₃F₂(a, b, 1; c, d | 1)`
   as an accelerated `-1 / 27`-rate hypergeometric series with degree-`5` polynomial factor
   `negTwentySeventhClassicalPoly a b c d n`.
2. **Section 4.5 Example 38 (`chu_zhang_ex27_sum`)**: Chu--Zhang's `-1/27` series for `15 π / 8`,
   proved via `theoremnegtwentyseventh_classical` at `(a, b, c, d) = (1/2, 1/2, 3/2, 1)` and
   `hasSum_gauss_hypergeom_symm`.
3. **Section 4.5 Example 39 (`chu_zhang_ex25_sum`)**: Chu--Zhang's `-1/27` series for `π^2 / 2`,
   proved via `theoremnegtwentyseventh_classical` at `(a, b, c, d) = (1, 1, 2, 2)` and
   `hasSum_basel_hypergeom`.
4. **Section 4.5 Example 40 (`chu_zhang_ex29_sum`)**: Chu--Zhang's `-1/27` series for `30 G`,
   proved via `theoremnegtwentyseventh_classical` at `(a, b, c, d) = (1, 1/2, 3/2, 3/2)` and
   `hasSum_catalan_hypergeom`.

## Main declarations

* `Papers.arxiv_2602_14314.negTwentySeventhClassicalPoly`,
  `Papers.arxiv_2602_14314.negTwentySeventhClassicalPoly_def`,
  `Papers.arxiv_2602_14314.negTwentySeventhClassicalPoly_apply`,
  `Papers.arxiv_2602_14314.theoremnegtwentyseventh_classical`.
* `Papers.arxiv_2602_14314.chu_zhang_ex27_sum`,
  `Papers.arxiv_2602_14314.chu_zhang_ex25_sum`,
  `Papers.arxiv_2602_14314.chu_zhang_ex29_sum`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{inputfor27}` (lines 1492--1500, classical `q → 1` limit):
    `negTwentySeventhClassicalPoly`, `theoremnegtwentyseventh_classical`.
  - Section 4.5 Example 38 (lines 1525--1530): `chu_zhang_ex27_sum`.
  - Section 4.5 Example 39 (lines 1553--1558): `chu_zhang_ex25_sum`.
  - Section 4.5 Example 40 (lines 1587--1592): `chu_zhang_ex29_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Classical `q → 1` WZ Theorem for Section 4.5 (`-1/27` Rate) -/

section TheoremNegTwentySeventhClassical

private def negTwentySeventhPolyAux (x y u v k : ℝ) : ℝ :=
  (u + k) * (v + k) * (u + v - x - y + 1) *
      ((u + v - x - y) * k + (u + v) * (u + v - x - y - 1) - u * v + x * y + x + y) +
    (u - x) * (u - y) * (v - x) * (v - y) * (u + v - x + 1 + k)

/-- Classical `q → 1` degree-`5` polynomial factor `p_cl(n)` for the Section 4.5 `-1 / 27` WZ
seed (`x = a`, `y = b + n`, `u = c + 2n`, `v = d + 2n`). -/
@[expose] def negTwentySeventhClassicalPoly (a b c d : ℝ) (n : ℕ) : ℝ :=
  (c + 2 * n) * (d + 2 * n) * (c + d - a - b + 1 + 3 * n) *
      ((c + d + 4 * n) * (c + d - a - b - 1 + 3 * n) -
        (c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n)) +
    (c - a + 2 * n) * (c - b + n) * (d - a + 2 * n) * (d - b + n) * (c + d - a + 1 + 4 * n)

theorem negTwentySeventhClassicalPoly_def (a b c d : ℝ) :
    negTwentySeventhClassicalPoly a b c d = fun n : ℕ ↦
      (c + 2 * n) * (d + 2 * n) * (c + d - a - b + 1 + 3 * n) *
          ((c + d + 4 * n) * (c + d - a - b - 1 + 3 * n) -
            (c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n)) +
        (c - a + 2 * n) * (c - b + n) * (d - a + 2 * n) * (d - b + n) *
          (c + d - a + 1 + 4 * n) :=
  rfl

@[simp, grind =]
theorem negTwentySeventhClassicalPoly_apply (a b c d : ℝ) (n : ℕ) :
    negTwentySeventhClassicalPoly a b c d n =
      (c + 2 * n) * (d + 2 * n) * (c + d - a - b + 1 + 3 * n) *
          ((c + d + 4 * n) * (c + d - a - b - 1 + 3 * n) -
            (c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n)) +
        (c - a + 2 * n) * (c - b + n) * (d - a + 2 * n) * (d - b + n) *
          (c + d - a + 1 + 4 * n) :=
  rfl

private lemma negTwentySeventhPolyAux_zero (a b c d : ℝ) (n : ℕ) :
    negTwentySeventhPolyAux a (b + n) (c + 2 * n) (d + 2 * n) 0 =
      negTwentySeventhClassicalPoly a b c d n := by
  dsimp only [negTwentySeventhPolyAux]
  rw [negTwentySeventhClassicalPoly_apply]
  ring

private noncomputable def negTwentySeventhClassicalCseq (a b c d : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n *
    (pochhammer b n * pochhammer (c - b) n * pochhammer (d - b) n *
      pochhammer (c - a) (2 * n) * pochhammer (d - a) (2 * n) /
      (pochhammer c (2 * n) * pochhammer d (2 * n) *
        pochhammer (c + d - a - b - 1) (3 * n)))

private noncomputable def negTwentySeventhClassicalFbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  (pochhammer a k * pochhammer (b + n) k /
    (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k)) *
    negTwentySeventhClassicalCseq a b c d n

private noncomputable def negTwentySeventhClassicalRbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  negTwentySeventhPolyAux a (b + n) (c + 2 * n) (d + 2 * n) k /
    ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) * (c + d - a - b + 1 + 3 * n) *
      (c + 2 * n + k) * (d + 2 * n + k))

private noncomputable def negTwentySeventhClassicalGbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  negTwentySeventhClassicalRbar a b c d n k * negTwentySeventhClassicalFbar a b c d n k

private lemma negTwentySeventhClassicalFbar_combined (a b c d : ℝ) (n k : ℕ) :
    negTwentySeventhClassicalFbar a b c d n k =
      (-1 : ℝ) ^ n *
        (pochhammer a k * pochhammer b (n + k) * pochhammer (c - b) n *
          pochhammer (d - b) n * pochhammer (c - a) (2 * n) * pochhammer (d - a) (2 * n)) /
        (pochhammer c (2 * n + k) * pochhammer d (2 * n + k) *
          pochhammer (c + d - a - b - 1) (3 * n)) := by
  dsimp only [negTwentySeventhClassicalFbar, negTwentySeventhClassicalCseq]
  have hb : pochhammer b (n + k) = pochhammer b n * pochhammer (b + n) k := pochhammer_add b n k
  have hc : pochhammer c (2 * n + k) = pochhammer c (2 * n) * pochhammer (c + 2 * n) k := by
    simpa [Nat.cast_mul] using pochhammer_add c (2 * n) k
  have hd : pochhammer d (2 * n + k) = pochhammer d (2 * n) * pochhammer (d + 2 * n) k := by
    simpa [Nat.cast_mul] using pochhammer_add d (2 * n) k
  rw [hb, hc, hd]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma negTwentySeventhClassical_wz_alg {x y u v kr : ℝ}
    (huk : u + kr ≠ 0) (huk1 : u + kr + 1 ≠ 0)
    (hvk : v + kr ≠ 0) (hvk1 : v + kr + 1 ≠ 0)
    (hw1 : u + v - x - y - 1 ≠ 0) (hw0 : u + v - x - y ≠ 0)
    (hw2 : u + v - x - y + 1 ≠ 0) :
    (-(u - x) * (u - x + 1) * (v - x) * (v - x + 1) * (u - y) * (v - y) * (y + kr) /
        ((u + v - x - y - 1) * (u + v - x - y) * (u + v - x - y + 1) *
          (u + kr) * (u + kr + 1) * (v + kr) * (v + kr + 1))) - 1 =
      (negTwentySeventhPolyAux x y u v (kr + 1) /
          ((u + v - x - y - 1) * (u + v - x - y) * (u + v - x - y + 1) *
            (u + kr + 1) * (v + kr + 1)) *
          ((x + kr) * (y + kr) / ((u + kr) * (v + kr))) -
        negTwentySeventhPolyAux x y u v kr /
          ((u + v - x - y - 1) * (u + v - x - y) * (u + v - x - y + 1) *
            (u + kr) * (v + kr))) := by
  dsimp only [negTwentySeventhPolyAux]
  field_simp [huk, huk1, hvk, hvk1, hw1, hw0, hw2]
  ring

private lemma isWZPair_negTwentySeventhClassicalFbar {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    IsWZPair (negTwentySeventhClassicalFbar a b c d)
      (negTwentySeventhClassicalGbar a b c d) := by
  rw [isWZPair_iff]
  intro n k
  set x : ℝ := a
  set y : ℝ := b + n
  set u : ℝ := c + 2 * (n : ℝ)
  set v : ℝ := d + 2 * (n : ℝ)
  have huk : u + k ≠ 0 := fun hh ↦ hc (2 * n + k) (by push_cast; linear_combination hh)
  have huk1 : u + k + 1 ≠ 0 := fun hh ↦ hc (2 * n + k + 1) (by push_cast; linear_combination hh)
  have hvk : v + k ≠ 0 := fun hh ↦ hd (2 * n + k) (by push_cast; linear_combination hh)
  have hvk1 : v + k + 1 ≠ 0 := fun hh ↦ hd (2 * n + k + 1) (by push_cast; linear_combination hh)
  have hw1 : u + v - x - y - 1 ≠ 0 := by
    dsimp only [x, y, u, v]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw0 : u + v - x - y ≠ 0 := by
    dsimp only [x, y, u, v]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw2 : u + v - x - y + 1 ≠ 0 := by
    dsimp only [x, y, u, v]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hF_step : negTwentySeventhClassicalFbar a b c d (n + 1) k =
      (-(u - x) * (u - x + 1) * (v - x) * (v - x + 1) * (u - y) * (v - y) * (y + k) /
        ((u + v - x - y - 1) * (u + v - x - y) * (u + v - x - y + 1) *
          (u + k) * (u + k + 1) * (v + k) * (v + k + 1))) *
        negTwentySeventhClassicalFbar a b c d n k := by
    rw [negTwentySeventhClassicalFbar_combined a b c d (n + 1) k,
      negTwentySeventhClassicalFbar_combined a b c d n k, pow_succ,
      show n + 1 + k = (n + k) + 1 by omega,
      show 2 * (n + 1) + k = ((2 * n + k) + 1) + 1 by omega,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      show 3 * (n + 1) = ((3 * n + 1) + 1) + 1 by omega,
      pochhammer_succ b (n + k), pochhammer_succ (c - b) n, pochhammer_succ (d - b) n,
      pochhammer_succ (c - a) (2 * n + 1), pochhammer_succ (c - a) (2 * n),
      pochhammer_succ (d - a) (2 * n + 1), pochhammer_succ (d - a) (2 * n),
      pochhammer_succ c ((2 * n + k) + 1), pochhammer_succ c (2 * n + k),
      pochhammer_succ d ((2 * n + k) + 1), pochhammer_succ d (2 * n + k),
      pochhammer_succ (c + d - a - b - 1) ((3 * n + 1) + 1),
      pochhammer_succ (c + d - a - b - 1) (3 * n + 1),
      pochhammer_succ (c + d - a - b - 1) (3 * n)]
    dsimp only [x, y, u, v]
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring
  have hF_k1 : negTwentySeventhClassicalFbar a b c d n (k + 1) =
      ((x + k) * (y + k) / ((u + k) * (v + k))) *
        negTwentySeventhClassicalFbar a b c d n k := by
    have hcn_k : pochhammer (c + 2 * n) k ≠ 0 :=
      pochhammer_ne_zero fun j _ hj ↦ hc (2 * n + j) (by push_cast; linear_combination hj)
    have hdn_k : pochhammer (d + 2 * n) k ≠ 0 :=
      pochhammer_ne_zero fun j _ hj ↦ hd (2 * n + j) (by push_cast; linear_combination hj)
    dsimp only [negTwentySeventhClassicalFbar, x, y, u, v]
    rw [pochhammer_succ a k, pochhammer_succ (b + n) k,
      pochhammer_succ (c + 2 * n) k, pochhammer_succ (d + 2 * n) k]
    generalize pochhammer a k = pa
    generalize pochhammer (b + n) k = pb
    generalize pochhammer (c + 2 * n) k = pc at hcn_k
    generalize pochhammer (d + 2 * n) k = pd at hdn_k
    generalize negTwentySeventhClassicalCseq a b c d n = cn
    field_simp [hcn_k, hdn_k, huk, hvk]
  have halg := negTwentySeventhClassical_wz_alg huk huk1 hvk hvk1 hw1 hw0 hw2
  have hR1 : negTwentySeventhClassicalRbar a b c d n (k + 1) =
      negTwentySeventhPolyAux x y u v (k + 1) /
        ((u + v - x - y - 1) * (u + v - x - y) * (u + v - x - y + 1) *
          (u + k + 1) * (v + k + 1)) := by
    dsimp only [negTwentySeventhClassicalRbar, x, y, u, v]
    push_cast
    congr 1
    ring
  have hR0 : negTwentySeventhClassicalRbar a b c d n k =
      negTwentySeventhPolyAux x y u v k /
        ((u + v - x - y - 1) * (u + v - x - y) * (u + v - x - y + 1) *
          (u + k) * (v + k)) := by
    dsimp only [negTwentySeventhClassicalRbar, x, y, u, v]
    congr 1
    ring
  dsimp only [negTwentySeventhClassicalGbar]
  rw [hF_step, hF_k1, hR1, hR0]
  linear_combination halg * negTwentySeventhClassicalFbar a b c d n k

private lemma negTwentySeventhClassicalCseq_succ (a b c d : ℝ) (n : ℕ) :
    negTwentySeventhClassicalCseq a b c d (n + 1) =
      (-(b + n) * (c - b + n) * (d - b + n) * (c - a + 2 * n) * (c - a + 2 * n + 1) *
          (d - a + 2 * n) * (d - a + 2 * n + 1) /
        ((c + 2 * n) * (c + 2 * n + 1) * (d + 2 * n) * (d + 2 * n + 1) *
          (c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
          (c + d - a - b + 1 + 3 * n))) *
        negTwentySeventhClassicalCseq a b c d n := by
  dsimp only [negTwentySeventhClassicalCseq]
  rw [pow_succ, pochhammer_succ b n, pochhammer_succ (c - b) n, pochhammer_succ (d - b) n,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    show 3 * (n + 1) = ((3 * n + 1) + 1) + 1 by omega,
    pochhammer_succ (c - a) (2 * n + 1), pochhammer_succ (c - a) (2 * n),
    pochhammer_succ (d - a) (2 * n + 1), pochhammer_succ (d - a) (2 * n),
    pochhammer_succ c (2 * n + 1), pochhammer_succ c (2 * n),
    pochhammer_succ d (2 * n + 1), pochhammer_succ d (2 * n),
    pochhammer_succ (c + d - a - b - 1) ((3 * n + 1) + 1),
    pochhammer_succ (c + d - a - b - 1) (3 * n + 1),
    pochhammer_succ (c + d - a - b - 1) (3 * n)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma summable_pow_six_mul_abs_negTwentySeventhCseq (a b c d : ℝ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 6 * |negTwentySeventhClassicalCseq a b c d n|) := by
  let fac : ℕ → ℝ := fun n ↦
    (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 6 *
      |-(b + n) * (c - b + n) * (d - b + n) * (c - a + 2 * n) * (c - a + 2 * n + 1) *
          (d - a + 2 * n) * (d - a + 2 * n + 1) /
        ((c + 2 * n) * (c + 2 * n + 1) * (d + 2 * n) * (d + 2 * n + 1) *
          (c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
          (c + d - a - b + 1 + 3 * n))|
  have hlin : ∀ m : ℝ, ∀ α : ℝ,
      Tendsto (fun n : ℕ ↦ (α + m * (n : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 m) := fun m α ↦ by
    have h : Tendsto (fun n : ℕ ↦ m + (α - m) / ((n : ℝ) + 1)) atTop (𝓝 (m + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h
    exact h.congr fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]; ring
  have hfac_lim : Tendsto fac atTop (𝓝 (1 / 27 : ℝ)) := by
    have hn1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa [one_mul, add_comm] using hlin 1 2
    have h1 : ∀ α : ℝ, Tendsto (fun n : ℕ ↦ (α + (n : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
      fun α ↦ (hlin 1 α).congr fun n ↦ by rw [one_mul]
    have h2 := hlin 2
    have h3 := hlin 3
    have hnum := (((((((h1 b).neg).mul (h1 (c - b))).mul (h1 (d - b))).mul
      (h2 (c - a))).mul (h2 (c - a + 1))).mul (h2 (d - a))).mul (h2 (d - a + 1))
    have hden := ((((((h2 c).mul (h2 (c + 1))).mul (h2 d)).mul (h2 (d + 1))).mul
      (h3 (c + d - a - b - 1))).mul (h3 (c + d - a - b))).mul (h3 (c + d - a - b + 1))
    have hq := (hnum.div hden (by norm_num)).abs
    have htot := (hn1.pow 6).mul hq
    rw [one_pow, one_mul,
      show |(-1 * 1 * 1 * 2 * 2 * 2 * 2 / (2 * 2 * 2 * 2 * 3 * 3 * 3) : ℝ)| = 1 / 27 by
        norm_num] at htot
    have hcancel7 : ∀ (s : ℝ), s ≠ 0 →
        ∀ x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 : ℝ,
        ((x1 / s) * (x2 / s) * (x3 / s) * (x4 / s) * (x5 / s) * (x6 / s) * (x7 / s)) /
          ((y1 / s) * (y2 / s) * (y3 / s) * (y4 / s) * (y5 / s) * (y6 / s) * (y7 / s)) =
        (x1 * x2 * x3 * x4 * x5 * x6 * x7) / (y1 * y2 * y3 * y4 * y5 * y6 * y7) := by
      intro s hs x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7
      calc
        ((x1 / s) * (x2 / s) * (x3 / s) * (x4 / s) * (x5 / s) * (x6 / s) * (x7 / s)) /
            ((y1 / s) * (y2 / s) * (y3 / s) * (y4 / s) * (y5 / s) * (y6 / s) * (y7 / s))
            = ((x1 * x2 * x3 * x4 * x5 * x6 * x7) / s ^ 7) /
                ((y1 * y2 * y3 * y4 * y5 * y6 * y7) / s ^ 7) := by ring
        _ = (x1 * x2 * x3 * x4 * x5 * x6 * x7) / (y1 * y2 * y3 * y4 * y5 * y6 * y7) :=
          div_div_div_cancel_right₀ (pow_ne_zero 7 hs) _ _
    refine htot.congr' (Eventually.of_forall fun n ↦ ?_)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [fac, Pi.div_apply]
    rw [show -((b + (n : ℝ)) / ((n : ℝ) + 1)) = (-(b + n)) / ((n : ℝ) + 1) by ring,
      hcancel7 ((n : ℝ) + 1) hn,
      show c - a + 1 + 2 * (n : ℝ) = c - a + 2 * n + 1 by ring,
      show d - a + 1 + 2 * (n : ℝ) = d - a + 2 * n + 1 by ring,
      show c + 1 + 2 * (n : ℝ) = c + 2 * n + 1 by ring,
      show d + 1 + 2 * (n : ℝ) = d + 2 * n + 1 by ring,
      show c + d - a - b + 1 + 3 * (n : ℝ) = c + d - a - b + 1 + 3 * n by ring]
  have hstep : ∀ᶠ n : ℕ in atTop,
      (((n + 1 : ℕ) : ℝ) + 1) ^ 6 * |negTwentySeventhClassicalCseq a b c d (n + 1)| =
        fac n * (((n : ℝ) + 1) ^ 6 * |negTwentySeventhClassicalCseq a b c d n|) := by
    refine Eventually.of_forall fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [fac]
    rw [negTwentySeventhClassicalCseq_succ a b c d n, abs_mul]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    field_simp [hn1]
  have hsn := summable_norm_of_tendsto_factor_lt_one
    (f := fun n : ℕ ↦ ((n : ℝ) + 1) ^ 6 * |negTwentySeventhClassicalCseq a b c d n|)
    (by rw [Real.norm_eq_abs]; norm_num : ‖(1 / 27 : ℝ)‖ < 1) hfac_lim hstep
  exact hsn.congr fun n ↦
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) 6) (abs_nonneg _))

private lemma pochhammer_nonneg_27 {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ pochhammer x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma abs_pochhammer_le_abs_27 (a : ℝ) (k : ℕ) :
    |pochhammer a k| ≤ pochhammer |a| k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ, pochhammer_succ, abs_mul]
    have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)
    have hk : |a + (k : ℝ)| ≤ |a| + (k : ℝ) := by
      calc |a + (k : ℝ)| ≤ |a| + |(k : ℝ)| := abs_add_le a (k : ℝ)
        _ = |a| + (k : ℝ) := by rw [hk_abs]
    exact mul_le_mul ih hk (abs_nonneg _) (pochhammer_nonneg_27 (abs_nonneg a) k)

private lemma tendsto_negTwentySeventhClassicalFbar_zero (a b c d : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ negTwentySeventhClassicalFbar a b c d N k) atTop (𝓝 0) := by
  have hC_sum := summable_pow_six_mul_abs_negTwentySeventhCseq a b c d
  have hC_zero : Tendsto (fun N : ℕ ↦ |negTwentySeventhClassicalCseq a b c d N|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 6 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact le_mul_of_one_le_left (abs_nonneg _) h1) hC_sum.tendsto_atTop_zero
  obtain ⟨N₁, hN₁_c, hN₁_bd⟩ : ∃ N₁ : ℕ, |c| + 1 ≤ N₁ ∧ |b| + |d| + 1 ≤ N₁ :=
    ⟨Nat.ceil (max (|c| + 1) (|b| + |d| + 1)),
      (le_max_left _ _).trans (Nat.le_ceil _),
      (le_max_right _ _).trans (Nat.le_ceil _)⟩
  have hrat_le1 : ∀ᶠ N : ℕ in atTop,
      |pochhammer (b + N) k / (pochhammer (c + 2 * N) k * pochhammer (d + 2 * N) k)| ≤ 1 := by
    refine eventually_atTop.mpr ⟨N₁, fun N hN ↦ ?_⟩
    have hN' : (N₁ : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hc1 : 1 ≤ c + 2 * (N : ℝ) := by linarith [neg_le_abs c]
    have hd1 : 1 ≤ d + 2 * (N : ℝ) := by linarith [neg_le_abs d, abs_nonneg b]
    have hpc1 : 1 ≤ pochhammer (c + 2 * (N : ℝ)) k := by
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
        exact mul_le_mul ih hfac (abs_nonneg _) (pochhammer_nonneg_27 (by linarith) m)
    have hpd_pos : 0 < pochhammer (d + 2 * (N : ℝ)) k := pochhammer_pos (by linarith) k
    have hpc_pos : 0 < pochhammer (c + 2 * (N : ℝ)) k := by linarith
    rw [abs_div, abs_of_pos (mul_pos hpc_pos hpd_pos), div_le_one (mul_pos hpc_pos hpd_pos)]
    exact hpb_le.trans (le_mul_of_one_le_left hpd_pos.le hpc1)
  have hlim : Tendsto (fun N : ℕ ↦ |pochhammer a k| *
      |negTwentySeventhClassicalCseq a b c d N|) atTop (𝓝 0) := by
    simpa only [mul_zero] using hC_zero.const_mul |pochhammer a k|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.norm_eq_abs] using
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (by
      filter_upwards [hrat_le1] with N hN
      dsimp only [negTwentySeventhClassicalFbar]
      rw [mul_div_assoc, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) hN) (abs_nonneg _)) hlim

private lemma negTwentySeventhClassicalRbar_decomp_alg
    {w1 w0 w2 uk vk uv xy x y ca cb da db uxp1 uv_s kr : ℝ}
    (hw1 : w1 ≠ 0) (hw0 : w0 ≠ 0) (hw2 : w2 ≠ 0) (huk : uk ≠ 0) (hvk : vk ≠ 0)
    (hw0_eq : w0 = w1 + 1) (hw2_eq : w2 = w1 + 2) :
    (uk * vk * w2 * (w0 * kr + uv_s * w1 - uv + xy + x + y) +
        ca * cb * da * db * (vk + uxp1)) / (w1 * w0 * w2 * uk * vk) =
      (kr + 1) / w1 + (uv_s / w0 + (-uv + xy + x + y - w0) / (w1 * w0)) +
        (ca * cb * da * db / (w1 * w0 * w2)) * (1 / uk) +
        (ca * uxp1 * cb * da * db / (w1 * w0 * w2)) * (1 / uk) * (1 / vk) := by
  subst hw0_eq hw2_eq
  field_simp [hw1, hw0, hw2, huk, hvk]
  ring

private lemma negTwentySeventhClassicalRbar_decomp {a b c d : ℝ} {n k : ℕ}
    (hw1 : c + d - a - b - 1 + 3 * (n : ℝ) ≠ 0)
    (hw0 : c + d - a - b + 3 * (n : ℝ) ≠ 0)
    (hw2 : c + d - a - b + 1 + 3 * (n : ℝ) ≠ 0)
    (huk : c + 2 * (n : ℝ) + k ≠ 0)
    (hvk : d + 2 * (n : ℝ) + k ≠ 0) :
    negTwentySeventhClassicalRbar a b c d n k =
      ((k : ℝ) + 1) / (c + d - a - b - 1 + 3 * n) +
        ((c + d + 4 * n) / (c + d - a - b + 3 * n) +
          (-(c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n) -
            (c + d - a - b + 3 * n)) /
            ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n))) +
        ((c - a + 2 * n) * (c - b + n) * (d - a + 2 * n) * (d - b + n) /
            ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
              (c + d - a - b + 1 + 3 * n))) * (1 / (c + 2 * n + k)) +
        ((c - a + 2 * n) * (c - a + 2 * n + 1) * (c - b + n) * (d - a + 2 * n) * (d - b + n) /
            ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
              (c + d - a - b + 1 + 3 * n))) *
          (1 / (c + 2 * n + k)) * (1 / (d + 2 * n + k)) := by
  dsimp only [negTwentySeventhClassicalRbar, negTwentySeventhPolyAux]
  have h1 : c + 2 * (n : ℝ) + (d + 2 * (n : ℝ)) - a - (b + (n : ℝ)) + 1 =
      c + d - a - b + 1 + 3 * (n : ℝ) := by ring
  have h2 : c + 2 * (n : ℝ) + (d + 2 * (n : ℝ)) - a - (b + (n : ℝ)) =
      c + d - a - b + 3 * (n : ℝ) := by ring
  have h3 : c + 2 * (n : ℝ) + (d + 2 * (n : ℝ)) - a - (b + (n : ℝ)) - 1 =
      c + d - a - b - 1 + 3 * (n : ℝ) := by ring
  have h4 : c + 2 * (n : ℝ) + (d + 2 * (n : ℝ)) = c + d + 4 * (n : ℝ) := by ring
  have h5 : c + 2 * (n : ℝ) + (d + 2 * (n : ℝ)) - a + 1 + k =
      (d + 2 * (n : ℝ) + k) + (c - a + 2 * (n : ℝ) + 1) := by ring
  have h6 : c + 2 * (n : ℝ) - a = c - a + 2 * (n : ℝ) := by ring
  have h7 : c + 2 * (n : ℝ) - (b + n) = c - b + n := by ring
  have h8 : d + 2 * (n : ℝ) - a = d - a + 2 * (n : ℝ) := by ring
  have h9 : d + 2 * (n : ℝ) - (b + n) = d - b + n := by ring
  have hneg : -(c + 2 * (n : ℝ)) * (d + 2 * n) = -((c + 2 * (n : ℝ)) * (d + 2 * n)) :=
    neg_mul _ _
  rw [h1, h3, h2, h5, h4, h6, h7, h8, h9, hneg]
  exact negTwentySeventhClassicalRbar_decomp_alg hw1 hw0 hw2 huk hvk (by ring) (by ring)

private lemma tendsto_negTwentySeventhClassicalGbar_zero {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) (n : ℕ) :
    Tendsto (fun k : ℕ ↦ negTwentySeventhClassicalGbar a b c d n k) atTop (𝓝 0) := by
  have huk : ∀ k : ℕ, c + 2 * (n : ℝ) + k ≠ 0 := fun k hh ↦
    hc (2 * n + k) (by push_cast; linear_combination hh)
  have hvk : ∀ k : ℕ, d + 2 * (n : ℝ) + k ≠ 0 := fun k hh ↦
    hd (2 * n + k) (by push_cast; linear_combination hh)
  have hw1 : c + d - a - b - 1 + 3 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw0 : c + d - a - b + 3 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw2 : c + d - a - b + 1 + 3 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hab_n : a + (b + n) + 1 < (c + 2 * (n : ℝ)) + (d + 2 * n) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp_zero := tendsto_pochhammer_ratio_zero (a := a) (b := b + n) huk hvk (by linarith)
  have hp_lin := tendsto_add_one_mul_pochhammer_ratio_zero (a := a) (b := b + n) huk hvk hab_n
  have hinv_u : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (c + 2 * (n : ℝ) + k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  have hinv_v : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (d + 2 * (n : ℝ) + k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  set Cconst : ℝ := (c + d + 4 * (n : ℝ)) / (c + d - a - b + 3 * n) +
    (-(c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n) -
      (c + d - a - b + 3 * n)) /
      ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n))
  set C1 : ℝ := (c - a + 2 * (n : ℝ)) * (c - b + n) * (d - a + 2 * n) * (d - b + n) /
    ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
      (c + d - a - b + 1 + 3 * n))
  set C2 : ℝ := (c - a + 2 * (n : ℝ)) * (c - a + 2 * n + 1) * (c - b + n) *
    (d - a + 2 * n) * (d - b + n) /
    ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
      (c + d - a - b + 1 + 3 * n))
  have htot := ((((hp_lin.const_mul (1 / (c + d - a - b - 1 + 3 * (n : ℝ)))).add
    (hp_zero.const_mul Cconst)).add
    (((hinv_u.const_mul C1).mul hp_zero))).add
    ((((hinv_u.const_mul C2).mul hinv_v).mul hp_zero))).const_mul
      (negTwentySeventhClassicalCseq a b c d n)
  simp only [mul_zero, add_zero] at htot
  refine htot.congr fun k ↦ ?_
  dsimp only [negTwentySeventhClassicalGbar, negTwentySeventhClassicalFbar]
  rw [negTwentySeventhClassicalRbar_decomp hw1 hw0 hw2 (huk k) (hvk k)]
  generalize pochhammer a k * pochhammer (b + n) k /
    (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k) = Pratio
  generalize negTwentySeventhClassicalCseq a b c d n = Cn
  dsimp only [Cconst, C1, C2]
  ring

private lemma abs_affine_nat_le_27 (α β : ℝ) (n : ℕ) :
    |α + β * (n : ℝ)| ≤ (|α| + |β|) * ((n : ℝ) + 1) := by
  have ht := abs_add_le α (β * (n : ℝ))
  have hn : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  rw [abs_mul, hn] at ht
  nlinarith [abs_nonneg α, abs_nonneg β, Nat.cast_nonneg (α := ℝ) n]

private lemma negTwentySeventhClassical_Rbar_abs_le {a b c d M₁ : ℝ} {n k : ℕ}
    (hw1_ge1 : 1 ≤ c + d - a - b - 1 + 3 * (n : ℝ))
    (hcu1 : 1 ≤ c + 2 * (n : ℝ)) (hdv1 : 1 ≤ d + 2 * (n : ℝ))
    (hM₁_bd : (|c + d| + 4) +
      ((|c| + 2) * (|d| + 2) + |a| * (|b| + 1) + |a| + (|b| + 1) +
        (|c + d - a - b| + 3)) +
      (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) +
      (|c - a| + 2) * (|c - a + 1| + 2) * (|c - b| + 1) * (|d - a| + 2) *
        (|d - b| + 1) ≤ M₁) :
    |negTwentySeventhClassicalRbar a b c d n k| ≤
      ((k : ℝ) + 1) + M₁ * ((n : ℝ) + 1) ^ 5 := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg (α := ℝ) n
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg (α := ℝ) k
  have hw0_ge1 : 1 ≤ c + d - a - b + 3 * (n : ℝ) := by linarith
  have hw2_ge1 : 1 ≤ c + d - a - b + 1 + 3 * (n : ℝ) := by linarith
  have huk_ge1 : 1 ≤ c + 2 * (n : ℝ) + k := by linarith
  have hvk_ge1 : 1 ≤ d + 2 * (n : ℝ) + k := by linarith
  have hw1_pos : 0 < c + d - a - b - 1 + 3 * (n : ℝ) := by linarith
  have hw0_pos : 0 < c + d - a - b + 3 * (n : ℝ) := by linarith
  have hw2_pos : 0 < c + d - a - b + 1 + 3 * (n : ℝ) := by linarith
  have huk_pos : 0 < c + 2 * (n : ℝ) + k := by linarith
  have hvk_pos : 0 < d + 2 * (n : ℝ) + k := by linarith
  have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hpow_le : ∀ r : ℕ, r ≤ 5 → ((n : ℝ) + 1) ^ r ≤ ((n : ℝ) + 1) ^ 5 := fun r hr ↦
    pow_le_pow_right₀ hn1_ge1 hr
  have h15 := hpow_le 1 (by omega)
  have h25 := hpow_le 2 (by omega)
  have h45 := hpow_le 4 (by omega)
  simp only [pow_one] at h15
  rw [negTwentySeventhClassicalRbar_decomp hw1_pos.ne' hw0_pos.ne' hw2_pos.ne'
    huk_pos.ne' hvk_pos.ne']
  have ht1 : |((k : ℝ) + 1) / (c + d - a - b - 1 + 3 * n)| ≤ (k : ℝ) + 1 := by
    rw [abs_div, abs_of_nonneg (by positivity), abs_of_pos hw1_pos]
    exact div_le_self (by positivity) hw1_ge1
  have hcd_4n : |c + d + 4 * (n : ℝ)| ≤ (|c + d| + 4) * ((n : ℝ) + 1) := by
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] using
      abs_affine_nat_le_27 (c + d) 4 n
  have hcn_2 : |c + 2 * (n : ℝ)| ≤ (|c| + 2) * ((n : ℝ) + 1) := by
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_affine_nat_le_27 c 2 n
  have hdn_2 : |d + 2 * (n : ℝ)| ≤ (|d| + 2) * ((n : ℝ) + 1) := by
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_affine_nat_le_27 d 2 n
  have hbn_1 : |b + (n : ℝ)| ≤ (|b| + 1) * ((n : ℝ) + 1) := by
    simpa using abs_affine_nat_le_27 b 1 n
  have hwn_3 : |c + d - a - b + 3 * (n : ℝ)| ≤ (|c + d - a - b| + 3) * ((n : ℝ) + 1) := by
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] using
      abs_affine_nat_le_27 (c + d - a - b) 3 n
  have hca_2 : |c - a + 2 * (n : ℝ)| ≤ (|c - a| + 2) * ((n : ℝ) + 1) := by
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
      abs_affine_nat_le_27 (c - a) 2 n
  have hca1_2 : |c - a + 2 * (n : ℝ) + 1| ≤ (|c - a + 1| + 2) * ((n : ℝ) + 1) := by
    simpa [add_assoc, add_comm (2 * (n : ℝ)) 1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      using abs_affine_nat_le_27 (c - a + 1) 2 n
  have hcb_1 : |c - b + (n : ℝ)| ≤ (|c - b| + 1) * ((n : ℝ) + 1) := by
    simpa using abs_affine_nat_le_27 (c - b) 1 n
  have hda_2 : |d - a + 2 * (n : ℝ)| ≤ (|d - a| + 2) * ((n : ℝ) + 1) := by
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
      abs_affine_nat_le_27 (d - a) 2 n
  have hdb_1 : |d - b + (n : ℝ)| ≤ (|d - b| + 1) * ((n : ℝ) + 1) := by
    simpa using abs_affine_nat_le_27 (d - b) 1 n
  have ht2a : |(c + d + 4 * (n : ℝ)) / (c + d - a - b + 3 * n)| ≤
      (|c + d| + 4) * ((n : ℝ) + 1) ^ 5 := by
    rw [abs_div, abs_of_pos hw0_pos]
    exact (div_le_self (abs_nonneg _) hw0_ge1).trans
      (hcd_4n.trans (mul_le_mul_of_nonneg_left h15 (by positivity)))
  have ht2b_num : |-(c + 2 * (n : ℝ)) * (d + 2 * n) + a * (b + n) + a + (b + n) -
        (c + d - a - b + 3 * n)| ≤
      ((|c| + 2) * (|d| + 2) + |a| * (|b| + 1) + |a| + (|b| + 1) +
        (|c + d - a - b| + 3)) * ((n : ℝ) + 1) ^ 2 := by
    have hcd_p : |-(c + 2 * (n : ℝ)) * (d + 2 * n)| ≤
        (|c| + 2) * (|d| + 2) * ((n : ℝ) + 1) ^ 2 := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul hcn_2 hdn_2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h12_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 :=
      by simpa using pow_le_pow_right₀ hn1_ge1 (by omega : 1 ≤ 2)
    have hab_p : |a * (b + (n : ℝ))| ≤ |a| * (|b| + 1) * ((n : ℝ) + 1) ^ 2 := by
      rw [abs_mul]
      calc |a| * |b + (n : ℝ)| ≤ |a| * ((|b| + 1) * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hbn_1 (abs_nonneg _)
        _ ≤ |a| * ((|b| + 1) * ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12_sq (by positivity))
              (abs_nonneg _)
        _ = _ := by ring
    have ha_p : |a| ≤ |a| * ((n : ℝ) + 1) ^ 2 :=
      le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hn1_ge1)
    have hbn_p : |b + (n : ℝ)| ≤ (|b| + 1) * ((n : ℝ) + 1) ^ 2 :=
      hbn_1.trans (mul_le_mul_of_nonneg_left h12_sq (by positivity))
    have hw_p : |c + d - a - b + 3 * (n : ℝ)| ≤
        (|c + d - a - b| + 3) * ((n : ℝ) + 1) ^ 2 :=
      hwn_3.trans (mul_le_mul_of_nonneg_left h12_sq (by positivity))
    have s1 := abs_sub (-(c + 2 * (n : ℝ)) * (d + 2 * n) + a * (b + n) + a + (b + n))
      (c + d - a - b + 3 * n)
    have s2 := abs_add_le (-(c + 2 * (n : ℝ)) * (d + 2 * n) + a * (b + n) + a) (b + n)
    have s3 := abs_add_le (-(c + 2 * (n : ℝ)) * (d + 2 * n) + a * (b + n)) a
    have s4 := abs_add_le (-(c + 2 * (n : ℝ)) * (d + 2 * n)) (a * (b + n))
    linarith
  have hden_12 : 1 ≤ (c + d - a - b - 1 + 3 * (n : ℝ)) * (c + d - a - b + 3 * n) :=
    one_le_mul_of_one_le_of_one_le hw1_ge1 hw0_ge1
  have hden_123 : 1 ≤ (c + d - a - b - 1 + 3 * (n : ℝ)) * (c + d - a - b + 3 * n) *
      (c + d - a - b + 1 + 3 * n) :=
    one_le_mul_of_one_le_of_one_le hden_12 hw2_ge1
  have ht2b : |(-(c + 2 * (n : ℝ)) * (d + 2 * n) + a * (b + n) + a + (b + n) -
        (c + d - a - b + 3 * n)) /
        ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n))| ≤
      ((|c| + 2) * (|d| + 2) + |a| * (|b| + 1) + |a| + (|b| + 1) +
        (|c + d - a - b| + 3)) * ((n : ℝ) + 1) ^ 5 := by
    rw [abs_div, abs_of_pos (mul_pos hw1_pos hw0_pos)]
    exact (div_le_self (abs_nonneg _) hden_12).trans
      (ht2b_num.trans (mul_le_mul_of_nonneg_left h25 (by positivity)))
  have ht3_num : |(c - a + 2 * (n : ℝ)) * (c - b + n) * (d - a + 2 * n) * (d - b + n)| ≤
      (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) *
        ((n : ℝ) + 1) ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul]
    have p12 := mul_le_mul hca_2 hcb_1 (abs_nonneg _) (by positivity)
    have p123 := mul_le_mul p12 hda_2 (abs_nonneg _) (by positivity)
    have p1234 := mul_le_mul p123 hdb_1 (abs_nonneg _) (by positivity)
    calc
      _ ≤ ((|c - a| + 2) * ((n : ℝ) + 1)) * ((|c - b| + 1) * ((n : ℝ) + 1)) *
            ((|d - a| + 2) * ((n : ℝ) + 1)) * ((|d - b| + 1) * ((n : ℝ) + 1)) := p1234
      _ = (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) *
            ((n : ℝ) + 1) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h45 (by positivity)
  have ht3 : |((c - a + 2 * (n : ℝ)) * (c - b + n) * (d - a + 2 * n) * (d - b + n) /
        ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
          (c + d - a - b + 1 + 3 * n))) * (1 / (c + 2 * n + k))| ≤
      (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) *
        ((n : ℝ) + 1) ^ 5 := by
    rw [abs_mul, abs_div, abs_div, abs_one,
      abs_of_pos (mul_pos (mul_pos hw1_pos hw0_pos) hw2_pos), abs_of_pos huk_pos]
    have hinv1 : (1 : ℝ) / (c + 2 * (n : ℝ) + k) ≤ 1 := (div_le_one huk_pos).mpr huk_ge1
    exact (mul_le_of_le_one_right (by positivity) hinv1).trans
      ((div_le_self (abs_nonneg _) hden_123).trans ht3_num)
  have ht4_num : |(c - a + 2 * (n : ℝ)) * (c - a + 2 * n + 1) * (c - b + n) *
        (d - a + 2 * n) * (d - b + n)| ≤
      (|c - a| + 2) * (|c - a + 1| + 2) * (|c - b| + 1) * (|d - a| + 2) *
        (|d - b| + 1) * ((n : ℝ) + 1) ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have p12 := mul_le_mul hca_2 hca1_2 (abs_nonneg _) (by positivity)
    have p123 := mul_le_mul p12 hcb_1 (abs_nonneg _) (by positivity)
    have p1234 := mul_le_mul p123 hda_2 (abs_nonneg _) (by positivity)
    have p12345 := mul_le_mul p1234 hdb_1 (abs_nonneg _) (by positivity)
    exact p12345.trans_eq (by ring)
  have ht4 : |((c - a + 2 * (n : ℝ)) * (c - a + 2 * n + 1) * (c - b + n) *
        (d - a + 2 * n) * (d - b + n) /
        ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
          (c + d - a - b + 1 + 3 * n))) *
        (1 / (c + 2 * n + k)) * (1 / (d + 2 * n + k))| ≤
      (|c - a| + 2) * (|c - a + 1| + 2) * (|c - b| + 1) * (|d - a| + 2) *
        (|d - b| + 1) * ((n : ℝ) + 1) ^ 5 := by
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_div, abs_one,
      abs_of_pos (mul_pos (mul_pos hw1_pos hw0_pos) hw2_pos),
      abs_of_pos huk_pos, abs_of_pos hvk_pos]
    have hinv1 : (1 : ℝ) / (c + 2 * (n : ℝ) + k) ≤ 1 := (div_le_one huk_pos).mpr huk_ge1
    have hinv2 : (1 : ℝ) / (d + 2 * (n : ℝ) + k) ≤ 1 := (div_le_one hvk_pos).mpr hvk_ge1
    exact (mul_le_of_le_one_right (by positivity) hinv2).trans
      ((mul_le_of_le_one_right (by positivity) hinv1).trans
        ((div_le_self (abs_nonneg _) hden_123).trans ht4_num))
  have htri1 := abs_add_le
    (((k : ℝ) + 1) / (c + d - a - b - 1 + 3 * n) +
      ((c + d + 4 * n) / (c + d - a - b + 3 * n) +
        (-(c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n) -
          (c + d - a - b + 3 * n)) /
          ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n))) +
      ((c - a + 2 * n) * (c - b + n) * (d - a + 2 * n) * (d - b + n) /
          ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
            (c + d - a - b + 1 + 3 * n))) * (1 / (c + 2 * n + k)))
    (((c - a + 2 * n) * (c - a + 2 * n + 1) * (c - b + n) * (d - a + 2 * n) *
        (d - b + n) /
          ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
            (c + d - a - b + 1 + 3 * n))) *
        (1 / (c + 2 * n + k)) * (1 / (d + 2 * n + k)))
  have htri2 := abs_add_le
    (((k : ℝ) + 1) / (c + d - a - b - 1 + 3 * n) +
      ((c + d + 4 * n) / (c + d - a - b + 3 * n) +
        (-(c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n) -
          (c + d - a - b + 3 * n)) /
          ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n))))
    (((c - a + 2 * n) * (c - b + n) * (d - a + 2 * n) * (d - b + n) /
        ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n) *
          (c + d - a - b + 1 + 3 * n))) * (1 / (c + 2 * n + k)))
  have htri3 := abs_add_le
    (((k : ℝ) + 1) / (c + d - a - b - 1 + 3 * n))
    ((c + d + 4 * n) / (c + d - a - b + 3 * n) +
      (-(c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n) -
        (c + d - a - b + 3 * n)) /
        ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n)))
  have htri4 := abs_add_le
    ((c + d + 4 * (n : ℝ)) / (c + d - a - b + 3 * n))
    ((-(c + 2 * n) * (d + 2 * n) + a * (b + n) + a + (b + n) -
        (c + d - a - b + 3 * n)) /
      ((c + d - a - b - 1 + 3 * n) * (c + d - a - b + 3 * n)))
  have hM₁_le : ((|c + d| + 4) +
      ((|c| + 2) * (|d| + 2) + |a| * (|b| + 1) + |a| + (|b| + 1) +
        (|c + d - a - b| + 3)) +
      (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) +
      (|c - a| + 2) * (|c - a + 1| + 2) * (|c - b| + 1) * (|d - a| + 2) *
        (|d - b| + 1)) * ((n : ℝ) + 1) ^ 5 ≤ M₁ * ((n : ℝ) + 1) ^ 5 :=
    mul_le_mul_of_nonneg_right hM₁_bd (by positivity)
  linarith

private lemma negTwentySeventhClassical_Gbar_norm_le {a b c d M₁ M₀ : ℝ} {N₀ n k : ℕ}
    (hn : N₀ ≤ n)
    (hN₀_c : |a| + 2 ≤ c + 2 * (N₀ : ℝ))
    (hN₀_d : |b| + 1 ≤ d + N₀)
    (hN₀_b : |b| ≤ N₀)
    (hN₀_den : 1 ≤ c + d - a - b - 1 + 3 * (N₀ : ℝ))
    (hM₁_nn : 0 ≤ M₁)
    (hc3_le_M1 : |c| + 3 ≤ M₁)
    (hM₁_bd : (|c + d| + 4) +
      ((|c| + 2) * (|d| + 2) + |a| * (|b| + 1) + |a| + (|b| + 1) +
        (|c + d - a - b| + 3)) +
      (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) +
      (|c - a| + 2) * (|c - a + 1| + 2) * (|c - b| + 1) * (|d - a| + 2) *
        (|d - b| + 1) ≤ M₁)
    (hM₀_eq : M₀ = (|c| + 3) * M₁) :
    ‖negTwentySeventhClassicalGbar a b c d n k‖ ≤
      M₀ * (((n : ℝ) + 1) ^ 6 * |negTwentySeventhClassicalCseq a b c d n|) := by
  have hn' : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg (α := ℝ) n
  have hbn_nn : 0 ≤ b + n := by linarith [neg_le_abs b]
  have hcu : 1 < c + 2 * (n : ℝ) := by linarith [abs_nonneg a]
  have hdv1 : 1 ≤ d + 2 * (n : ℝ) := by linarith [abs_nonneg b]
  have hdv : 0 < d + 2 * (n : ℝ) := by linarith
  have hstep : ∀ j < k, (|a| + (j : ℝ)) * (b + (n : ℝ) + (j : ℝ)) ≤
      (c + 2 * (n : ℝ) - 1 + (j : ℝ)) * (d + 2 * (n : ℝ) + (j : ℝ)) := fun j _ ↦ by
    have h1 : |a| + (j : ℝ) ≤ c + 2 * (n : ℝ) - 1 + (j : ℝ) := by linarith
    have h2 : b + (n : ℝ) + (j : ℝ) ≤ d + 2 * (n : ℝ) + (j : ℝ) := by linarith [le_abs_self b]
    exact mul_le_mul h1 h2 (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hnn : ∀ j < k, 0 ≤ (|a| + (j : ℝ)) * (b + (n : ℝ) + (j : ℝ)) := fun j _ ↦
    mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  obtain ⟨hrat_nn, hrat_le⟩ := pochhammer_ratio_le_div_add hcu hdv k hnn hstep
  have hrat_le1 : pochhammer |a| k * pochhammer (b + n) k /
      (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k) ≤ 1 := by
    refine hrat_le.trans ?_
    rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrat_lin := add_one_mul_pochhammer_ratio_le hcu hdv k hnn hstep
  have hc_pos : 0 < pochhammer (c + 2 * (n : ℝ)) k := pochhammer_pos (by linarith) k
  have hd_pos : 0 < pochhammer (d + 2 * (n : ℝ)) k := pochhammer_pos hdv k
  have hpb_nn : 0 ≤ pochhammer (b + n) k := pochhammer_nonneg_27 hbn_nn k
  have hratio_abs1 : |pochhammer a k * pochhammer (b + n) k /
      (pochhammer (c + 2 * (n : ℝ)) k * pochhammer (d + 2 * (n : ℝ)) k)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_nonneg hpb_nn, abs_of_pos (mul_pos hc_pos hd_pos)]
    have hnum_abs : |pochhammer a k| * pochhammer (b + n) k ≤
        pochhammer |a| k * pochhammer (b + n) k :=
      mul_le_mul_of_nonneg_right (abs_pochhammer_le_abs_27 a k) hpb_nn
    exact (div_le_div_of_nonneg_right hnum_abs (mul_pos hc_pos hd_pos).le).trans hrat_le1
  have hratio_lin : ((k : ℝ) + 1) * |pochhammer a k * pochhammer (b + n) k /
      (pochhammer (c + 2 * (n : ℝ)) k * pochhammer (d + 2 * (n : ℝ)) k)| ≤
      c + 2 * (n : ℝ) := by
    rw [abs_div, abs_mul, abs_of_nonneg hpb_nn, abs_of_pos (mul_pos hc_pos hd_pos)]
    have hnum_abs : |pochhammer a k| * pochhammer (b + n) k ≤
        pochhammer |a| k * pochhammer (b + n) k :=
      mul_le_mul_of_nonneg_right (abs_pochhammer_le_abs_27 a k) hpb_nn
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hnum_abs (mul_pos hc_pos hd_pos).le)
      (by positivity)).trans hrat_lin
  have hw1_ge1 : 1 ≤ c + d - a - b - 1 + 3 * (n : ℝ) := by linarith
  have hR_le : |negTwentySeventhClassicalRbar a b c d n k| ≤
      ((k : ℝ) + 1) + M₁ * ((n : ℝ) + 1) ^ 5 :=
    negTwentySeventhClassical_Rbar_abs_le hw1_ge1 hcu.le hdv1 hM₁_bd
  have hcn_le : c + 2 * (n : ℝ) ≤ (|c| + 3) * ((n : ℝ) + 1) := by
    have s := (le_abs_self _).trans (abs_affine_nat_le_27 c 2 n)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at s
    have h0 : 0 ≤ (n : ℝ) + 1 := by positivity
    linarith
  have hR_prod : |negTwentySeventhClassicalRbar a b c d n k| *
      |pochhammer a k * pochhammer (b + n) k /
        (pochhammer (c + 2 * (n : ℝ)) k * pochhammer (d + 2 * (n : ℝ)) k)| ≤
      M₀ * ((n : ℝ) + 1) ^ 6 := by
    have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hp56 : ((n : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 1) ^ 6 :=
      pow_le_pow_right₀ hn1_ge1 (by omega)
    have hp16 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 6 := by
      simpa using pow_le_pow_right₀ hn1_ge1 (by omega : 1 ≤ 6)
    have hc2_ge1 : 1 ≤ |c| + 2 := by linarith [abs_nonneg c]
    have h_part1 : (|c| + 3) * ((n : ℝ) + 1) ≤ M₁ * ((n : ℝ) + 1) ^ 6 := by
      calc (|c| + 3) * ((n : ℝ) + 1)
          ≤ (|c| + 3) * ((n : ℝ) + 1) ^ 6 :=
            mul_le_mul_of_nonneg_left hp16 (by positivity)
        _ ≤ M₁ * ((n : ℝ) + 1) ^ 6 :=
            mul_le_mul_of_nonneg_right hc3_le_M1 (by positivity)
    have h_part2 : M₁ * ((n : ℝ) + 1) ^ 5 ≤ (|c| + 2) * M₁ * ((n : ℝ) + 1) ^ 6 := by
      calc M₁ * ((n : ℝ) + 1) ^ 5
          ≤ M₁ * ((n : ℝ) + 1) ^ 6 := mul_le_mul_of_nonneg_left hp56 hM₁_nn
        _ = 1 * (M₁ * ((n : ℝ) + 1) ^ 6) := (one_mul _).symm
        _ ≤ (|c| + 2) * (M₁ * ((n : ℝ) + 1) ^ 6) :=
            mul_le_mul_of_nonneg_right hc2_ge1 (mul_nonneg hM₁_nn (by positivity))
        _ = (|c| + 2) * M₁ * ((n : ℝ) + 1) ^ 6 := by ring
    have h_sum : (|c| + 3) * ((n : ℝ) + 1) + M₁ * ((n : ℝ) + 1) ^ 5 ≤
        M₀ * ((n : ℝ) + 1) ^ 6 := by
      calc (|c| + 3) * ((n : ℝ) + 1) + M₁ * ((n : ℝ) + 1) ^ 5
          ≤ M₁ * ((n : ℝ) + 1) ^ 6 + (|c| + 2) * M₁ * ((n : ℝ) + 1) ^ 6 :=
            add_le_add h_part1 h_part2
        _ = (|c| + 3) * M₁ * ((n : ℝ) + 1) ^ 6 := by ring
        _ = M₀ * ((n : ℝ) + 1) ^ 6 := by rw [← hM₀_eq]
    calc
      |negTwentySeventhClassicalRbar a b c d n k| *
          |pochhammer a k * pochhammer (b + n) k /
            (pochhammer (c + 2 * (n : ℝ)) k * pochhammer (d + 2 * (n : ℝ)) k)|
          ≤ (((k : ℝ) + 1) + M₁ * ((n : ℝ) + 1) ^ 5) *
              |pochhammer a k * pochhammer (b + n) k /
                (pochhammer (c + 2 * (n : ℝ)) k * pochhammer (d + 2 * (n : ℝ)) k)| :=
            mul_le_mul_of_nonneg_right hR_le (abs_nonneg _)
      _ = ((k : ℝ) + 1) * |pochhammer a k * pochhammer (b + n) k /
              (pochhammer (c + 2 * (n : ℝ)) k * pochhammer (d + 2 * (n : ℝ)) k)| +
            M₁ * ((n : ℝ) + 1) ^ 5 * |pochhammer a k * pochhammer (b + n) k /
              (pochhammer (c + 2 * (n : ℝ)) k * pochhammer (d + 2 * (n : ℝ)) k)| := by ring
      _ ≤ (c + 2 * (n : ℝ)) + M₁ * ((n : ℝ) + 1) ^ 5 * 1 :=
            add_le_add hratio_lin (mul_le_mul_of_nonneg_left hratio_abs1 (by positivity))
      _ ≤ (|c| + 3) * ((n : ℝ) + 1) + M₁ * ((n : ℝ) + 1) ^ 5 := by linarith [hcn_le]
      _ ≤ M₀ * ((n : ℝ) + 1) ^ 6 := h_sum
  dsimp only [negTwentySeventhClassicalGbar, negTwentySeventhClassicalFbar]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
  have hcn_nn : 0 ≤ |negTwentySeventhClassicalCseq a b c d n| := abs_nonneg _
  generalize |negTwentySeventhClassicalCseq a b c d n| = cn_abs at hcn_nn ⊢
  generalize |negTwentySeventhClassicalRbar a b c d n k| = r_abs at hR_prod ⊢
  generalize |pochhammer a k * pochhammer (b + n) k /
    (pochhammer (c + 2 * (n : ℝ)) k * pochhammer (d + 2 * (n : ℝ)) k)| = p_abs at hR_prod ⊢
  calc r_abs * p_abs * cn_abs
      ≤ (M₀ * ((n : ℝ) + 1) ^ 6) * cn_abs := mul_le_mul_of_nonneg_right hR_prod hcn_nn
    _ = M₀ * (((n : ℝ) + 1) ^ 6 * cn_abs) := by ring

/-- **Classical `q → 1` WZ Theorem (Section 4.5, `-1 / 27` Rate)**:
for real parameters `a, b, c, d : ℝ` with `a + b + 1 < c + d` and non-pole denominators
`∀ m : ℕ, c + m ≠ 0` and `∀ m : ℕ, d + m ≠ 0`, equates
`c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1) * ₃F₂(a, b, 1; c, d | 1)`
with the accelerated `-1 / 27`-rate series involving `negTwentySeventhClassicalPoly a b c d n`. -/
theorem theoremnegtwentyseventh_classical {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (-1 / 27 : ℝ) ^ n *
        (pochhammer ((c - a) / 2) n * pochhammer ((c - a + 1) / 2) n *
          pochhammer ((d - a) / 2) n * pochhammer ((d - a + 1) / 2) n /
          (pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n *
            pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n *
            pochhammer ((c + d - a - b + 2) / 3) n *
            pochhammer ((c + d - a - b + 3) / 3) n *
            pochhammer ((c + d - a - b + 4) / 3) n)) *
        (pochhammer b n * pochhammer (c - b) n * pochhammer (d - b) n) *
        negTwentySeventhClassicalPoly a b c d n)
      (c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1) *
        ∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) := by
  have hC_sum_poly := summable_pow_six_mul_abs_negTwentySeventhCseq a b c d
  have hF0_sum : Summable (fun k : ℕ ↦ negTwentySeventhClassicalFbar a b c d 0 k) := by
    refine (summable_abs_pochhammer_ratio hc hd hconv).of_abs.congr fun k ↦ ?_
    simp only [negTwentySeventhClassicalFbar, negTwentySeventhClassicalCseq, Nat.cast_zero,
      add_zero, mul_zero, pow_zero, pochhammer_zero, div_one, mul_one]
  obtain ⟨N₀, hN₀_c, hN₀_d, hN₀_b, hN₀_den⟩ :
      ∃ N₀ : ℕ, |a| + 2 ≤ c + 2 * (N₀ : ℝ) ∧ |b| + 1 ≤ d + N₀ ∧ |b| ≤ N₀ ∧
        1 ≤ c + d - a - b - 1 + 3 * (N₀ : ℝ) := by
    let x₀ : ℝ :=
      max (max ((|a| + 2 - c) / 2) (|b| + 1 - d)) (max |b| ((a + b + 2 - c - d) / 3))
    refine ⟨Nat.ceil x₀, ?_, ?_, ?_, ?_⟩
    · linarith [(le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_ceil x₀))]
    · linarith [(le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_ceil x₀))]
    · linarith [(le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_ceil x₀))]
    · linarith [(le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_ceil x₀))]
  obtain ⟨M₁, hM₁_def⟩ : ∃ M₁ : ℝ, M₁ = (|c| + 3) + (|c + d| + 4) +
      ((|c| + 2) * (|d| + 2) + |a| * (|b| + 1) + |a| + (|b| + 1) + (|c + d - a - b| + 3)) +
      (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) +
      (|c - a| + 2) * (|c - a + 1| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) :=
    ⟨_, rfl⟩
  have hM₁_nn : 0 ≤ M₁ := by rw [hM₁_def]; positivity
  have hc3_le_M1 : |c| + 3 ≤ M₁ := by
    rw [hM₁_def]
    have h1 : 0 ≤ (|c + d| + 4) := by positivity
    have h2 : 0 ≤ ((|c| + 2) * (|d| + 2) + |a| * (|b| + 1) + |a| + (|b| + 1) +
        (|c + d - a - b| + 3)) := by positivity
    have h3 : 0 ≤ (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) := by positivity
    have h4 : 0 ≤ (|c - a| + 2) * (|c - a + 1| + 2) * (|c - b| + 1) * (|d - a| + 2) *
        (|d - b| + 1) := by positivity
    linarith
  have hM₁_bd : (|c + d| + 4) +
      ((|c| + 2) * (|d| + 2) + |a| * (|b| + 1) + |a| + (|b| + 1) +
        (|c + d - a - b| + 3)) +
      (|c - a| + 2) * (|c - b| + 1) * (|d - a| + 2) * (|d - b| + 1) +
      (|c - a| + 2) * (|c - a + 1| + 2) * (|c - b| + 1) * (|d - a| + 2) *
        (|d - b| + 1) ≤ M₁ := by
    rw [hM₁_def]
    linarith [abs_nonneg c]
  obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℝ, M₀ = (|c| + 3) * M₁ := ⟨_, rfl⟩
  let B : ℕ → ℝ := fun n ↦ M₀ * (((n : ℝ) + 1) ^ 6 * |negTwentySeventhClassicalCseq a b c d n|)
  have hB_sum : Summable B := hC_sum_poly.mul_left M₀
  have hdom : ∀ n ≥ N₀, ∀ k : ℕ, ‖negTwentySeventhClassicalGbar a b c d n k‖ ≤ B n :=
    fun n hn k ↦ negTwentySeventhClassical_Gbar_norm_le hn hN₀_c hN₀_d hN₀_b hN₀_den
      hM₁_nn hc3_le_M1 hM₁_bd hM₀_eq
  obtain ⟨hcol_sum, hGK⟩ := tendsto_tsum_zero_of_eventually_dominated
    (tendsto_negTwentySeventhClassicalGbar_zero hconv hc hd) hB_sum hdom
  have hwz := hasSum_wz_of_tendsto_zero (isWZPair_negTwentySeventhClassicalFbar hconv hc hd)
    hF0_sum (tendsto_negTwentySeventhClassicalFbar_zero a b c d) hcol_sum hGK
  have hwz' : HasSum
      (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k))
      (∑' n : ℕ, negTwentySeventhClassicalGbar a b c d n 0) := by
    refine hwz.congr_fun fun k ↦ ?_
    simp only [negTwentySeventhClassicalFbar, negTwentySeventhClassicalCseq, Nat.cast_zero,
      add_zero, mul_zero, pow_zero, pochhammer_zero, div_one, mul_one]
  have hG0_sum : HasSum (fun n : ℕ ↦ negTwentySeventhClassicalGbar a b c d n 0)
      (∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) :=
    hwz'.tsum_eq ▸ (hcol_sum 0).hasSum
  refine (hG0_sum.mul_left
    (c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1))).congr_fun
    fun n ↦ Eq.symm ?_
  dsimp only [negTwentySeventhClassicalGbar, negTwentySeventhClassicalRbar,
    negTwentySeventhClassicalFbar, negTwentySeventhClassicalCseq]
  simp only [Nat.cast_zero, add_zero, pochhammer_zero, mul_one, one_mul, div_one,
    negTwentySeventhPolyAux_zero]
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hw1_0 : c + d - a - b - 1 ≠ 0 := by linarith
  have hw0_0 : c + d - a - b ≠ 0 := by linarith
  have hw2_0 : c + d - a - b + 1 ≠ 0 := by linarith
  have hcn0 : c + 2 * (n : ℝ) ≠ 0 := by simpa [Nat.cast_mul] using hc (2 * n)
  have hdn0 : d + 2 * (n : ℝ) ≠ 0 := by simpa [Nat.cast_mul] using hd (2 * n)
  have hw1_n : c + d - a - b - 1 + 3 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw0_n : c + d - a - b + 3 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw2_n : c + d - a - b + 1 + 3 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc2n_ne : pochhammer c (2 * n) ≠ 0 := pochhammer_ne_zero fun j _ ↦ hc j
  have hd2n_ne : pochhammer d (2 * n) ≠ 0 := pochhammer_ne_zero fun j _ ↦ hd j
  have hw3n_ne : pochhammer (c + d - a - b - 1) (3 * n) ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hc_h1 : pochhammer ((c + 1) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hc (2 * j + 1) (by push_cast; linear_combination 2 * hj)
  have hc_h2 : pochhammer ((c + 2) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hc (2 * j + 2) (by push_cast; linear_combination 2 * hj)
  have hd_h1 : pochhammer ((d + 1) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hd (2 * j + 1) (by push_cast; linear_combination 2 * hj)
  have hd_h2 : pochhammer ((d + 2) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hd (2 * j + 2) (by push_cast; linear_combination 2 * hj)
  have hw_t1 : pochhammer ((c + d - a - b + 2) / 3) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hw_t2 : pochhammer ((c + d - a - b + 3) / 3) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hw_t3 : pochhammer ((c + d - a - b + 4) / 3) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hca_dup : pochhammer (c - a) (2 * n) =
      (4 : ℝ) ^ n * pochhammer ((c - a) / 2) n * pochhammer ((c - a + 1) / 2) n :=
    pochhammer_two_mul (c - a) n
  have hda_dup : pochhammer (d - a) (2 * n) =
      (4 : ℝ) ^ n * pochhammer ((d - a) / 2) n * pochhammer ((d - a + 1) / 2) n :=
    pochhammer_two_mul (d - a) n
  have hc_shift : pochhammer c (2 * n) * (c + 2 * (n : ℝ)) =
      c * ((4 : ℝ) ^ n * pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n) := by
    have h1 : pochhammer c (2 * n + 1) = pochhammer c (2 * n) * (c + 2 * (n : ℝ)) := by
      simpa [Nat.cast_mul] using pochhammer_succ c (2 * n)
    have h2 : pochhammer c (2 * n + 1) = c * pochhammer (c + 1) (2 * n) :=
      pochhammer_succ_left c (2 * n)
    have hdup := pochhammer_two_mul (c + 1) n
    rw [show (c + 1 + 1) / 2 = (c + 2) / 2 by ring] at hdup
    rw [← h1, h2, hdup]
  have hd_shift : pochhammer d (2 * n) * (d + 2 * (n : ℝ)) =
      d * ((4 : ℝ) ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n) := by
    have h1 : pochhammer d (2 * n + 1) = pochhammer d (2 * n) * (d + 2 * (n : ℝ)) := by
      simpa [Nat.cast_mul] using pochhammer_succ d (2 * n)
    have h2 : pochhammer d (2 * n + 1) = d * pochhammer (d + 1) (2 * n) :=
      pochhammer_succ_left d (2 * n)
    have hdup := pochhammer_two_mul (d + 1) n
    rw [show (d + 1 + 1) / 2 = (d + 2) / 2 by ring] at hdup
    rw [← h1, h2, hdup]
  have hw_shift : pochhammer (c + d - a - b - 1) (3 * n) *
      ((c + d - a - b - 1 + 3 * (n : ℝ)) * (c + d - a - b + 3 * (n : ℝ)) *
        (c + d - a - b + 1 + 3 * (n : ℝ))) =
      (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1) *
        ((27 : ℝ) ^ n * pochhammer ((c + d - a - b + 2) / 3) n *
          pochhammer ((c + d - a - b + 3) / 3) n *
          pochhammer ((c + d - a - b + 4) / 3) n) := by
    let s : ℝ := c + d - a - b - 1
    have h1 : pochhammer s (((3 * n + 1) + 1) + 1) =
        pochhammer s (3 * n) * ((s + 3 * (n : ℝ)) * (s + 1 + 3 * (n : ℝ)) *
          (s + 2 + 3 * (n : ℝ))) := by
      rw [pochhammer_succ, pochhammer_succ, pochhammer_succ]
      push_cast
      ring
    have h2 : pochhammer s (((3 * n + 1) + 1) + 1) =
        s * (s + 1) * (s + 2) * pochhammer (s + 3) (3 * n) := by
      rw [show (((3 * n + 1) + 1) + 1) = 3 + 3 * n by omega, pochhammer_add,
        pochhammer_succ, pochhammer_succ, pochhammer_one]
      push_cast
      ring
    have htri := pochhammer_three_mul (s + 3) n
    have heq := h1.symm.trans (h2.trans (by rw [htri]))
    have hf1 : s + 1 + 3 * (n : ℝ) = c + d - a - b + 3 * (n : ℝ) := by dsimp [s]; ring
    have hf2 : s + 2 + 3 * (n : ℝ) = c + d - a - b + 1 + 3 * (n : ℝ) := by dsimp [s]; ring
    have hf3 : s + 1 = c + d - a - b := by dsimp [s]; ring
    have hf4 : s + 2 = c + d - a - b + 1 := by dsimp [s]; ring
    have hf5 : (s + 3) / 3 = (c + d - a - b + 2) / 3 := by dsimp [s]; ring
    have hf6 : (s + 3 + 1) / 3 = (c + d - a - b + 3) / 3 := by dsimp [s]; ring
    have hf7 : (s + 3 + 2) / 3 = (c + d - a - b + 4) / 3 := by dsimp [s]; ring
    rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7] at heq
    exact heq
  generalize negTwentySeventhClassicalPoly a b c d n = Ppoly
  generalize pochhammer b n * pochhammer (c - b) n * pochhammer (d - b) n = Pnum
  have h27 : (27 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hstep1 :
      c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1) *
          (Ppoly / ((c + d - a - b - 1 + 3 * (n : ℝ)) * (c + d - a - b + 3 * n) *
              (c + d - a - b + 1 + 3 * n) * (c + 2 * n) * (d + 2 * n)) *
            ((-1 : ℝ) ^ n * (Pnum * pochhammer (c - a) (2 * n) * pochhammer (d - a) (2 * n) /
              (pochhammer c (2 * n) * pochhammer d (2 * n) *
                pochhammer (c + d - a - b - 1) (3 * n))))) =
        (c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1)) *
            (-1 : ℝ) ^ n * pochhammer (c - a) (2 * n) * pochhammer (d - a) (2 * n) *
            Pnum * Ppoly /
            ((pochhammer c (2 * n) * (c + 2 * (n : ℝ))) *
              (pochhammer d (2 * n) * (d + 2 * (n : ℝ))) *
              (pochhammer (c + d - a - b - 1) (3 * n) *
                ((c + d - a - b - 1 + 3 * (n : ℝ)) * (c + d - a - b + 3 * n) *
                  (c + d - a - b + 1 + 3 * n)))) := by
    generalize pochhammer c (2 * n) = pc2 at hc2n_ne ⊢
    generalize pochhammer d (2 * n) = pd2 at hd2n_ne ⊢
    generalize pochhammer (c + d - a - b - 1) (3 * n) = pw3 at hw3n_ne ⊢
    generalize pochhammer (c - a) (2 * n) = pca2
    generalize pochhammer (d - a) (2 * n) = pda2
    generalize c + 2 * (n : ℝ) = cn at hcn0 ⊢
    generalize d + 2 * (n : ℝ) = dn at hdn0 ⊢
    generalize c + d - a - b - 1 + 3 * (n : ℝ) = wn1 at hw1_n ⊢
    generalize c + d - a - b + 3 * (n : ℝ) = wn0 at hw0_n ⊢
    generalize c + d - a - b + 1 + 3 * (n : ℝ) = wn2 at hw2_n ⊢
    field_simp [hc2n_ne, hd2n_ne, hw3n_ne, hcn0, hdn0, hw1_n, hw0_n, hw2_n]
  calc
    c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1) *
        (Ppoly / ((c + d - a - b - 1 + 3 * (n : ℝ)) * (c + d - a - b + 3 * n) *
            (c + d - a - b + 1 + 3 * n) * (c + 2 * n) * (d + 2 * n)) *
          ((-1 : ℝ) ^ n * (Pnum * pochhammer (c - a) (2 * n) * pochhammer (d - a) (2 * n) /
            (pochhammer c (2 * n) * pochhammer d (2 * n) *
              pochhammer (c + d - a - b - 1) (3 * n)))))
        = (c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1)) *
            (-1 : ℝ) ^ n * pochhammer (c - a) (2 * n) * pochhammer (d - a) (2 * n) *
            Pnum * Ppoly /
            ((pochhammer c (2 * n) * (c + 2 * (n : ℝ))) *
              (pochhammer d (2 * n) * (d + 2 * (n : ℝ))) *
              (pochhammer (c + d - a - b - 1) (3 * n) *
                ((c + d - a - b - 1 + 3 * (n : ℝ)) * (c + d - a - b + 3 * n) *
                  (c + d - a - b + 1 + 3 * n)))) := hstep1
    _ = (c * d * (c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1)) *
          (-1 : ℝ) ^ n *
          ((4 : ℝ) ^ n * pochhammer ((c - a) / 2) n * pochhammer ((c - a + 1) / 2) n) *
          ((4 : ℝ) ^ n * pochhammer ((d - a) / 2) n * pochhammer ((d - a + 1) / 2) n) *
          Pnum * Ppoly /
          ((c * ((4 : ℝ) ^ n * pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n)) *
            (d * ((4 : ℝ) ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n)) *
            ((c + d - a - b - 1) * (c + d - a - b) * (c + d - a - b + 1) *
              ((27 : ℝ) ^ n * pochhammer ((c + d - a - b + 2) / 3) n *
                pochhammer ((c + d - a - b + 3) / 3) n *
                pochhammer ((c + d - a - b + 4) / 3) n))) := by
          rw [hca_dup, hda_dup, hc_shift, hd_shift, hw_shift]
    _ = (-1 / 27 : ℝ) ^ n *
          (pochhammer ((c - a) / 2) n * pochhammer ((c - a + 1) / 2) n *
            pochhammer ((d - a) / 2) n * pochhammer ((d - a + 1) / 2) n /
            (pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n *
              pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n *
              pochhammer ((c + d - a - b + 2) / 3) n *
              pochhammer ((c + d - a - b + 3) / 3) n *
              pochhammer ((c + d - a - b + 4) / 3) n)) * Pnum * Ppoly := by
          rw [show (-1 / 27 : ℝ) ^ n = (-1 : ℝ) ^ n / (27 : ℝ) ^ n by rw [div_pow]]
          have h4n : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
          generalize pochhammer ((c - a) / 2) n = qca1
          generalize pochhammer ((c - a + 1) / 2) n = qca2
          generalize pochhammer ((d - a) / 2) n = qda1
          generalize pochhammer ((d - a + 1) / 2) n = qda2
          generalize pochhammer ((c + 1) / 2) n = qc1 at hc_h1 ⊢
          generalize pochhammer ((c + 2) / 2) n = qc2 at hc_h2 ⊢
          generalize pochhammer ((d + 1) / 2) n = qd1 at hd_h1 ⊢
          generalize pochhammer ((d + 2) / 2) n = qd2 at hd_h2 ⊢
          generalize pochhammer ((c + d - a - b + 2) / 3) n = qw1 at hw_t1 ⊢
          generalize pochhammer ((c + d - a - b + 3) / 3) n = qw2 at hw_t2 ⊢
          generalize pochhammer ((c + d - a - b + 4) / 3) n = qw3 at hw_t3 ⊢
          generalize c + d - a - b - 1 = w10 at hw1_0 ⊢
          generalize c + d - a - b + 1 = w20 at hw2_0 ⊢
          generalize c + d - a - b = w00 at hw0_0 ⊢
          field_simp [hc0, hd0, hw1_0, hw0_0, hw2_0, hc_h1, hc_h2, hd_h1, hd_h2,
            hw_t1, hw_t2, hw_t3, h4n, h27]

end TheoremNegTwentySeventhClassical

/-! ### Part 2: Section 4.5 Examples 38--40 Classical `-1/27` Evaluations -/

section NegTwentySeventhClassicalExamples

private lemma pochhammer_div_add_one_27 {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (n : ℕ) :
    pochhammer x n / pochhammer (x + 1) n = x / (x + n) := by
  have hden : pochhammer (x + 1) n ≠ 0 :=
    pochhammer_ne_zero fun j _ hj ↦ hx (j + 1) (by push_cast; linear_combination hj)
  have hxn : x + n ≠ 0 := hx n
  rw [div_eq_div_iff hden hxn]
  exact (pochhammer_succ x n).symm.trans (pochhammer_succ_left x n)

/-- **Section 4.5 Example 38 (Chu--Zhang Example 27, `15 π / 8`)**:
`HasSum (fun k ↦ (-1 / 27) ^ k * (pochhammer 1 k * pochhammer (1 / 2) k /`
` (pochhammer (7 / 6) k * pochhammer (11 / 6) k)) * (7 * k + 6)) (15 * π / 8)`. -/
theorem chu_zhang_ex27_sum :
    HasSum (fun k : ℕ ↦
      (-1 / 27 : ℝ) ^ k *
        (pochhammer (1 : ℝ) k * pochhammer (1 / 2 : ℝ) k /
          (pochhammer (7 / 6 : ℝ) k * pochhammer (11 / 6 : ℝ) k)) *
        (7 * (k : ℝ) + 6))
      (15 * Real.pi / 8) := by
  have hcl := theoremnegtwentyseventh_classical (a := 1 / 2) (b := 1 / 2) (c := 3 / 2) (d := 1)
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
  have hscale := hcl.mul_left (4 / 3 : ℝ)
  have hval : (4 / 3 : ℝ) *
      ((3 / 2 : ℝ) * 1 * (3 / 2 + 1 - 1 / 2 - 1 / 2 - 1) * (3 / 2 + 1 - 1 / 2 - 1 / 2) *
        (3 / 2 + 1 - 1 / 2 - 1 / 2 + 1) * (Real.pi / 2)) =
      15 * Real.pi / 8 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((3 / 2 : ℝ) - 1 / 2) / 2 = 1 / 2 ∧ ((3 / 2 : ℝ) - 1 / 2 + 1) / 2 = 1 ∧
      ((1 : ℝ) - 1 / 2) / 2 = 1 / 4 ∧ ((1 : ℝ) - 1 / 2 + 1) / 2 = 3 / 4 ∧
      ((3 / 2 : ℝ) + 1) / 2 = 5 / 4 ∧ ((3 / 2 : ℝ) + 2) / 2 = 7 / 4 ∧
      ((1 : ℝ) + 1) / 2 = 1 ∧ ((1 : ℝ) + 2) / 2 = 3 / 2 ∧
      ((3 / 2 : ℝ) + 1 - 1 / 2 - 1 / 2 + 2) / 3 = 7 / 6 ∧
      ((3 / 2 : ℝ) + 1 - 1 / 2 - 1 / 2 + 3) / 3 = 3 / 2 ∧
      ((3 / 2 : ℝ) + 1 - 1 / 2 - 1 / 2 + 4) / 3 = 11 / 6 ∧
      (3 / 2 : ℝ) - 1 / 2 = 1 ∧ (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hpoly : negTwentySeventhClassicalPoly (1 / 2) (1 / 2) (3 / 2) 1 n =
      (2 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * (7 * (n : ℝ) + 6) / 4 := by
    rw [negTwentySeventhClassicalPoly_apply]; ring
  have hr14 := pochhammer_div_add_one_27 (x := 1 / 4) (fun m ↦ by positivity) n
  have hr34 := pochhammer_div_add_one_27 (x := 3 / 4) (fun m ↦ by positivity) n
  have hr12 := pochhammer_div_add_one_27 (x := 1 / 2) (fun m ↦ by positivity) n
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hr14
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hr34
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  have h1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h116 : pochhammer (11 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.2.2.2.2.2.2, hpoly]
  have hrew :
      (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 / 4 : ℝ) n *
          pochhammer (3 / 4 : ℝ) n /
          (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
            pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (7 / 6 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (11 / 6 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n) =
      (pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n /
          (pochhammer (7 / 6 : ℝ) n * pochhammer (11 / 6 : ℝ) n)) *
        (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) *
        (pochhammer (3 / 4 : ℝ) n / pochhammer (7 / 4 : ℝ) n) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) ^ 2 := by
    field_simp [h1, h32, h54, h74, h76, h116]
  calc
    (4 / 3 : ℝ) * ((-1 / 27 : ℝ) ^ n *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 / 4 : ℝ) n *
          pochhammer (3 / 4 : ℝ) n /
          (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
            pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (7 / 6 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (11 / 6 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n) *
        ((2 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * (7 * (n : ℝ) + 6) / 4))
        = (4 / 3 : ℝ) * (-1 / 27 : ℝ) ^ n *
            ((pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n /
                (pochhammer (7 / 6 : ℝ) n * pochhammer (11 / 6 : ℝ) n)) *
              (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) *
              (pochhammer (3 / 4 : ℝ) n / pochhammer (7 / 4 : ℝ) n) *
              (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) ^ 2) *
            ((2 * (n : ℝ) + 1) ^ 2 * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) *
              (7 * (n : ℝ) + 6) / 4) := by rw [← hrew]; ring
    _ = (-1 / 27 : ℝ) ^ n *
          (pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n /
            (pochhammer (7 / 6 : ℝ) n * pochhammer (11 / 6 : ℝ) n)) *
          (7 * (n : ℝ) + 6) := by
          rw [hr14, hr34, hr12]
          have d1 : (1 / 4 : ℝ) + n ≠ 0 := by positivity
          have d2 : (3 / 4 : ℝ) + n ≠ 0 := by positivity
          have d3 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
          field_simp [d1, d2, d3]
          ring

/-- **Section 4.5 Example 39 (Chu--Zhang Example 25, `π^2 / 2`)**:
`HasSum (fun k ↦ (-1 / 27) ^ k * (pochhammer 1 k ^ 2 /`
` (pochhammer (4 / 3) k * pochhammer (5 / 3) k)) * ((7 * k + 5) / (2 * k + 1))) (π ^ 2 / 2)`. -/
theorem chu_zhang_ex25_sum :
    HasSum (fun k : ℕ ↦
      (-1 / 27 : ℝ) ^ k *
        (pochhammer (1 : ℝ) k ^ 2 /
          (pochhammer (4 / 3 : ℝ) k * pochhammer (5 / 3 : ℝ) k)) *
        ((7 * (k : ℝ) + 5) / (2 * (k : ℝ) + 1)))
      (Real.pi ^ 2 / 2) := by
  have hcl := theoremnegtwentyseventh_classical (a := 1) (b := 1) (c := 2) (d := 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_basel_hypergeom.tsum_eq] at hcl
  have hscale := hcl.mul_left (1 / 8 : ℝ)
  have hval : (1 / 8 : ℝ) * ((2 : ℝ) * 2 * (2 + 2 - 1 - 1 - 1) * (2 + 2 - 1 - 1) *
      (2 + 2 - 1 - 1 + 1) * (Real.pi ^ 2 / 6)) = Real.pi ^ 2 / 2 := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((2 : ℝ) - 1) / 2 = 1 / 2 ∧ ((2 : ℝ) - 1 + 1) / 2 = 1 ∧
      ((2 : ℝ) + 1) / 2 = 3 / 2 ∧ ((2 : ℝ) + 2) / 2 = 2 ∧
      ((2 : ℝ) + 2 - 1 - 1 + 2) / 3 = 4 / 3 ∧
      ((2 : ℝ) + 2 - 1 - 1 + 3) / 3 = 5 / 3 ∧
      ((2 : ℝ) + 2 - 1 - 1 + 4) / 3 = 2 ∧
      (2 : ℝ) - 1 = 1 := by norm_num
  have hpoly : negTwentySeventhClassicalPoly 1 1 2 2 n =
      8 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 1) * (7 * (n : ℝ) + 5) := by
    rw [negTwentySeventhClassicalPoly_apply]; ring
  have hr12 := pochhammer_div_add_one_27 (x := 1 / 2) (fun m ↦ by positivity) n
  have hr1 := pochhammer_div_add_one_27 (x := 1) (fun m ↦ by positivity) n
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hr1
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2 : pochhammer (2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h43 : pochhammer (4 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h53 : pochhammer (5 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew :
      (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n *
          pochhammer (1 : ℝ) n /
          (pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n *
            pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n *
            pochhammer (4 / 3 : ℝ) n * pochhammer (5 / 3 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n) =
      (pochhammer (1 : ℝ) n ^ 2 / (pochhammer (4 / 3 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) ^ 2 *
        (pochhammer (1 : ℝ) n / pochhammer (2 : ℝ) n) ^ 3 := by
    field_simp [h32, h2, h43, h53]
  calc
    (1 / 8 : ℝ) * ((-1 / 27 : ℝ) ^ n *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n *
          pochhammer (1 : ℝ) n /
          (pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n *
            pochhammer (3 / 2 : ℝ) n * pochhammer (2 : ℝ) n *
            pochhammer (4 / 3 : ℝ) n * pochhammer (5 / 3 : ℝ) n * pochhammer (2 : ℝ) n)) *
        (pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n) *
        (8 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 1) * (7 * (n : ℝ) + 5)))
        = (1 / 8 : ℝ) * (-1 / 27 : ℝ) ^ n *
            ((pochhammer (1 : ℝ) n ^ 2 /
                (pochhammer (4 / 3 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
              (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) ^ 2 *
              (pochhammer (1 : ℝ) n / pochhammer (2 : ℝ) n) ^ 3) *
            (8 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 1) * (7 * (n : ℝ) + 5)) := by
          rw [← hrew]; ring
    _ = (-1 / 27 : ℝ) ^ n *
          (pochhammer (1 : ℝ) n ^ 2 /
            (pochhammer (4 / 3 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
          ((7 * (n : ℝ) + 5) / (2 * (n : ℝ) + 1)) := by
          rw [hr12, hr1]
          have d1 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
          have d2 : (1 : ℝ) + n ≠ 0 := by positivity
          have d3 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [d1, d2, d3]
          ring

/-- **Section 4.5 Example 40 (Chu--Zhang Example 29, `30 G`)**:
`HasSum (fun k ↦ (-1 / 27) ^ k * (pochhammer 1 k ^ 2 /`
` (pochhammer (7 / 6) k * pochhammer (11 / 6) k)) *`
` ((112 * k ^ 2 + 192 * k + 83) / ((4 * k + 1) * (4 * k + 3)))) (30 * Real.catalanConstant)`. -/
theorem chu_zhang_ex29_sum :
    HasSum (fun k : ℕ ↦
      (-1 / 27 : ℝ) ^ k *
        (pochhammer (1 : ℝ) k ^ 2 /
          (pochhammer (7 / 6 : ℝ) k * pochhammer (11 / 6 : ℝ) k)) *
        ((112 * (k : ℝ) ^ 2 + 192 * (k : ℝ) + 83) /
          ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3))))
      (30 * Real.catalanConstant) := by
  have hcl := theoremnegtwentyseventh_classical (a := 1) (b := 1 / 2) (c := 3 / 2) (d := 3 / 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  have hcat : (∑' k : ℕ, pochhammer (1 : ℝ) k * pochhammer (1 / 2 : ℝ) k /
      (pochhammer (3 / 2 : ℝ) k * pochhammer (3 / 2 : ℝ) k)) = 2 * Real.catalanConstant := by
    have hs := hasSum_catalan_hypergeom.congr_fun fun k ↦ by
      rw [mul_comm (pochhammer (1 / 2 : ℝ) k) (pochhammer (1 : ℝ) k)]
    exact hs.tsum_eq
  rw [hcat] at hcl
  have hscale := hcl.mul_left (32 / 9 : ℝ)
  have hval : (32 / 9 : ℝ) *
      ((3 / 2 : ℝ) * (3 / 2) * (3 / 2 + 3 / 2 - 1 - 1 / 2 - 1) *
        (3 / 2 + 3 / 2 - 1 - 1 / 2) * (3 / 2 + 3 / 2 - 1 - 1 / 2 + 1) *
        (2 * Real.catalanConstant)) = 30 * Real.catalanConstant := by ring
  rw [hval] at hscale
  refine hscale.congr_fun fun n ↦ Eq.symm ?_
  have hnorm : ((3 / 2 : ℝ) - 1) / 2 = 1 / 4 ∧ ((3 / 2 : ℝ) - 1 + 1) / 2 = 3 / 4 ∧
      ((3 / 2 : ℝ) + 1) / 2 = 5 / 4 ∧ ((3 / 2 : ℝ) + 2) / 2 = 7 / 4 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 - 1 / 2 + 2) / 3 = 7 / 6 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 - 1 / 2 + 3) / 3 = 3 / 2 ∧
      ((3 / 2 : ℝ) + 3 / 2 - 1 - 1 / 2 + 4) / 3 = 11 / 6 ∧
      (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
  have hpoly : negTwentySeventhClassicalPoly 1 (1 / 2) (3 / 2) (3 / 2) n =
      (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) *
        (112 * (n : ℝ) ^ 2 + 192 * (n : ℝ) + 83) / 32 := by
    rw [negTwentySeventhClassicalPoly_apply]; ring
  have hr14 := pochhammer_div_add_one_27 (x := 1 / 4) (fun m ↦ by positivity) n
  have hr34 := pochhammer_div_add_one_27 (x := 3 / 4) (fun m ↦ by positivity) n
  have hr12 := pochhammer_div_add_one_27 (x := 1 / 2) (fun m ↦ by positivity) n
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hr14
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hr34
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hr12
  have h54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h116 : pochhammer (11 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2, hpoly]
  have hrew :
      (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (1 / 4 : ℝ) n *
          pochhammer (3 / 4 : ℝ) n /
          (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
            pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
            pochhammer (7 / 6 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (11 / 6 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n) =
      (pochhammer (1 : ℝ) n ^ 2 / (pochhammer (7 / 6 : ℝ) n * pochhammer (11 / 6 : ℝ) n)) *
        (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) ^ 2 *
        (pochhammer (3 / 4 : ℝ) n / pochhammer (7 / 4 : ℝ) n) ^ 2 *
        (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) := by
    field_simp [h54, h74, h32, h76, h116]
  calc
    (32 / 9 : ℝ) * ((-1 / 27 : ℝ) ^ n *
        (pochhammer (1 / 4 : ℝ) n * pochhammer (3 / 4 : ℝ) n * pochhammer (1 / 4 : ℝ) n *
          pochhammer (3 / 4 : ℝ) n /
          (pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
            pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
            pochhammer (7 / 6 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (11 / 6 : ℝ) n)) *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n) *
        ((2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) *
          (112 * (n : ℝ) ^ 2 + 192 * (n : ℝ) + 83) / 32))
        = (32 / 9 : ℝ) * (-1 / 27 : ℝ) ^ n *
            ((pochhammer (1 : ℝ) n ^ 2 /
                (pochhammer (7 / 6 : ℝ) n * pochhammer (11 / 6 : ℝ) n)) *
              (pochhammer (1 / 4 : ℝ) n / pochhammer (5 / 4 : ℝ) n) ^ 2 *
              (pochhammer (3 / 4 : ℝ) n / pochhammer (7 / 4 : ℝ) n) ^ 2 *
              (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n)) *
            ((2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) *
              (112 * (n : ℝ) ^ 2 + 192 * (n : ℝ) + 83) / 32) := by rw [← hrew]; ring
    _ = (-1 / 27 : ℝ) ^ n *
          (pochhammer (1 : ℝ) n ^ 2 /
            (pochhammer (7 / 6 : ℝ) n * pochhammer (11 / 6 : ℝ) n)) *
          ((112 * (n : ℝ) ^ 2 + 192 * (n : ℝ) + 83) /
            ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3))) := by
          rw [hr14, hr34, hr12]
          have d1 : (1 / 4 : ℝ) + n ≠ 0 := by positivity
          have d2 : (3 / 4 : ℝ) + n ≠ 0 := by positivity
          have d3 : (1 / 2 : ℝ) + n ≠ 0 := by positivity
          have d4 : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
          have d5 : 4 * (n : ℝ) + 3 ≠ 0 := by positivity
          field_simp [d1, d2, d3, d4, d5]
          ring

end NegTwentySeventhClassicalExamples

end Papers.arxiv_2602_14314
