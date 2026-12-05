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
# Classical `q → 1` Section 4.4 `+1/64` WZ Theorem and Examples 35--37 Series

This module proves under standard Lean axioms the classical (`q → 1`) WZ transformation
underlying Section 4.4 and Section 3.4 of John M. Campbell's paper *"The construction of
$q$-analogues via
$_3\phi_2$-series and $q$-difference equations"* (`arXiv:2602.14314v1`), together with all three
accelerated `+1/64` hypergeometric series evaluations in Examples 35--37:

1. **General classical Section 4.4 `+1/64` WZ identity (`theoremsixtyfourth_classical`)**:
   for real parameters `a, b, c, d : ℝ` with `a + b + 1 < c + d` and non-pole denominators
   `c + m ≠ 0`, `d + m ≠ 0`, expresses
   `c * d * (c + d - a - b - 1) * (c + d - a - b) * ₃F₂(a, b, 1; c, d | 1)` as an accelerated
   `1 / 64`-rate hypergeometric series with quartic polynomial factor
   `sixtyFourthClassicalPoly a b c d n`.
2. **Section 3.4 / Example 35 (`zeilberger_sixty_fourth_sum`)**: Zeilberger's `4 π^2 / 3`
   `+1/64` series (`\eqref{displayZeilberger}`), proved via `theoremsixtyfourth_classical` at
   `(a, b, c, d) = (1, 1, 2, 2)` and `hasSum_basel_hypergeom`.
3. **Section 4.4 Example 36 (`chu_ex36_sum`)**: Chu's `9 π / 4` `+1/64` series with cubic factor
   `42 n^3 + 75 n^2 + 42 n + 7`, proved via `theoremsixtyfourth_classical` at
   `(a, b, c, d) = (1/2, 1/2, 1, 3/2)` and `hasSum_gauss_hypergeom`.
4. **Section 4.4 Example 37 (`ramanujan_type_ex37_sum`)**: the Ramanujan-type `+1/64` series for
   `2^(14/3) √3 Γ(1/3)^3 / π^2`, proved via `theoremsixtyfourth_classical` at
   `(a, b, c, d) = (1/2, 1/6, 1, 1)` and `hasSum_gauss_hypergeom`.

## Main declarations

* `Papers.arxiv_2602_14314.sixtyFourthClassicalPoly`,
  `Papers.arxiv_2602_14314.theoremsixtyfourth_classical`.
* `Papers.arxiv_2602_14314.zeilberger_sixty_fourth_sum`,
  `Papers.arxiv_2602_14314.chu_ex36_sum`,
  `Papers.arxiv_2602_14314.ramanujan_type_ex37_sum`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{sectionZeilberger}`, `\label{displayZeilberger}` (lines 650--662) and Section 4.4
    Example 35 (lines 1432--1437): `zeilberger_sixty_fourth_sum`.
  - `\label{Ffor64}` (lines 1420--1430):
    `sixtyFourthClassicalPoly`, `theoremsixtyfourth_classical`.
  - Section 4.4 Example 36 (lines 1463--1474): `chu_ex36_sum`.
  - Section 4.4 Example 37 (lines 1476--1490): `ramanujan_type_ex37_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_14314

open Filter Finset
open scoped Topology

/-! ### Part 1: Classical `q → 1` WZ Theorem for Section 4.4 (`+1/64` Rate) -/

section TheoremSixtyFourthClassical

private def sixtyFourthPolyAux (x y u v k : ℝ) : ℝ :=
  (u + k) * (v + k) * ((u + v - x - y) * (k + u + v - 1) - u * v + x * y) +
    (u - x) * (u - y) * (v - x) * (v - y)

/-- Classical `q → 1` quartic polynomial factor `p_cl(n)` for the Section 4.4 `+1/64` WZ seed. -/
def sixtyFourthClassicalPoly (a b c d : ℝ) (n : ℕ) : ℝ :=
  (c + 2 * n) * (d + 2 * n) *
      ((c + d - a - b + 2 * n) * (c + d - 1 + 4 * n) -
        (c + 2 * n) * (d + 2 * n) + (a + n) * (b + n)) +
    (c - a + n) * (c - b + n) * (d - a + n) * (d - b + n)

theorem sixtyFourthClassicalPoly_def (a b c d : ℝ) (n : ℕ) :
    sixtyFourthClassicalPoly a b c d n =
      (c + 2 * n) * (d + 2 * n) *
          ((c + d - a - b + 2 * n) * (c + d - 1 + 4 * n) -
            (c + 2 * n) * (d + 2 * n) + (a + n) * (b + n)) +
        (c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) := by
  rfl

private noncomputable def sixtyFourthClassicalFbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  (pochhammer (a + n) k * pochhammer (b + n) k /
    (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k)) *
    (pochhammer a n * pochhammer b n * pochhammer (c - a) n * pochhammer (c - b) n *
      pochhammer (d - a) n * pochhammer (d - b) n /
      (pochhammer c (2 * n) * pochhammer d (2 * n) *
        pochhammer (c + d - a - b - 1) (2 * n)))

private noncomputable def sixtyFourthClassicalRbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  sixtyFourthPolyAux (a + n) (b + n) (c + 2 * n) (d + 2 * n) k /
    ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n) *
      (c + 2 * n + k) * (d + 2 * n + k))

private noncomputable def sixtyFourthClassicalGbar (a b c d : ℝ) (n k : ℕ) : ℝ :=
  sixtyFourthClassicalRbar a b c d n k * sixtyFourthClassicalFbar a b c d n k

private lemma pochhammer_mul_shift_succ64 (x : ℝ) (n k : ℕ) :
    pochhammer x (n + 1) * pochhammer (x + ((n + 1 : ℕ) : ℝ)) k =
      pochhammer x n * pochhammer (x + n) k * (x + n + k) := by
  rw [← pochhammer_add x (n + 1) k, ← pochhammer_add x n k,
    show n + 1 + k = (n + k) + 1 by omega, pochhammer_succ]
  push_cast
  ring

private lemma pochhammer_two_mul_shift_succ64 (x : ℝ) (n k : ℕ) :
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

private lemma sixtyFourthClassicalFbar_succ (a b c d : ℝ) (n k : ℕ) :
    sixtyFourthClassicalFbar a b c d (n + 1) k =
      ((a + n + k) * (b + n + k) * (c - a + n) * (c - b + n) *
        (d - a + n) * (d - b + n) /
        ((c + 2 * n + k) * (c + 2 * n + k + 1) * (d + 2 * n + k) * (d + 2 * n + k + 1) *
          (c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n))) *
        sixtyFourthClassicalFbar a b c d n k := by
  have hrew : ∀ m : ℕ, sixtyFourthClassicalFbar a b c d m k =
      ((pochhammer a m * pochhammer (a + m) k) *
        (pochhammer b m * pochhammer (b + m) k) *
        pochhammer (c - a) m * pochhammer (c - b) m *
        pochhammer (d - a) m * pochhammer (d - b) m) /
      ((pochhammer c (2 * m) * pochhammer (c + 2 * m) k) *
        (pochhammer d (2 * m) * pochhammer (d + 2 * m) k) *
        pochhammer (c + d - a - b - 1) (2 * m)) := fun m ↦ by
    dsimp only [sixtyFourthClassicalFbar]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrew (n + 1), hrew n,
    pochhammer_mul_shift_succ64 a n k, pochhammer_mul_shift_succ64 b n k,
    pochhammer_two_mul_shift_succ64 c n k, pochhammer_two_mul_shift_succ64 d n k,
    pochhammer_succ (c - a) n, pochhammer_succ (c - b) n,
    pochhammer_succ (d - a) n, pochhammer_succ (d - b) n,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    pochhammer_succ (c + d - a - b - 1) (2 * n + 1),
    pochhammer_succ (c + d - a - b - 1) (2 * n)]
  push_cast
  rw [show c + d - a - b - 1 + (2 * (n : ℝ) + 1) = c + d - a - b + 2 * (n : ℝ) by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma sixtyFourthClassicalFbar_k_succ (a b c d : ℝ) (n k : ℕ) :
    sixtyFourthClassicalFbar a b c d n (k + 1) =
      ((a + n + k) * (b + n + k) / ((c + 2 * n + k) * (d + 2 * n + k))) *
        sixtyFourthClassicalFbar a b c d n k := by
  dsimp only [sixtyFourthClassicalFbar]
  rw [pochhammer_succ (a + n) k, pochhammer_succ (b + n) k,
    pochhammer_succ (c + 2 * n) k, pochhammer_succ (d + 2 * n) k]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma sixtyFourthClassical_wz_alg {x y u v kr : ℝ}
    (huk : u + kr ≠ 0) (huk1 : u + kr + 1 ≠ 0)
    (hvk : v + kr ≠ 0) (hvk1 : v + kr + 1 ≠ 0)
    (hsub1 : u + v - x - y - 1 ≠ 0) (hsub0 : u + v - x - y ≠ 0) :
    ((x + kr) * (y + kr) * (u - x) * (u - y) * (v - x) * (v - y) /
        ((u + kr) * (u + kr + 1) * (v + kr) * (v + kr + 1) *
          (u + v - x - y - 1) * (u + v - x - y))) - 1 =
      (sixtyFourthPolyAux x y u v (kr + 1) /
          ((u + v - x - y - 1) * (u + v - x - y) * (u + kr + 1) * (v + kr + 1)) *
          ((x + kr) * (y + kr) / ((u + kr) * (v + kr))) -
        sixtyFourthPolyAux x y u v kr /
          ((u + v - x - y - 1) * (u + v - x - y) * (u + kr) * (v + kr))) := by
  dsimp only [sixtyFourthPolyAux]
  field_simp [huk, huk1, hvk, hvk1, hsub1, hsub0]
  ring

private lemma isWZPair_sixtyFourthClassicalFbar {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    IsWZPair (sixtyFourthClassicalFbar a b c d) (sixtyFourthClassicalGbar a b c d) := by
  rw [isWZPair_iff]
  intro n k
  have hcnk : c + 2 * (n : ℝ) + k ≠ 0 :=
    fun hh ↦ hc (2 * n + k) (by push_cast; linear_combination hh)
  have hcnk1 : c + 2 * (n : ℝ) + k + 1 ≠ 0 :=
    fun hh ↦ hc (2 * n + k + 1) (by push_cast; linear_combination hh)
  have hdnk : d + 2 * (n : ℝ) + k ≠ 0 :=
    fun hh ↦ hd (2 * n + k) (by push_cast; linear_combination hh)
  have hdnk1 : d + 2 * (n : ℝ) + k + 1 ≠ 0 :=
    fun hh ↦ hd (2 * n + k + 1) (by push_cast; linear_combination hh)
  have hsub1 : (c + 2 * (n : ℝ)) + (d + 2 * n) - (a + n) - (b + n) - 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsub0 : (c + 2 * (n : ℝ)) + (d + 2 * n) - (a + n) - (b + n) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have halg := sixtyFourthClassical_wz_alg (x := a + n) (y := b + n) (u := c + 2 * n)
    (v := d + 2 * n) (kr := k) hcnk hcnk1 hdnk hdnk1 hsub1 hsub0
  have hux : c + 2 * (n : ℝ) - (a + n) = c - a + n := by ring
  have huy : c + 2 * (n : ℝ) - (b + n) = c - b + n := by ring
  have hvx : d + 2 * (n : ℝ) - (a + n) = d - a + n := by ring
  have hvy : d + 2 * (n : ℝ) - (b + n) = d - b + n := by ring
  have huv1 : c + 2 * (n : ℝ) + (d + 2 * n) - (a + n) - (b + n) - 1 =
      c + d - a - b - 1 + 2 * n := by ring
  have huv0 : c + 2 * (n : ℝ) + (d + 2 * n) - (a + n) - (b + n) =
      c + d - a - b + 2 * n := by ring
  rw [hux, huy, hvx, hvy, huv1, huv0] at halg
  dsimp only [sixtyFourthClassicalGbar, sixtyFourthClassicalRbar]
  rw [sixtyFourthClassicalFbar_succ, sixtyFourthClassicalFbar_k_succ]
  push_cast
  rw [show c + 2 * (n : ℝ) + ((k : ℝ) + 1) = c + 2 * (n : ℝ) + (k : ℝ) + 1 by ring,
    show d + 2 * (n : ℝ) + ((k : ℝ) + 1) = d + 2 * (n : ℝ) + (k : ℝ) + 1 by ring]
  linear_combination halg * sixtyFourthClassicalFbar a b c d n k

private noncomputable def sixtyFourthCseq (a b c d : ℝ) (n : ℕ) : ℝ :=
  pochhammer a n * pochhammer b n * pochhammer (c - a) n * pochhammer (c - b) n *
    pochhammer (d - a) n * pochhammer (d - b) n /
    (pochhammer c (2 * n) * pochhammer d (2 * n) * pochhammer (c + d - a - b - 1) (2 * n))

private lemma sixtyFourthCseq_succ (a b c d : ℝ) (n : ℕ) :
    sixtyFourthCseq a b c d (n + 1) =
      ((a + n) * (b + n) * (c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) /
        ((c + 2 * n) * (c + (2 * n + 1)) * (d + 2 * n) * (d + (2 * n + 1)) *
          (c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n))) *
        sixtyFourthCseq a b c d n := by
  dsimp only [sixtyFourthCseq]
  rw [pochhammer_succ a n, pochhammer_succ b n,
    pochhammer_succ (c - a) n, pochhammer_succ (c - b) n,
    pochhammer_succ (d - a) n, pochhammer_succ (d - b) n,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    pochhammer_succ c (2 * n + 1), pochhammer_succ c (2 * n),
    pochhammer_succ d (2 * n + 1), pochhammer_succ d (2 * n),
    pochhammer_succ (c + d - a - b - 1) (2 * n + 1),
    pochhammer_succ (c + d - a - b - 1) (2 * n)]
  push_cast
  rw [show c + d - a - b - 1 + (2 * (n : ℝ) + 1) = c + d - a - b + 2 * (n : ℝ) by ring,
    div_mul_div_comm]
  congr 1 <;> ring

private lemma sixtyFourthClassicalRbar_decomp {a b c d : ℝ} {n k : ℕ}
    (hw1 : c + d - a - b - 1 + 2 * (n : ℝ) ≠ 0)
    (hw0 : c + d - a - b + 2 * (n : ℝ) ≠ 0)
    (huk : c + 2 * (n : ℝ) + k ≠ 0)
    (hvk : d + 2 * (n : ℝ) + k ≠ 0) :
    sixtyFourthClassicalRbar a b c d n k =
      (((k : ℝ) + 1) + (c + d - 2 + 4 * n)) / (c + d - a - b - 1 + 2 * n) +
        ((a + n) * (b + n) - (c + 2 * n) * (d + 2 * n)) /
          ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n)) +
        ((c - a + n) * (c - b + n) * (d - a + n) * (d - b + n)) /
          ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n) *
            (c + 2 * n + k) * (d + 2 * n + k)) := by
  dsimp only [sixtyFourthClassicalRbar, sixtyFourthPolyAux]
  field_simp [hw1, hw0, huk, hvk]
  ring

private lemma abs_affine_nat_le (α β : ℝ) (n : ℕ) :
    |α + β * (n : ℝ)| ≤ (|α| + |β|) * ((n : ℝ) + 1) := by
  have ht := abs_add_le α (β * (n : ℝ))
  have hn : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  rw [abs_mul, hn] at ht
  nlinarith [abs_nonneg α, abs_nonneg β, Nat.cast_nonneg (α := ℝ) n]

/-- **Classical `q → 1` WZ Theorem (Section 4.4, `+1/64` Rate)**:
for real parameters `a, b, c, d : ℝ` with `a + b + 1 < c + d` and non-pole denominators
`∀ m : ℕ, c + m ≠ 0` and `∀ m : ℕ, d + m ≠ 0`, equates
`c * d * (c + d - a - b - 1) * (c + d - a - b) * ₃F₂(a, b, 1; c, d | 1)` with the accelerated
`1 / 64`-rate series involving `sixtyFourthClassicalPoly a b c d n`. -/
theorem theoremsixtyfourth_classical {a b c d : ℝ} (hconv : a + b + 1 < c + d)
    (hc : ∀ m : ℕ, c + m ≠ 0) (hd : ∀ m : ℕ, d + m ≠ 0) :
    HasSum (fun n : ℕ ↦
      (1 / 64 : ℝ) ^ n *
        (pochhammer a n * pochhammer b n * pochhammer (c - a) n * pochhammer (c - b) n *
          pochhammer (d - a) n * pochhammer (d - b) n /
          (pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n *
            pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n *
            pochhammer ((c + d - a - b + 1) / 2) n *
            pochhammer ((c + d - a - b + 2) / 2) n)) *
        sixtyFourthClassicalPoly a b c d n)
      (c * d * (c + d - a - b - 1) * (c + d - a - b) *
        ∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) := by
  let Cseq : ℕ → ℝ := sixtyFourthCseq a b c d
  have hC_sum_poly : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 4 * |Cseq n|) := by
    let fac : ℕ → ℝ := fun n ↦
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ 4 *
        |(a + n) * (b + n) * (c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) /
          ((c + 2 * n) * (c + (2 * n + 1)) * (d + 2 * n) * (d + (2 * n + 1)) *
            (c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n))|
    have hfac_lim : Tendsto fac atTop (𝓝 (1 / 64 : ℝ)) := by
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
      have hnum := (((((hlin a).mul (hlin b)).mul (hlin (c - a))).mul (hlin (c - b))).mul
        (hlin (d - a))).mul (hlin (d - b))
      have hden := (((((hlin2 c).mul (hlin2 (c + 1))).mul (hlin2 d)).mul
        (hlin2 (d + 1))).mul (hlin2 (c + d - a - b - 1))).mul (hlin2 (c + d - a - b))
      have hq := (hnum.div hden (by norm_num)).abs
      have htot := (hn1.pow 4).mul hq
      rw [one_pow, one_mul,
        show |(1 * 1 * 1 * 1 * 1 * 1 / (2 * 2 * 2 * 2 * 2 * 2) : ℝ)| = 1 / 64 by norm_num] at htot
      have hcancel6 : ∀ (d : ℝ), d ≠ 0 → ∀ x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 : ℝ,
          ((x1 / d) * (x2 / d) * (x3 / d) * (x4 / d) * (x5 / d) * (x6 / d)) /
            ((y1 / d) * (y2 / d) * (y3 / d) * (y4 / d) * (y5 / d) * (y6 / d)) =
          (x1 * x2 * x3 * x4 * x5 * x6) / (y1 * y2 * y3 * y4 * y5 * y6) := by
        intro d hd x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6
        calc
          ((x1 / d) * (x2 / d) * (x3 / d) * (x4 / d) * (x5 / d) * (x6 / d)) /
              ((y1 / d) * (y2 / d) * (y3 / d) * (y4 / d) * (y5 / d) * (y6 / d))
              = ((x1 * x2 * x3 * x4 * x5 * x6) / d ^ 6) /
                  ((y1 * y2 * y3 * y4 * y5 * y6) / d ^ 6) := by ring
          _ = (x1 * x2 * x3 * x4 * x5 * x6) / (y1 * y2 * y3 * y4 * y5 * y6) :=
            div_div_div_cancel_right₀ (pow_ne_zero 6 hd) _ _
      refine htot.congr' (Eventually.of_forall fun n ↦ ?_)
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [fac, Pi.div_apply]
      rw [hcancel6 ((n : ℝ) + 1) hn,
        show c + 1 + 2 * (n : ℝ) = c + (2 * (n : ℝ) + 1) by ring,
        show d + 1 + 2 * (n : ℝ) = d + (2 * (n : ℝ) + 1) by ring]
    have hstep : ∀ᶠ n : ℕ in atTop,
        (((n + 1 : ℕ) : ℝ) + 1) ^ 4 * |Cseq (n + 1)| =
          fac n * (((n : ℝ) + 1) ^ 4 * |Cseq n|) := by
      refine Eventually.of_forall fun n ↦ ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [fac, Cseq]
      rw [sixtyFourthCseq_succ a b c d n, abs_mul]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      field_simp [hn1]
    have hsn := summable_norm_of_tendsto_factor_lt_one
      (f := fun n : ℕ ↦ ((n : ℝ) + 1) ^ 4 * |Cseq n|)
      (by rw [Real.norm_eq_abs]; norm_num : ‖(1 / 64 : ℝ)‖ < 1) hfac_lim hstep
    exact hsn.congr fun n ↦
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) 4) (abs_nonneg _))
  have hC_zero : Tendsto Cseq atTop (𝓝 0) := by
    have hlim := hC_sum_poly.tendsto_atTop_zero
    have h0 : Tendsto (fun n : ℕ ↦ |Cseq n|) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦
        le_mul_of_one_le_left (abs_nonneg _)
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))) hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h0)
  have hF_col : ∀ k : ℕ,
      Tendsto (fun N : ℕ ↦ sixtyFourthClassicalFbar a b c d N k) atTop (𝓝 0) := by
    intro k
    have hrat_bdd : ∀ᶠ N : ℕ in atTop,
        |pochhammer (a + N) k * pochhammer (b + N) k /
          (pochhammer (c + 2 * N) k * pochhammer (d + 2 * N) k)| ≤ 4 ^ k := by
      let N₁ : ℕ := Nat.ceil (max (|a| + |c| + 1) (|b| + |d| + 1))
      refine eventually_atTop.mpr ⟨N₁, fun N hN ↦ ?_⟩
      have hN' : (N₁ : ℝ) ≤ N := Nat.cast_le.mpr hN
      have hNa : |a| + |c| + 1 ≤ N :=
        ((le_max_left _ _).trans (Nat.le_ceil _)).trans hN'
      have hNb : |b| + |d| + 1 ≤ N :=
        ((le_max_right _ _).trans (Nat.le_ceil _)).trans hN'
      clear hN hN'
      induction k with
      | zero => simp
      | succ m ih =>
        have hcm : 0 < c + 2 * (N : ℝ) + m := by
          linarith [neg_le_abs c, abs_nonneg a, Nat.cast_nonneg (α := ℝ) m]
        have hdm : 0 < d + 2 * (N : ℝ) + m := by
          linarith [neg_le_abs d, abs_nonneg b, Nat.cast_nonneg (α := ℝ) m]
        have ham : |a + (N : ℝ) + m| ≤ 2 * (c + 2 * (N : ℝ) + m) := by
          rw [abs_le]
          constructor <;> linarith [neg_le_abs a, le_abs_self a, neg_le_abs c,
            Nat.cast_nonneg (α := ℝ) m]
        have hbm : |b + (N : ℝ) + m| ≤ 2 * (d + 2 * (N : ℝ) + m) := by
          rw [abs_le]
          constructor <;> linarith [neg_le_abs b, le_abs_self b, neg_le_abs d,
            Nat.cast_nonneg (α := ℝ) m]
        have hstep_le : |(a + (N : ℝ) + m) * (b + (N : ℝ) + m) /
            ((c + 2 * (N : ℝ) + m) * (d + 2 * (N : ℝ) + m))| ≤ 4 := by
          rw [abs_div, abs_mul, abs_of_pos (mul_pos hcm hdm), div_le_iff₀ (mul_pos hcm hdm)]
          have hm12 := mul_le_mul ham hbm (abs_nonneg _) (by positivity)
          linarith
        have hrew : pochhammer (a + N) (m + 1) * pochhammer (b + N) (m + 1) /
            (pochhammer (c + 2 * N) (m + 1) * pochhammer (d + 2 * N) (m + 1)) =
            (pochhammer (a + N) m * pochhammer (b + N) m /
              (pochhammer (c + 2 * N) m * pochhammer (d + 2 * N) m)) *
              ((a + N + m) * (b + N + m) / ((c + 2 * N + m) * (d + 2 * N + m))) := by
          simp only [pochhammer_succ, div_eq_mul_inv, mul_inv]; ring
        rw [hrew, abs_mul, pow_succ]
        exact mul_le_mul ih hstep_le (abs_nonneg _) (by positivity)
    have hlim : Tendsto (fun N : ℕ ↦ (4 : ℝ) ^ k * |Cseq N|) atTop (𝓝 0) := by
      simpa only [mul_zero, abs_zero] using hC_zero.abs.const_mul ((4 : ℝ) ^ k)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (by
        filter_upwards [hrat_bdd] with N hN
        dsimp only [sixtyFourthClassicalFbar, Cseq]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)) hlim
  have hF0_sum : Summable (fun k : ℕ ↦ sixtyFourthClassicalFbar a b c d 0 k) := by
    refine (summable_abs_pochhammer_ratio hc hd hconv).of_abs.congr fun k ↦ ?_
    simp only [sixtyFourthClassicalFbar, Nat.cast_zero, add_zero, mul_zero, pochhammer_zero,
      div_one, mul_one]
  have hG_lim : ∀ n : ℕ,
      Tendsto (fun k : ℕ ↦ sixtyFourthClassicalGbar a b c d n k) atTop (𝓝 0) := by
    intro n
    have hcn_k : ∀ k : ℕ, c + 2 * (n : ℝ) + k ≠ 0 := fun k hh ↦
      hc (2 * n + k) (by push_cast; linear_combination hh)
    have hdn_k : ∀ k : ℕ, d + 2 * (n : ℝ) + k ≠ 0 := fun k hh ↦
      hd (2 * n + k) (by push_cast; linear_combination hh)
    have hab_n : (a + n) + (b + n) + 1 < (c + 2 * (n : ℝ)) + (d + 2 * (n : ℝ)) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw1_n : c + d - a - b - 1 + 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw0_n : c + d - a - b + 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp_zero := tendsto_pochhammer_ratio_zero (a := a + n) (b := b + n)
      hcn_k hdn_k (by linarith)
    have hp_lin := tendsto_add_one_mul_pochhammer_ratio_zero hcn_k hdn_k hab_n
    set Cconst : ℝ := (c + d - 2 + 4 * (n : ℝ)) / (c + d - a - b - 1 + 2 * n) +
      ((a + n) * (b + n) - (c + 2 * n) * (d + 2 * n)) /
        ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n))
    set Cnum4 : ℝ := (c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) /
      ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n))
    have hinv_u : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (c + 2 * (n : ℝ) + k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    have hinv_v : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (d + 2 * (n : ℝ) + k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    have hinv_uv : Tendsto (fun k : ℕ ↦
        Cnum4 * ((1 : ℝ) / (c + 2 * (n : ℝ) + k)) * ((1 : ℝ) / (d + 2 * (n : ℝ) + k)))
        atTop (𝓝 0) := by
      simpa using (hinv_u.const_mul Cnum4).mul hinv_v
    have htot := (((hp_lin.const_mul (1 / (c + d - a - b - 1 + 2 * (n : ℝ)))).add
      (hp_zero.const_mul Cconst)).add (hinv_uv.mul hp_zero)).const_mul (Cseq n)
    simp only [mul_zero, add_zero] at htot
    refine htot.congr fun k ↦ ?_
    dsimp only [sixtyFourthClassicalGbar, sixtyFourthClassicalFbar, Cseq, sixtyFourthCseq,
      Cconst, Cnum4]
    rw [sixtyFourthClassicalRbar_decomp hw1_n hw0_n (hcn_k k) (hdn_k k)]
    generalize pochhammer (a + n) k * pochhammer (b + n) k /
      (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k) = Pratio
    generalize pochhammer a n * pochhammer b n * pochhammer (c - a) n * pochhammer (c - b) n *
      pochhammer (d - a) n * pochhammer (d - b) n /
      (pochhammer c (2 * n) * pochhammer d (2 * n) *
        pochhammer (c + d - a - b - 1) (2 * n)) = Cn
    simp only [div_eq_mul_inv, mul_inv]
    ring
  let x₀ : ℝ := max
    (max (max (-a) (-b)) (max ((2 - c) / 2) ((1 - d) / 2)))
    (max ((2 - (c + d - a - b)) / 2) (max (a - c + 1) (b - d)))
  let N₀ : ℕ := max 1 (Nat.ceil x₀)
  have hN₀_x : x₀ ≤ N₀ :=
    (Nat.le_ceil x₀).trans (by exact_mod_cast le_max_right 1 (Nat.ceil x₀))
  have hN₀_a : 0 ≤ a + N₀ := by
    have h := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN₀_x))
    linarith
  have hN₀_b : 0 ≤ b + N₀ := by
    have h := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN₀_x))
    linarith
  have hN₀_c : 2 ≤ c + 2 * (N₀ : ℝ) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN₀_x))
    linarith
  have hN₀_d : 1 ≤ d + 2 * (N₀ : ℝ) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN₀_x))
    linarith
  have hN₀_w : 1 ≤ c + d - a - b - 1 + 2 * (N₀ : ℝ) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hN₀_x)
    linarith
  have hN₀_ac : a + N₀ ≤ c - 1 + 2 * (N₀ : ℝ) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN₀_x))
    linarith
  have hN₀_bd : b + N₀ ≤ d + 2 * (N₀ : ℝ) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN₀_x))
    linarith
  let M₀ : ℝ :=
    (|c| + 2) + (|c + d - 2| + 4) +
      ((|a| + 1) * (|b| + 1) + (|c| + 2) * (|d| + 2)) +
      (|c - a| + 1) * (|c - b| + 1) * (|d - a| + 1) * (|d - b| + 1)
  let B : ℕ → ℝ := fun n ↦ M₀ * (((n : ℝ) + 1) ^ 4 * |Cseq n|)
  have hB_sum : Summable B := hC_sum_poly.mul_left M₀
  have hdom : ∀ n ≥ N₀, ∀ k : ℕ, ‖sixtyFourthClassicalGbar a b c d n k‖ ≤ B n := by
    intro n hn k
    have hn' : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
    have han : 0 ≤ a + n := by linarith
    have hbn : 0 ≤ b + n := by linarith
    have hcn2 : 2 ≤ c + 2 * (n : ℝ) := by linarith
    have hdn1 : 1 ≤ d + 2 * (n : ℝ) := by linarith
    have hw1 : 1 ≤ c + d - a - b - 1 + 2 * (n : ℝ) := by linarith
    have hw0 : 2 ≤ c + d - a - b + 2 * (n : ℝ) := by linarith
    have hac_n : a + (n : ℝ) ≤ c - 1 + 2 * (n : ℝ) := by linarith
    have hbd_n : b + (n : ℝ) ≤ d + 2 * (n : ℝ) := by linarith
    have hnn : ∀ j < k, 0 ≤ (a + (n : ℝ) + j) * (b + (n : ℝ) + j) := fun j _ ↦
      mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hstep_j : ∀ j < k, (a + (n : ℝ) + j) * (b + (n : ℝ) + j) ≤
        (c + 2 * (n : ℝ) - 1 + j) * (d + 2 * (n : ℝ) + j) := fun j _ ↦ by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨hrat_nn, hrat_le⟩ := pochhammer_ratio_le_div_add (u := c + 2 * n) (v := d + 2 * n)
      (by linarith) (by linarith) k hnn hstep_j
    have hrat_le1 : pochhammer (a + n) k * pochhammer (b + n) k /
        (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k) ≤ 1 := by
      refine hrat_le.trans ?_
      rw [div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hrat_lin := add_one_mul_pochhammer_ratio_le (u := c + 2 * n) (v := d + 2 * n)
      (by linarith) (by linarith) k hnn hstep_j
    set Tconst : ℝ := (c + d - 2 + 4 * (n : ℝ)) +
      |(a + n) * (b + n) - (c + 2 * n) * (d + 2 * n)| +
      |(c - a + n) * (c - b + n) * (d - a + n) * (d - b + n)|
    have hR_le : |sixtyFourthClassicalRbar a b c d n k| ≤ ((k : ℝ) + 1) + Tconst := by
      have huk_ge : 1 ≤ c + 2 * (n : ℝ) + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hvk_ge : 1 ≤ d + 2 * (n : ℝ) + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hw1_pos : 0 < c + d - a - b - 1 + 2 * (n : ℝ) := by linarith
      have hw0_pos : 0 < c + d - a - b + 2 * (n : ℝ) := by linarith
      have huk_pos : 0 < c + 2 * (n : ℝ) + k := by linarith
      have hvk_pos : 0 < d + 2 * (n : ℝ) + k := by linarith
      rw [sixtyFourthClassicalRbar_decomp hw1_pos.ne' hw0_pos.ne' huk_pos.ne' hvk_pos.ne']
      have hk_nn : 0 ≤ ((k : ℝ) + 1) + (c + d - 2 + 4 * n) := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have s1 := abs_add_le
        ((((k : ℝ) + 1) + (c + d - 2 + 4 * n)) / (c + d - a - b - 1 + 2 * n) +
          ((a + n) * (b + n) - (c + 2 * n) * (d + 2 * n)) /
            ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n)))
        (((c - a + n) * (c - b + n) * (d - a + n) * (d - b + n)) /
          ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n) *
            (c + 2 * n + k) * (d + 2 * n + k)))
      have s2 := abs_add_le
        ((((k : ℝ) + 1) + (c + d - 2 + 4 * n)) / (c + d - a - b - 1 + 2 * n))
        (((a + n) * (b + n) - (c + 2 * n) * (d + 2 * n)) /
          ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n)))
      have b1 : |(((k : ℝ) + 1) + (c + d - 2 + 4 * n)) / (c + d - a - b - 1 + 2 * n)| ≤
          ((k : ℝ) + 1) + (c + d - 2 + 4 * n) := by
        rw [abs_div, abs_of_nonneg hk_nn, abs_of_pos hw1_pos]
        exact div_le_self hk_nn hw1
      have hden2_ge1 : 1 ≤ (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * n) := by
        nlinarith
      have hden2_pos : 0 < (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * n) :=
        mul_pos hw1_pos hw0_pos
      have b2 : |((a + (n : ℝ)) * (b + n) - (c + 2 * n) * (d + 2 * n)) /
          ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n))| ≤
          |(a + (n : ℝ)) * (b + n) - (c + 2 * n) * (d + 2 * n)| := by
        rw [abs_div, abs_of_pos hden2_pos]
        exact div_le_self (abs_nonneg _) hden2_ge1
      have hden4_ge1 : 1 ≤ (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * n) *
          (c + 2 * n + k) * (d + 2 * n + k) := by
        have h123 : 1 ≤ (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * n) *
            (c + 2 * n + k) := one_le_mul_of_one_le_of_one_le hden2_ge1 huk_ge
        exact one_le_mul_of_one_le_of_one_le h123 hvk_ge
      have hden4_pos : 0 < (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * n) *
          (c + 2 * n + k) * (d + 2 * n + k) :=
        mul_pos (mul_pos hden2_pos huk_pos) hvk_pos
      have b3 : |((c - a + (n : ℝ)) * (c - b + n) * (d - a + n) * (d - b + n)) /
          ((c + d - a - b - 1 + 2 * n) * (c + d - a - b + 2 * n) *
            (c + 2 * n + k) * (d + 2 * n + k))| ≤
          |(c - a + (n : ℝ)) * (c - b + n) * (d - a + n) * (d - b + n)| := by
        rw [abs_div, abs_of_pos hden4_pos]
        exact div_le_self (abs_nonneg _) hden4_ge1
      dsimp only [Tconst]
      linarith
    have hprod_le : |sixtyFourthClassicalRbar a b c d n k| *
        |pochhammer (a + n) k * pochhammer (b + n) k /
          (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k)| ≤
        M₀ * ((n : ℝ) + 1) ^ 4 := by
      rw [abs_of_nonneg hrat_nn]
      have hm1 := mul_le_mul_of_nonneg_right hR_le hrat_nn
      have hT_nn : 0 ≤ Tconst := by
        dsimp only [Tconst]
        have : 1 ≤ c + d - 2 + 4 * (n : ℝ) := by linarith
        positivity
      have hm2 : Tconst * (pochhammer (a + n) k * pochhammer (b + n) k /
          (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k)) ≤ Tconst :=
        mul_le_of_le_one_right hT_nn hrat_le1
      have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpow14 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := by
        simpa using pow_le_pow_right₀ hn1_ge1 (by omega : 1 ≤ 4)
      have hpow24 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 :=
        pow_le_pow_right₀ hn1_ge1 (by omega : 2 ≤ 4)
      have bu : c + 2 * (n : ℝ) ≤ (|c| + 2) * ((n : ℝ) + 1) ^ 4 := by
        have h1 := (le_abs_self _).trans (abs_affine_nat_le c 2 n)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hpow14 (by positivity))
      have buv : c + d - 2 + 4 * (n : ℝ) ≤ (|c + d - 2| + 4) * ((n : ℝ) + 1) ^ 4 := by
        have h1 := (le_abs_self _).trans (abs_affine_nat_le (c + d - 2) 4 n)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hpow14 (by positivity))
      have bxyuv : |(a + (n : ℝ)) * (b + n) - (c + 2 * n) * (d + 2 * n)| ≤
          ((|a| + 1) * (|b| + 1) + (|c| + 2) * (|d| + 2)) * ((n : ℝ) + 1) ^ 4 := by
        have htri := abs_sub (a + (n : ℝ) |> fun x ↦ x * (b + n))
          ((c + 2 * (n : ℝ)) * (d + 2 * n))
        rw [abs_mul, abs_mul] at htri
        have ha1 : |a + (n : ℝ)| ≤ (|a| + 1) * ((n : ℝ) + 1) := by
          simpa using abs_affine_nat_le a 1 n
        have hb1 : |b + (n : ℝ)| ≤ (|b| + 1) * ((n : ℝ) + 1) := by
          simpa using abs_affine_nat_le b 1 n
        have hc2 : |c + 2 * (n : ℝ)| ≤ (|c| + 2) * ((n : ℝ) + 1) := by
          simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_affine_nat_le c 2 n
        have hd2 : |d + 2 * (n : ℝ)| ≤ (|d| + 2) * ((n : ℝ) + 1) := by
          simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_affine_nat_le d 2 n
        have hab2 : |a + (n : ℝ)| * |b + n| ≤
            (|a| + 1) * (|b| + 1) * ((n : ℝ) + 1) ^ 2 := by
          calc _ ≤ ((|a| + 1) * ((n : ℝ) + 1)) * ((|b| + 1) * ((n : ℝ) + 1)) :=
                mul_le_mul ha1 hb1 (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have hcd2 : |c + 2 * (n : ℝ)| * |d + 2 * n| ≤
            (|c| + 2) * (|d| + 2) * ((n : ℝ) + 1) ^ 2 := by
          calc _ ≤ ((|c| + 2) * ((n : ℝ) + 1)) * ((|d| + 2) * ((n : ℝ) + 1)) :=
                mul_le_mul hc2 hd2 (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have hsq : |(a + (n : ℝ)) * (b + n) - (c + 2 * n) * (d + 2 * n)| ≤
            ((|a| + 1) * (|b| + 1) + (|c| + 2) * (|d| + 2)) * ((n : ℝ) + 1) ^ 2 := by
          linarith
        exact hsq.trans (mul_le_mul_of_nonneg_left hpow24 (by positivity))
      have b4 : |(c - a + (n : ℝ)) * (c - b + n) * (d - a + n) * (d - b + n)| ≤
          (|c - a| + 1) * (|c - b| + 1) * (|d - a| + 1) * (|d - b| + 1) *
            ((n : ℝ) + 1) ^ 4 := by
        rw [abs_mul, abs_mul, abs_mul]
        have f1 : |c - a + (n : ℝ)| ≤ (|c - a| + 1) * ((n : ℝ) + 1) := by
          simpa using abs_affine_nat_le (c - a) 1 n
        have f2 : |c - b + (n : ℝ)| ≤ (|c - b| + 1) * ((n : ℝ) + 1) := by
          simpa using abs_affine_nat_le (c - b) 1 n
        have f3 : |d - a + (n : ℝ)| ≤ (|d - a| + 1) * ((n : ℝ) + 1) := by
          simpa using abs_affine_nat_le (d - a) 1 n
        have f4 : |d - b + (n : ℝ)| ≤ (|d - b| + 1) * ((n : ℝ) + 1) := by
          simpa using abs_affine_nat_le (d - b) 1 n
        have f12 := mul_le_mul f1 f2 (abs_nonneg _) (by positivity)
        have f123 := mul_le_mul f12 f3 (abs_nonneg _) (by positivity)
        have f1234 := mul_le_mul f123 f4 (abs_nonneg _) (by positivity)
        calc _ ≤ (((|c - a| + 1) * ((n : ℝ) + 1)) * ((|c - b| + 1) * ((n : ℝ) + 1)) *
                ((|d - a| + 1) * ((n : ℝ) + 1)) * ((|d - b| + 1) * ((n : ℝ) + 1))) := f1234
          _ = _ := by ring
      dsimp only [M₀, Tconst] at *
      linarith
    dsimp only [sixtyFourthClassicalGbar, sixtyFourthClassicalFbar, B, Cseq, sixtyFourthCseq]
    rw [Real.norm_eq_abs, abs_mul, abs_mul (pochhammer (a + n) k * pochhammer (b + n) k / _),
      ← mul_assoc]
    calc
      |sixtyFourthClassicalRbar a b c d n k| *
          |pochhammer (a + n) k * pochhammer (b + n) k /
            (pochhammer (c + 2 * n) k * pochhammer (d + 2 * n) k)| *
          |pochhammer a n * pochhammer b n * pochhammer (c - a) n * pochhammer (c - b) n *
            pochhammer (d - a) n * pochhammer (d - b) n /
            (pochhammer c (2 * n) * pochhammer d (2 * n) *
              pochhammer (c + d - a - b - 1) (2 * n))|
          ≤ (M₀ * ((n : ℝ) + 1) ^ 4) *
              |pochhammer a n * pochhammer b n * pochhammer (c - a) n * pochhammer (c - b) n *
                pochhammer (d - a) n * pochhammer (d - b) n /
                (pochhammer c (2 * n) * pochhammer d (2 * n) *
                  pochhammer (c + d - a - b - 1) (2 * n))| :=
        mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
      _ = _ := by ring
  obtain ⟨hcol_sum, hGK⟩ := tendsto_tsum_zero_of_eventually_dominated hG_lim hB_sum hdom
  have hwz := hasSum_wz_of_tendsto_zero (isWZPair_sixtyFourthClassicalFbar hconv hc hd)
    hF0_sum hF_col hcol_sum hGK
  have hwz' : HasSum
      (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k))
      (∑' n : ℕ, sixtyFourthClassicalGbar a b c d n 0) := by
    refine hwz.congr_fun fun k ↦ ?_
    simp only [sixtyFourthClassicalFbar, Nat.cast_zero, add_zero, mul_zero, pochhammer_zero,
      div_one, mul_one]
  have hG0_sum : HasSum (fun n : ℕ ↦ sixtyFourthClassicalGbar a b c d n 0)
      (∑' k : ℕ, pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)) :=
    hwz'.tsum_eq ▸ (hcol_sum 0).hasSum
  refine (hG0_sum.mul_left (c * d * (c + d - a - b - 1) * (c + d - a - b))).congr_fun
    fun n ↦ Eq.symm ?_
  dsimp only [sixtyFourthClassicalGbar, sixtyFourthClassicalRbar,
    sixtyFourthClassicalFbar, sixtyFourthClassicalPoly, sixtyFourthPolyAux]
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hd0 : d ≠ 0 := by simpa using hd 0
  have hw1_0 : c + d - a - b - 1 ≠ 0 := by linarith
  have hw0_0 : c + d - a - b ≠ 0 := by linarith
  have hc2n_ne : pochhammer c (2 * n) ≠ 0 := pochhammer_ne_zero fun j _ ↦ hc j
  have hd2n_ne : pochhammer d (2 * n) ≠ 0 := pochhammer_ne_zero fun j _ ↦ hd j
  have hcn0 : c + 2 * (n : ℝ) ≠ 0 := by simpa [Nat.cast_mul] using hc (2 * n)
  have hdn0 : d + 2 * (n : ℝ) ≠ 0 := by simpa [Nat.cast_mul] using hd (2 * n)
  have hw1_n : c + d - a - b - 1 + 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw0_n : c + d - a - b + 2 * (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw2n_ne : pochhammer (c + d - a - b - 1) (2 * n) ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hc_half1 : pochhammer ((c + 1) / 2) n ≠ 0 := by
    refine pochhammer_ne_zero fun j _ hj ↦ hc (2 * j + 1) ?_
    push_cast; linear_combination 2 * hj
  have hc_half2 : pochhammer ((c + 2) / 2) n ≠ 0 := by
    refine pochhammer_ne_zero fun j _ hj ↦ hc (2 * j + 2) ?_
    push_cast; linear_combination 2 * hj
  have hd_half1 : pochhammer ((d + 1) / 2) n ≠ 0 := by
    refine pochhammer_ne_zero fun j _ hj ↦ hd (2 * j + 1) ?_
    push_cast; linear_combination 2 * hj
  have hd_half2 : pochhammer ((d + 2) / 2) n ≠ 0 := by
    refine pochhammer_ne_zero fun j _ hj ↦ hd (2 * j + 2) ?_
    push_cast; linear_combination 2 * hj
  have hw_half1 : pochhammer ((c + d - a - b + 1) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hw_half2 : pochhammer ((c + d - a - b + 2) / 2) n ≠ 0 :=
    pochhammer_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hc_shift : pochhammer c (2 * n) * (c + 2 * (n : ℝ)) =
      c * (4 ^ n * pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n) := by
    have h1 : pochhammer c (2 * n + 1) = pochhammer c (2 * n) * (c + 2 * (n : ℝ)) := by
      simpa [Nat.cast_mul] using pochhammer_succ c (2 * n)
    have h2 : pochhammer c (2 * n + 1) = c * pochhammer (c + 1) (2 * n) :=
      pochhammer_succ_left c (2 * n)
    have hdup := pochhammer_two_mul (c + 1) n
    rw [show (c + 1 + 1) / 2 = (c + 2) / 2 by ring] at hdup
    rw [← h1, h2, hdup]
  have hd_shift : pochhammer d (2 * n) * (d + 2 * (n : ℝ)) =
      d * (4 ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n) := by
    have h1 : pochhammer d (2 * n + 1) = pochhammer d (2 * n) * (d + 2 * (n : ℝ)) := by
      simpa [Nat.cast_mul] using pochhammer_succ d (2 * n)
    have h2 : pochhammer d (2 * n + 1) = d * pochhammer (d + 1) (2 * n) :=
      pochhammer_succ_left d (2 * n)
    have hdup := pochhammer_two_mul (d + 1) n
    rw [show (d + 1 + 1) / 2 = (d + 2) / 2 by ring] at hdup
    rw [← h1, h2, hdup]
  have hw_shift : pochhammer (c + d - a - b - 1) (2 * n) *
      (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ)) =
      (c + d - a - b - 1) * (c + d - a - b) *
        (4 ^ n * pochhammer ((c + d - a - b + 1) / 2) n *
          pochhammer ((c + d - a - b + 2) / 2) n) := by
    set s : ℝ := c + d - a - b - 1
    have h1 : pochhammer s ((2 * n + 1) + 1) =
        pochhammer s (2 * n) * (s + 2 * (n : ℝ)) * (s + 1 + 2 * (n : ℝ)) := by
      rw [pochhammer_succ, pochhammer_succ]; push_cast; ring
    have h2 : pochhammer s ((2 * n + 1) + 1) =
        s * (s + 1) * pochhammer (s + 2) (2 * n) := by
      rw [pochhammer_succ_left, pochhammer_succ_left, mul_assoc]
      congr 2; ring
    have hdup := pochhammer_two_mul (s + 2) n
    have heq := h1.symm.trans (h2.trans (by rw [hdup]))
    dsimp only [s] at heq
    rw [show c + d - a - b - 1 + 1 + 2 * (n : ℝ) = c + d - a - b + 2 * (n : ℝ) by ring,
      show c + d - a - b - 1 + 1 = c + d - a - b by ring,
      show (c + d - a - b - 1 + 2) / 2 = (c + d - a - b + 1) / 2 by ring,
      show (c + d - a - b - 1 + 2 + 1) / 2 = (c + d - a - b + 2) / 2 by ring] at heq
    exact heq
  simp only [Nat.cast_zero, add_zero, zero_add, pochhammer_zero, div_one, one_mul]
  have hp0 : (c + 2 * (n : ℝ)) * (d + 2 * n) *
      ((c + 2 * (n : ℝ) + (d + 2 * n) - (a + n) - (b + n)) *
        (c + 2 * (n : ℝ) + (d + 2 * n) - 1) -
        (c + 2 * n) * (d + 2 * n) + (a + n) * (b + n)) +
      (c + 2 * (n : ℝ) - (a + n)) * (c + 2 * n - (b + n)) *
        (d + 2 * n - (a + n)) * (d + 2 * n - (b + n)) =
      (c + 2 * (n : ℝ)) * (d + 2 * n) *
        ((c + d - a - b + 2 * n) * (c + d - 1 + 4 * n) -
          (c + 2 * n) * (d + 2 * n) + (a + n) * (b + n)) +
        (c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) := by ring
  rw [hp0]
  generalize pochhammer a n * pochhammer b n * pochhammer (c - a) n * pochhammer (c - b) n *
    pochhammer (d - a) n * pochhammer (d - b) n = Pnum
  generalize (c + 2 * (n : ℝ)) * (d + 2 * n) *
    ((c + d - a - b + 2 * n) * (c + d - 1 + 4 * n) -
      (c + 2 * n) * (d + 2 * n) + (a + n) * (b + n)) +
    (c - a + n) * (c - b + n) * (d - a + n) * (d - b + n) = Ppoly
  have h64 : (4 : ℝ) ^ n * (4 : ℝ) ^ n * (4 : ℝ) ^ n = (64 : ℝ) ^ n := by
    rw [← mul_pow, ← mul_pow]; norm_num
  calc
    c * d * (c + d - a - b - 1) * (c + d - a - b) *
        (Ppoly / ((c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * n) *
            (c + 2 * n) * (d + 2 * n)) *
          (Pnum / (pochhammer c (2 * n) * pochhammer d (2 * n) *
            pochhammer (c + d - a - b - 1) (2 * n))))
        = (c * d * (c + d - a - b - 1) * (c + d - a - b)) * (Pnum * Ppoly) /
            ((pochhammer c (2 * n) * (c + 2 * (n : ℝ))) *
              (pochhammer d (2 * n) * (d + 2 * (n : ℝ))) *
              (pochhammer (c + d - a - b - 1) (2 * n) *
                (c + d - a - b - 1 + 2 * (n : ℝ)) * (c + d - a - b + 2 * (n : ℝ)))) := by
          field_simp [hc2n_ne, hd2n_ne, hw2n_ne, hcn0, hdn0, hw1_n, hw0_n]
    _ = (c * d * (c + d - a - b - 1) * (c + d - a - b)) * (Pnum * Ppoly) /
          ((c * (4 ^ n * pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n)) *
            (d * (4 ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n)) *
            ((c + d - a - b - 1) * (c + d - a - b) *
              (4 ^ n * pochhammer ((c + d - a - b + 1) / 2) n *
                pochhammer ((c + d - a - b + 2) / 2) n))) := by
          rw [hc_shift, hd_shift, hw_shift]
    _ = (1 / 64 : ℝ) ^ n *
          (Pnum / (pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n *
            pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n *
            pochhammer ((c + d - a - b + 1) / 2) n *
            pochhammer ((c + d - a - b + 2) / 2) n)) * Ppoly := by
          have hden_rearr :
              (c * ((4 : ℝ) ^ n * pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n)) *
                (d * ((4 : ℝ) ^ n * pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n)) *
                ((c + d - a - b - 1) * (c + d - a - b) *
                  ((4 : ℝ) ^ n * pochhammer ((c + d - a - b + 1) / 2) n *
                    pochhammer ((c + d - a - b + 2) / 2) n)) =
              (c * d * (c + d - a - b - 1) * (c + d - a - b)) *
                (((4 : ℝ) ^ n * (4 : ℝ) ^ n * (4 : ℝ) ^ n) *
                  (pochhammer ((c + 1) / 2) n * pochhammer ((c + 2) / 2) n *
                    pochhammer ((d + 1) / 2) n * pochhammer ((d + 2) / 2) n *
                    pochhammer ((c + d - a - b + 1) / 2) n *
                    pochhammer ((c + d - a - b + 2) / 2) n)) := by ring
          rw [hden_rearr, h64, one_div, inv_pow]
          field_simp [hc0, hd0, hw1_0, hw0_0, hc_half1, hc_half2, hd_half1, hd_half2,
            hw_half1, hw_half2]

end TheoremSixtyFourthClassical

/-! ### Part 2: Section 3.4 and Examples 35--37 Classical `+1/64` Evaluations -/

section SixtyFourthClassicalExamples

private lemma pochhammer_ratio_succ_step64 {a : ℝ} (ha0 : a ≠ 0) (ha : ∀ j : ℕ, a + 1 + j ≠ 0)
    (n : ℕ) :
    pochhammer a n / pochhammer (a + 1) n = a / (a + n) := by
  have hden : pochhammer (a + 1) n ≠ 0 := pochhammer_ne_zero fun j _ ↦ ha j
  have han : a + n ≠ 0 := by
    cases n with
    | zero => simpa using ha0
    | succ m => simpa [Nat.cast_succ, add_assoc, add_comm, add_left_comm] using ha m
  rw [div_eq_div_iff hden han]
  exact (pochhammer_succ a n).symm.trans (pochhammer_succ_left a n)

/-- **Section 3.4 / Section 4.4 Example 35 (`\eqref{displayZeilberger}`)**:
Zeilberger's `+1/64` series `4 π^2 / 3 = ∑_{k ≥ 0} (1 / 64)^k ((1)_k^3 / (3 / 2)_k^3) (21k + 13)`,
proved by specializing `theoremsixtyfourth_classical` at `(a, b, c, d) = (1, 1, 2, 2)`. -/
theorem zeilberger_sixty_fourth_sum :
    HasSum (fun k : ℕ ↦
      (1 / 64 : ℝ) ^ k * (pochhammer (1 : ℝ) k ^ 3 / pochhammer (3 / 2 : ℝ) k ^ 3) *
        (21 * (k : ℝ) + 13))
      (4 * Real.pi ^ 2 / 3) := by
  have hcl := theoremsixtyfourth_classical (a := 1) (b := 1) (c := 2) (d := 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)
  rw [hasSum_basel_hypergeom.tsum_eq,
    show (2 : ℝ) * 2 * (2 + 2 - 1 - 1 - 1) * (2 + 2 - 1 - 1) * (Real.pi ^ 2 / 6) =
      4 * Real.pi ^ 2 / 3 by ring] at hcl
  refine hcl.congr_fun fun k ↦ Eq.symm ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num,
    show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num,
    show ((2 : ℝ) + 2) / 2 = 2 by norm_num,
    show ((2 : ℝ) + 2 - 1 - 1 + 1) / 2 = 3 / 2 by norm_num,
    show ((2 : ℝ) + 2 - 1 - 1 + 2) / 2 = 2 by norm_num]
  have hrat : pochhammer (1 : ℝ) k / pochhammer (2 : ℝ) k = 1 / ((k : ℝ) + 1) := by
    have hr := pochhammer_ratio_succ_step64 (a := 1) one_ne_zero (fun j ↦ by positivity) k
    rwa [show (1 : ℝ) + 1 = 2 by norm_num, add_comm (1 : ℝ) (k : ℝ)] at hr
  have hp2 : pochhammer (2 : ℝ) k ≠ 0 := (pochhammer_pos (by norm_num) k).ne'
  have hp32 : pochhammer (3 / 2 : ℝ) k ≠ 0 := (pochhammer_pos (by norm_num) k).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hpoly : sixtyFourthClassicalPoly 1 1 2 2 k =
      ((k : ℝ) + 1) ^ 3 * (21 * (k : ℝ) + 13) := by
    dsimp only [sixtyFourthClassicalPoly]; ring
  rw [hpoly]
  calc
    (1 / 64 : ℝ) ^ k *
        (pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k *
          pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k * pochhammer (1 : ℝ) k /
          (pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k *
            pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k *
            pochhammer (3 / 2 : ℝ) k * pochhammer (2 : ℝ) k)) *
        (((k : ℝ) + 1) ^ 3 * (21 * (k : ℝ) + 13))
        = (1 / 64 : ℝ) ^ k *
            ((pochhammer (1 : ℝ) k ^ 3 / pochhammer (3 / 2 : ℝ) k ^ 3) *
              (pochhammer (1 : ℝ) k / pochhammer (2 : ℝ) k) ^ 3) *
            (((k : ℝ) + 1) ^ 3 * (21 * (k : ℝ) + 13)) := by
          field_simp [hp2, hp32]
    _ = (1 / 64 : ℝ) ^ k * (pochhammer (1 : ℝ) k ^ 3 / pochhammer (3 / 2 : ℝ) k ^ 3) *
          (21 * (k : ℝ) + 13) := by
          rw [hrat]; field_simp [hk1]

/-- **Section 4.4 Example 36**:
Chu's `+1/64` formula `9 π / 4 = ∑_{n ≥ 0} (1 / 64)^n [1, 1/2, 1/2, 1/2; 5/4, 5/4, 7/4, 7/4]_n`
`* (42 n^3 + 75 n^2 + 42 n + 7)`, proved by specializing `theoremsixtyfourth_classical` at
`(a, b, c, d) = (1/2, 1/2, 1, 3/2)`. -/
theorem chu_ex36_sum :
    HasSum (fun n : ℕ ↦
      (1 / 64 : ℝ) ^ n *
        (pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n ^ 3 /
          (pochhammer (5 / 4 : ℝ) n ^ 2 * pochhammer (7 / 4 : ℝ) n ^ 2)) *
        (42 * (n : ℝ) ^ 3 + 75 * (n : ℝ) ^ 2 + 42 * (n : ℝ) + 7))
      (9 * Real.pi / 4) := by
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 2) (b := 1 / 2) (d := 3 / 2)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma (3 / 2) * Real.Gamma (3 / 2 - 1 / 2 - 1 / 2) /
      (Real.Gamma (3 / 2 - 1 / 2) * Real.Gamma (3 / 2 - 1 / 2)) = Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) - 1 / 2 - 1 / 2 = 1 / 2 by norm_num,
      show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, gamma_three_halves,
      Real.Gamma_one_half_eq, Real.Gamma_one, mul_one, div_one, div_mul_eq_mul_div,
      Real.mul_self_sqrt Real.pi_pos.le]
  rw [hgauss_val] at hgauss
  have hcl := (theoremsixtyfourth_classical (a := 1 / 2) (b := 1 / 2) (c := 1) (d := 3 / 2)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)).mul_left 4
  rw [hgauss.tsum_eq,
    show 4 * ((1 : ℝ) * (3 / 2) * (1 + 3 / 2 - 1 / 2 - 1 / 2 - 1) *
      (1 + 3 / 2 - 1 / 2 - 1 / 2) * (Real.pi / 2)) = 9 * Real.pi / 4 by ring] at hcl
  refine hcl.congr_fun fun n ↦ Eq.symm ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    show ((1 : ℝ) + 2) / 2 = 3 / 2 by norm_num,
    show ((3 / 2 : ℝ) + 1) / 2 = 5 / 4 by norm_num,
    show ((3 / 2 : ℝ) + 2) / 2 = 7 / 4 by norm_num,
    show ((1 : ℝ) + 3 / 2 - 1 / 2 - 1 / 2 + 1) / 2 = 5 / 4 by norm_num,
    show ((1 : ℝ) + 3 / 2 - 1 / 2 - 1 / 2 + 2) / 2 = 7 / 4 by norm_num]
  have hrat := pochhammer_half_div_three_halves (K := ℝ) n
  have hp1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have hp32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have hp54 : pochhammer (5 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have hp74 : pochhammer (7 / 4 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hpoly : sixtyFourthClassicalPoly (1 / 2) (1 / 2) 1 (3 / 2) n =
      (2 * (n : ℝ) + 1) * (42 * (n : ℝ) ^ 3 + 75 * (n : ℝ) ^ 2 + 42 * (n : ℝ) + 7) / 4 := by
    dsimp only [sixtyFourthClassicalPoly]; ring
  rw [hpoly]
  calc
    4 * ((1 / 64 : ℝ) ^ n *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (1 / 2 : ℝ) n *
          pochhammer (1 / 2 : ℝ) n * pochhammer (1 : ℝ) n * pochhammer (1 : ℝ) n /
          (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n *
            pochhammer (5 / 4 : ℝ) n * pochhammer (7 / 4 : ℝ) n)) *
        ((2 * (n : ℝ) + 1) * (42 * (n : ℝ) ^ 3 + 75 * (n : ℝ) ^ 2 + 42 * (n : ℝ) + 7) / 4))
        = (1 / 64 : ℝ) ^ n *
            (pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n ^ 3 /
              (pochhammer (5 / 4 : ℝ) n ^ 2 * pochhammer (7 / 4 : ℝ) n ^ 2)) *
            (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) *
            ((2 * (n : ℝ) + 1) * (42 * (n : ℝ) ^ 3 + 75 * (n : ℝ) ^ 2 + 42 * (n : ℝ) + 7)) := by
          field_simp [hp1, hp32, hp54, hp74]
    _ = (1 / 64 : ℝ) ^ n *
          (pochhammer (1 : ℝ) n * pochhammer (1 / 2 : ℝ) n ^ 3 /
            (pochhammer (5 / 4 : ℝ) n ^ 2 * pochhammer (7 / 4 : ℝ) n ^ 2)) *
          (42 * (n : ℝ) ^ 3 + 75 * (n : ℝ) ^ 2 + 42 * (n : ℝ) + 7) := by
          rw [hrat]; field_simp [h2n1]

/-- **Section 4.4 Example 37**:
Ramanujan-type `+1/64` formula `2^(14/3) √3 Γ(1/3)^3 / π^2 =`
`∑_{n ≥ 0} (1 / 64)^n [1/2, 5/6, 5/6; 1, 1, 5/3]_n (126 n + 85)`, proved by specializing
`theoremsixtyfourth_classical` at `(a, b, c, d) = (1/2, 1/6, 1, 1)`. -/
theorem ramanujan_type_ex37_sum :
    HasSum (fun n : ℕ ↦
      (1 / 64 : ℝ) ^ n *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n ^ 2 /
          (pochhammer (1 : ℝ) n ^ 2 * pochhammer (5 / 3 : ℝ) n)) *
        (126 * (n : ℝ) + 85))
      ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2) := by
  have hgauss := hasSum_gauss_hypergeom (a := 1 / 2) (b := 1 / 6) (d := 1)
    (fun m ↦ by positivity) (by norm_num)
  have hgauss_val : Real.Gamma 1 * Real.Gamma (1 - 1 / 2 - 1 / 6) /
      (Real.Gamma (1 - 1 / 2) * Real.Gamma (1 - 1 / 6)) =
      Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi ^ 2) := by
    rw [show (1 : ℝ) - 1 / 2 - 1 / 6 = 1 / 3 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
      Real.Gamma_one, one_mul, Real.Gamma_one_half_eq, gamma_five_sixths_eq_gamma_one_third]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hp2 : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hG3, hs3, hspi, hp2, Real.pi_ne_zero]
    rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hgauss_val] at hgauss
  have hcl := (theoremsixtyfourth_classical (a := 1 / 2) (b := 1 / 6) (c := 1) (d := 1)
    (by norm_num) (fun m ↦ by positivity) (fun m ↦ by positivity)).mul_left 144
  have hval : 144 * ((1 : ℝ) * 1 * (1 + 1 - 1 / 2 - 1 / 6 - 1) * (1 + 1 - 1 / 2 - 1 / 6) *
      (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi ^ 2))) =
      (2 : ℝ) ^ (14 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2 := by
    rw [show (1 : ℝ) * 1 * (1 + 1 - 1 / 2 - 1 / 6 - 1) * (1 + 1 - 1 / 2 - 1 / 6) = 4 / 9 by
        norm_num]
    have hp64 : (2 : ℝ) ^ (14 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) = 64 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (14 / 3 : ℝ) + 4 / 3 = (6 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hp2 : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    calc
      144 * (4 / 9 * (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 /
          ((2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi ^ 2)))
          = ((64 / (2 : ℝ) ^ (4 / 3 : ℝ)) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3) /
              Real.pi ^ 2 := by ring
      _ = ((2 : ℝ) ^ (14 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3) / Real.pi ^ 2 := by
          rw [← hp64, mul_div_cancel_right₀ _ hp2]
      _ = (2 : ℝ) ^ (14 / 3 : ℝ) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / Real.pi ^ 2 := by ring
  rw [hgauss.tsum_eq, hval] at hcl
  refine hcl.congr_fun fun n ↦ Eq.symm ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    show ((1 : ℝ) + 2) / 2 = 3 / 2 by norm_num,
    show ((1 : ℝ) + 1 - 1 / 2 - 1 / 6 + 1) / 2 = 7 / 6 by norm_num,
    show ((1 : ℝ) + 1 - 1 / 2 - 1 / 6 + 2) / 2 = 5 / 3 by norm_num]
  have hrat_half := pochhammer_half_div_three_halves (K := ℝ) n
  have hrat_sixth : pochhammer (1 / 6 : ℝ) n / pochhammer (7 / 6 : ℝ) n =
      1 / (6 * (n : ℝ) + 1) := by
    have hr := pochhammer_ratio_succ_step64 (a := 1 / 6) (by norm_num) (fun j ↦ by positivity) n
    rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num] at hr
    rw [hr, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hp1 : pochhammer (1 : ℝ) n ≠ 0 := (pochhammer_pos zero_lt_one n).ne'
  have hp32 : pochhammer (3 / 2 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have hp76 : pochhammer (7 / 6 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have hp53 : pochhammer (5 / 3 : ℝ) n ≠ 0 := (pochhammer_pos (by norm_num) n).ne'
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h6n1 : 6 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hpoly : sixtyFourthClassicalPoly (1 / 2) (1 / 6) 1 1 n =
      (2 * (n : ℝ) + 1) ^ 2 * (6 * (n : ℝ) + 1) * (126 * (n : ℝ) + 85) / 144 := by
    dsimp only [sixtyFourthClassicalPoly]; ring
  rw [hpoly]
  calc
    144 * ((1 / 64 : ℝ) ^ n *
        (pochhammer (1 / 2 : ℝ) n * pochhammer (1 / 6 : ℝ) n * pochhammer (1 / 2 : ℝ) n *
          pochhammer (5 / 6 : ℝ) n * pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n /
          (pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (1 : ℝ) n * pochhammer (3 / 2 : ℝ) n *
            pochhammer (7 / 6 : ℝ) n * pochhammer (5 / 3 : ℝ) n)) *
        ((2 * (n : ℝ) + 1) ^ 2 * (6 * (n : ℝ) + 1) * (126 * (n : ℝ) + 85) / 144))
        = (1 / 64 : ℝ) ^ n *
            (pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n ^ 2 /
              (pochhammer (1 : ℝ) n ^ 2 * pochhammer (5 / 3 : ℝ) n)) *
            (pochhammer (1 / 2 : ℝ) n / pochhammer (3 / 2 : ℝ) n) ^ 2 *
            (pochhammer (1 / 6 : ℝ) n / pochhammer (7 / 6 : ℝ) n) *
            ((2 * (n : ℝ) + 1) ^ 2 * (6 * (n : ℝ) + 1) * (126 * (n : ℝ) + 85)) := by
          field_simp [hp1, hp32, hp76, hp53]
    _ = (1 / 64 : ℝ) ^ n *
          (pochhammer (1 / 2 : ℝ) n * pochhammer (5 / 6 : ℝ) n ^ 2 /
            (pochhammer (1 : ℝ) n ^ 2 * pochhammer (5 / 3 : ℝ) n)) *
          (126 * (n : ℝ) + 85) := by
          rw [hrat_half, hrat_sixth]; field_simp [h2n1, h6n1]

end SixtyFourthClassicalExamples

end Papers.arxiv_2602_14314
