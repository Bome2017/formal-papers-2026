module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hacène Belbachir, "Inverse trigonometric
   and hyperbolic identities,series and products for Lucas sequences", arXiv:2610.24667,
   https://arxiv.org/abs/2610.24667. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_24667/README.md.
-/

public import Papers.arxiv_2610_24667.Preliminaries
public import Papers.arxiv_2610_24667.TwoTermSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite and Finite Products for Generalized Lucas Sequences

This module formalizes Section 5 of Belbachir (`arXiv:2610.24667`) on top of
`Papers.arxiv_2610_24667.Preliminaries` and `Papers.arxiv_2610_24667.TwoTermSeries`: the
infinite products obtained by exponentiating the hyperbolic telescoping series of Section 4,
their starting-index specializations for $x \ge 1$ and unit-power evaluations, the finite
products derived from the second two-term identity, the exact $x \ge 1$ admissibility
classification, the simplified factors for $\eta = 1$ together with the even-step cross-sequence
product identity, and the infinite-product limits for $\eta = 1$ and $\eta = -1$, all under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2610_24667.hasProd_quot_binetW_from`, `tprod_quot_binetW_from`,
  `hasProd_quot_binetW_startIndexT3`, `tprod_quot_binetW_startIndexT3`, `hasProd_quot_binetW`,
  `tprod_quot_binetW`: general infinite products starting at $m_0 \ge 1$, at `startIndexT3`,
  and at $m_0 = 1$.
* `Papers.arxiv_2610_24667.hasProd_quot_binetW_one_r_zero_from_two`,
  `hasProd_quot_binetW_two_r_zero_odd_from_two`, `hasProd_quot_fib_one_one_from_two`,
  `tprod_quot_fib_one_one_from_two_eq_half`, `hasProd_quot_binetW_two_r_zero_even`,
  `tprod_quot_binetW_two_r_zero_even`: $x \ge 1$ exceptional $m_0 = 2$ products and the
  unit evaluation $\alpha^{2s}$.
* `Papers.arxiv_2610_24667.prodArgZ`, `prodArgZ_def`,
  `prod_Icc_one_add_prodArgZ_div_one_sub`, `prod_range_one_add_prodArgZ_div_one_sub`,
  `forall_binetW_step_lt_iff_of_one_le`: finite products for $Z_{i,m}$ and exact $x \ge 1$
  admissibility classification.
* `Papers.arxiv_2610_24667.prodArgZ_one_of_even`, `prodArgZ_one_of_odd`,
  `binetW_one_quot_mul_binetW_two_quot_of_even`, `domRoot_pow_sub_one_div_add_one_eq_tanh`,
  `hasProd_one_add_prodArgZ_div_one_sub`, `tendsto_prod_Icc_alternating_prodArgZ_odd`,
  `tendsto_prod_Icc_alternating_prodArgZ_even`, `not_tendsto_prod_Icc_alternating_prodArgZ`:
  simplifications for $\eta = 1$, cross-sequence product identity, and asymptotic limits.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 5:
  * Theorem `\label{T4}` (lines 162–168): `hasProd_quot_binetW_from`, `tprod_quot_binetW_from`,
    `hasProd_quot_binetW_startIndexT3`, `tprod_quot_binetW_startIndexT3`, `hasProd_quot_binetW`,
    `tprod_quot_binetW`, and the $m_0 = 2$ specializations.
  * Line 174 unit evaluation: `hasProd_quot_binetW_two_r_zero_even`,
    `tprod_quot_binetW_two_r_zero_even`.
  * Theorem `\label{T5}` (lines 176–186): `prodArgZ`, `prodArgZ_def`,
    `prod_Icc_one_add_prodArgZ_div_one_sub`, `prod_range_one_add_prodArgZ_div_one_sub`,
    `forall_binetW_step_lt_iff_of_one_le`.
  * Lines 192–202 simplifications and limits: `prodArgZ_one_of_even`, `prodArgZ_one_of_odd`,
    `binetW_one_quot_mul_binetW_two_quot_of_even`, `domRoot_pow_sub_one_div_add_one_eq_tanh`,
    `hasProd_one_add_prodArgZ_div_one_sub`, `tprod_one_add_prodArgZ_div_one_sub`,
    `tendsto_prod_range_one_add_prodArgZ_div_one_sub`,
    `tendsto_prod_Icc_one_add_prodArgZ_div_one_sub`,
    `tendsto_prod_Icc_alternating_prodArgZ_odd`,
    `tendsto_prod_Icc_alternating_prodArgZ_even`, `not_tendsto_prod_Icc_alternating_prodArgZ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Infinite Products from the First Telescoping Series -/

private lemma one_add_seriesArgT3_div_one_sub {x : ℝ} (hx : 0 < x) (i : ℕ) (η : ℤ)
    {s r m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    (1 + seriesArgT3 x i η s r m) / (1 - seriesArgT3 x i η s r m) =
      (binetW x i (2 * (s : ℤ) * m + r) ^ 2 +
        binetW x 1 s * (binetW x i ((2 * (m : ℤ) + 1) * s + r) -
          (η : ℝ) * binetW x i ((2 * (m : ℤ) - 1) * s + r))) /
      (binetW x i (2 * (s : ℤ) * m + r) ^ 2 -
        binetW x 1 s * (binetW x i ((2 * (m : ℤ) + 1) * s + r) -
          (η : ℝ) * binetW x i ((2 * (m : ℤ) - 1) * s + r))) := by
  have hW_ne : binetW x i (2 * (s : ℤ) * m + r) ≠ 0 :=
    (binetW_pos hx (by nlinarith)).ne'
  rw [seriesArgT3_def]
  field_simp [hW_ne]

/-- **General infinite product starting at $m_0 \ge 1$.** For $x > 0$, $i \in \{1, 2\}$,
$\eta \in \{1, -1\}$, $s \ge 1$, $r < 2s$, and $m_0 \ge 1$, when $(-1)^{s+r+i-1}\eta = -1$ and
$W_{1,s}(x) < W_{i,(2m_0-1)s+r}(x)$, the infinite product starting at $m_0$ converges (`HasProd`)
to $((W_{i,(2m_0-1)s+r}(x) + W_{1,s}(x)) / (W_{i,(2m_0-1)s+r}(x) - W_{1,s}(x)))^{\eta^{m_0-1}}$. -/
theorem hasProd_quot_binetW_from {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m₀ : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s) (hm₀ : 1 ≤ m₀)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1)
    (hdom : binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :
    HasProd
      (fun k : ℕ ↦
        ((binetW x i (2 * (s : ℤ) * (k + m₀) + r) ^ 2 +
            binetW x 1 s * (binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) + 1) * s + r) -
              (η : ℝ) * binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) - 1) * s + r))) /
          (binetW x i (2 * (s : ℤ) * (k + m₀) + r) ^ 2 -
            binetW x 1 s * (binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) + 1) * s + r) -
              (η : ℝ) * binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) - 1) * s + r)))) ^
          (η ^ (k + m₀ - 1)))
      (((binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) + binetW x 1 s) /
        (binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) - binetW x 1 s)) ^ (η ^ (m₀ - 1))) := by
  have hsum := hasSum_invTrig_seriesArgT3_from hx hi hη hs hr hm₀ (fun _ ↦ hdom)
  dsimp only at hsum
  simp only [hθ, invTrig_neg_one] at hsum
  have hsum' : HasSum
      (fun k : ℕ ↦ ((η ^ (k + m₀ - 1) : ℤ) : ℝ) * Real.artanh (seriesArgT3 x i η s r (k + m₀)))
      ((η : ℝ) ^ (m₀ - 1) *
        Real.artanh (binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r))) := by
    simpa only [Int.cast_pow] using hsum
  have hu : ∀ k : ℕ, |seriesArgT3 x i η s r (k + m₀)| < 1 := fun k ↦
    abs_seriesArgT3_lt_one hx hi hη hs hm₀ (Nat.le_add_left m₀ k) hθ hdom
  have hprod := hasProd_zpow_one_add_div_one_sub_of_hasSum_artanh hu hsum'
  have hW1_pos : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
  have hW0_pos : 0 < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) := binetW_pos hx (by nlinarith)
  have ha0 : |binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)| < 1 := by
    rw [abs_of_pos (div_pos hW1_pos hW0_pos), div_lt_one hW0_pos]; exact hdom
  have hexp :
      Real.exp (2 * ((η : ℝ) ^ (m₀ - 1) *
        Real.artanh (binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)))) =
      ((binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) + binetW x 1 s) /
        (binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) - binetW x 1 s)) ^ (η ^ (m₀ - 1)) := by
    rw [show 2 * ((η : ℝ) ^ (m₀ - 1) *
          Real.artanh (binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r))) =
        ((η ^ (m₀ - 1) : ℤ) : ℝ) *
          (2 * Real.artanh (binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r))) by
        push_cast; ring,
      exp_zpow_two_mul_artanh (η ^ (m₀ - 1)) ha0]
    congr 1
    have hsub_ne : binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) - binetW x 1 s ≠ 0 := by linarith
    field_simp [hW0_pos.ne', hsub_ne]
  rw [hexp] at hprod
  refine hprod.congr_fun fun k ↦ ?_
  rw [one_add_seriesArgT3_div_one_sub hx i η hs (by omega)]
  push_cast; rfl

/-- `tprod` form of `hasProd_quot_binetW_from`. -/
theorem tprod_quot_binetW_from {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m₀ : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s) (hm₀ : 1 ≤ m₀)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1)
    (hdom : binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :
    (∏' k : ℕ,
      ((binetW x i (2 * (s : ℤ) * (k + m₀) + r) ^ 2 +
          binetW x 1 s * (binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) + 1) * s + r) -
            (η : ℝ) * binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) - 1) * s + r))) /
        (binetW x i (2 * (s : ℤ) * (k + m₀) + r) ^ 2 -
          binetW x 1 s * (binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) + 1) * s + r) -
            (η : ℝ) * binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) - 1) * s + r)))) ^
        (η ^ (k + m₀ - 1))) =
      ((binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) + binetW x 1 s) /
        (binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) - binetW x 1 s)) ^ (η ^ (m₀ - 1)) :=
  (hasProd_quot_binetW_from hx hi hη hs hr hm₀ hθ hdom).tprod_eq

/-- **Canonical starting-index infinite product.** Specializes `hasProd_quot_binetW_from` at
$m_0 = \mathrm{startIndexT3}(x, i, \eta, s, r)$ with no additional domain assumption. -/
theorem hasProd_quot_binetW_startIndexT3 {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1) :
    let m₀ : ℕ := startIndexT3 x i η s r
    HasProd
      (fun k : ℕ ↦
        ((binetW x i (2 * (s : ℤ) * (k + m₀) + r) ^ 2 +
            binetW x 1 s * (binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) + 1) * s + r) -
              (η : ℝ) * binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) - 1) * s + r))) /
          (binetW x i (2 * (s : ℤ) * (k + m₀) + r) ^ 2 -
            binetW x 1 s * (binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) + 1) * s + r) -
              (η : ℝ) * binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) - 1) * s + r)))) ^
          (η ^ (k + m₀ - 1)))
      (((binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) + binetW x 1 s) /
        (binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) - binetW x 1 s)) ^ (η ^ (m₀ - 1))) :=
  hasProd_quot_binetW_from hx hi hη hs hr (one_le_startIndexT3 x i η s r) hθ
    (startIndexT3_spec hx i η hs r hθ)

/-- `tprod` form of `hasProd_quot_binetW_startIndexT3`. -/
theorem tprod_quot_binetW_startIndexT3 {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1) :
    let m₀ : ℕ := startIndexT3 x i η s r
    (∏' k : ℕ,
      ((binetW x i (2 * (s : ℤ) * (k + m₀) + r) ^ 2 +
          binetW x 1 s * (binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) + 1) * s + r) -
            (η : ℝ) * binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) - 1) * s + r))) /
        (binetW x i (2 * (s : ℤ) * (k + m₀) + r) ^ 2 -
          binetW x 1 s * (binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) + 1) * s + r) -
            (η : ℝ) * binetW x i ((2 * ((k + m₀ : ℕ) : ℤ) - 1) * s + r)))) ^
        (η ^ (k + m₀ - 1))) =
      ((binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) + binetW x 1 s) /
        (binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) - binetW x 1 s)) ^ (η ^ (m₀ - 1)) :=
  (hasProd_quot_binetW_startIndexT3 hx hi hη hs hr hθ).tprod_eq

/-- **Standard $m_0 = 1$ infinite product.** For $x > 0$, $i \in \{1, 2\}$, $\eta \in \{1, -1\}$,
$s \ge 1$, and $r < 2s$, when $(-1)^{s+r+i-1}\eta = -1$ and $W_{1,s}(x) < W_{i,s+r}(x)$, the
infinite product starting at $m = 1$ evaluates to
$(W_{i,s+r}(x) + W_{1,s}(x)) / (W_{i,s+r}(x) - W_{1,s}(x))$. -/
theorem hasProd_quot_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1)
    (hdom : binetW x 1 s < binetW x i ((s + r : ℕ) : ℤ)) :
    HasProd
      (fun k : ℕ ↦
        ((binetW x i (2 * (s : ℤ) * (k + 1) + r) ^ 2 +
            binetW x 1 s * (binetW x i ((2 * ((k + 1 : ℕ) : ℤ) + 1) * s + r) -
              (η : ℝ) * binetW x i ((2 * ((k + 1 : ℕ) : ℤ) - 1) * s + r))) /
          (binetW x i (2 * (s : ℤ) * (k + 1) + r) ^ 2 -
            binetW x 1 s * (binetW x i ((2 * ((k + 1 : ℕ) : ℤ) + 1) * s + r) -
              (η : ℝ) * binetW x i ((2 * ((k + 1 : ℕ) : ℤ) - 1) * s + r)))) ^ (η ^ k))
      ((binetW x i ((s + r : ℕ) : ℤ) + binetW x 1 s) /
        (binetW x i ((s + r : ℕ) : ℤ) - binetW x 1 s)) := by
  have hdom' : binetW x 1 s < binetW x i ((2 * ((1 : ℕ) : ℤ) - 1) * s + r) := by
    convert hdom using 3; push_cast; ring
  have h := hasProd_quot_binetW_from hx hi hη hs hr (m₀ := 1) le_rfl hθ hdom'
  have hidx : (2 * ((1 : ℕ) : ℤ) - 1) * (s : ℤ) + r = ((s + r : ℕ) : ℤ) := by
    push_cast; ring
  rw [hidx] at h
  simpa only [Nat.cast_one, Nat.add_sub_cancel, Nat.sub_self, pow_zero, zpow_one] using h

/-- `tprod` form of `hasProd_quot_binetW`. -/
theorem tprod_quot_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1)
    (hdom : binetW x 1 s < binetW x i ((s + r : ℕ) : ℤ)) :
    (∏' k : ℕ,
      ((binetW x i (2 * (s : ℤ) * (k + 1) + r) ^ 2 +
          binetW x 1 s * (binetW x i ((2 * ((k + 1 : ℕ) : ℤ) + 1) * s + r) -
            (η : ℝ) * binetW x i ((2 * ((k + 1 : ℕ) : ℤ) - 1) * s + r))) /
        (binetW x i (2 * (s : ℤ) * (k + 1) + r) ^ 2 -
          binetW x 1 s * (binetW x i ((2 * ((k + 1 : ℕ) : ℤ) + 1) * s + r) -
            (η : ℝ) * binetW x i ((2 * ((k + 1 : ℕ) : ℤ) - 1) * s + r)))) ^ (η ^ k)) =
      (binetW x i ((s + r : ℕ) : ℤ) + binetW x 1 s) /
        (binetW x i ((s + r : ℕ) : ℤ) - binetW x 1 s) :=
  (hasProd_quot_binetW hx hi hη hs hr hθ hdom).tprod_eq

/-- **First exceptional $x \ge 1$ infinite product starting at $m = 2$.** For $x \ge 1$, $s \ge 1$,
$i = 1$, $r = 0$, and $\eta = -(-1)^s$, the infinite product starting at $m = 2$ evaluates to
$((W_{1,3s}(x) + W_{1,s}(x)) / (W_{1,3s}(x) - W_{1,s}(x)))^\eta$. -/
theorem hasProd_quot_binetW_one_r_zero_from_two {x : ℝ} (hx : 1 ≤ x) {s : ℕ} (hs : 1 ≤ s) :
    let η : ℤ := -((-1 : ℤ) ^ s)
    HasProd
      (fun k : ℕ ↦
        ((binetW x 1 (2 * (s : ℤ) * (k + 2)) ^ 2 +
            binetW x 1 s * (binetW x 1 ((2 * ((k + 2 : ℕ) : ℤ) + 1) * s) -
              (η : ℝ) * binetW x 1 ((2 * ((k + 2 : ℕ) : ℤ) - 1) * s))) /
          (binetW x 1 (2 * (s : ℤ) * (k + 2)) ^ 2 -
            binetW x 1 s * (binetW x 1 ((2 * ((k + 2 : ℕ) : ℤ) + 1) * s) -
              (η : ℝ) * binetW x 1 ((2 * ((k + 2 : ℕ) : ℤ) - 1) * s)))) ^ (η ^ (k + 1)))
      (((binetW x 1 (3 * (s : ℤ)) + binetW x 1 s) /
        (binetW x 1 (3 * (s : ℤ)) - binetW x 1 s)) ^ η) := by
  intro η
  have hη : η = 1 ∨ η = -1 := by
    rcases Nat.even_or_odd s with he | ho
    · exact Or.inr (by simp [η, he.neg_one_pow])
    · exact Or.inl (by simp [η, ho.neg_one_pow])
  have hθ : (-1 : ℤ) ^ ((s : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * η = -1 := by
    have hnat : ((s : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs = s := by omega
    rw [hnat]; dsimp only [η]
    rcases Nat.even_or_odd s with he | ho
    · rw [he.neg_one_pow]; norm_num
    · rw [ho.neg_one_pow]; norm_num
  have hstart : startIndexT3 x 1 η s 0 = 2 := by
    rw [startIndexT3_eq_if_of_one_le hx (Or.inl rfl) hη hs (by omega)]
    exact ite_eq_left_iff.mpr fun hno ↦ absurd (Or.inl ⟨rfl, rfl, rfl⟩) hno
  have h := hasProd_quot_binetW_startIndexT3 (by linarith) (Or.inl rfl) hη hs (r := 0)
    (by omega) hθ
  dsimp only at h
  rw [hstart] at h
  have hksub : ∀ k : ℕ, k + 2 - 1 = k + 1 := fun k ↦ by omega
  have h2cast : ((2 : ℕ) : ℤ) = 2 := rfl
  have h3s : (2 * (2 : ℤ) - 1) * (s : ℤ) = 3 * (s : ℤ) := by ring
  simpa only [Nat.cast_zero, add_zero, h2cast, h3s, show 2 - 1 = 1 from rfl, pow_one, hksub]
    using h

/-- `tprod` form of `hasProd_quot_binetW_one_r_zero_from_two`. -/
theorem tprod_quot_binetW_one_r_zero_from_two {x : ℝ} (hx : 1 ≤ x) {s : ℕ} (hs : 1 ≤ s) :
    let η : ℤ := -((-1 : ℤ) ^ s)
    (∏' k : ℕ,
      ((binetW x 1 (2 * (s : ℤ) * (k + 2)) ^ 2 +
          binetW x 1 s * (binetW x 1 ((2 * ((k + 2 : ℕ) : ℤ) + 1) * s) -
            (η : ℝ) * binetW x 1 ((2 * ((k + 2 : ℕ) : ℤ) - 1) * s))) /
        (binetW x 1 (2 * (s : ℤ) * (k + 2)) ^ 2 -
          binetW x 1 s * (binetW x 1 ((2 * ((k + 2 : ℕ) : ℤ) + 1) * s) -
            (η : ℝ) * binetW x 1 ((2 * ((k + 2 : ℕ) : ℤ) - 1) * s)))) ^ (η ^ (k + 1))) =
      ((binetW x 1 (3 * (s : ℤ)) + binetW x 1 s) /
        (binetW x 1 (3 * (s : ℤ)) - binetW x 1 s)) ^ η :=
  (hasProd_quot_binetW_one_r_zero_from_two hx hs).tprod_eq

/-- **Second exceptional $x \ge 1$ infinite product starting at $m = 2$.** For $x \ge 1$, $s$ odd,
$i = 2$, $r = 0$, and $\eta = -1$, the infinite product starting at $m = 2$ evaluates to
$(W_{2,3s}(x) - W_{1,s}(x)) / (W_{2,3s}(x) + W_{1,s}(x))$. -/
theorem hasProd_quot_binetW_two_r_zero_odd_from_two {x : ℝ} (hx : 1 ≤ x) {s : ℕ} (hs : Odd s) :
    HasProd
      (fun k : ℕ ↦
        ((binetW x 2 (2 * (s : ℤ) * (k + 2)) ^ 2 +
            binetW x 1 s * (binetW x 2 ((2 * ((k + 2 : ℕ) : ℤ) + 1) * s) +
              binetW x 2 ((2 * ((k + 2 : ℕ) : ℤ) - 1) * s))) /
          (binetW x 2 (2 * (s : ℤ) * (k + 2)) ^ 2 -
            binetW x 1 s * (binetW x 2 ((2 * ((k + 2 : ℕ) : ℤ) + 1) * s) +
              binetW x 2 ((2 * ((k + 2 : ℕ) : ℤ) - 1) * s)))) ^ ((-1 : ℤ) ^ (k + 1)))
      ((binetW x 2 (3 * (s : ℤ)) - binetW x 1 s) /
        (binetW x 2 (3 * (s : ℤ)) + binetW x 1 s)) := by
  have hs1 : 1 ≤ s := hs.pos
  have hθ : (-1 : ℤ) ^ ((s : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) = -1 := by
    have hnat : ((s : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs = s + 1 := by omega
    rw [hnat]
    rcases hs with ⟨d, rfl⟩
    rw [show 2 * d + 1 + 1 = 2 * (d + 1) by omega, pow_mul]; norm_num
  have hstart : startIndexT3 x 2 (-1) s 0 = 2 := by
    rw [startIndexT3_eq_if_of_one_le hx (Or.inr rfl) (Or.inr rfl) hs1 (by omega)]
    exact ite_eq_left_iff.mpr fun hno ↦ absurd (Or.inr (Or.inl ⟨rfl, rfl, hs, rfl⟩)) hno
  have h := hasProd_quot_binetW_startIndexT3 (by linarith) (Or.inr rfl) (Or.inr rfl) hs1 (r := 0)
    (by omega) hθ
  dsimp only at h
  rw [hstart] at h
  have hksub : ∀ k : ℕ, k + 2 - 1 = k + 1 := fun k ↦ by omega
  have h2cast : ((2 : ℕ) : ℤ) = 2 := rfl
  have h3s : (2 * (2 : ℤ) - 1) * (s : ℤ) = 3 * (s : ℤ) := by ring
  simp only [Nat.cast_zero, add_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    sub_neg_eq_add, h2cast, h3s, show 2 - 1 = 1 from rfl, pow_one, zpow_neg_one, inv_div,
    hksub] at h
  exact h

/-- `tprod` form of `hasProd_quot_binetW_two_r_zero_odd_from_two`. -/
theorem tprod_quot_binetW_two_r_zero_odd_from_two {x : ℝ} (hx : 1 ≤ x) {s : ℕ} (hs : Odd s) :
    (∏' k : ℕ,
      ((binetW x 2 (2 * (s : ℤ) * (k + 2)) ^ 2 +
          binetW x 1 s * (binetW x 2 ((2 * ((k + 2 : ℕ) : ℤ) + 1) * s) +
            binetW x 2 ((2 * ((k + 2 : ℕ) : ℤ) - 1) * s))) /
        (binetW x 2 (2 * (s : ℤ) * (k + 2)) ^ 2 -
          binetW x 1 s * (binetW x 2 ((2 * ((k + 2 : ℕ) : ℤ) + 1) * s) +
            binetW x 2 ((2 * ((k + 2 : ℕ) : ℤ) - 1) * s)))) ^ ((-1 : ℤ) ^ (k + 1))) =
      (binetW x 2 (3 * (s : ℤ)) - binetW x 1 s) /
        (binetW x 2 (3 * (s : ℤ)) + binetW x 1 s) :=
  (hasProd_quot_binetW_two_r_zero_odd_from_two hx hs).tprod_eq

/-- **Third exceptional $x = 1$ infinite product starting at $m = 2$.** For
$(x, i, s, r, \eta) = (1, 1, 1, 1, -1)$, the infinite product starting at $m = 2$ evaluates to
$(F_4 - F_1) / (F_4 + F_1) = 1 / 2$. -/
theorem hasProd_quot_fib_one_one_from_two :
    HasProd
      (fun k : ℕ ↦
        ((binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ) + 1) ^ 2 +
            binetW 1 1 1 * (binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ) + 2) +
              binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ)))) /
          (binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ) + 1) ^ 2 -
            binetW 1 1 1 * (binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ) + 2) +
              binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ))))) ^ ((-1 : ℤ) ^ (k + 1)))
      (((Int.fib 4 : ℝ) - (Int.fib 1 : ℝ)) / ((Int.fib 4 : ℝ) + (Int.fib 1 : ℝ))) := by
  have hθ : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) = -1 := by
    decide
  have hstart : startIndexT3 1 1 (-1) 1 1 = 2 := by
    rw [startIndexT3_eq_if_of_one_le le_rfl (Or.inl rfl) (Or.inr rfl) le_rfl (by decide)]
    exact ite_eq_left_iff.mpr fun hno ↦
      absurd (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)) hno
  have h := hasProd_quot_binetW_startIndexT3 zero_lt_one (Or.inl rfl) (Or.inr rfl) (s := 1) (r := 1)
    le_rfl (by decide) hθ
  dsimp only at h
  rw [hstart] at h
  simp only [Nat.cast_one] at h
  have h4 : (2 * ((2 : ℕ) : ℤ) - 1) * (1 : ℤ) + 1 = (4 : ℤ) := by norm_num
  have hrhs :
      ((binetW 1 1 ((2 * ((2 : ℕ) : ℤ) - 1) * (1 : ℤ) + 1) + binetW 1 1 1) /
        (binetW 1 1 ((2 * ((2 : ℕ) : ℤ) - 1) * (1 : ℤ) + 1) - binetW 1 1 1)) ^
        ((-1 : ℤ) ^ (2 - 1)) =
      ((Int.fib 4 : ℝ) - (Int.fib 1 : ℝ)) / ((Int.fib 4 : ℝ) + (Int.fib 1 : ℝ)) := by
    rw [h4, show 2 - 1 = 1 from rfl, pow_one, zpow_neg_one, inv_div,
      binetW_one_one_param, binetW_one_one_param]
    have hs5 : √5 ≠ 0 := by positivity
    field_simp [hs5]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  have h1 : 2 * (1 : ℤ) * ((k : ℤ) + ((2 : ℕ) : ℤ)) + 1 = 2 * ((k + 2 : ℕ) : ℤ) + 1 := by
    push_cast; ring
  have h2 : (2 * ((k + 2 : ℕ) : ℤ) + 1) * (1 : ℤ) + 1 = 2 * ((k + 2 : ℕ) : ℤ) + 2 := by
    push_cast; ring
  have h3 : (2 * ((k + 2 : ℕ) : ℤ) - 1) * (1 : ℤ) + 1 = 2 * ((k + 2 : ℕ) : ℤ) := by
    push_cast; ring
  have hk : k + 2 - 1 = k + 1 := by omega
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add, h1, h2, h3, hk]

/-- `tprod` evaluation to `1 / 2` for `hasProd_quot_fib_one_one_from_two`. -/
theorem tprod_quot_fib_one_one_from_two_eq_half :
    (∏' k : ℕ,
      ((binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ) + 1) ^ 2 +
          binetW 1 1 1 * (binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ) + 2) +
            binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ)))) /
        (binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ) + 1) ^ 2 -
          binetW 1 1 1 * (binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ) + 2) +
            binetW 1 1 (2 * ((k + 2 : ℕ) : ℤ))))) ^ ((-1 : ℤ) ^ (k + 1))) = 1 / 2 := by
  rw [hasProd_quot_fib_one_one_from_two.tprod_eq]
  have hfib2 : Int.fib 2 = 1 := by
    rw [show (2 : ℤ) = 0 + 2 from rfl, Int.fib_add_two, show (0 : ℤ) + 1 = 1 from rfl]; simp
  have hfib3 : Int.fib 3 = 2 := by
    rw [show (3 : ℤ) = 1 + 2 from rfl, Int.fib_add_two,
      show (1 : ℤ) + 1 = 2 from rfl, hfib2]; simp
  have hfib4 : Int.fib 4 = 3 := by
    rw [show (4 : ℤ) = 2 + 2 from rfl, Int.fib_add_two,
      show (2 : ℤ) + 1 = 3 from rfl, hfib2, hfib3]; norm_num
  rw [hfib4]; norm_num

/-- **Unit-power infinite product (line 174).** For $x > 0$, $i = 2$, $r = 0$, $s \ge 1$ even, and
$\eta = 1$, the infinite product evaluates to $\alpha(x)^{2s}$. -/
theorem hasProd_quot_binetW_two_r_zero_even {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s)
    (heven : Even s) :
    HasProd
      (fun k : ℕ ↦
        (binetW x 2 (2 * (s : ℤ) * (k + 1)) ^ 2 +
          binetW x 1 s * (binetW x 2 ((2 * ((k + 1 : ℕ) : ℤ) + 1) * s) -
            binetW x 2 ((2 * ((k + 1 : ℕ) : ℤ) - 1) * s))) /
        (binetW x 2 (2 * (s : ℤ) * (k + 1)) ^ 2 -
          binetW x 1 s * (binetW x 2 ((2 * ((k + 1 : ℕ) : ℤ) + 1) * s) -
            binetW x 2 ((2 * ((k + 1 : ℕ) : ℤ) - 1) * s))))
      (domRoot x ^ (2 * (s : ℤ))) := by
  have hθ : (-1 : ℤ) ^ ((s : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) = -1 := by
    have hnat : ((s : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs = s + 1 := by omega
    rw [hnat, mul_one]
    rcases heven with ⟨d, rfl⟩
    rw [show d + d + 1 = 2 * d + 1 by omega, pow_add, pow_mul]; norm_num
  have hdom : binetW x 1 s < binetW x 2 ((s + 0 : ℕ) : ℤ) := by
    have h0 : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
    have h2 : 0 < binetW x 2 s := binetW_pos hx (by exact_mod_cast hs)
    have hsq : binetW x 2 s ^ 2 - binetW x 1 s ^ 2 = 4 := by
      have h := binetW_two_sq_sub_one_sq x s
      have hevz : Even (s : ℤ) := (Int.even_natCast s).mpr heven
      rwa [hevz.neg_one_zpow, mul_one] at h
    rw [Nat.add_zero]
    nlinarith
  have h := hasProd_quot_binetW hx (Or.inr rfl) (Or.inl rfl) hs (r := 0) (by omega) hθ hdom
  rw [Nat.add_zero, binetW_two_add_div_sub_of_even x ((Int.even_natCast s).mpr heven)] at h
  simpa only [Nat.cast_zero, add_zero, Int.cast_one, one_mul, one_pow, zpow_one] using h

/-- `tprod` form of `hasProd_quot_binetW_two_r_zero_even`. -/
theorem tprod_quot_binetW_two_r_zero_even {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s)
    (heven : Even s) :
    (∏' k : ℕ,
      (binetW x 2 (2 * (s : ℤ) * (k + 1)) ^ 2 +
        binetW x 1 s * (binetW x 2 ((2 * ((k + 1 : ℕ) : ℤ) + 1) * s) -
          binetW x 2 ((2 * ((k + 1 : ℕ) : ℤ) - 1) * s))) /
      (binetW x 2 (2 * (s : ℤ) * (k + 1)) ^ 2 -
        binetW x 1 s * (binetW x 2 ((2 * ((k + 1 : ℕ) : ℤ) + 1) * s) -
          binetW x 2 ((2 * ((k + 1 : ℕ) : ℤ) - 1) * s)))) =
      domRoot x ^ (2 * (s : ℤ)) :=
  (hasProd_quot_binetW_two_r_zero_even hx hs heven).tprod_eq

/-! ### Part 2: Finite Products from the Second Two-Term Identity -/

/-- The $m$-th factor argument
$Z_{i,m} = ((1 - \eta)W_{i,sm+r}^2 + (-1)^{s(m-1)+r+i} W_{1,s}^2) /
(W_{i,sm+r}(W_{i,s(m+1)+r} - \eta W_{i,s(m-1)+r}))$
of the finite product theorem. -/
@[expose] noncomputable def prodArgZ (x : ℝ) (i : ℕ) (η : ℤ) (s r m : ℕ) : ℝ :=
  ((1 - (η : ℝ)) * binetW x i ((s : ℤ) * m + r) ^ 2 +
    (-1 : ℝ) ^ ((s : ℤ) * ((m : ℤ) - 1) + r + (i : ℤ)) * binetW x 1 s ^ 2) /
    (binetW x i ((s : ℤ) * m + r) *
      (binetW x i ((s : ℤ) * ((m : ℤ) + 1) + r) -
        (η : ℝ) * binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r)))

/-- Definitional unfolding of `prodArgZ`. -/
theorem prodArgZ_def (x : ℝ) (i : ℕ) (η : ℤ) (s r m : ℕ) :
    prodArgZ x i η s r m =
      ((1 - (η : ℝ)) * binetW x i ((s : ℤ) * m + r) ^ 2 +
        (-1 : ℝ) ^ ((s : ℤ) * ((m : ℤ) - 1) + r + (i : ℤ)) * binetW x 1 s ^ 2) /
        (binetW x i ((s : ℤ) * m + r) *
          (binetW x i ((s : ℤ) * ((m : ℤ) + 1) + r) -
            (η : ℝ) * binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r))) := rfl

private lemma binetW_nonneg_of_nat_index {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    (n : ℕ) : 0 ≤ binetW x i (n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases hi with rfl | rfl <;> simp
  · exact (binetW_pos hx (by exact_mod_cast hn)).le

private lemma prodArgZ_step_artanh {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hlt1 : binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r) < binetW x i ((s : ℤ) * m + r))
    (hlt2 : binetW x i ((s : ℤ) * m + r) < binetW x i ((s : ℤ) * ((m : ℤ) + 1) + r)) :
    |prodArgZ x i η s r m| < 1 ∧
      Real.artanh (binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r) / binetW x i ((s : ℤ) * m + r)) -
        (η : ℝ) *
          Real.artanh (binetW x i ((s : ℤ) * m + r) / binetW x i ((s : ℤ) * ((m : ℤ) + 1) + r)) =
        Real.artanh (prodArgZ x i η s r m) := by
  have hnonneg : 0 ≤ binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r) := by
    have hidx : (s : ℤ) * ((m : ℤ) - 1) + r = ((s * (m - 1) + r : ℕ) : ℤ) := by
      have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      push_cast [hm1]; ring
    rw [hidx]
    exact binetW_nonneg_of_nat_index hx hi _
  have hW_pos : 0 < binetW x i ((s : ℤ) * m + r) := binetW_pos hx (by nlinarith)
  have hW2_pos : 0 < binetW x i ((s : ℤ) * ((m : ℤ) + 1) + r) := binetW_pos hx (by nlinarith)
  let a : ℝ := binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r) / binetW x i ((s : ℤ) * m + r)
  let b : ℝ := binetW x i ((s : ℤ) * m + r) / binetW x i ((s : ℤ) * ((m : ℤ) + 1) + r)
  have ha : |a| < 1 := by
    rw [abs_of_nonneg (div_nonneg hnonneg hW_pos.le), div_lt_one hW_pos]; exact hlt1
  have hb : |b| < 1 := by
    rw [abs_of_pos (div_pos hW_pos hW2_pos), div_lt_one hW2_pos]; exact hlt2
  have hden2 : binetW x i ((s : ℤ) * ((m : ℤ) + 1) + r) -
      (η : ℝ) * binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r) ≠ 0 := by
    rcases hη with rfl | rfl <;> norm_num <;> linarith
  have hcat := binetW_add_mul_sub x i ((s : ℤ) * m + r) s
  rw [show (s : ℤ) * m + r + s = (s : ℤ) * ((m : ℤ) + 1) + r by ring,
    show (s : ℤ) * m + r - s = (s : ℤ) * ((m : ℤ) - 1) + r by ring] at hcat
  have hnum_eq :
      binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r) * binetW x i ((s : ℤ) * ((m : ℤ) + 1) + r) -
        (η : ℝ) * binetW x i ((s : ℤ) * m + r) ^ 2 =
      (1 - (η : ℝ)) * binetW x i ((s : ℤ) * m + r) ^ 2 +
        (-1 : ℝ) ^ ((s : ℤ) * ((m : ℤ) - 1) + r + (i : ℤ)) * binetW x 1 s ^ 2 := by
    rw [mul_comm (binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r)), hcat,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hsign : (-1 : ℝ) ^ (i : ℤ) *
        ((-1 : ℝ) ^ ((s : ℤ) * ((m : ℤ) - 1)) * (-1 : ℝ) ^ (r : ℤ)) =
        (-1 : ℝ) ^ ((s : ℤ) * ((m : ℤ) - 1) + r + (i : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      congr 1; ring
    linear_combination binetW x 1 s ^ 2 * hsign
  have hquot : prodArgZ x i η s r m = (a - (η : ℝ) * b) / (1 - (η : ℝ) * a * b) := by
    rw [prodArgZ_def, ← hnum_eq]
    dsimp only [a, b]
    field_simp [hW_pos.ne', hW2_pos.ne', hden2]
  refine ⟨?_, ?_⟩
  · rw [hquot]; exact abs_sub_sign_div_lt_one hη ha hb
  · have hadm : AdmissibleAdd (-1) η a b := admissibleAdd_neg_one_iff.mpr ⟨ha, hb⟩
    have h := invTrig_sub_mul_eq (Or.inr rfl) hη hadm
    simp only [invTrig_neg_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at h
    rw [show 1 + -(η : ℝ) * a * b = 1 - (η : ℝ) * a * b by ring] at h
    rw [h, hquot]

/-- **Finite product formula (range-indexed).** For $x > 0$, $i \in \{1, 2\}$, $\eta \in \{1, -1\}$,
$s \ge 1$, $r \ge 0$, and $N \ge 1$, under $W_{i,ls+r}(x) < W_{i,(l+1)s+r}(x)$ for all
$l \le N$,
$\prod_{k=0}^{N-1} \left(\frac{1 + Z_{i,k+1}}{1 - Z_{i,k+1}}\right)^{\eta^k} =
\frac{W_{i,s+r}(x) + W_{i,r}(x)}{W_{i,s+r}(x) - W_{i,r}(x)} \cdot
\left(\frac{W_{i,sN+s+r}(x) - \eta W_{i,sN+r}(x)}
{W_{i,sN+s+r}(x) + \eta W_{i,sN+r}(x)}\right)^{\eta^{N-1}}$. -/
theorem prod_range_one_add_prodArgZ_div_one_sub {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hdom : ∀ l ≤ N,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    ∏ k ∈ Finset.range N,
      ((1 + prodArgZ x i η s r (k + 1)) / (1 - prodArgZ x i η s r (k + 1))) ^ (η ^ k) =
      ((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
      ((binetW x i ((s : ℤ) * N + s + r) - (η : ℝ) * binetW x i ((s : ℤ) * N + r)) /
        (binetW x i ((s : ℤ) * N + s + r) + (η : ℝ) * binetW x i ((s : ℤ) * N + r))) ^
        (η ^ (N - 1)) := by
  let f : ℕ → ℝ := fun m ↦
    Real.artanh (binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r) / binetW x i ((s : ℤ) * m + r))
  have hstep : ∀ k ∈ Finset.range N,
      |prodArgZ x i η s r (k + 1)| < 1 ∧
        ((η ^ k : ℤ) : ℝ) * Real.artanh (prodArgZ x i η s r (k + 1)) =
          (η : ℝ) ^ k * (f (k + 1) - (η : ℝ) * f (k + 2)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hlt1 : binetW x i ((s : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) + r) <
        binetW x i ((s : ℤ) * (k + 1) + r) := by
      have h := hdom k (by omega)
      convert h using 3 <;> (push_cast; ring)
    have hlt2 : binetW x i ((s : ℤ) * (k + 1) + r) <
        binetW x i ((s : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) + r) := by
      have h := hdom (k + 1) (by omega)
      convert h using 3 <;> (push_cast; ring)
    rcases prodArgZ_step_artanh hx hi hη hs (m := k + 1) (by omega) hlt1 hlt2 with ⟨hab, heq⟩
    refine ⟨hab, ?_⟩
    rw [Int.cast_pow, ← heq]
    dsimp only [f]
    congr 4
    push_cast; ring
  rw [prod_zpow_one_add_div_one_sub_eq_exp (Finset.range N) (fun k ↦ η ^ k)
    (fun k hk ↦ (hstep k hk).1)]
  have hsum_congr :
      ∑ k ∈ Finset.range N, ((η ^ k : ℤ) : ℝ) * Real.artanh (prodArgZ x i η s r (k + 1)) =
        ∑ k ∈ Finset.range N, (η : ℝ) ^ k * (f (k + 1) - (η : ℝ) * f (k + 2)) :=
    Finset.sum_congr rfl fun k hk ↦ (hstep k hk).2
  rw [hsum_congr, sum_range_sign_sub_one η f N,
    show 2 * (f 1 - (η : ℝ) ^ N * f (N + 1)) =
      2 * f 1 + (2 * (-((η : ℝ) ^ N) * f (N + 1))) by ring, Real.exp_add]
  have hlt0 : binetW x i r < binetW x i ((s : ℤ) + r) := by
    have h := hdom 0 (by omega)
    convert h using 3 <;> (push_cast; ring)
  have hltN : binetW x i ((s : ℤ) * N + r) < binetW x i ((s : ℤ) * N + s + r) := by
    have h := hdom N le_rfl
    convert h using 3 <;> (push_cast; ring)
  have hr_nonneg : 0 ≤ binetW x i r := binetW_nonneg_of_nat_index hx hi r
  have hsr_pos : 0 < binetW x i ((s : ℤ) + r) := binetW_pos hx (by nlinarith)
  have hN_nonneg : 0 ≤ binetW x i ((s : ℤ) * N + r) := by
    rw [show (s : ℤ) * N + r = ((s * N + r : ℕ) : ℤ) by push_cast; ring]
    exact binetW_nonneg_of_nat_index hx hi _
  have hNs_pos : 0 < binetW x i ((s : ℤ) * N + s + r) := binetW_pos hx (by nlinarith)
  have ha1 : |binetW x i r / binetW x i ((s : ℤ) + r)| < 1 := by
    rw [abs_of_nonneg (div_nonneg hr_nonneg hsr_pos.le), div_lt_one hsr_pos]; exact hlt0
  have haN : |binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r)| < 1 := by
    rw [abs_of_nonneg (div_nonneg hN_nonneg hNs_pos.le), div_lt_one hNs_pos]; exact hltN
  have hexp1 : Real.exp (2 * f 1) =
      (binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r) := by
    have hf1 : f 1 = Real.artanh (binetW x i r / binetW x i ((s : ℤ) + r)) := by
      dsimp only [f]; congr 3 <;> (push_cast; ring)
    rw [hf1, exp_two_mul_artanh ha1]
    have hsub_ne : binetW x i ((s : ℤ) + r) - binetW x i r ≠ 0 := by linarith
    field_simp [hsr_pos.ne', hsub_ne]
  have hexpN : Real.exp (2 * (-((η : ℝ) ^ N) * f (N + 1))) =
      ((binetW x i ((s : ℤ) * N + s + r) - (η : ℝ) * binetW x i ((s : ℤ) * N + r)) /
        (binetW x i ((s : ℤ) * N + s + r) + (η : ℝ) * binetW x i ((s : ℤ) * N + r))) ^
        (η ^ (N - 1)) := by
    have hfN : f (N + 1) =
        Real.artanh (binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r)) := by
      dsimp only [f]; congr 3; push_cast; ring
    have hpow_eq : -((η : ℝ) ^ N) = (((-η) * η ^ (N - 1) : ℤ) : ℝ) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1]
      rw [pow_succ']
      push_cast; ring
    rw [hfN, hpow_eq,
      show 2 * ((((-η) * η ^ (N - 1) : ℤ) : ℝ) *
          Real.artanh (binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r))) =
        (((-η) * η ^ (N - 1) : ℤ) : ℝ) *
          (2 * Real.artanh (binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r))) by
        ring,
      exp_zpow_two_mul_artanh ((-η) * η ^ (N - 1)) haN, zpow_mul]
    congr 1
    have hden_ne :
        binetW x i ((s : ℤ) * N + s + r) + (η : ℝ) * binetW x i ((s : ℤ) * N + r) ≠ 0 := by
      rcases hη with rfl | rfl <;> norm_num <;> linarith
    rcases hη with rfl | rfl
    · simp only [Int.cast_one, one_mul, zpow_neg_one, inv_div]
      field_simp [hNs_pos.ne', hden_ne]
    · simp only [neg_neg, zpow_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        sub_neg_eq_add, ← sub_eq_add_neg]
      field_simp [hNs_pos.ne', hden_ne]
  rw [hexp1, hexpN]

/-- **Finite product formula (`Finset.Icc 1 N`-indexed, Theorem 5.2).** For $x > 0$,
$i \in \{1, 2\}$, $\eta \in \{1, -1\}$, $s \ge 1$, $r \ge 0$, and $N \ge 1$, under
$W_{i,ls+r}(x) < W_{i,(l+1)s+r}(x)$ for all $l \le N$,
$\prod_{m=1}^N \left(\frac{1 + Z_{i,m}}{1 - Z_{i,m}}\right)^{\eta^{m-1}} =
\frac{W_{i,s+r}(x) + W_{i,r}(x)}{W_{i,s+r}(x) - W_{i,r}(x)} \cdot
\left(\frac{W_{i,sN+s+r}(x) - \eta W_{i,sN+r}(x)}
{W_{i,sN+s+r}(x) + \eta W_{i,sN+r}(x)}\right)^{\eta^{N-1}}$. -/
theorem prod_Icc_one_add_prodArgZ_div_one_sub {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hdom : ∀ l ≤ N,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    ∏ m ∈ Finset.Icc 1 N,
      ((1 + prodArgZ x i η s r m) / (1 - prodArgZ x i η s r m)) ^ (η ^ (m - 1)) =
      ((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
      ((binetW x i ((s : ℤ) * N + s + r) - (η : ℝ) * binetW x i ((s : ℤ) * N + r)) /
        (binetW x i ((s : ℤ) * N + s + r) + (η : ℝ) * binetW x i ((s : ℤ) * N + r))) ^
        (η ^ (N - 1)) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← prod_range_one_add_prodArgZ_div_one_sub hx hi hη hs hN hdom]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.add_sub_cancel_left, add_comm 1 k]

/-- **Exact $x \ge 1$ admissibility classification for Theorem 5.2.** For $x \ge 1$,
$i \in \{1, 2\}$, $s \ge 1$, and $r \ge 0$, the strict step condition
$W_{i,ls+r}(x) < W_{i,(l+1)s+r}(x)$ holds for all $N \ge 1$ and $l \le N$ if and only if
$(x, i, s, r)$ is none of $(1, 1, 1, 0)$, $(1, 1, 1, 1)$, or $(x, 2, 1, 0)$ with $x \le 2$. -/
theorem forall_binetW_step_lt_iff_of_one_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {s r : ℕ} (hs : 1 ≤ s) :
    (∀ N : ℕ, 1 ≤ N → ∀ l ≤ N,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) ↔
      ¬((i = 1 ∧ ((x = 1 ∧ s = 1 ∧ r = 0) ∨ (x = 1 ∧ s = 1 ∧ r = 1))) ∨
        (i = 2 ∧ s = 1 ∧ r = 0 ∧ x ≤ 2)) := by
  have hx0 : 0 < x := by linarith
  refine ⟨fun hall hex ↦ ?_, fun hnot N _ l _ ↦ ?_⟩
  · rcases hex with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl, hx2⟩
    · have h1 := hall 1 le_rfl 1 le_rfl
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Nat.reduceAdd, Nat.cast_ofNat,
        binetW_one_one_param] at h1
      norm_num at h1
    · have h0 := hall 1 le_rfl 0 (Nat.zero_le 1)
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, zero_add, binetW_one_one_param] at h0
      norm_num at h0
    · have h0 := hall 1 le_rfl 0 (Nat.zero_le 1)
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
        binetW_two_zero, binetW_two_one] at h0
      linarith
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul]
        rcases hi with rfl | rfl
        · rw [binetW_one_zero]; exact binetW_pos hx0 (by exact_mod_cast hs)
        · rw [binetW_two_zero]
          rcases eq_or_lt_of_le hs with rfl | hs2
          · rw [Nat.cast_one, binetW_two_one]
            exact lt_of_not_ge fun hle ↦ hnot (Or.inr ⟨rfl, rfl, rfl, hle⟩)
          · have h2 : (2 : ℝ) < binetW x 2 2 := by
              rw [binetW_two_eq_genLucas, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, genLucas_natCast,
                LinearRecurrence.kLucas_two]
              nlinarith
            exact h2.trans_le (binetW_mono_of_one_le hx (Or.inr rfl) (by decide) (by omega))
      · refine binetW_lt_binetW_of_one_le hx hi (by omega) (by omega) ?_
        rintro ⟨hx1, hi1, hr1, hsr2⟩
        apply hnot; left
        refine ⟨hi1, Or.inr ⟨hx1, by omega, by omega⟩⟩
    · have hls : (1 : ℤ) ≤ (l : ℤ) * s := by nlinarith
      have hlt_idx : (l : ℤ) * s + r < ((l + 1 : ℕ) : ℤ) * s + r := by push_cast; nlinarith
      refine binetW_lt_binetW_of_one_le hx hi (by omega) hlt_idx ?_
      rintro ⟨hx1, hi1, hlsr1, hlsr2⟩
      push_cast at hlsr2
      have hs1 : s = 1 := by nlinarith
      have hl1 : l = 1 := by nlinarith
      have hr0 : r = 0 := by nlinarith
      exact hnot (Or.inl ⟨hi1, Or.inl ⟨hx1, hs1, hr0⟩⟩)

/-! ### Part 3: Simplifications and Asymptotic Limits of `prodArgZ` -/

/-- **Simplification of `prodArgZ` for $\eta = 1$ and even $s$ (line 194).** When $x > 0$,
$i \in \{1, 2\}$, $s \ge 1$ is even, and $m \ge 1$,
$Z_{i,m} = (-1)^{s(m-1)+r+i} W_{1,s}(x) / W_{1,2sm+2r}(x)$. -/
theorem prodArgZ_one_of_even {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {s r m : ℕ} (hs : 1 ≤ s) (heven : Even s) (hm : 1 ≤ m) :
    prodArgZ x i 1 s r m =
      (-1 : ℝ) ^ ((s : ℤ) * ((m : ℤ) - 1) + r + (i : ℤ)) *
        (binetW x 1 s / binetW x 1 (2 * (s : ℤ) * m + 2 * r)) := by
  have hevz : Even (s : ℤ) := (Int.even_natCast s).mpr heven
  have hadd := binetW_add_sub_of_eq_neg_one_pow x hi ((s : ℤ) * m + r) s
    (by rw [Int.cast_one]; exact hevz.neg_one_zpow.symm)
  rw [show (s : ℤ) * m + r + s = (s : ℤ) * ((m : ℤ) + 1) + r by ring,
    show (s : ℤ) * m + r - s = (s : ℤ) * ((m : ℤ) - 1) + r by ring, Int.cast_one] at hadd
  have hprod_idx :
      binetW x i ((s : ℤ) * m + r) * binetW x (3 - i) ((s : ℤ) * m + r) =
        binetW x 1 (2 * (s : ℤ) * m + 2 * r) := by
    rw [show 2 * (s : ℤ) * m + 2 * r = 2 * ((s : ℤ) * m + r) by ring, ← binetW_one_mul_two]
    rcases hi with rfl | rfl
    · norm_num
    · norm_num; ring
  have hW1s_ne : binetW x 1 s ≠ 0 := (binetW_pos hx (by exact_mod_cast hs)).ne'
  have hW12_ne : binetW x 1 (2 * (s : ℤ) * m + 2 * r) ≠ 0 := (binetW_pos hx (by nlinarith)).ne'
  rw [prodArgZ_def, Int.cast_one, sub_self, zero_mul, zero_add, hadd,
    ← mul_assoc (binetW x i ((s : ℤ) * m + r)), hprod_idx]
  field_simp [hW1s_ne, hW12_ne]

/-- **Simplification of `prodArgZ` for $\eta = 1$ and odd $s$ (line 194).** When $s$ is odd,
$Z_{i,m} = (-1)^{s(m-1)+r+i} W_{1,s}(x)^2 / (W_{2,s}(x) W_{i,sm+r}(x)^2)$. -/
theorem prodArgZ_one_of_odd (x : ℝ) (i s r m : ℕ) (hodd : Odd s) :
    prodArgZ x i 1 s r m =
      (-1 : ℝ) ^ ((s : ℤ) * ((m : ℤ) - 1) + r + (i : ℤ)) *
        (binetW x 1 s ^ 2 / (binetW x 2 s * binetW x i ((s : ℤ) * m + r) ^ 2)) := by
  have hoddz : Odd (s : ℤ) := (Int.odd_natCast s).mpr hodd
  have hadd := binetW_add_sub_of_eq_neg_neg_one_pow x i ((s : ℤ) * m + r) s
    (by rw [Int.cast_one, hoddz.neg_one_zpow]; norm_num)
  rw [show (s : ℤ) * m + r + s = (s : ℤ) * ((m : ℤ) + 1) + r by ring,
    show (s : ℤ) * m + r - s = (s : ℤ) * ((m : ℤ) - 1) + r by ring, Int.cast_one] at hadd
  rw [prodArgZ_def, Int.cast_one, sub_self, zero_mul, zero_add, hadd]
  ring

/-- **Cross-sequence product identity for even step $s$ (line 197).** For $x > 0$, $s \ge 1$
even, and $n \in \mathbb{N}$,
$\frac{W_{1,s+n}(x) + W_{1,n}(x)}{W_{1,s+n}(x) - W_{1,n}(x)} \cdot
\frac{W_{2,s+n}(x) + W_{2,n}(x)}{W_{2,s+n}(x) - W_{2,n}(x)} =
\frac{W_{2,s}(x) + 2}{W_{2,s}(x) - 2}$. -/
theorem binetW_one_quot_mul_binetW_two_quot_of_even {x : ℝ} (hx : 0 < x) {s n : ℕ}
    (hs : 1 ≤ s) (heven : Even s) :
    ((binetW x 1 ((s : ℤ) + n) + binetW x 1 n) / (binetW x 1 ((s : ℤ) + n) - binetW x 1 n)) *
      ((binetW x 2 ((s : ℤ) + n) + binetW x 2 n) / (binetW x 2 ((s : ℤ) + n) - binetW x 2 n)) =
      (binetW x 2 s + 2) / (binetW x 2 s - 2) := by
  have hα0 : domRoot x ≠ 0 := (domRoot_pos x).ne'
  have hs_ne : domRoot x ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ hα0
  have hn_ne : domRoot x ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ hα0
  have hevz : Even (s : ℤ) := (Int.even_natCast s).mpr heven
  have hpar_sn : Even (((s : ℤ) + n) - n) := ⟨(s : ℤ) / 2, by
    rcases hevz with ⟨d, hd⟩; omega⟩
  have hd1 : binetW x 1 ((s : ℤ) + n) - binetW x 1 n ≠ 0 :=
    (sub_pos.mpr (binetW_lt_binetW_of_same_parity hx (by omega) (by omega) hpar_sn)).ne'
  have hd2 : binetW x 2 ((s : ℤ) + n) - binetW x 2 n ≠ 0 :=
    (sub_pos.mpr (binetW_lt_binetW_of_same_parity hx (by omega) (by omega) hpar_sn)).ne'
  have hd3 : binetW x 2 s - 2 ≠ 0 := by
    have hgt := two_lt_binetW_of_even hx (i := 2) (n := (s : ℤ)) (by omega)
      ⟨1 + (s : ℤ) / 2, by rcases hevz with ⟨d, hd⟩; omega⟩
    linarith
  have h1n : binetW x 1 n = domRoot x ^ (n : ℤ) - (-1 : ℝ) ^ (n : ℤ) * (domRoot x ^ (n : ℤ))⁻¹ := by
    rw [binetW_def, Nat.cast_one, zpow_add₀ (by norm_num), zpow_one, zpow_neg]; ring
  have h2n : binetW x 2 n = domRoot x ^ (n : ℤ) + (-1 : ℝ) ^ (n : ℤ) * (domRoot x ^ (n : ℤ))⁻¹ := by
    rw [binetW_def, show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_add₀ (by norm_num),
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, zpow_neg]; ring
  have hneg_sn : (-1 : ℝ) ^ ((s : ℤ) + n) = (-1 : ℝ) ^ (n : ℤ) := by
    rw [zpow_add₀ (by norm_num), hevz.neg_one_zpow, one_mul]
  have h1sn : binetW x 1 ((s : ℤ) + n) =
      domRoot x ^ (s : ℤ) * domRoot x ^ (n : ℤ) -
        (-1 : ℝ) ^ (n : ℤ) * (domRoot x ^ (s : ℤ))⁻¹ * (domRoot x ^ (n : ℤ))⁻¹ := by
    rw [binetW_def, Nat.cast_one, zpow_add₀ hα0, zpow_add₀ (by norm_num), zpow_one,
      hneg_sn, zpow_neg, zpow_add₀ hα0, mul_inv]; ring
  have h2sn : binetW x 2 ((s : ℤ) + n) =
      domRoot x ^ (s : ℤ) * domRoot x ^ (n : ℤ) +
        (-1 : ℝ) ^ (n : ℤ) * (domRoot x ^ (s : ℤ))⁻¹ * (domRoot x ^ (n : ℤ))⁻¹ := by
    rw [binetW_def, show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_add₀ hα0, zpow_add₀ (by norm_num),
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, hneg_sn, zpow_neg, zpow_add₀ hα0, mul_inv]; ring
  have h2s : binetW x 2 s = domRoot x ^ (s : ℤ) + (domRoot x ^ (s : ℤ))⁻¹ := by
    rw [binetW_def, show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_add₀ (by norm_num),
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, hevz.neg_one_zpow, zpow_neg]; ring
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3, h1n, h2n, h1sn, h2sn, h2s]
  field_simp [hs_ne, hn_ne]
  rcases Int.even_or_odd (n : ℤ) with hn_even | hn_odd
  · rw [hn_even.neg_one_zpow]; ring
  · rw [hn_odd.neg_one_zpow]; ring

/-- **Hyperbolic tangent representation of $(\alpha^s - 1)/(\alpha^s + 1)$ (line 201).** For
$x \in \mathbb{R}$ and $s \in \mathbb{N}$,
$(\alpha(x)^s - 1) / (\alpha(x)^s + 1) = \tanh(s \log \alpha(x) / 2)$. -/
theorem domRoot_pow_sub_one_div_add_one_eq_tanh (x : ℝ) (s : ℕ) :
    (domRoot x ^ s - 1) / (domRoot x ^ s + 1) =
      Real.tanh ((s : ℝ) * Real.log (domRoot x) / 2) := by
  have hα0 : 0 < domRoot x := domRoot_pos x
  set y : ℝ := (s : ℝ) * Real.log (domRoot x) / 2
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hexp2 : Real.exp y ^ 2 = domRoot x ^ s := by
    rw [sq, ← Real.exp_add, show y + y = (s : ℝ) * Real.log (domRoot x) by simp [y],
      Real.exp_nat_mul, Real.exp_log hα0]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp [hexp_pos.ne']
  rw [hexp2]; ring

private lemma le_artanh_of_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u ≤ Real.artanh u := by
  have hexp : Real.exp (2 * u) ≤ (1 + u) / (1 - u) := by
    have hb := Real.exp_bound' (x := 2 * u) (by linarith) (by linarith) (n := 3) (by decide)
    have hsum :
        (∑ m ∈ Finset.range 3, (2 * u) ^ m / (m.factorial : ℝ)) +
            (2 * u) ^ 3 * ((3 : ℕ) + 1) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) =
          1 + 2 * u + 2 * u ^ 2 + 16 / 9 * u ^ 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hsum] at hb
    have hpoly : (1 + 2 * u + 2 * u ^ 2 + 16 / 9 * u ^ 3) * (1 - u) ≤ 1 + u := by
      have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
      have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu0 4
      linarith [show (1 + 2 * u + 2 * u ^ 2 + 16 / 9 * u ^ 3) * (1 - u) =
        1 + u - 2 / 9 * u ^ 3 - 16 / 9 * u ^ 4 by ring]
    rw [le_div_iff₀ (show 0 < 1 - u by linarith)]
    exact (mul_le_mul_of_nonneg_right hb (by linarith)).trans hpoly
  have hlog : 2 * u ≤ Real.log ((1 + u) / (1 - u)) :=
    (Real.le_log_iff_exp_le (div_pos (by linarith) (by linarith))).mpr hexp
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
  linarith

private lemma abs_artanh_le_two_mul_self {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.artanh t| ≤ 2 * |t| := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.artanh u ≤ 2 * u := fun u hu0 huhalf ↦ by
    have h1mu : 0 < 1 - u := by linarith
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1 + u by linarith) h1mu)
    have hsub : (1 + u) / (1 - u) - 1 = 2 * u / (1 - u) := by field_simp [h1mu.ne']; ring
    linarith [(div_le_iff₀ h1mu).mpr (show 2 * u ≤ 4 * u * (1 - u) by nlinarith)]
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg (Real.artanh_nonneg ht0), abs_of_nonneg ht0]
    exact hnonneg t ht0 (by linarith [(abs_le.mp ht).2])
  · have hnt : 0 ≤ -t := by linarith
    rw [← abs_neg (Real.artanh t), ← artanh_neg, abs_of_nonneg (Real.artanh_nonneg hnt),
      ← abs_neg t, abs_of_nonneg hnt]
    exact hnonneg (-t) hnt (by linarith [(abs_le.mp ht).1])

private lemma summable_const_div_binetW_of_nonneg {x : ℝ} (hx : 0 < x) {i : ℕ} {c : ℝ}
    (hc : 0 ≤ c) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Summable (fun k : ℕ ↦ c / binetW x i ((a * k + b : ℕ) : ℤ)) := by
  have hinv := summable_invTrig_const_div_binetW hx (i := i) (-1) c ha b
  simp only [invTrig_neg_one] at hinv
  have hlim := tendsto_const_div_binetW_atTop hx (i := i) c ha b
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      ‖c / binetW x i ((a * k + b : ℕ) : ℤ)‖ ≤
        Real.artanh (c / binetW x i ((a * k + b : ℕ) : ℤ)) := by
    filter_upwards [hlim (Metric.closedBall_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num)),
      Filter.eventually_ge_atTop 1] with k hk hk1
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hk
    have hpos_idx : (1 : ℤ) ≤ ((a * k + b : ℕ) : ℤ) := by
      exact_mod_cast (show 1 ≤ a * k + b by nlinarith)
    have hnonneg : 0 ≤ c / binetW x i ((a * k + b : ℕ) : ℤ) :=
      div_nonneg hc (binetW_pos hx hpos_idx).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact le_artanh_of_nonneg hnonneg (by linarith [(abs_le.mp hk).2])
  exact Summable.of_norm_bounded_eventually_nat hinv hev

private lemma abs_neg_one_zpow_real (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rw [abs_zpow, abs_neg, abs_one, one_zpow]

private lemma binetW_ge_one_sub_inv_sq_mul_pow {x : ℝ} (hx : 0 < x) (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ n ≤ binetW x i (n : ℤ) := by
  have hα := one_lt_domRoot hx
  have hα0 : 0 < domRoot x := domRoot_pos x
  have hle : domRoot x ^ (-(n : ℤ)) ≤ (domRoot x ^ 2)⁻¹ * domRoot x ^ n := by
    rw [← zpow_natCast (domRoot x) 2, ← zpow_neg, ← zpow_natCast (domRoot x) n,
      ← zpow_add₀ hα0.ne']
    exact zpow_le_zpow_right₀ hα.le (by omega)
  have hge : -(domRoot x ^ (-(n : ℤ))) ≤
      (-1 : ℝ) ^ ((i : ℤ) + (n : ℤ)) * domRoot x ^ (-(n : ℤ)) := by
    have habs : |(-1 : ℝ) ^ ((i : ℤ) + (n : ℤ)) * domRoot x ^ (-(n : ℤ))| =
        domRoot x ^ (-(n : ℤ)) := by
      rw [abs_mul, abs_neg_one_zpow_real, one_mul, abs_of_pos (zpow_pos hα0 _)]
    linarith [neg_le_abs ((-1 : ℝ) ^ ((i : ℤ) + (n : ℤ)) * domRoot x ^ (-(n : ℤ)))]
  rw [binetW_def, zpow_natCast]
  linarith

private lemma summable_artanh_prodArgZ_one {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {s r : ℕ} (hs : 1 ≤ s) :
    Summable (fun k : ℕ ↦ Real.artanh (prodArgZ x i 1 s r (k + 1))) := by
  have habs_sum : Summable (fun k : ℕ ↦ |prodArgZ x i 1 s r (k + 1)|) := by
    rcases Nat.even_or_odd s with hev | hodd
    · have hW1 : 0 ≤ binetW x 1 s := (binetW_pos hx (by exact_mod_cast hs)).le
      have hbase := summable_const_div_binetW_of_nonneg hx (i := 1) hW1 (a := 2 * s) (by omega)
        (2 * s + 2 * r)
      refine hbase.congr fun k ↦ ?_
      have hidx_pos : (1 : ℤ) ≤ 2 * (s : ℤ) * ((k + 1 : ℕ) : ℤ) + 2 * r := by
        push_cast; nlinarith
      rw [prodArgZ_one_of_even hx hi hs hev (by omega), abs_mul, abs_neg_one_zpow_real, one_mul,
        abs_of_nonneg (div_nonneg hW1 (binetW_pos hx hidx_pos).le)]
      congr 3; push_cast; ring
    · have hα := one_lt_domRoot hx
      have hα0 : 0 < domRoot x := domRoot_pos x
      have hW1 : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
      have hW2 : 0 < binetW x 2 s := binetW_pos hx (by exact_mod_cast hs)
      have h1m : 0 < 1 - (domRoot x ^ 2)⁻¹ := by
        linarith [inv_lt_one_of_one_lt₀ (show 1 < domRoot x ^ 2 by nlinarith)]
      set B : ℝ := (1 - (domRoot x ^ 2)⁻¹) * domRoot x ^ (s + r)
      have hB : 0 < B := mul_pos h1m (pow_pos hα0 _)
      set c : ℝ := (binetW x 1 s ^ 2 / binetW x 2 s) / B
      have hc : 0 ≤ c := by positivity
      have hbase := summable_const_div_binetW_of_nonneg hx (i := i) hc (a := s) hs (s + r)
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hbase
      rw [prodArgZ_one_of_odd x i s r (k + 1) hodd, abs_mul, abs_neg_one_zpow_real, one_mul]
      have hidx2 : (s : ℤ) * ((k + 1 : ℕ) : ℤ) + r = ((s * k + (s + r) : ℕ) : ℤ) := by
        push_cast; ring
      have hn1 : 1 ≤ s * k + (s + r) := by nlinarith
      have hWk : 0 < binetW x i ((s * k + (s + r) : ℕ) : ℤ) :=
        binetW_pos hx (by exact_mod_cast hn1)
      have hle_B : B ≤ binetW x i ((s * k + (s + r) : ℕ) : ℤ) := by
        have hpow : domRoot x ^ (s + r) ≤ domRoot x ^ (s * k + (s + r)) :=
          pow_le_pow_right₀ hα.le (by omega)
        exact (mul_le_mul_of_nonneg_left hpow h1m.le).trans
          (binetW_ge_one_sub_inv_sq_mul_pow hx i hn1)
      rw [abs_of_nonneg (by positivity), hidx2]
      calc
        binetW x 1 s ^ 2 / (binetW x 2 s * binetW x i ((s * k + (s + r) : ℕ) : ℤ) ^ 2)
          = (binetW x 1 s ^ 2 / binetW x 2 s) / binetW x i ((s * k + (s + r) : ℕ) : ℤ) /
              binetW x i ((s * k + (s + r) : ℕ) : ℤ) := by ring
        _ ≤ ((binetW x 1 s ^ 2 / binetW x 2 s) / B) /
              binetW x i ((s * k + (s + r) : ℕ) : ℤ) := by gcongr
        _ = c / binetW x i ((s * k + (s + r) : ℕ) : ℤ) := rfl
  refine Summable.of_norm_bounded_eventually_nat (habs_sum.mul_left 2) ?_
  filter_upwards [(habs_sum.tendsto_atTop_zero)
    (Metric.closedBall_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num))] with k hk
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at hk
  rw [Real.norm_eq_abs]
  exact abs_artanh_le_two_mul_self hk

private lemma tendsto_artanh_ratio_atTop {x : ℝ} (hx : 0 < x) (i : ℕ) {s r : ℕ} (hs : 1 ≤ s) :
    Filter.Tendsto
      (fun N : ℕ ↦
        Real.artanh (binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r)))
      Filter.atTop (nhds (Real.artanh (domRoot x ^ (-(s : ℤ))))) := by
  have hα := one_lt_domRoot hx
  have hα0 : 0 < domRoot x := domRoot_pos x
  have hlt1 : domRoot x ^ (-(s : ℤ)) < 1 := zpow_lt_one_of_neg₀ hα (by omega)
  have hpos : 0 < domRoot x ^ (-(s : ℤ)) := zpow_pos hα0 _
  have hratio : Filter.Tendsto
      (fun N : ℕ ↦ binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r))
      Filter.atTop (nhds (domRoot x ^ (-(s : ℤ)))) := by
    have h := tendsto_binetW_div_binetW_add_atTop hx (i := i) (a := s) hs r (d := (s : ℤ))
    refine h.congr fun N ↦ ?_
    congr 2; push_cast; ring
  have hlog_arg : Filter.Tendsto
      (fun N : ℕ ↦
        (1 + binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r)) /
          (1 - binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r)))
      Filter.atTop
      (nhds ((1 + domRoot x ^ (-(s : ℤ))) / (1 - domRoot x ^ (-(s : ℤ))))) :=
    (tendsto_const_nhds.add hratio).div (tendsto_const_nhds.sub hratio) (by linarith)
  have hlog := (hlog_arg.log (div_ne_zero (by linarith) (by linarith))).const_mul (1 / 2 : ℝ)
  have hgt_neg1 : -1 < domRoot x ^ (-(s : ℤ)) := lt_trans (by norm_num : (-1 : ℝ) < 0) hpos
  rw [← Real.artanh_eq_half_log ⟨hgt_neg1.le, hlt1.le⟩] at hlog
  refine Filter.Tendsto.congr' ?_ hlog
  filter_upwards [hratio (Metric.ball_mem_nhds (domRoot x ^ (-(s : ℤ)))
    (show 0 < min (domRoot x ^ (-(s : ℤ))) (1 - domRoot x ^ (-(s : ℤ))) / 2 by
      have : 0 < min (domRoot x ^ (-(s : ℤ))) (1 - domRoot x ^ (-(s : ℤ))) :=
        lt_min hpos (by linarith)
      linarith))] with N hball
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hball
  have hmin : min (domRoot x ^ (-(s : ℤ))) (1 - domRoot x ^ (-(s : ℤ))) / 2 <
      min (domRoot x ^ (-(s : ℤ))) (1 - domRoot x ^ (-(s : ℤ))) := by
    have : 0 < min (domRoot x ^ (-(s : ℤ))) (1 - domRoot x ^ (-(s : ℤ))) :=
      lt_min hpos (by linarith)
    linarith
  have hb1 : -1 < binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r) := by
    linarith [(abs_lt.mp hball).1,
      min_le_left (domRoot x ^ (-(s : ℤ))) (1 - domRoot x ^ (-(s : ℤ)))]
  have hb2 : binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r) < 1 := by
    linarith [(abs_lt.mp hball).2,
      min_le_right (domRoot x ^ (-(s : ℤ))) (1 - domRoot x ^ (-(s : ℤ)))]
  rw [Real.artanh_eq_half_log ⟨hb1.le, hb2.le⟩]

/-- **Infinite product for $\eta = 1$ (line 200, `HasProd`).** For $x > 0$, $i \in \{1, 2\}$,
$s \ge 1$, and $r \ge 0$, under $W_{i,ls+r}(x) < W_{i,(l+1)s+r}(x)$ for all $l \in \mathbb{N}$,
$\prod_{m=0}^\infty \frac{1 + Z_{i,m+1}}{1 - Z_{i,m+1}} =
\frac{W_{i,s+r}(x) + W_{i,r}(x)}{W_{i,s+r}(x) - W_{i,r}(x)} \cdot
\frac{\alpha(x)^s - 1}{\alpha(x)^s + 1}$. -/
theorem hasProd_one_add_prodArgZ_div_one_sub {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {s r : ℕ} (hs : 1 ≤ s)
    (hdom : ∀ l : ℕ,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    HasProd
      (fun m : ℕ ↦ (1 + prodArgZ x i 1 s r (m + 1)) / (1 - prodArgZ x i 1 s r (m + 1)))
      (((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
        ((domRoot x ^ s - 1) / (domRoot x ^ s + 1))) := by
  let f : ℕ → ℝ := fun m ↦
    Real.artanh (binetW x i ((s : ℤ) * ((m : ℤ) - 1) + r) / binetW x i ((s : ℤ) * m + r))
  have hstep : ∀ k : ℕ,
      |prodArgZ x i 1 s r (k + 1)| < 1 ∧
        Real.artanh (prodArgZ x i 1 s r (k + 1)) = f (k + 1) - f (k + 2) := by
    intro k
    have hlt1 : binetW x i ((s : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) + r) <
        binetW x i ((s : ℤ) * (k + 1) + r) := by
      have h := hdom k; convert h using 3 <;> (push_cast; ring)
    have hlt2 : binetW x i ((s : ℤ) * (k + 1) + r) <
        binetW x i ((s : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) + r) := by
      have h := hdom (k + 1); convert h using 3 <;> (push_cast; ring)
    rcases prodArgZ_step_artanh hx hi (Or.inl rfl) hs (m := k + 1) (by omega) hlt1 hlt2 with
      ⟨hab, heq⟩
    refine ⟨hab, ?_⟩
    rw [Int.cast_one, one_mul] at heq
    rw [← heq]
    dsimp only [f]
    congr 4; push_cast; ring
  have hsumm : Summable (fun k : ℕ ↦ Real.artanh (prodArgZ x i 1 s r (k + 1))) :=
    summable_artanh_prodArgZ_one hx hi hs
  have hlim_f : Filter.Tendsto (fun N : ℕ ↦ f (N + 1)) Filter.atTop
      (nhds (Real.artanh (domRoot x ^ (-(s : ℤ))))) := by
    refine (tendsto_artanh_ratio_atTop hx i (r := r) hs).congr fun N ↦ ?_
    dsimp only [f]; congr 3; push_cast; ring
  have hsum_tendsto : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Real.artanh (prodArgZ x i 1 s r (k + 1)))
      Filter.atTop (nhds (f 1 - Real.artanh (domRoot x ^ (-(s : ℤ))))) := by
    have hcongr : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Real.artanh (prodArgZ x i 1 s r (k + 1))) =
        fun N : ℕ ↦ f 1 - f (N + 1) := by
      ext N
      have h1 : ∑ k ∈ Finset.range N, Real.artanh (prodArgZ x i 1 s r (k + 1)) =
          ∑ k ∈ Finset.range N, ((1 : ℤ) : ℝ) ^ k * (f (k + 1) - ((1 : ℤ) : ℝ) * f (k + 2)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [(hstep k).2]; norm_num
      rw [h1, sum_range_sign_sub_one 1 f N]; norm_num
    rw [hcongr]
    exact tendsto_const_nhds.sub hlim_f
  have hsum : HasSum (fun k : ℕ ↦ ((1 : ℤ) : ℝ) * Real.artanh (prodArgZ x i 1 s r (k + 1)))
      (f 1 - Real.artanh (domRoot x ^ (-(s : ℤ)))) := by
    simpa only [Int.cast_one, one_mul] using (hsumm.hasSum_iff_tendsto_nat).mpr hsum_tendsto
  have hprod := hasProd_zpow_one_add_div_one_sub_of_hasSum_artanh
    (e := fun _ ↦ 1) (fun k ↦ (hstep k).1) hsum
  have hlt0 : binetW x i r < binetW x i ((s : ℤ) + r) := by
    have h := hdom 0; convert h using 3 <;> (push_cast; ring)
  have hr_nonneg : 0 ≤ binetW x i r := binetW_nonneg_of_nat_index hx hi r
  have hsr_pos : 0 < binetW x i ((s : ℤ) + r) := binetW_pos hx (by nlinarith)
  have ha1 : |binetW x i r / binetW x i ((s : ℤ) + r)| < 1 := by
    rw [abs_of_nonneg (div_nonneg hr_nonneg hsr_pos.le), div_lt_one hsr_pos]; exact hlt0
  have hα := one_lt_domRoot hx
  have hα0 : 0 < domRoot x := domRoot_pos x
  have ha_lim : |domRoot x ^ (-(s : ℤ))| < 1 := by
    rw [abs_of_pos (zpow_pos hα0 _)]; exact zpow_lt_one_of_neg₀ hα (by omega)
  have hexp : Real.exp (2 * (f 1 - Real.artanh (domRoot x ^ (-(s : ℤ))))) =
      ((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
        ((domRoot x ^ s - 1) / (domRoot x ^ s + 1)) := by
    have hf1 : f 1 = Real.artanh (binetW x i r / binetW x i ((s : ℤ) + r)) := by
      dsimp only [f]; congr 3 <;> (push_cast; ring)
    rw [mul_sub, Real.exp_sub, hf1, exp_two_mul_artanh ha1, exp_two_mul_artanh ha_lim,
      div_eq_mul_inv, inv_div]
    congr 1
    · have hsub_ne : binetW x i ((s : ℤ) + r) - binetW x i r ≠ 0 := by linarith
      field_simp [hsr_pos.ne', hsub_ne]
    · rw [zpow_neg, zpow_natCast]
      have hp_ne : domRoot x ^ s ≠ 0 := pow_ne_zero s hα0.ne'
      have hp1_ne : domRoot x ^ s + 1 ≠ 0 := by positivity
      have hp2_ne : 1 + (domRoot x ^ s)⁻¹ ≠ 0 := by positivity
      field_simp [hp_ne, hp1_ne, hp2_ne]
  rw [hexp] at hprod
  simpa only [zpow_one] using hprod

/-- `tprod` form of `hasProd_one_add_prodArgZ_div_one_sub`. -/
theorem tprod_one_add_prodArgZ_div_one_sub {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {s r : ℕ} (hs : 1 ≤ s)
    (hdom : ∀ l : ℕ,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    (∏' m : ℕ, (1 + prodArgZ x i 1 s r (m + 1)) / (1 - prodArgZ x i 1 s r (m + 1))) =
      ((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
        ((domRoot x ^ s - 1) / (domRoot x ^ s + 1)) :=
  (hasProd_one_add_prodArgZ_div_one_sub hx hi hs hdom).tprod_eq

/-- Partial-product `Tendsto` form of `hasProd_one_add_prodArgZ_div_one_sub` (`Finset.range N`). -/
theorem tendsto_prod_range_one_add_prodArgZ_div_one_sub {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {s r : ℕ} (hs : 1 ≤ s)
    (hdom : ∀ l : ℕ,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∏ m ∈ Finset.range N, (1 + prodArgZ x i 1 s r (m + 1)) / (1 - prodArgZ x i 1 s r (m + 1)))
      Filter.atTop
      (nhds (((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
        ((domRoot x ^ s - 1) / (domRoot x ^ s + 1)))) :=
  (hasProd_one_add_prodArgZ_div_one_sub hx hi hs hdom).tendsto_prod_nat

/-- Partial-product `Tendsto` form of `hasProd_one_add_prodArgZ_div_one_sub` (`Finset.Icc 1 N`). -/
theorem tendsto_prod_Icc_one_add_prodArgZ_div_one_sub {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {s r : ℕ} (hs : 1 ≤ s)
    (hdom : ∀ l : ℕ,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∏ m ∈ Finset.Icc 1 N, (1 + prodArgZ x i 1 s r m) / (1 - prodArgZ x i 1 s r m))
      Filter.atTop
      (nhds (((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
        ((domRoot x ^ s - 1) / (domRoot x ^ s + 1)))) := by
  refine (tendsto_prod_range_one_add_prodArgZ_div_one_sub hx hi hs hdom).congr fun N ↦ ?_
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [add_comm 1 k]

private lemma tendsto_two_mul_add_atTop (c : ℕ) :
    Filter.Tendsto (fun K : ℕ ↦ 2 * K + c) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun K hK ↦ by omega⟩

private lemma tendsto_binetW_add_div_sub_atTop {x : ℝ} (hx : 0 < x) (i : ℕ) {s r : ℕ}
    (hs : 1 ≤ s) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (binetW x i ((s : ℤ) * N + s + r) + binetW x i ((s : ℤ) * N + r)) /
          (binetW x i ((s : ℤ) * N + s + r) - binetW x i ((s : ℤ) * N + r)))
      Filter.atTop (nhds ((domRoot x ^ s + 1) / (domRoot x ^ s - 1))) := by
  have hα := one_lt_domRoot hx
  have hα0 : 0 < domRoot x := domRoot_pos x
  have hp_gt1 : 1 < domRoot x ^ s := one_lt_pow₀ hα (by omega)
  have hratio : Filter.Tendsto
      (fun N : ℕ ↦ binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r))
      Filter.atTop (nhds ((domRoot x ^ s)⁻¹)) := by
    have h := tendsto_binetW_div_binetW_add_atTop hx (i := i) (a := s) hs r (d := (s : ℤ))
    rw [zpow_neg, zpow_natCast] at h
    refine h.congr fun N ↦ ?_
    congr 2; push_cast; ring
  have hden_lim : 1 - (domRoot x ^ s)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hp_gt1]
  have hquot :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add hratio).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio) hden_lim
  have hlim_eq : (1 + (domRoot x ^ s)⁻¹) / (1 - (domRoot x ^ s)⁻¹) =
      (domRoot x ^ s + 1) / (domRoot x ^ s - 1) := by
    have hp_ne : domRoot x ^ s ≠ 0 := pow_ne_zero s hα0.ne'
    have hsub_ne : domRoot x ^ s - 1 ≠ 0 := by linarith
    field_simp [hp_ne, hsub_ne]
  rw [hlim_eq] at hquot
  refine Filter.Tendsto.congr' ?_ hquot
  filter_upwards [hratio (Metric.ball_mem_nhds ((domRoot x ^ s)⁻¹)
    (show 0 < (1 - (domRoot x ^ s)⁻¹) / 2 by
      linarith [inv_lt_one_of_one_lt₀ hp_gt1])),
    Filter.eventually_ge_atTop 1] with N hball hN
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hball
  have hq_lt : binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r) < 1 := by
    linarith [(abs_lt.mp hball).2, inv_lt_one_of_one_lt₀ hp_gt1]
  have hWadd_ne : binetW x i ((s : ℤ) * N + s + r) ≠ 0 := (binetW_pos hx (by nlinarith)).ne'
  have h1mq_ne : 1 - binetW x i ((s : ℤ) * N + r) / binetW x i ((s : ℤ) * N + s + r) ≠ 0 := by
    linarith
  simp only [Pi.div_apply]
  field_simp [hWadd_ne, h1mq_ne]

/-- **Odd-rank partial-product limit for $\eta = -1$ (line 202).** For $x > 0$, $i \in \{1, 2\}$,
$s \ge 1$, and $r \ge 0$, under $W_{i,ls+r}(x) < W_{i,(l+1)s+r}(x)$ for all $l \in \mathbb{N}$,
the odd-rank partial products $N = 2K + 1$ tend to
$A \cdot (\alpha(x)^s + 1) / (\alpha(x)^s - 1)$ as $K \to \infty$, where
$A = (W_{i,s+r}(x) + W_{i,r}(x)) / (W_{i,s+r}(x) - W_{i,r}(x))$. -/
theorem tendsto_prod_Icc_alternating_prodArgZ_odd {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {s r : ℕ} (hs : 1 ≤ s)
    (hdom : ∀ l : ℕ,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    Filter.Tendsto
      (fun K : ℕ ↦
        ∏ m ∈ Finset.Icc 1 (2 * K + 1),
          ((1 + prodArgZ x i (-1) s r m) / (1 - prodArgZ x i (-1) s r m)) ^ ((-1 : ℤ) ^ (m - 1)))
      Filter.atTop
      (nhds (((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
        ((domRoot x ^ s + 1) / (domRoot x ^ s - 1)))) := by
  have hsub :=
    (tendsto_binetW_add_div_sub_atTop hx i (r := r) hs).comp (tendsto_two_mul_add_atTop 1)
  have hlim := hsub.const_mul
    ((binetW x i ((s : ℤ) + r) + binetW x i r) / (binetW x i ((s : ℤ) + r) - binetW x i r))
  refine hlim.congr fun K ↦ ?_
  rw [prod_Icc_one_add_prodArgZ_div_one_sub hx hi (Or.inr rfl) hs (by omega)
    (fun l _ ↦ hdom l)]
  simp only [Function.comp_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add,
    ← sub_eq_add_neg, show 2 * K + 1 - 1 = 2 * K by omega, pow_mul,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, zpow_one]

/-- **Even-rank partial-product limit for $\eta = -1$ (line 202).** For $x > 0$, $i \in \{1, 2\}$,
$s \ge 1$, and $r \ge 0$, under $W_{i,ls+r}(x) < W_{i,(l+1)s+r}(x)$ for all $l \in \mathbb{N}$,
the even-rank partial products $N = 2K + 2$ tend to
$A \cdot (\alpha(x)^s - 1) / (\alpha(x)^s + 1)$ as $K \to \infty$, where
$A = (W_{i,s+r}(x) + W_{i,r}(x)) / (W_{i,s+r}(x) - W_{i,r}(x))$. -/
theorem tendsto_prod_Icc_alternating_prodArgZ_even {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {s r : ℕ} (hs : 1 ≤ s)
    (hdom : ∀ l : ℕ,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    Filter.Tendsto
      (fun K : ℕ ↦
        ∏ m ∈ Finset.Icc 1 (2 * K + 2),
          ((1 + prodArgZ x i (-1) s r m) / (1 - prodArgZ x i (-1) s r m)) ^ ((-1 : ℤ) ^ (m - 1)))
      Filter.atTop
      (nhds (((binetW x i ((s : ℤ) + r) + binetW x i r) /
        (binetW x i ((s : ℤ) + r) - binetW x i r)) *
        ((domRoot x ^ s - 1) / (domRoot x ^ s + 1)))) := by
  have hsub := ((tendsto_binetW_add_div_sub_atTop hx i (r := r) hs).inv₀ (by
    have hα := one_lt_domRoot hx
    have h1 : 1 < domRoot x ^ s := one_lt_pow₀ hα (by omega)
    exact div_ne_zero (by linarith) (by linarith))).comp (tendsto_two_mul_add_atTop 2)
  have hlim := hsub.const_mul
    ((binetW x i ((s : ℤ) + r) + binetW x i r) / (binetW x i ((s : ℤ) + r) - binetW x i r))
  rw [inv_div] at hlim
  refine hlim.congr fun K ↦ ?_
  rw [prod_Icc_one_add_prodArgZ_div_one_sub hx hi (Or.inr rfl) hs (by omega)
    (fun l _ ↦ hdom l)]
  simp only [Function.comp_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    sub_neg_eq_add, ← sub_eq_add_neg, show 2 * K + 2 - 1 = 2 * K + 1 by omega, pow_succ, pow_mul,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul, zpow_neg_one, inv_div]

/-- **Non-convergence of the alternating partial products ($\eta = -1$, line 202).** Because the
odd-rank limit $A(\alpha^s + 1)/(\alpha^s - 1)$ and even-rank limit $A(\alpha^s - 1)/(\alpha^s + 1)$
are distinct, the sequence of partial products for $\eta = -1$ has no limit as $N \to \infty$. -/
theorem not_tendsto_prod_Icc_alternating_prodArgZ {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {s r : ℕ} (hs : 1 ≤ s)
    (hdom : ∀ l : ℕ,
      binetW x i ((l : ℤ) * s + r) < binetW x i (((l + 1 : ℕ) : ℤ) * s + r)) :
    ¬∃ L : ℝ, Filter.Tendsto
      (fun N : ℕ ↦
        ∏ m ∈ Finset.Icc 1 N,
          ((1 + prodArgZ x i (-1) s r m) / (1 - prodArgZ x i (-1) s r m)) ^ ((-1 : ℤ) ^ (m - 1)))
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hodd := hL.comp (tendsto_two_mul_add_atTop 1)
  have heven := hL.comp (tendsto_two_mul_add_atTop 2)
  have h1 := tendsto_nhds_unique hodd (tendsto_prod_Icc_alternating_prodArgZ_odd hx hi hs hdom)
  have h2 := tendsto_nhds_unique heven (tendsto_prod_Icc_alternating_prodArgZ_even hx hi hs hdom)
  have hα := one_lt_domRoot hx
  have hp : 1 < domRoot x ^ s := one_lt_pow₀ hα (by omega)
  have hlt0 : binetW x i r < binetW x i ((s : ℤ) + r) := by
    have h := hdom 0; convert h using 3 <;> (push_cast; ring)
  have hr_nonneg : 0 ≤ binetW x i r := binetW_nonneg_of_nat_index hx hi r
  have hsr_pos : 0 < binetW x i ((s : ℤ) + r) := binetW_pos hx (by nlinarith)
  have hA_ne : (binetW x i ((s : ℤ) + r) + binetW x i r) /
      (binetW x i ((s : ℤ) + r) - binetW x i r) ≠ 0 :=
    div_ne_zero (by linarith) (by linarith)
  have hdiff_ne : (domRoot x ^ s + 1) / (domRoot x ^ s - 1) ≠
      (domRoot x ^ s - 1) / (domRoot x ^ s + 1) := by
    intro heq
    have hmul := (div_eq_div_iff (by linarith) (by linarith)).mp heq
    nlinarith
  exact hdiff_ne (mul_left_cancel₀ hA_ne (h1.symm.trans h2))

end Papers.arxiv_2610_24667
