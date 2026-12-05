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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Term Inverse Tangent Identities and Telescoping Lucas Series

This module formalizes Sections 3 and 4 of Belbachir (`arXiv:2610.24667`) on top of
`Papers.arxiv_2610_24667.Preliminaries`: the unified two-term identities
`invTrig_binetW_sub_add` and `invTrig_binetW_quot_sub`, their explicit reduced forms and circular
unconditional versions, admissibility for $x \ge 1$, the telescoping/alternating series theorem
`hasSum_invTrig_seriesArgT3_from` and its starting-index characterization `startIndexT3`, the
$\pi/4$ and $\log\alpha$ series, the hyperbolic $\tau = 1$ specialization, and the explicit finite
remainder formula, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_24667.invTrig_binetW_sub_add`, `arctan_binetW_sub_add`,
  `invTrig_binetW_sub_add_of_eq_neg_one_pow`, `invTrig_binetW_sub_add_of_eq_neg_neg_one_pow`,
  `binetW_one_lt_binetW_sub_of_one_le`: Section 3 first two-term identity, explicit forms,
  unconditional circular branch, and $x \ge 1$ hyperbolic admissibility.
* `Papers.arxiv_2610_24667.invTrig_binetW_quot_sub`, `arctan_binetW_quot_sub`,
  `invTrig_binetW_quot_sub_of_eq_neg_one_pow`, `invTrig_binetW_quot_sub_of_eq_neg_neg_one_pow`,
  `binetW_sub_lt_binetW_lt_add_of_one_le`: Section 3 second two-term identity, explicit
  denominators, unconditional circular branch, and $x \ge 1$ admissibility.
* `Papers.arxiv_2610_24667.seriesArgT3`, `abs_seriesArgT3_lt_one`,
  `sum_range_invTrig_seriesArgT3_from`, `hasSum_invTrig_seriesArgT3_from`,
  `tsum_invTrig_seriesArgT3_from`, `hasSum_invTrig_seriesArgT3`, `tsum_invTrig_seriesArgT3`:
  general telescoping/alternating series of Section 4.
* `Papers.arxiv_2610_24667.forall_abs_seriesArgT3_lt_one_iff`, `startIndexT3`,
  `startIndexT3_eq_if_of_one_le`: exact admissibility equivalence and starting-index rule.
* `Papers.arxiv_2610_24667.hasSum_arctan_genFib_even_sq_mul_genLucas`,
  `hasSum_alternating_arctan_genFib_odd_sq_mul_genLucas`,
  `hasSum_artanh_sqrtDisc_cube_mul_genFib`, and the $\tau = 1$ and finite-remainder formulas.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 2/3 admissibility (`x ≥ 1`,
  line 74): `binetW_one_lt_binetW_sub_of_one_le`, `binetW_sub_lt_binetW_lt_add_of_one_le`.
* `Trig1_arxiv_final.tex`, Section 3:
  * Theorem `\label{T1}` & `\label{T1explicit}`: `invTrig_binetW_sub_add`, `arctan_binetW_sub_add`,
    `invTrig_binetW_sub_add_of_eq_neg_one_pow`, `invTrig_binetW_sub_add_of_eq_neg_neg_one_pow`.
  * Theorem `\label{T2}` & denominator forms (line 116): `invTrig_binetW_quot_sub`,
    `arctan_binetW_quot_sub`, `invTrig_binetW_quot_sub_of_eq_neg_one_pow`,
    `invTrig_binetW_quot_sub_of_eq_neg_neg_one_pow`.
* `Trig1_arxiv_final.tex`, Section 4:
  * Theorem `\label{T3}`: `seriesArgT3`, `abs_seriesArgT3_lt_one`,
    `sum_range_invTrig_seriesArgT3_from`, `hasSum_invTrig_seriesArgT3_from`,
    `tsum_invTrig_seriesArgT3_from`, `hasSum_invTrig_seriesArgT3`, `tsum_invTrig_seriesArgT3`,
    `forall_abs_seriesArgT3_lt_one_iff`, `startIndexT3`, `startIndexT3_eq_if_of_one_le`.
  * Line 138 evaluations, Corollary `\label{C-pi}`,
    $\tau = 1$ example (line 154), and explicit remainder (line 156).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Sign Arithmetic and First Two-Term Identity -/

private lemma cast_neg_one_pow_natAbs (m : ℤ) :
    (((-1 : ℤ) ^ m.natAbs : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
  rcases Int.even_or_odd m with hm | hm
  · have h1 : m.negOnePow = 1 := Int.negOnePow_even m hm
    rw [← Int.coe_negOnePow ℤ m, h1, hm.neg_one_zpow]; norm_num
  · have h1 : m.negOnePow = -1 := Int.negOnePow_odd m hm
    rw [← Int.coe_negOnePow ℤ m, h1, hm.neg_one_zpow]; norm_num

private lemma neg_one_pow_natAbs_eq_or (m : ℤ) :
    (-1 : ℤ) ^ m.natAbs = 1 ∨ (-1 : ℤ) ^ m.natAbs = -1 := by
  rcases Nat.even_or_odd m.natAbs with he | ho
  · exact Or.inl he.neg_one_pow
  · exact Or.inr ho.neg_one_pow

private lemma sign_mul_eq_one_or_neg_one {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma binetW_one_lt_binetW_two_succ {x : ℝ} (hx : 0 < x) {k : ℤ} (hk : 1 ≤ k) :
    binetW x 1 k < binetW x 2 (k + 1) := by
  have h0 : 0 < domRoot x := domRoot_pos x
  have h1 : 1 < domRoot x := one_lt_domRoot hx
  have hsub : binetW x 2 (k + 1) - binetW x 1 k =
      ((domRoot x - 1) * (domRoot x ^ (2 * k + 1) + (-1 : ℝ) ^ k)) / domRoot x ^ (k + 1) := by
    rw [binetW_def, binetW_def]
    have hp1 : domRoot x ^ (k + 1) = domRoot x ^ k * domRoot x := zpow_add_one₀ h0.ne' k
    have hp2 : domRoot x ^ (-(k + 1)) = (domRoot x ^ k * domRoot x)⁻¹ := by rw [zpow_neg, hp1]
    have hp3 : domRoot x ^ (-k) = (domRoot x ^ k)⁻¹ := zpow_neg _ _
    have hs1 : (-1 : ℝ) ^ ((2 : ℕ) + (k + 1)) = -((-1 : ℝ) ^ k) := by
      rw [Nat.cast_ofNat, show (2 : ℤ) + (k + 1) = k + 3 by ring, zpow_add₀ (by norm_num)]
      norm_num
    have hs2 : (-1 : ℝ) ^ ((1 : ℕ) + k) = -((-1 : ℝ) ^ k) := by
      rw [Nat.cast_one, show (1 : ℤ) + k = k + 1 by ring, zpow_add_one₀ (by norm_num)]
      ring
    have hp4 : domRoot x ^ (2 * k + 1) = (domRoot x ^ k) ^ 2 * domRoot x := by
      rw [show 2 * k + 1 = (k + k) + 1 by ring, zpow_add_one₀ h0.ne', zpow_add₀ h0.ne', sq]
    rw [hp1, hp2, hp3, hs1, hs2, hp4]
    have hkn0 : domRoot x ^ k ≠ 0 := zpow_ne_zero k h0.ne'
    field_simp [hkn0, h0.ne']
    ring
  have hnum : 0 < (domRoot x - 1) * (domRoot x ^ (2 * k + 1) + (-1 : ℝ) ^ k) := by
    refine mul_pos (sub_pos.mpr h1) ?_
    have hpow : 1 < domRoot x ^ (2 * k + 1) := one_lt_zpow₀ h1 (by omega)
    have hs : -1 ≤ (-1 : ℝ) ^ k := by
      rcases Int.even_or_odd k with he | ho
      · rw [he.neg_one_zpow]; norm_num
      · rw [ho.neg_one_zpow]
    linarith
  have hden : 0 < domRoot x ^ (k + 1) := zpow_pos h0 (k + 1)
  linarith [div_pos hnum hden]

private lemma binetW_one_lt_binetW_two_plus {x : ℝ} (hx : 0 < x) {i : ℕ} {n k : ℤ}
    (hk : 1 ≤ k) (hkn : k < n) (hlt : binetW x 1 k < binetW x i (n - k)) :
    binetW x 1 k < binetW x i (n + k) := by
  have hpar : Even ((n + k) - (n - k)) := ⟨k, by ring⟩
  exact hlt.trans (binetW_lt_binetW_of_same_parity hx (by omega) (by omega) hpar)

private lemma sign_eq_of_T1_theta {i : ℕ} {η : ℤ} (n k : ℤ)
    (hθ : ((-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η : ℤ) = 1) :
    (η : ℝ) * (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (i : ℤ) = -1 := by
  have hc : (-1 : ℝ) ^ (n - k + (i : ℤ) - 1) * (η : ℝ) = 1 := by
    rw [← cast_neg_one_pow_natAbs]; exact_mod_cast hθ
  have hpow : (-1 : ℝ) ^ (n - k + (i : ℤ) - 1) =
      -((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ (i : ℤ)) := by
    rw [show n - k + (i : ℤ) - 1 = (n - k) + (i : ℤ) + (-1 : ℤ) by ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    norm_num
  rw [hpow] at hc
  linarith

private lemma admissibleAdd_T1 {x : ℝ} (hx : 0 < x) {i : ℕ} {η : ℤ}
    {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hdom : (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 k < binetW x i (n - k)) :
    AdmissibleAdd ((-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η) η
      (binetW x 1 k / binetW x i (n - k)) (binetW x 1 k / binetW x i (n + k)) := by
  have hW1_pos : 0 < binetW x 1 k := binetW_pos hx hk
  have hWsub_pos : 0 < binetW x i (n - k) := binetW_pos hx (by omega)
  have hWadd_pos : 0 < binetW x i (n + k) := binetW_pos hx (by omega)
  have hWin_pos : 0 < binetW x i n := binetW_pos hx (by omega)
  have ha_pos : 0 < binetW x 1 k / binetW x i (n - k) := div_pos hW1_pos hWsub_pos
  have hb_pos : 0 < binetW x 1 k / binetW x i (n + k) := div_pos hW1_pos hWadd_pos
  have hab_pos :
      0 < (binetW x 1 k / binetW x i (n - k)) * (binetW x 1 k / binetW x i (n + k)) :=
    mul_pos ha_pos hb_pos
  rw [admissibleAdd_iff]
  refine ⟨fun hθ1 ↦ ⟨fun _ ↦ by linarith, fun hηneg ↦ ?_⟩, fun hθneg ↦ ?_⟩
  · have hsign := sign_eq_of_T1_theta n k hθ1
    rw [hηneg, Int.cast_neg, Int.cast_one] at hsign
    have hprod_pos : (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (n - k) = 1 := by linarith
    rw [div_mul_div_comm, div_lt_one (mul_pos hWsub_pos hWadd_pos), ← sq,
      mul_comm (binetW x i (n - k)), binetW_add_mul_sub, hprod_pos, one_mul]
    linarith [sq_pos_of_pos hWin_pos]
  · have h1 := hdom hθneg
    have h2 := binetW_one_lt_binetW_two_plus hx hk hkn h1
    refine ⟨?_, ?_⟩
    · rwa [abs_of_pos ha_pos, div_lt_one hWsub_pos]
    · rwa [abs_of_pos hb_pos, div_lt_one hWadd_pos]

/-- **First unified two-term identity.** For $x > 0$, $i \in \{1, 2\}$, $\eta \in \{1, -1\}$, and
integers $n > k \ge 1$, setting $\theta = (-1)^{n-k+i-1}\eta$, under the hyperbolic domain condition
$W_{1,k}(x) < W_{i,n-k}(x)$ when $\theta = -1$,
$T_\theta(W_{1,k}(x) / W_{i,n-k}(x)) - \eta\,T_\theta(W_{1,k}(x) / W_{i,n+k}(x)) =
T_\theta(W_{1,k}(x)(W_{i,n+k}(x) - \eta W_{i,n-k}(x)) / W_{i,n}(x)^2)$. -/
theorem invTrig_binetW_sub_add {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hdom : (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 k < binetW x i (n - k)) :
    let θ : ℤ := (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η
    invTrig θ (binetW x 1 k / binetW x i (n - k)) -
        (η : ℝ) * invTrig θ (binetW x 1 k / binetW x i (n + k)) =
      invTrig θ (binetW x 1 k * (binetW x i (n + k) - (η : ℝ) * binetW x i (n - k)) /
        binetW x i n ^ 2) := by
  intro θ
  have _ := hi
  have hθ : θ = 1 ∨ θ = -1 :=
    sign_mul_eq_one_or_neg_one (neg_one_pow_natAbs_eq_or _) hη
  have hadm := admissibleAdd_T1 hx hk hkn hdom
  rw [invTrig_sub_mul_eq hθ hη hadm]
  congr 1
  have hWsub_ne : binetW x i (n - k) ≠ 0 := (binetW_pos hx (by omega)).ne'
  have hWadd_ne : binetW x i (n + k) ≠ 0 := (binetW_pos hx (by omega)).ne'
  have hWin_ne : binetW x i n ≠ 0 := (binetW_pos hx (by omega)).ne'
  have hηθ : (η : ℝ) * (θ : ℝ) = -((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (n - k)) := by
    have hη2 : (η : ℝ) * (η : ℝ) = 1 := by rcases hη with rfl | rfl <;> norm_num
    have hpow : (-1 : ℝ) ^ (n - k + (i : ℤ) - 1) =
        -((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (n - k)) := by
      rw [show n - k + (i : ℤ) - 1 = (n - k) + (i : ℤ) + (-1 : ℤ) by ring,
        zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
      norm_num; ring
    dsimp only [θ]
    rw [Int.cast_mul, cast_neg_one_pow_natAbs, hpow]
    linear_combination -((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (n - k)) * hη2
  have hden : binetW x i (n - k) * binetW x i (n + k) +
      (η : ℝ) * (θ : ℝ) * binetW x 1 k ^ 2 = binetW x i n ^ 2 := by
    rw [hηθ, mul_comm (binetW x i (n - k)), binetW_add_mul_sub]
    ring
  have hden' : 1 + (η : ℝ) * (θ : ℝ) * (binetW x 1 k / binetW x i (n - k)) *
      (binetW x 1 k / binetW x i (n + k)) =
      binetW x i n ^ 2 / (binetW x i (n - k) * binetW x i (n + k)) := by
    rw [← hden]
    field_simp [hWsub_ne, hWadd_ne]
  rw [hden']
  field_simp [hWsub_ne, hWadd_ne, hWin_ne]

/-- **Unconditional circular specialization of `invTrig_binetW_sub_add`.** When
$(-1)^{n-k+i-1}\eta = 1$, for all $x > 0$ and all integers $n > k \ge 1$ with no extra domain
hypothesis, $\arctan(W_{1,k}(x)/W_{i,n-k}(x)) - \eta\,\arctan(W_{1,k}(x)/W_{i,n+k}(x)) =
\arctan(W_{1,k}(x)(W_{i,n+k}(x) - \eta W_{i,n-k}(x))/W_{i,n}(x)^2)$. -/
theorem arctan_binetW_sub_add {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hθ : (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η = 1) :
    Real.arctan (binetW x 1 k / binetW x i (n - k)) -
        (η : ℝ) * Real.arctan (binetW x 1 k / binetW x i (n + k)) =
      Real.arctan (binetW x 1 k * (binetW x i (n + k) - (η : ℝ) * binetW x i (n - k)) /
        binetW x i n ^ 2) := by
  have h := invTrig_binetW_sub_add hx hi hη hk hkn (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rwa [hθ, invTrig_one, invTrig_one, invTrig_one] at h

/-- **Explicit first branch of `invTrig_binetW_sub_add`.** When $\eta = (-1)^k$, the right-hand
side simplifies to $T_\theta(W_{1,k}(x)^2 W_{3-i,n}(x) / W_{i,n}(x)^2)$. -/
theorem invTrig_binetW_sub_add_of_eq_neg_one_pow {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {η : ℤ} (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hpar : (η : ℝ) = (-1 : ℝ) ^ k)
    (hdom : (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 k < binetW x i (n - k)) :
    let θ : ℤ := (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η
    invTrig θ (binetW x 1 k / binetW x i (n - k)) -
        (η : ℝ) * invTrig θ (binetW x 1 k / binetW x i (n + k)) =
      invTrig θ (binetW x 1 k ^ 2 * binetW x (3 - i) n / binetW x i n ^ 2) := by
  have h := invTrig_binetW_sub_add hx hi hη hk hkn hdom
  rwa [binetW_add_sub_of_eq_neg_one_pow x hi n k hpar,
    show binetW x 1 k * (binetW x (3 - i) n * binetW x 1 k) =
      binetW x 1 k ^ 2 * binetW x (3 - i) n by ring] at h

/-- **Explicit second branch of `invTrig_binetW_sub_add`.** When $\eta = -(-1)^k$, the right-hand
side equals both $T_\theta(W_{1,k}(x) W_{2,k}(x) / W_{i,n}(x))$ and
$T_\theta(W_{1,2k}(x) / W_{i,n}(x))$. -/
theorem invTrig_binetW_sub_add_of_eq_neg_neg_one_pow {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {η : ℤ} (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hpar : (η : ℝ) = -((-1 : ℝ) ^ k))
    (hdom : (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 k < binetW x i (n - k)) :
    let θ : ℤ := (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η
    invTrig θ (binetW x 1 k / binetW x i (n - k)) -
        (η : ℝ) * invTrig θ (binetW x 1 k / binetW x i (n + k)) =
      invTrig θ (binetW x 1 k * binetW x 2 k / binetW x i n) ∧
    invTrig θ (binetW x 1 k / binetW x i (n - k)) -
        (η : ℝ) * invTrig θ (binetW x 1 k / binetW x i (n + k)) =
      invTrig θ (binetW x 1 (2 * k) / binetW x i n) := by
  have h := invTrig_binetW_sub_add hx hi hη hk hkn hdom
  have hWin_ne : binetW x i n ≠ 0 := (binetW_pos hx (by omega)).ne'
  rw [binetW_add_sub_of_eq_neg_neg_one_pow x i n k hpar] at h
  have hsimp : binetW x 1 k * (binetW x i n * binetW x 2 k) / binetW x i n ^ 2 =
      binetW x 1 k * binetW x 2 k / binetW x i n := by
    field_simp [hWin_ne]
  rw [hsimp] at h
  refine ⟨h, ?_⟩
  rwa [binetW_one_mul_two] at h

/-- **Admissibility of the first two-term hyperbolic branch for $x \ge 1$.** When $x \ge 1$,
$i \in \{1, 2\}$, $\eta \in \{1, -1\}$, $1 \le k$, $2k < n$, $(-1)^{n-k+i-1}\eta = -1$, and
$\neg(x = 1 \wedge k = 1 \wedge n = 3)$, one has $W_{1,k}(x) < W_{i,n-k}(x)$. -/
theorem binetW_one_lt_binetW_sub_of_one_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (h2kn : 2 * k < n)
    (hθ : (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs * η = -1)
    (hne : ¬(x = 1 ∧ k = 1 ∧ n = 3)) :
    binetW x 1 k < binetW x i (n - k) := by
  have _ := hη; have _ := hθ
  have hkn : k < n - k := by omega
  rcases hi with rfl | rfl
  · refine binetW_lt_binetW_of_one_le hx (Or.inl rfl) hk hkn ?_
    rintro ⟨hx1, _, hk1, hn3⟩
    exact hne ⟨hx1, hk1, by omega⟩
  · have hlt : binetW x 1 k < binetW x 2 (k + 1) :=
      binetW_one_lt_binetW_two_succ (by linarith) hk
    have hle : binetW x 2 (k + 1) ≤ binetW x 2 (n - k) :=
      binetW_mono_of_one_le hx (Or.inr rfl) (by omega) (by omega)
    exact lt_of_lt_of_le hlt hle

/-! ### Part 2: Second Two-Term Identity (Theorem 3.2) -/

private lemma admissibleAdd_T2 {x : ℝ} (hx : 0 < x) {i : ℕ} {θ η : ℤ}
    (hθ : θ = 1 ∨ θ = -1) (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hdom : θ = -1 → binetW x i (n - k) < binetW x i n ∧ binetW x i n < binetW x i (n + k)) :
    AdmissibleAdd θ η (binetW x i (n - k) / binetW x i n)
      (binetW x i n / binetW x i (n + k)) := by
  have _ := hθ; have _ := hη
  have hWsub_pos : 0 < binetW x i (n - k) := binetW_pos hx (by omega)
  have hWin_pos : 0 < binetW x i n := binetW_pos hx (by omega)
  have hWadd_pos : 0 < binetW x i (n + k) := binetW_pos hx (by omega)
  have ha_pos : 0 < binetW x i (n - k) / binetW x i n := div_pos hWsub_pos hWin_pos
  have hb_pos : 0 < binetW x i n / binetW x i (n + k) := div_pos hWin_pos hWadd_pos
  have hab_pos :
      0 < (binetW x i (n - k) / binetW x i n) * (binetW x i n / binetW x i (n + k)) :=
    mul_pos ha_pos hb_pos
  have hprod_lt_one :
      (binetW x i (n - k) / binetW x i n) * (binetW x i n / binetW x i (n + k)) < 1 := by
    have hsub_lt_add : binetW x i (n - k) < binetW x i (n + k) :=
      binetW_lt_binetW_of_same_parity hx (by omega) (by omega) ⟨k, by ring⟩
    rw [div_mul_div_cancel₀ hWin_pos.ne', div_lt_one hWadd_pos]
    exact hsub_lt_add
  rw [admissibleAdd_iff]
  refine ⟨fun _ ↦ ⟨fun _ ↦ by linarith, fun _ ↦ hprod_lt_one⟩, fun hθneg ↦ ?_⟩
  rcases hdom hθneg with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rwa [abs_of_pos ha_pos, div_lt_one hWin_pos]
  · rwa [abs_of_pos hb_pos, div_lt_one hWadd_pos]

/-- **Second unified two-term identity.** For $x > 0$, $i \in \{1, 2\}$,
$\theta, \eta \in \{1, -1\}$, and integers $n > k \ge 1$, under the hyperbolic domain condition
$W_{i,n-k}(x) < W_{i,n}(x) < W_{i,n+k}(x)$ when $\theta = -1$,
$T_\theta(W_{i,n-k}(x) / W_{i,n}(x)) - \eta\,T_\theta(W_{i,n}(x) / W_{i,n+k}(x)) =
T_\theta(((1 - \eta)W_{i,n}(x)^2 + (-1)^{n-k+i} W_{1,k}(x)^2) /
(W_{i,n}(x)(W_{i,n+k}(x) + \theta\eta W_{i,n-k}(x))))$. -/
theorem invTrig_binetW_quot_sub {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1) (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hdom : θ = -1 →
      binetW x i (n - k) < binetW x i n ∧ binetW x i n < binetW x i (n + k)) :
    invTrig θ (binetW x i (n - k) / binetW x i n) -
        (η : ℝ) * invTrig θ (binetW x i n / binetW x i (n + k)) =
      invTrig θ (((1 - (η : ℝ)) * binetW x i n ^ 2 + (-1 : ℝ) ^ (n - k + (i : ℤ)) *
        binetW x 1 k ^ 2) / (binetW x i n *
          (binetW x i (n + k) + (θ : ℝ) * (η : ℝ) * binetW x i (n - k)))) := by
  have _ := hi
  have hadm := admissibleAdd_T2 hx hθ hη hk hkn hdom
  rw [invTrig_sub_mul_eq hθ hη hadm]
  congr 1
  have hWin_ne : binetW x i n ≠ 0 := (binetW_pos hx (by omega)).ne'
  have hWadd_ne : binetW x i (n + k) ≠ 0 := (binetW_pos hx (by omega)).ne'
  have hsub_lt_add : binetW x i (n - k) < binetW x i (n + k) :=
    binetW_lt_binetW_of_same_parity hx (by omega) (by omega) ⟨k, by ring⟩
  have hWsub_pos : 0 < binetW x i (n - k) := binetW_pos hx (by omega)
  have hden2 : binetW x i (n + k) + (θ : ℝ) * (η : ℝ) * binetW x i (n - k) ≠ 0 := by
    rcases hθ with rfl | rfl <;> rcases hη with rfl | rfl <;> norm_num <;> linarith
  have hcat : binetW x i (n - k) * binetW x i (n + k) - (η : ℝ) * binetW x i n ^ 2 =
      (1 - (η : ℝ)) * binetW x i n ^ 2 + (-1 : ℝ) ^ (n - k + (i : ℤ)) * binetW x 1 k ^ 2 := by
    rw [mul_comm (binetW x i (n - k)), binetW_add_mul_sub, zpow_add₀ (by norm_num)]
    ring
  rw [← hcat]
  field_simp [hWin_ne, hWadd_ne, hden2]

/-- **Unconditional circular specialization of `invTrig_binetW_quot_sub`.** For all $x > 0$,
$i \in \{1, 2\}$, $\eta \in \{1, -1\}$, and integers $n > k \ge 1$ with no domain hypothesis,
$\arctan(W_{i,n-k}(x)/W_{i,n}(x)) - \eta\,\arctan(W_{i,n}(x)/W_{i,n+k}(x)) =
\arctan(((1 - \eta) W_{i,n}(x)^2 + (-1)^{n-k+i} W_{1,k}(x)^2) /
(W_{i,n}(x)(W_{i,n+k}(x) + \eta W_{i,n-k}(x))))$. -/
theorem arctan_binetW_quot_sub {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n) :
    Real.arctan (binetW x i (n - k) / binetW x i n) -
        (η : ℝ) * Real.arctan (binetW x i n / binetW x i (n + k)) =
      Real.arctan (((1 - (η : ℝ)) * binetW x i n ^ 2 + (-1 : ℝ) ^ (n - k + (i : ℤ)) *
        binetW x 1 k ^ 2) / (binetW x i n * (binetW x i (n + k) +
          (η : ℝ) * binetW x i (n - k)))) := by
  have h := invTrig_binetW_quot_sub hx hi (Or.inl rfl) hη hk hkn (fun h1 ↦ by omega)
  simpa only [invTrig_one, Int.cast_one, one_mul] using h

/-- **Explicit first denominator form of `invTrig_binetW_quot_sub`.** When $\theta\eta = (-1)^k$,
the denominator factor $W_{i,n}(x)(W_{i,n+k}(x) + \theta\eta W_{i,n-k}(x))$ simplifies to
$W_{i,n}(x)^2 W_{2,k}(x)$. -/
theorem invTrig_binetW_quot_sub_of_eq_neg_one_pow {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1) (hη : η = 1 ∨ η = -1)
    {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hpar : ((θ * η : ℤ) : ℝ) = (-1 : ℝ) ^ k)
    (hdom : θ = -1 → binetW x i (n - k) < binetW x i n ∧ binetW x i n < binetW x i (n + k)) :
    invTrig θ (binetW x i (n - k) / binetW x i n) -
        (η : ℝ) * invTrig θ (binetW x i n / binetW x i (n + k)) =
      invTrig θ (((1 - (η : ℝ)) * binetW x i n ^ 2 + (-1 : ℝ) ^ (n - k + (i : ℤ)) *
        binetW x 1 k ^ 2) / (binetW x i n ^ 2 * binetW x 2 k)) := by
  have h := invTrig_binetW_quot_sub hx hi hθ hη hk hkn hdom
  have hadd := binetW_add_sub_of_eq_neg_neg_one_pow x i (η := -(θ * η)) n k
    (by push_cast at hpar ⊢; linarith)
  have heq : binetW x i (n + k) + (θ : ℝ) * (η : ℝ) * binetW x i (n - k) =
      binetW x i n * binetW x 2 k := by
    push_cast at hadd; linarith
  rw [heq, show binetW x i n * (binetW x i n * binetW x 2 k) =
    binetW x i n ^ 2 * binetW x 2 k by ring] at h
  exact h

/-- **Explicit second denominator form of `invTrig_binetW_quot_sub`.** When $\theta\eta = -(-1)^k$,
the denominator factor $W_{i,n}(x)(W_{i,n+k}(x) + \theta\eta W_{i,n-k}(x))$ simplifies to
$W_{i,n}(x) W_{3-i,n}(x) W_{1,k}(x)$. -/
theorem invTrig_binetW_quot_sub_of_eq_neg_neg_one_pow {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1) (hη : η = 1 ∨ η = -1)
    {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hpar : ((θ * η : ℤ) : ℝ) = -((-1 : ℝ) ^ k))
    (hdom : θ = -1 → binetW x i (n - k) < binetW x i n ∧ binetW x i n < binetW x i (n + k)) :
    invTrig θ (binetW x i (n - k) / binetW x i n) -
        (η : ℝ) * invTrig θ (binetW x i n / binetW x i (n + k)) =
      invTrig θ (((1 - (η : ℝ)) * binetW x i n ^ 2 + (-1 : ℝ) ^ (n - k + (i : ℤ)) *
        binetW x 1 k ^ 2) / (binetW x i n * binetW x (3 - i) n * binetW x 1 k)) := by
  have h := invTrig_binetW_quot_sub hx hi hθ hη hk hkn hdom
  have hadd := binetW_add_sub_of_eq_neg_one_pow x hi (η := -(θ * η)) n k
    (by push_cast at hpar ⊢; linarith)
  have heq : binetW x i (n + k) + (θ : ℝ) * (η : ℝ) * binetW x i (n - k) =
      binetW x (3 - i) n * binetW x 1 k := by
    push_cast at hadd; linarith
  rw [heq, ← mul_assoc] at h
  exact h

private lemma binetW_sub_lt_binetW_lt_add_helper {x : ℝ} (hx : 1 ≤ x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hne : ¬(x = 1 ∧ i = 1 ∧ k = 1 ∧ n = 2)) :
    binetW x i (n - k) < binetW x i n ∧ binetW x i n < binetW x i (n + k) := by
  refine ⟨?_, ?_⟩
  · refine binetW_lt_binetW_of_one_le hx hi (by omega) (by omega) ?_
    rintro ⟨hx1, hi1, hsub, hn2⟩
    exact hne ⟨hx1, hi1, by omega, hn2⟩
  · refine binetW_lt_binetW_of_one_le hx hi (by omega) (by omega) ?_
    rintro ⟨hx1, hi1, hn1, _⟩
    omega

/-- **Admissibility of the second two-term hyperbolic branch for $x \ge 1$.** When $x \ge 1$,
$i \in \{1, 2\}$, $1 \le k < n$, and $\neg(x = 1 \wedge i = 1 \wedge k = 1 \wedge n = 2)$,
one has $W_{i,n-k}(x) < W_{i,n}(x) < W_{i,n+k}(x)$. -/
theorem binetW_sub_lt_binetW_lt_add_of_one_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n) (hne : ¬(x = 1 ∧ i = 1 ∧ k = 1 ∧ n = 2)) :
    binetW x i (n - k) < binetW x i n ∧ binetW x i n < binetW x i (n + k) :=
  binetW_sub_lt_binetW_lt_add_helper hx hi hk hkn hne

/-! ### Part 3: General Telescoping and Alternating Series (Theorem 4.1) -/

/-- The $m$-th series argument
$W_{1,s}(x)(W_{i,(2m+1)s+r}(x) - \eta W_{i,(2m-1)s+r}(x)) / W_{i,2sm+r}(x)^2$
along the arithmetic progression $n = 2sm + r$, written in integer-index form. -/
@[expose] noncomputable def seriesArgT3 (x : ℝ) (i : ℕ) (η : ℤ) (s r m : ℕ) : ℝ :=
  binetW x 1 s *
    (binetW x i ((2 * (m : ℤ) + 1) * s + r) - (η : ℝ) * binetW x i ((2 * (m : ℤ) - 1) * s + r)) /
    binetW x i (2 * (s : ℤ) * m + r) ^ 2

/-- Definitional unfolding of `seriesArgT3`. -/
theorem seriesArgT3_def (x : ℝ) (i : ℕ) (η : ℤ) (s r m : ℕ) :
    seriesArgT3 x i η s r m = binetW x 1 s *
      (binetW x i ((2 * (m : ℤ) + 1) * s + r) -
        (η : ℝ) * binetW x i ((2 * (m : ℤ) - 1) * s + r)) /
      binetW x i (2 * (s : ℤ) * m + r) ^ 2 := rfl

private lemma parity_shift_sign {s r m : ℕ} {i : ℕ} :
    (-1 : ℤ) ^ ((2 * (s : ℤ) * m + r) - s + (i : ℤ) - 1).natAbs =
      (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs := by
  have hev : Even (((2 * (s : ℤ) * m + r) - s + (i : ℤ) - 1) - ((s : ℤ) + r + (i : ℤ) - 1)) :=
    ⟨(m - 1) * s, by ring⟩
  rw [← Int.coe_negOnePow ℤ _, ← Int.coe_negOnePow ℤ _, (Int.negOnePow_eq_iff _ _).mpr hev]

private lemma binetW_lt_step_from {x : ℝ} (hx : 0 < x) {i : ℕ} {s r m₀ m : ℕ}
    (hs : 1 ≤ s) (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (hlt : binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :
    binetW x 1 s < binetW x i ((2 * (m : ℤ) - 1) * s + r) := by
  rcases eq_or_lt_of_le hm with rfl | hltm
  · exact hlt
  · have hpos : 0 ≤ (2 * (m₀ : ℤ) - 1) * (s : ℤ) + r := by nlinarith
    have hpar : Even (((2 * (m : ℤ) - 1) * s + r) - ((2 * (m₀ : ℤ) - 1) * s + r)) :=
      ⟨((m : ℤ) - m₀) * s, by ring⟩
    refine hlt.trans (binetW_lt_binetW_of_same_parity hx hpos ?_ hpar)
    nlinarith

private lemma seriesArgT3_one_sub_sq {x : ℝ} (hx : 0 < x) {i : ℕ} {η : ℤ} (hη : η = 1 ∨ η = -1)
    {s r m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1) :
    let a : ℝ := binetW x 1 s / binetW x i ((2 * (m : ℤ) - 1) * s + r)
    let b : ℝ := binetW x 1 s / binetW x i ((2 * (m : ℤ) + 1) * s + r)
    1 - seriesArgT3 x i η s r m ^ 2 =
      (1 - a ^ 2) * (1 - b ^ 2) / (1 - (η : ℝ) * a * b) ^ 2 ∧
    0 < 1 - (η : ℝ) * a * b := by
  intro a b
  have hn1 : (1 : ℤ) ≤ (2 * (m : ℤ) - 1) * s + r := by nlinarith
  have hn2 : (1 : ℤ) ≤ (2 * (m : ℤ) + 1) * s + r := by nlinarith
  have hnm : (1 : ℤ) ≤ 2 * (s : ℤ) * m + r := by nlinarith
  have hW1_pos : 0 < binetW x i ((2 * (m : ℤ) - 1) * s + r) := binetW_pos hx hn1
  have hW2_pos : 0 < binetW x i ((2 * (m : ℤ) + 1) * s + r) := binetW_pos hx hn2
  have hWm_pos : 0 < binetW x i (2 * (s : ℤ) * m + r) := binetW_pos hx hnm
  have hsign : (η : ℝ) * (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (2 * (s : ℤ) * m + r - s) = 1 := by
    have hc : (-1 : ℝ) ^ ((s : ℤ) + r + (i : ℤ) - 1) * (η : ℝ) = -1 := by
      rw [← cast_neg_one_pow_natAbs]; exact_mod_cast hθ
    have hpar : (-1 : ℝ) ^ (2 * (s : ℤ) * m + r - s) = (-1 : ℝ) ^ ((s : ℤ) + r) := by
      have hev : Even ((2 * (s : ℤ) * m + r - s) - ((s : ℤ) + r)) := ⟨(m - 1) * s, by ring⟩
      have hsub := hev.neg_one_zpow (α := ℝ)
      rw [zpow_sub₀ (by norm_num), div_eq_one_iff_eq (zpow_ne_zero _ (by norm_num))] at hsub
      exact hsub
    have hpow : (-1 : ℝ) ^ ((s : ℤ) + r + (i : ℤ) - 1) =
        -((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ ((s : ℤ) + r)) := by
      rw [show (s : ℤ) + r + (i : ℤ) - 1 = ((s : ℤ) + r) + (i : ℤ) + (-1 : ℤ) by ring,
        zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
      norm_num; ring
    rw [hpow] at hc
    rw [hpar]
    linarith
  have hcat := binetW_add_mul_sub x i (2 * (s : ℤ) * m + r) s
  rw [show (2 * (s : ℤ) * m + r) + s = (2 * (m : ℤ) + 1) * s + r by ring,
    show (2 * (s : ℤ) * m + r) - s = (2 * (m : ℤ) - 1) * s + r by ring] at hcat
  have hden_eq : 1 - (η : ℝ) * a * b =
      binetW x i (2 * (s : ℤ) * m + r) ^ 2 /
        (binetW x i ((2 * (m : ℤ) - 1) * s + r) * binetW x i ((2 * (m : ℤ) + 1) * s + r)) := by
    dsimp only [a, b]
    have hden1 : binetW x i ((2 * (m : ℤ) - 1) * s + r) * binetW x i ((2 * (m : ℤ) + 1) * s + r) -
        (η : ℝ) * binetW x 1 s ^ 2 = binetW x i (2 * (s : ℤ) * m + r) ^ 2 := by
      rw [mul_comm (binetW x i ((2 * (m : ℤ) - 1) * s + r)), hcat]
      have hmul : (η : ℝ) = (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (2 * (s : ℤ) * m + r - s) := by
        have h1 : ((-1 : ℝ) ^ (i : ℤ)) ^ 2 = 1 := by
          rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
        have h2 : ((-1 : ℝ) ^ (2 * (s : ℤ) * m + r - s)) ^ 2 = 1 := by
          rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
        calc
          (η : ℝ) = (η : ℝ) * 1 * 1 := by ring
          _ = (η : ℝ) * ((-1 : ℝ) ^ (i : ℤ)) ^ 2 *
                ((-1 : ℝ) ^ (2 * (s : ℤ) * m + r - s)) ^ 2 := by rw [h1, h2]
          _ = ((η : ℝ) * (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (2 * (s : ℤ) * m + r - s)) *
                ((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (2 * (s : ℤ) * m + r - s)) := by ring
          _ = (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (2 * (s : ℤ) * m + r - s) := by
            rw [hsign, one_mul]
      rw [hmul]
      have hidx : (2 * (s : ℤ) * m + r) - s = (2 * (m : ℤ) - 1) * s + r := by ring
      rw [hidx]
      ring
    rw [← hden1]
    field_simp [hW1_pos.ne', hW2_pos.ne']
  have hden_pos : 0 < 1 - (η : ℝ) * a * b := by
    rw [hden_eq]; positivity
  have harg_eq : seriesArgT3 x i η s r m = (a - (η : ℝ) * b) / (1 - (η : ℝ) * a * b) := by
    rw [seriesArgT3_def, hden_eq]
    dsimp only [a, b]
    field_simp [hW1_pos.ne', hW2_pos.ne', hWm_pos.ne']
  refine ⟨?_, hden_pos⟩
  rw [harg_eq]
  exact one_sub_sq_add_arg hη hden_pos.ne'

/-- **Hyperbolic unit-interval bound for `seriesArgT3`.** When $x > 0$, $i \in \{1, 2\}$,
$\eta \in \{1, -1\}$, $s \ge 1$, $m_0 \ge 1$, $(-1)^{s+r+i-1}\eta = -1$, and
$W_{1,s}(x) < W_{i,(2m_0-1)s+r}(x)$, we have $|\mathrm{seriesArgT3}(x, i, \eta, s, r, m)| < 1$
for every $m \ge m_0$. -/
theorem abs_seriesArgT3_lt_one {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m₀ m : ℕ} (hs : 1 ≤ s) (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1)
    (hdom : binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :
    |seriesArgT3 x i η s r m| < 1 := by
  have _ := hi
  have h1 : binetW x 1 s < binetW x i ((2 * (m : ℤ) - 1) * s + r) :=
    binetW_lt_step_from hx hs hm₀ hm hdom
  have h2 : binetW x 1 s < binetW x i ((2 * (m : ℤ) + 1) * s + r) := by
    have hpar : Even (((2 * (m : ℤ) + 1) * s + r) - ((2 * (m : ℤ) - 1) * s + r)) := ⟨s, by ring⟩
    refine h1.trans (binetW_lt_binetW_of_same_parity hx (by nlinarith) (by nlinarith) hpar)
  have hn1 : 0 < binetW x i ((2 * (m : ℤ) - 1) * s + r) := binetW_pos hx (by nlinarith)
  have hn2 : 0 < binetW x i ((2 * (m : ℤ) + 1) * s + r) := binetW_pos hx (by nlinarith)
  have hW1 : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
  have ha : |binetW x 1 s / binetW x i ((2 * (m : ℤ) - 1) * s + r)| < 1 := by
    rw [abs_of_pos (div_pos hW1 hn1), div_lt_one hn1]; exact h1
  have hb : |binetW x 1 s / binetW x i ((2 * (m : ℤ) + 1) * s + r)| < 1 := by
    rw [abs_of_pos (div_pos hW1 hn2), div_lt_one hn2]; exact h2
  rcases seriesArgT3_one_sub_sq hx hη hs (hm₀.trans hm) hθ with ⟨hsq, _⟩
  have ha2 : 0 < 1 - (binetW x 1 s / binetW x i ((2 * (m : ℤ) - 1) * s + r)) ^ 2 := by
    nlinarith [sq_lt_sq.mpr (show |binetW x 1 s / binetW x i ((2 * (m : ℤ) - 1) * s + r)| < |1|
      by simpa using ha)]
  have hb2 : 0 < 1 - (binetW x 1 s / binetW x i ((2 * (m : ℤ) + 1) * s + r)) ^ 2 := by
    nlinarith [sq_lt_sq.mpr (show |binetW x 1 s / binetW x i ((2 * (m : ℤ) + 1) * s + r)| < |1|
      by simpa using hb)]
  have hpos : 0 < 1 - seriesArgT3 x i η s r m ^ 2 := by rw [hsq]; positivity
  simpa using sq_lt_sq.mp (show seriesArgT3 x i η s r m ^ 2 < 1 ^ 2 by linarith)

private lemma seriesArgT3_step_eq {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m₀ k : ℕ} (hs : 1 ≤ s) (hm₀ : 1 ≤ m₀)
    (hdom : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :
    let θ : ℤ := (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η
    let f : ℕ → ℝ := fun m ↦ invTrig θ (binetW x 1 s / binetW x i ((2 * (m : ℤ) - 1) * s + r))
    invTrig θ (seriesArgT3 x i η s r (k + m₀)) = f (k + m₀) - (η : ℝ) * f (k + m₀ + 1) := by
  intro θ f
  let m := k + m₀
  have hm : m₀ ≤ m := Nat.le_add_left m₀ k
  have hk1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hkn : (s : ℤ) < 2 * (s : ℤ) * m + r := by
    have hm1 : 1 ≤ m := hm₀.trans hm
    nlinarith
  have hpar : (-1 : ℤ) ^ ((2 * (s : ℤ) * m + r) - s + (i : ℤ) - 1).natAbs * η = θ := by
    rw [parity_shift_sign]
  have hidx1 : (2 * (s : ℤ) * m + r) - s = (2 * (m : ℤ) - 1) * s + r := by ring
  have hidx2 : (2 * (s : ℤ) * m + r) + s = (2 * ((k + m₀ + 1 : ℕ) : ℤ) - 1) * s + r := by
    push_cast [m]; ring
  have hidx3 : (2 * (s : ℤ) * m + r) + s = (2 * (m : ℤ) + 1) * s + r := by ring
  have hT1 := invTrig_binetW_sub_add hx hi hη hk1 hkn (fun hneg ↦ by
    rw [hpar] at hneg
    rw [hidx1]
    exact binetW_lt_step_from hx hs hm₀ hm (hdom hneg))
  dsimp only at hT1
  rw [hpar, hidx1, hidx3] at hT1
  have hT2 : invTrig θ (binetW x 1 s / binetW x i ((2 * (m : ℤ) - 1) * s + r)) -
      (η : ℝ) * invTrig θ (binetW x 1 s / binetW x i ((2 * (m : ℤ) + 1) * s + r)) =
      invTrig θ (seriesArgT3 x i η s r (k + m₀)) := by
    rw [seriesArgT3_def]; exact hT1
  rw [← hT2, show (2 * (m : ℤ) + 1) * s + r = (2 * ((k + m₀ + 1 : ℕ) : ℤ) - 1) * s + r by
    rw [← hidx3, hidx2]]

/-- **Finite partial-sum telescoping identity for `seriesArgT3`.** -/
theorem sum_range_invTrig_seriesArgT3_from {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m₀ : ℕ} (hs : 1 ≤ s) (hm₀ : 1 ≤ m₀) (N : ℕ)
    (hdom : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :
    let θ : ℤ := (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η
    ∑ k ∈ Finset.range N, (η : ℝ) ^ (k + m₀ - 1) * invTrig θ (seriesArgT3 x i η s r (k + m₀)) =
      (η : ℝ) ^ (m₀ - 1) * invTrig θ (binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) -
        (η : ℝ) ^ (N + m₀ - 1) *
          invTrig θ (binetW x 1 s / binetW x i ((2 * ((N + m₀ : ℕ) : ℤ) - 1) * s + r)) := by
  intro θ
  let f : ℕ → ℝ := fun m ↦ invTrig θ (binetW x 1 s / binetW x i ((2 * (m : ℤ) - 1) * s + r))
  have hcongr : ∀ k ∈ Finset.range N,
      (η : ℝ) ^ (k + m₀ - 1) * invTrig θ (seriesArgT3 x i η s r (k + m₀)) =
        (η : ℝ) ^ (k + m₀ - 1) * (f (k + m₀) - (η : ℝ) * f (k + m₀ + 1)) := by
    intro k _
    rw [seriesArgT3_step_eq hx hi hη hs hm₀ hdom]
  rw [Finset.sum_congr rfl hcongr]
  exact sum_range_sign_sub η f m₀ N hm₀

/-- **Infinite telescoping/alternating series starting at $m_0 \ge 1$.** For $x > 0$,
$i \in \{1, 2\}$, $\eta \in \{1, -1\}$, $s \ge 1$, $r < 2s$, and $m_0 \ge 1$, with
$\theta = (-1)^{s+r+i-1}\eta$, under $W_{1,s}(x) < W_{i,(2m_0-1)s+r}(x)$ when $\theta = -1$,
the series
$\sum_{k=0}^\infty \eta^{k+m_0-1} T_\theta(\mathrm{seriesArgT3}(x, i, \eta, s, r, k+m_0))$
converges (`HasSum`) to $\eta^{m_0-1} T_\theta(W_{1,s}(x) / W_{i,(2m_0-1)s+r}(x))$. -/
theorem hasSum_invTrig_seriesArgT3_from {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m₀ : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s) (hm₀ : 1 ≤ m₀)
    (hdom : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :
    let θ : ℤ := (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η
    HasSum
      (fun k : ℕ ↦ (η : ℝ) ^ (k + m₀ - 1) * invTrig θ (seriesArgT3 x i η s r (k + m₀)))
      ((η : ℝ) ^ (m₀ - 1) *
        invTrig θ (binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r))) := by
  have _ := hr
  intro θ
  let f : ℕ → ℝ := fun m ↦
    if m = 0 then 0 else invTrig θ (binetW x 1 s / binetW x i ((2 * (m : ℤ) - 1) * s + r))
  have hf_sum : Summable f := by
    have hshift : Summable (fun k : ℕ ↦ f (k + 1)) := by
      have heq : (fun k : ℕ ↦ f (k + 1)) =
          fun k : ℕ ↦
            invTrig θ (binetW x 1 s / binetW x i (((2 * s) * k + (s + r) : ℕ) : ℤ)) := by
        ext k
        simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        congr 3; push_cast; ring
      rw [heq]
      exact summable_invTrig_const_div_binetW hx θ (binetW x 1 s) (by nlinarith) (s + r)
    exact (summable_nat_add_iff 1).mp hshift
  have hmain := hasSum_sign_sub hη hf_sum hm₀
  have hfm₀ : f m₀ = invTrig θ (binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :=
    ite_eq_right_iff.mpr fun hm0 ↦ absurd hm0 (by omega)
  rw [hfm₀] at hmain
  refine hmain.congr_fun fun k ↦ ?_
  have hk1 : k + m₀ ≠ 0 := by omega
  have hk2 : k + m₀ + 1 ≠ 0 := by omega
  simp only [f, hk1, hk2, ↓reduceIte]
  rw [seriesArgT3_step_eq hx hi hη hs hm₀ hdom]

/-- `tsum` form of `hasSum_invTrig_seriesArgT3_from`. -/
theorem tsum_invTrig_seriesArgT3_from {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m₀ : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s) (hm₀ : 1 ≤ m₀)
    (hdom : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :
    let θ : ℤ := (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η
    (∑' k : ℕ, (η : ℝ) ^ (k + m₀ - 1) * invTrig θ (seriesArgT3 x i η s r (k + m₀))) =
      (η : ℝ) ^ (m₀ - 1) *
        invTrig θ (binetW x 1 s / binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) :=
  (hasSum_invTrig_seriesArgT3_from hx hi hη hs hr hm₀ hdom).tsum_eq

/-- **Standard $m_0 = 1$ infinite series evaluation.** For $x > 0$, $i \in \{1, 2\}$,
$\eta \in \{1, -1\}$, $s \ge 1$, and $r < 2s$, setting $\theta = (-1)^{s+r+i-1}\eta$, under
$W_{1,s}(x) < W_{i,s+r}(x)$ when $\theta = -1$,
$\sum_{m=0}^\infty \eta^m T_\theta(\mathrm{seriesArgT3}(x, i, \eta, s, r, m + 1)) =
T_\theta(W_{1,s}(x) / W_{i,s+r}(x))$. -/
theorem hasSum_invTrig_seriesArgT3 {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s)
    (hdom : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 s < binetW x i ((s + r : ℕ) : ℤ)) :
    let θ : ℤ := (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η
    HasSum (fun m : ℕ ↦ (η : ℝ) ^ m * invTrig θ (seriesArgT3 x i η s r (m + 1)))
      (invTrig θ (binetW x 1 s / binetW x i ((s + r : ℕ) : ℤ))) := by
  have hdom' : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 s < binetW x i ((2 * ((1 : ℕ) : ℤ) - 1) * s + r) := by
    intro h
    convert hdom h using 3
    push_cast; ring
  have h := hasSum_invTrig_seriesArgT3_from hx hi hη hs hr (m₀ := 1) le_rfl hdom'
  simpa [show ((2 * ((1 : ℕ) : ℤ) - 1) * s + r : ℤ) = ((s + r : ℕ) : ℤ) by push_cast; ring] using h

/-- `tsum` form of `hasSum_invTrig_seriesArgT3`. -/
theorem tsum_invTrig_seriesArgT3 {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s)
    (hdom : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
      binetW x 1 s < binetW x i ((s + r : ℕ) : ℤ)) :
    let θ : ℤ := (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η
    (∑' m : ℕ, (η : ℝ) ^ m * invTrig θ (seriesArgT3 x i η s r (m + 1))) =
      invTrig θ (binetW x 1 s / binetW x i ((s + r : ℕ) : ℤ)) :=
  (hasSum_invTrig_seriesArgT3 hx hi hη hs hr hdom).tsum_eq

/-! ### Part 4: Starting-Index Characterization and `x ≥ 1` Classification -/

private lemma exists_binetW_one_lt_tail {x : ℝ} (hx : 0 < x) (i s r : ℕ) (hs : 1 ≤ s) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) := by
  have ht := tendsto_const_div_binetW_atTop hx (i := i) (binetW x 1 s)
    (a := 2 * s) (by nlinarith) (s + r)
  have hev := (ht.eventually (Metric.ball_mem_nhds 0 one_half_pos)).exists
  rcases hev with ⟨N, hN⟩
  refine ⟨N + 1, by omega, ?_⟩
  have hidx : ((2 * s * N + (s + r) : ℕ) : ℤ) = (2 * ((N + 1 : ℕ) : ℤ) - 1) * s + r := by
    push_cast; ring
  have hn1 : (1 : ℤ) ≤ (2 * ((N + 1 : ℕ) : ℤ) - 1) * s + r := by
    have hN1 : (1 : ℤ) ≤ 2 * ((N + 1 : ℕ) : ℤ) - 1 := by omega
    have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
    nlinarith
  have hpos : 0 < binetW x i ((2 * ((N + 1 : ℕ) : ℤ) - 1) * s + r) := binetW_pos hx hn1
  have hW1 : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
  have hball : |binetW x 1 s / binetW x i ((2 * ((N + 1 : ℕ) : ℤ) - 1) * s + r)| < 1 / 2 := by
    rw [abs_div]
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hidx] using hN
  rw [abs_of_pos (div_pos hW1 hpos), div_lt_iff₀ hpos] at hball
  linarith

/-- **Exact admissibility equivalence for the hyperbolic `seriesArgT3` series.** When $x > 0$,
$i \in \{1, 2\}$, $\eta \in \{1, -1\}$, $s \ge 1$, $m_0 \ge 1$, and $(-1)^{s+r+i-1}\eta = -1$,
every series argument satisfies $|\mathrm{seriesArgT3}(x, i, \eta, s, r, m)| < 1$ for $m \ge m_0$
if and only if $W_{1,s}(x) < W_{i,(2m_0-1)s+r}(x)$. -/
theorem forall_abs_seriesArgT3_lt_one_iff {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r m₀ : ℕ} (hs : 1 ≤ s) (hm₀ : 1 ≤ m₀)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1) :
    (∀ m ≥ m₀, |seriesArgT3 x i η s r m| < 1) ↔
      binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r) := by
  refine ⟨fun hall ↦ ?_, fun hdom m hm ↦ abs_seriesArgT3_lt_one hx hi hη hs hm₀ hm hθ hdom⟩
  by_contra hle
  push Not at hle
  let P : ℕ → Prop := fun m ↦ binetW x 1 s < binetW x i ((2 * (m : ℤ) - 1) * s + r)
  classical
  have hex : ∃ m, m₀ ≤ m ∧ P m := by
    rcases exists_binetW_one_lt_tail hx i s r hs with ⟨M, _, hM⟩
    refine ⟨max m₀ M, le_max_left _ _, ?_⟩
    exact binetW_lt_step_from hx hs (by omega) (le_max_right m₀ M) hM
  let M : ℕ := Nat.find hex
  have hMspec : m₀ ≤ M ∧ P M := Nat.find_spec hex
  have hMgt : m₀ < M := by
    rcases eq_or_lt_of_le hMspec.1 with hEq | hgt
    · rw [← hEq] at hMspec
      linarith [hMspec.2]
    · exact hgt
  let m₁ : ℕ := M - 1
  have hm₁_ge : m₀ ≤ m₁ := by omega
  have hm₁_succ : m₁ + 1 = M := by omega
  have hm₁_ge1 : 1 ≤ m₁ := hm₀.trans hm₁_ge
  have hnot : ¬P m₁ := by
    intro hP
    exact Nat.find_min hex (show m₁ < M by omega) ⟨hm₁_ge, hP⟩
  have hge_a : binetW x i ((2 * (m₁ : ℤ) - 1) * s + r) ≤ binetW x 1 s := by
    dsimp only [P] at hnot
    linarith
  have hlt_b : binetW x 1 s < binetW x i ((2 * (m₁ : ℤ) + 1) * s + r) := by
    have hidx : (2 * (m₁ : ℤ) + 1) * s + r = (2 * (M : ℤ) - 1) * s + r := by
      have hm1 : (M : ℤ) = (m₁ : ℤ) + 1 := by exact_mod_cast hm₁_succ.symm
      rw [hm1]; ring
    rw [hidx]
    exact hMspec.2
  have hW1_pos : 0 < binetW x i ((2 * (m₁ : ℤ) - 1) * s + r) := binetW_pos hx (by nlinarith)
  have hW2_pos : 0 < binetW x i ((2 * (m₁ : ℤ) + 1) * s + r) := binetW_pos hx (by nlinarith)
  let a : ℝ := binetW x 1 s / binetW x i ((2 * (m₁ : ℤ) - 1) * s + r)
  let b : ℝ := binetW x 1 s / binetW x i ((2 * (m₁ : ℤ) + 1) * s + r)
  have ha1 : 1 ≤ a := (one_le_div hW1_pos).mpr hge_a
  have hb0 : 0 < b := div_pos (binetW_pos hx (by exact_mod_cast hs)) hW2_pos
  have hb1 : b < 1 := (div_lt_one hW2_pos).mpr hlt_b
  have ha2_le : 1 - a ^ 2 ≤ 0 := by nlinarith
  have hb2_pos : 0 < 1 - b ^ 2 := by nlinarith
  rcases seriesArgT3_one_sub_sq hx hη hs hm₁_ge1 hθ with ⟨hsq, _⟩
  have hprod_nonpos : (1 - a ^ 2) * (1 - b ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ha2_le hb2_pos.le
  have harg_ge : seriesArgT3 x i η s r m₁ ^ 2 ≥ 1 := by
    have hle0 : 1 - seriesArgT3 x i η s r m₁ ^ 2 ≤ 0 := by
      dsimp only [a, b] at hprod_nonpos
      rw [hsq]
      exact div_nonpos_of_nonpos_of_nonneg hprod_nonpos (sq_nonneg _)
    linarith
  have habs_lt : |seriesArgT3 x i η s r m₁| < 1 := hall m₁ hm₁_ge
  have hsq_lt : seriesArgT3 x i η s r m₁ ^ 2 < 1 ^ 2 := by
    simpa using sq_lt_sq.mpr (show |seriesArgT3 x i η s r m₁| < |1| by simpa using habs_lt)
  linarith

/-- Existence of a starting index $m_0 \ge 1$ for Theorem 4.1. -/
theorem exists_startIndexT3 {x : ℝ} (hx : 0 < x) (i : ℕ) (η : ℤ) {s r : ℕ} (hs : 1 ≤ s) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      ((-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
        binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) := by
  rcases exists_binetW_one_lt_tail hx i s r hs with ⟨m₀, hm₀, hlt⟩
  exact ⟨m₀, hm₀, fun _ ↦ hlt⟩

/-- **Canonical starting index $m_0 \ge 1$ for Theorem 4.1.** For $0 < x$ and $1 \le s$,
returns the least $m_0 \ge 1$ such that $(-1)^{s+r+i-1}\eta = -1$ implies
$W_{1,s}(x) < W_{i,(2m_0-1)s+r}(x)$; defaults to $1$ outside $0 < x \wedge 1 \le s$. -/
@[expose] noncomputable def startIndexT3 (x : ℝ) (i : ℕ) (η : ℤ) (s r : ℕ) : ℕ := by
  classical
  exact if h : 0 < x ∧ 1 ≤ s then
    Nat.find (exists_startIndexT3 h.1 i η h.2 (r := r))
  else 1

/-- Definitional unfolding of `startIndexT3`. -/
theorem startIndexT3_def (x : ℝ) (i : ℕ) (η : ℤ) (s r : ℕ) :
    startIndexT3 x i η s r = by
      classical
      exact if h : 0 < x ∧ 1 ≤ s then
        Nat.find (exists_startIndexT3 h.1 i η h.2 (r := r))
      else 1 := by
  classical
  rfl

/-- The starting index `startIndexT3` is always at least $1$. -/
theorem one_le_startIndexT3 (x : ℝ) (i : ℕ) (η : ℤ) (s r : ℕ) :
    1 ≤ startIndexT3 x i η s r := by
  classical
  rw [startIndexT3_def]
  split_ifs with h
  · exact (Nat.find_spec (exists_startIndexT3 h.1 i η h.2 (r := r))).1
  · exact le_rfl

/-- Domain specification satisfied at `m₀ = startIndexT3 x i η s r`. -/
theorem startIndexT3_spec {x : ℝ} (hx : 0 < x) (i : ℕ) (η : ℤ) {s : ℕ} (hs : 1 ≤ s) (r : ℕ)
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1) :
    binetW x 1 s < binetW x i ((2 * (startIndexT3 x i η s r : ℤ) - 1) * s + r) := by
  classical
  rw [startIndexT3_def]
  split_ifs with h
  · exact (Nat.find_spec (exists_startIndexT3 hx i η hs (r := r))).2 hθ
  · exact absurd ⟨hx, hs⟩ h

/-- Minimality characterization of `startIndexT3`: for $1 \le m_0$, `startIndexT3 ≤ m₀` iff the
admissibility condition holds at $m_0$. -/
theorem startIndexT3_le_iff {x : ℝ} (hx : 0 < x) (i : ℕ) (η : ℤ) {s r m₀ : ℕ}
    (hs : 1 ≤ s) (hm₀ : 1 ≤ m₀) :
    startIndexT3 x i η s r ≤ m₀ ↔
      ((-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
        binetW x 1 s < binetW x i ((2 * (m₀ : ℤ) - 1) * s + r)) := by
  classical
  rw [startIndexT3_def]
  split_ifs with h
  · refine ⟨fun hle hθ ↦ ?_, fun hdom ↦ Nat.find_min' _ ⟨hm₀, hdom⟩⟩
    have hspec := (Nat.find_spec (exists_startIndexT3 hx i η hs (r := r))).2 hθ
    have hge1 := (Nat.find_spec (exists_startIndexT3 hx i η hs (r := r))).1
    exact binetW_lt_step_from hx hs hge1 hle hspec
  · exact absurd ⟨hx, hs⟩ h

/-- Exact equality `startIndexT3 = 1` iff the admissibility condition holds at $m_0 = 1$. -/
theorem startIndexT3_eq_one_iff {x : ℝ} (hx : 0 < x) (i : ℕ) (η : ℤ) {s r : ℕ} (hs : 1 ≤ s) :
    startIndexT3 x i η s r = 1 ↔
      ((-1 : ℤ) ^ ((s : ℤ) + r + (i : ℤ) - 1).natAbs * η = -1 →
        binetW x 1 s < binetW x i ((s + r : ℕ) : ℤ)) := by
  have h1 : startIndexT3 x i η s r = 1 ↔ startIndexT3 x i η s r ≤ 1 :=
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (one_le_startIndexT3 x i η s r)⟩
  rw [h1, startIndexT3_le_iff hx i η hs le_rfl]
  simp only [Nat.cast_one, show (2 * (1 : ℤ) - 1) * (s : ℤ) + r = ((s + r : ℕ) : ℤ) by
    push_cast; ring]

private lemma binetW_one_lt_two_same {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s)
    (hpar : Even s) : binetW x 1 s < binetW x 2 s := by
  have h0 : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
  have h2 : 0 < binetW x 2 s := binetW_pos hx (by exact_mod_cast hs)
  have hsq : binetW x 2 s ^ 2 - binetW x 1 s ^ 2 = 4 := by
    have h := binetW_two_sq_sub_one_sq x s
    have hparz : Even (s : ℤ) := (Int.even_natCast s).mpr hpar
    rwa [hparz.neg_one_zpow, mul_one] at h
  nlinarith

private lemma binetW_two_le_one_same {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s)
    (hpar : Odd s) : binetW x 2 s < binetW x 1 s := by
  have h0 : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
  have h2 : 0 < binetW x 2 s := binetW_pos hx (by exact_mod_cast hs)
  have hsq : binetW x 2 s ^ 2 - binetW x 1 s ^ 2 = -4 := by
    have h := binetW_two_sq_sub_one_sq x s
    have hparz : Odd (s : ℤ) := (Int.odd_natCast s).mpr hpar
    rw [hparz.neg_one_zpow] at h
    linarith
  nlinarith

/-- **Exact $x \ge 1$ starting-index classification.** For $x \ge 1$, $i \in \{1, 2\}$,
$\eta \in \{1, -1\}$, $s \ge 1$, and $r < 2s$, `startIndexT3 x i η s r` equals $2$ precisely in
the exceptional cases $(r = 0 \wedge i = 1 \wedge \eta = -(-1)^s)$,
$(r = 0 \wedge i = 2 \wedge \mathrm{Odd}(s) \wedge \eta = -1)$, and
$(x = 1 \wedge s = 1 \wedge r = 1 \wedge i = 1 \wedge \eta = -1)$, and equals $1$ otherwise. -/
theorem startIndexT3_eq_if_of_one_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (hr : r < 2 * s) :
    startIndexT3 x i η s r =
      if (r = 0 ∧ i = 1 ∧ η = -((-1 : ℤ) ^ s)) ∨
          (r = 0 ∧ i = 2 ∧ Odd s ∧ η = -1) ∨
          (x = 1 ∧ s = 1 ∧ r = 1 ∧ i = 1 ∧ η = -1)
        then 2 else 1 := by
  have _ := hr; have _ := hη
  have hx0 : 0 < x := by linarith
  have hle2 : startIndexT3 x i η s r ≤ 2 := by
    rw [startIndexT3_le_iff hx0 i η hs (by decide)]
    intro _
    have hidx : (2 * ((2 : ℕ) : ℤ) - 1) * s + r = 3 * (s : ℤ) + r := by push_cast; ring
    rw [hidx]
    rcases hi with rfl | rfl
    · refine binetW_lt_binetW_of_one_le hx (Or.inl rfl) (by omega) (by omega) ?_
      rintro ⟨_, _, _, h3⟩
      omega
    · refine lt_of_lt_of_le (binetW_one_lt_binetW_two_succ hx0 (by omega))
        (binetW_mono_of_one_le hx (Or.inr rfl) (by omega) (by omega))
  have hge1 := one_le_startIndexT3 x i η s r
  split_ifs with hex
  · have hnot1 : startIndexT3 x i η s r ≠ 1 := by
      rw [ne_eq, startIndexT3_eq_one_iff hx0 i η hs]
      push Not
      rcases hex with ⟨rfl, rfl, hηeq⟩ | ⟨rfl, rfl, hodd, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · refine ⟨?_, ?_⟩
        · rw [Nat.cast_zero, Nat.cast_one, show ((s : ℤ) + 0 + 1 - 1).natAbs = s by omega, hηeq]
          rcases Nat.even_or_odd s with he | ho
          · rw [he.neg_one_pow]; norm_num
          · rw [ho.neg_one_pow]; norm_num
        · simp
      · refine ⟨?_, ?_⟩
        · rw [Nat.cast_zero, Nat.cast_ofNat, show ((s : ℤ) + 0 + 2 - 1).natAbs = s + 1 by omega]
          rcases hodd with ⟨k, rfl⟩
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
        · simpa using (binetW_two_le_one_same hx0 hs hodd).le
      · refine ⟨by decide, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, binetW_one_one_param, binetW_one_one_param]
        norm_num
    omega
  · suffices h1 : startIndexT3 x i η s r = 1 from h1
    rw [startIndexT3_eq_one_iff hx0 i η hs]
    intro hθ
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rcases hi with rfl | rfl
      · exfalso
        apply hex; left
        refine ⟨rfl, rfl, ?_⟩
        rw [Nat.cast_zero, Nat.cast_one, show ((s : ℤ) + 0 + 1 - 1).natAbs = s by omega] at hθ
        rcases Nat.even_or_odd s with hs_ev | hs_odd
        · rw [hs_ev.neg_one_pow] at hθ ⊢; linarith
        · rw [hs_odd.neg_one_pow] at hθ ⊢; linarith
      · rcases Nat.even_or_odd s with hs_ev | hs_odd
        · simpa using binetW_one_lt_two_same hx0 hs hs_ev
        · exfalso
          apply hex; right; left
          refine ⟨rfl, rfl, hs_odd, ?_⟩
          rw [Nat.cast_zero, Nat.cast_ofNat,
            show ((s : ℤ) + 0 + 2 - 1).natAbs = s + 1 by omega] at hθ
          have hev : (-1 : ℤ) ^ (s + 1) = 1 := by
            rcases hs_odd with ⟨k, rfl⟩
            rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
          rw [hev] at hθ
          linarith
    · rcases hi with rfl | rfl
      · refine binetW_lt_binetW_of_one_le hx (Or.inl rfl) (by omega) (by omega) ?_
        rintro ⟨hx1, _, hs1, hsr2⟩
        have hs_eq : s = 1 := by omega
        have hr1 : r = 1 := by omega
        apply hex; right; right
        refine ⟨hx1, hs_eq, hr1, rfl, ?_⟩
        rw [hs_eq, hr1] at hθ
        norm_num at hθ
        exact hθ
      · refine lt_of_lt_of_le (binetW_one_lt_binetW_two_succ hx0 (by omega))
          (binetW_mono_of_one_le hx (Or.inr rfl) (by omega) (by omega))

/-! ### Part 5: Line 138 Evaluations, Corollary 4.2, $\tau = 1$ Example, and Explicit Remainder -/

/-- Circular right-hand side evaluation (line 138):
$\arctan(W_{1,s}(x) / W_{i,s+r}(x)) = \frac{\pi}{2} - \arctan(W_{i,s+r}(x) / W_{1,s}(x))$. -/
theorem arctan_binetW_one_div_eq_pi_div_two_sub {x : ℝ} (hx : 0 < x) {i : ℕ}
    {s r : ℕ} (hs : 1 ≤ s) :
    Real.arctan (binetW x 1 s / binetW x i ((s + r : ℕ) : ℤ)) =
      Real.pi / 2 - Real.arctan (binetW x i ((s + r : ℕ) : ℤ) / binetW x 1 s) := by
  have h1 : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
  have h2 : 0 < binetW x i ((s + r : ℕ) : ℤ) := binetW_pos hx (by omega)
  have hdiv : binetW x 1 s / binetW x i ((s + r : ℕ) : ℤ) =
      (binetW x i ((s + r : ℕ) : ℤ) / binetW x 1 s)⁻¹ := by
    rw [inv_div]
  rw [hdiv]
  exact Real.arctan_inv_of_pos (div_pos h2 h1)

/-- For $i = 1$ and $r = 0$, the circular evaluation gives $\pi / 4$ whenever $0 < x$ and
$1 \le s$. -/
theorem arctan_binetW_one_div_self {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) :
    Real.arctan (binetW x 1 s / binetW x 1 (s : ℤ)) = Real.pi / 4 := by
  have h1 : 0 < binetW x 1 s := binetW_pos hx (by exact_mod_cast hs)
  rw [div_self h1.ne', Real.arctan_one]

/-- Hyperbolic right-hand side evaluation (line 138): for $i = 2$, $r = 0$, $s$ even,
$\mathrm{artanh}(W_{1,s}(x) / W_{2,s}(x)) = s \log \alpha(x)$. -/
theorem artanh_binetW_one_div_two_of_even_nat (x : ℝ) {s : ℕ} (hs : Even s) :
    Real.artanh (binetW x 1 s / binetW x 2 s) = (s : ℝ) * Real.log (domRoot x) := by
  simpa using artanh_binetW_one_div_two_of_even x ((Int.even_natCast s).mpr hs)

private lemma seriesArgT3_r_zero_eq_genFib_genLucas {x : ℝ} (s m : ℕ) (hs : 1 ≤ s) :
    (seriesArgT3 x 1 1 (2 * s) 0 m =
        genFib x (2 * s) ^ 2 * genLucas x (4 * s * m) / genFib x (4 * s * m) ^ 2) ∧
    (seriesArgT3 x 1 (-1) (2 * s - 1) 0 m =
        genFib x (2 * (s : ℤ) - 1) ^ 2 * genLucas x ((4 * (s : ℤ) - 2) * m) /
          genFib x ((4 * (s : ℤ) - 2) * m) ^ 2) ∧
    (seriesArgT3 x 2 1 (2 * s) 0 m =
        sqrtDisc x ^ 3 * genFib x (2 * s) ^ 2 * genFib x (4 * s * m) /
          genLucas x (4 * s * m) ^ 2) := by
  have hδ : sqrtDisc x ≠ 0 := sqrtDisc_ne_zero x
  have h1 : seriesArgT3 x 1 1 (2 * s) 0 m =
      genFib x (2 * s) ^ 2 * genLucas x (4 * s * m) / genFib x (4 * s * m) ^ 2 := by
    rw [seriesArgT3_def]
    have hidx : 2 * ((2 * s : ℕ) : ℤ) * m + (0 : ℕ) = 4 * (s : ℤ) * m := by push_cast; ring
    have h2s : ((2 * s : ℕ) : ℤ) = 2 * (s : ℤ) := by push_cast; ring
    have hadd := binetW_add_sub_of_eq_neg_one_pow x (Or.inl rfl) (4 * (s : ℤ) * m) (2 * s)
      (by rw [Int.cast_one]; exact (Even.neg_one_zpow ⟨(s : ℤ), by ring⟩).symm)
    rw [show (4 * (s : ℤ) * m) + 2 * s = (2 * (m : ℤ) + 1) * ((2 * s : ℕ) : ℤ) + (0 : ℕ) by
        push_cast; ring,
      show (4 * (s : ℤ) * m) - 2 * s = (2 * (m : ℤ) - 1) * ((2 * s : ℕ) : ℤ) + (0 : ℕ) by
        push_cast; ring] at hadd
    rw [hidx, hadd, h2s, show 3 - 1 = 2 from rfl, binetW_one_eq_sqrtDisc_mul_genFib,
      binetW_two_eq_genLucas, binetW_one_eq_sqrtDisc_mul_genFib]
    field_simp [hδ]
  have h2 : seriesArgT3 x 1 (-1) (2 * s - 1) 0 m =
      genFib x (2 * (s : ℤ) - 1) ^ 2 * genLucas x ((4 * (s : ℤ) - 2) * m) /
        genFib x ((4 * (s : ℤ) - 2) * m) ^ 2 := by
    rw [seriesArgT3_def]
    have hsc : ((2 * s - 1 : ℕ) : ℤ) = 2 * (s : ℤ) - 1 := by omega
    have hidx : 2 * ((2 * s - 1 : ℕ) : ℤ) * m + (0 : ℕ) = (4 * (s : ℤ) - 2) * m := by
      rw [hsc]; ring
    have hpar : ((-1 : ℤ) : ℝ) = (-1 : ℝ) ^ (2 * (s : ℤ) - 1) := by
      have hodd : Odd (2 * (s : ℤ) - 1) := ⟨(s : ℤ) - 1, by ring⟩
      rw [hodd.neg_one_zpow]; norm_num
    have hadd := binetW_add_sub_of_eq_neg_one_pow x (Or.inl rfl)
      ((4 * (s : ℤ) - 2) * m) (2 * (s : ℤ) - 1) hpar
    have hadd1 : (4 * (s : ℤ) - 2) * m + (2 * (s : ℤ) - 1) =
        (2 * (m : ℤ) + 1) * (2 * (s : ℤ) - 1) + (0 : ℕ) := by push_cast; ring
    have hadd2 : (4 * (s : ℤ) - 2) * m - (2 * (s : ℤ) - 1) =
        (2 * (m : ℤ) - 1) * (2 * (s : ℤ) - 1) + (0 : ℕ) := by push_cast; ring
    rw [hadd1, hadd2] at hadd
    rw [hidx, hsc, hadd, show 3 - 1 = 2 from rfl, binetW_one_eq_sqrtDisc_mul_genFib,
      binetW_two_eq_genLucas, binetW_one_eq_sqrtDisc_mul_genFib]
    field_simp [hδ]
  have h3 : seriesArgT3 x 2 1 (2 * s) 0 m =
      sqrtDisc x ^ 3 * genFib x (2 * s) ^ 2 * genFib x (4 * s * m) /
        genLucas x (4 * s * m) ^ 2 := by
    rw [seriesArgT3_def]
    have hidx : 2 * ((2 * s : ℕ) : ℤ) * m + (0 : ℕ) = 4 * (s : ℤ) * m := by push_cast; ring
    have h2s : ((2 * s : ℕ) : ℤ) = 2 * (s : ℤ) := by push_cast; ring
    have hadd := binetW_add_sub_of_eq_neg_one_pow x (Or.inr rfl) (4 * (s : ℤ) * m) (2 * s)
      (by rw [Int.cast_one]; exact (Even.neg_one_zpow ⟨(s : ℤ), by ring⟩).symm)
    rw [show (4 * (s : ℤ) * m) + 2 * s = (2 * (m : ℤ) + 1) * ((2 * s : ℕ) : ℤ) + (0 : ℕ) by
        push_cast; ring,
      show (4 * (s : ℤ) * m) - 2 * s = (2 * (m : ℤ) - 1) * ((2 * s : ℕ) : ℤ) + (0 : ℕ) by
        push_cast; ring] at hadd
    rw [hidx, hadd, h2s, show 3 - 2 = 1 from rfl, binetW_one_eq_sqrtDisc_mul_genFib,
      binetW_one_eq_sqrtDisc_mul_genFib, binetW_two_eq_genLucas]
    ring
  exact ⟨h1, h2, h3⟩

/-- **First $\pi / 4$ series of Corollary 4.2.** For all $x > 0$ and all $s \ge 1$ with no
extra domain hypotheses,
$\sum_{m=0}^\infty \arctan\!\left(\frac{U_{2s}(x)^2 V_{4s(m+1)}(x)}{U_{4s(m+1)}(x)^2}\right) =
\frac{\pi}{4}$. -/
theorem hasSum_arctan_genFib_even_sq_mul_genLucas {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      Real.arctan (genFib x (2 * s) ^ 2 * genLucas x (4 * s * (m + 1)) /
        genFib x (4 * s * (m + 1)) ^ 2)) (Real.pi / 4) := by
  have hθ : (-1 : ℤ) ^ (((2 * s : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      1 := by
    have h : (((2 * s : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs = 2 * s := by omega
    rw [h, mul_one, Even.neg_one_pow ⟨s, by omega⟩]
  have h := hasSum_invTrig_seriesArgT3 hx (Or.inl rfl) (Or.inl rfl) (s := 2 * s) (r := 0)
    (by omega) (by omega) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ, invTrig_one] at h
  have hidx : ((2 * s + 0 : ℕ) : ℤ) = ((2 * s : ℕ) : ℤ) := by push_cast; ring
  rw [hidx, div_self (binetW_pos hx (by omega)).ne', Real.arctan_one] at h
  refine h.congr_fun fun m ↦ ?_
  rw [Int.cast_one, one_pow, one_mul, invTrig_one]
  rcases seriesArgT3_r_zero_eq_genFib_genLucas s (m + 1) hs (x := x) with ⟨harg, _, _⟩
  rw [harg]; push_cast; ring_nf

/-- `tsum` form of `hasSum_arctan_genFib_even_sq_mul_genLucas`. -/
theorem tsum_arctan_genFib_even_sq_mul_genLucas {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, Real.arctan (genFib x (2 * s) ^ 2 * genLucas x (4 * s * (m + 1)) /
      genFib x (4 * s * (m + 1)) ^ 2)) = Real.pi / 4 :=
  (hasSum_arctan_genFib_even_sq_mul_genLucas hx hs).tsum_eq

/-- **Second (alternating) $\pi / 4$ series of Corollary 4.2.** For all $x > 0$ and all $s \ge 1$
with no extra domain hypotheses,
$\sum_{m=0}^\infty (-1)^m \arctan\!\left(\frac{U_{2s-1}(x)^2 V_{(4s-2)(m+1)}(x)}
{U_{(4s-2)(m+1)}(x)^2}\right) = \frac{\pi}{4}$. -/
theorem hasSum_alternating_arctan_genFib_odd_sq_mul_genLucas {x : ℝ} (hx : 0 < x)
    {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * Real.arctan (genFib x (2 * (s : ℤ) - 1) ^ 2 *
        genLucas x ((4 * (s : ℤ) - 2) * (m + 1)) /
        genFib x ((4 * (s : ℤ) - 2) * (m + 1)) ^ 2)) (Real.pi / 4) := by
  have hθ : (-1 : ℤ) ^ (((2 * s - 1 : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs *
      (-1 : ℤ) = 1 := by
    have h : (((2 * s - 1 : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs = 2 * s - 1 := by omega
    have hodd : Odd (2 * s - 1) := ⟨s - 1, by omega⟩
    rw [h, hodd.neg_one_pow]; norm_num
  have h := hasSum_invTrig_seriesArgT3 hx (Or.inl rfl) (Or.inr rfl) (s := 2 * s - 1) (r := 0)
    (by omega) (by omega) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ, invTrig_one, show ((2 * s - 1 + 0 : ℕ) : ℤ) = ((2 * s - 1 : ℕ) : ℤ) by push_cast; ring,
    div_self (binetW_pos hx (by omega)).ne', Real.arctan_one] at h
  refine h.congr_fun fun m ↦ ?_
  rw [Int.cast_neg, Int.cast_one, invTrig_one]
  rcases seriesArgT3_r_zero_eq_genFib_genLucas s (m + 1) hs (x := x) with ⟨_, harg, _⟩
  rw [harg]; push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_arctan_genFib_odd_sq_mul_genLucas`. -/
theorem tsum_alternating_arctan_genFib_odd_sq_mul_genLucas {x : ℝ} (hx : 0 < x)
    {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (genFib x (2 * (s : ℤ) - 1) ^ 2 *
      genLucas x ((4 * (s : ℤ) - 2) * (m + 1)) /
      genFib x ((4 * (s : ℤ) - 2) * (m + 1)) ^ 2)) = Real.pi / 4 :=
  (hasSum_alternating_arctan_genFib_odd_sq_mul_genLucas hx hs).tsum_eq

/-- **Logarithmic $\log \alpha(x)$ series of Corollary 4.2.** For all $x > 0$ and all $s \ge 1$
with no extra domain hypotheses,
$\sum_{m=0}^\infty \mathrm{artanh}\!\left(\frac{\delta(x)^3 U_{2s}(x)^2 U_{4s(m+1)}(x)}
{V_{4s(m+1)}(x)^2}\right) = 2s \log \alpha(x)$. -/
theorem hasSum_artanh_sqrtDisc_cube_mul_genFib {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      Real.artanh (sqrtDisc x ^ 3 * genFib x (2 * s) ^ 2 * genFib x (4 * s * (m + 1)) /
        genLucas x (4 * s * (m + 1)) ^ 2)) (2 * (s : ℝ) * Real.log (domRoot x)) := by
  have hθ : (-1 : ℤ) ^ (((2 * s : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 := by
    have h : (((2 * s : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs = 2 * s + 1 := by omega
    have hodd : Odd (2 * s + 1) := ⟨s, by omega⟩
    rw [h, mul_one, hodd.neg_one_pow]
  have hdom : (-1 : ℤ) ^ (((2 * s : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 → binetW x 1 (2 * s : ℕ) < binetW x 2 ((2 * s + 0 : ℕ) : ℤ) := by
    intro _
    have hlt := binetW_one_lt_two_same hx (s := 2 * s) (by omega) ⟨s, by omega⟩
    convert hlt using 2
  have h := hasSum_invTrig_seriesArgT3 hx (Or.inr rfl) (Or.inl rfl) (s := 2 * s) (r := 0)
    (by omega) (by omega) hdom
  dsimp only at h
  rw [hθ, invTrig_neg_one, show ((2 * s + 0 : ℕ) : ℤ) = ((2 * s : ℕ) : ℤ) by push_cast; ring,
    artanh_binetW_one_div_two_of_even_nat x ⟨s, by omega⟩, Nat.cast_mul, Nat.cast_ofNat] at h
  refine h.congr_fun fun m ↦ ?_
  rw [Int.cast_one, one_pow, one_mul, invTrig_neg_one]
  rcases seriesArgT3_r_zero_eq_genFib_genLucas s (m + 1) hs (x := x) with ⟨_, _, harg⟩
  rw [harg]; push_cast; ring_nf

/-- `tsum` form of `hasSum_artanh_sqrtDisc_cube_mul_genFib`. -/
theorem tsum_artanh_sqrtDisc_cube_mul_genFib {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, Real.artanh (sqrtDisc x ^ 3 * genFib x (2 * s) ^ 2 *
      genFib x (4 * s * (m + 1)) / genLucas x (4 * s * (m + 1)) ^ 2)) =
      2 * (s : ℝ) * Real.log (domRoot x) :=
  (hasSum_artanh_sqrtDisc_cube_mul_genFib hx hs).tsum_eq

private lemma genFib_two_mul_sinh_two :
    genFib (2 * Real.sinh 1) 2 = Real.sinh 2 / Real.cosh 1 := by
  have h := binetW_one_eq_sqrtDisc_mul_genFib (2 * Real.sinh 1) 2
  have hnot : ¬Even ((1 : ℕ) + (2 : ℤ) : ℤ) := by decide
  rw [binetW_two_mul_sinh, ite_eq_right_iff.mpr fun hno ↦ absurd hno hnot,
    sqrtDisc_two_mul_sinh] at h
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  rw [show ((2 : ℤ) : ℝ) * 1 = 2 by ring] at h
  exact mul_left_cancel₀ (by positivity : 2 * Real.cosh 1 ≠ 0)
    (by rw [← h]; field_simp [hc])

private lemma genFib_two_mul_sinh_four_mul (n : ℕ) :
    genFib (2 * Real.sinh 1) (4 * (n : ℤ)) = Real.sinh (4 * (n : ℝ)) / Real.cosh 1 := by
  have h := binetW_one_eq_sqrtDisc_mul_genFib (2 * Real.sinh 1) (4 * (n : ℤ))
  have hnot : ¬Even ((1 : ℕ) + (4 * (n : ℤ)) : ℤ) := by
    intro ⟨d, hd⟩; omega
  rw [binetW_two_mul_sinh, ite_eq_right_iff.mpr fun hno ↦ absurd hno hnot,
    sqrtDisc_two_mul_sinh] at h
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  rw [show ((4 * (n : ℤ) : ℤ) : ℝ) * 1 = 4 * (n : ℝ) by push_cast; ring] at h
  exact mul_left_cancel₀ (by positivity : 2 * Real.cosh 1 ≠ 0)
    (by rw [← h]; field_simp [hc])

private lemma genLucas_two_mul_sinh_four_mul (n : ℕ) :
    genLucas (2 * Real.sinh 1) (4 * (n : ℤ)) = 2 * Real.cosh (4 * (n : ℝ)) := by
  have h := binetW_two_eq_genLucas (2 * Real.sinh 1) (4 * (n : ℤ))
  have hev : Even ((2 : ℕ) + (4 * (n : ℤ)) : ℤ) := ⟨1 + 2 * n, by push_cast; ring⟩
  rw [binetW_two_mul_sinh, ite_eq_left_iff.mpr fun hno ↦ absurd hev hno] at h
  rw [← h, show ((4 * (n : ℤ) : ℤ) : ℝ) * 1 = 4 * (n : ℝ) by push_cast; ring]

/-- **Hyperbolic $\tau = 1$ series example (line 154).**
$\sum_{m=0}^\infty \mathrm{artanh}\!\left(\frac{2\sinh^2 2\,\sinh(4(m+1))}{\cosh^2(4(m+1))}\right)
= 2$. -/
theorem hasSum_artanh_two_mul_sinh_sq_mul_sinh :
    HasSum (fun m : ℕ ↦
      Real.artanh (2 * Real.sinh 2 ^ 2 * Real.sinh (4 * (m + 1 : ℝ)) /
        Real.cosh (4 * (m + 1 : ℝ)) ^ 2)) 2 := by
  have hx : 0 < 2 * Real.sinh 1 := two_mul_sinh_pos one_pos
  have h := hasSum_artanh_sqrtDisc_cube_mul_genFib hx (s := 1) le_rfl
  rw [Nat.cast_one, mul_one, log_domRoot_two_mul_sinh, mul_one] at h
  norm_num at h
  have h1 : HasSum (fun m : ℕ ↦
      Real.artanh (sqrtDisc (2 * Real.sinh 1) ^ 3 * genFib (2 * Real.sinh 1) 2 ^ 2 *
        genFib (2 * Real.sinh 1) (4 * ((m + 1 : ℕ) : ℤ)) /
        genLucas (2 * Real.sinh 1) (4 * ((m + 1 : ℕ) : ℤ)) ^ 2)) 2 :=
    h.congr_fun fun m ↦ by push_cast; rfl
  refine h1.congr_fun fun m ↦ ?_
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  rw [sqrtDisc_two_mul_sinh, genFib_two_mul_sinh_two, genFib_two_mul_sinh_four_mul (m + 1),
    genLucas_two_mul_sinh_four_mul (m + 1)]
  push_cast
  field_simp [hc]

/-- **Hyperbolic $\tau = 1$ infinite product example (line 154).** At $x = 2\sinh 1$,
$\prod_{m=0}^\infty \frac{V_{4(m+1)}(x)^2 + \delta(x)^3 U_2(x)^2 U_{4(m+1)}(x)}
{V_{4(m+1)}(x)^2 - \delta(x)^3 U_2(x)^2 U_{4(m+1)}(x)} = e^4$. -/
theorem hasProd_tau_one_genLucas_sq_add_div_sub :
    HasProd (fun m : ℕ ↦
      (genLucas (2 * Real.sinh 1) (4 * (m + 1)) ^ 2 +
        sqrtDisc (2 * Real.sinh 1) ^ 3 * genFib (2 * Real.sinh 1) 2 ^ 2 *
          genFib (2 * Real.sinh 1) (4 * (m + 1))) /
      (genLucas (2 * Real.sinh 1) (4 * (m + 1)) ^ 2 -
        sqrtDisc (2 * Real.sinh 1) ^ 3 * genFib (2 * Real.sinh 1) 2 ^ 2 *
          genFib (2 * Real.sinh 1) (4 * (m + 1)))) (Real.exp 4) := by
  have hx : 0 < 2 * Real.sinh 1 := two_mul_sinh_pos one_pos
  have hsum := hasSum_artanh_sqrtDisc_cube_mul_genFib hx (s := 1) le_rfl
  rw [Nat.cast_one, mul_one, log_domRoot_two_mul_sinh, mul_one] at hsum
  norm_num at hsum
  have hθ : (-1 : ℤ) ^ (((2 : ℕ) : ℤ) + (0 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      -1 := by decide
  have hdom : binetW (2 * Real.sinh 1) 1 (2 : ℕ) <
      binetW (2 * Real.sinh 1) 2 ((2 * (1 : ℤ) - 1) * ((2 : ℕ) : ℤ) + (0 : ℕ)) := by
    simpa using binetW_one_lt_two_same hx (by decide) ⟨1, rfl⟩
  have hu : ∀ m : ℕ,
      |sqrtDisc (2 * Real.sinh 1) ^ 3 * genFib (2 * Real.sinh 1) 2 ^ 2 *
        genFib (2 * Real.sinh 1) (4 * (m + 1)) /
        genLucas (2 * Real.sinh 1) (4 * (m + 1)) ^ 2| < 1 := by
    intro m
    rcases seriesArgT3_r_zero_eq_genFib_genLucas 1 (m + 1) le_rfl (x := 2 * Real.sinh 1)
      with ⟨_, _, harg⟩
    rw [Nat.mul_one] at harg
    have hlt := abs_seriesArgT3_lt_one hx (Or.inr rfl) (Or.inl rfl) (s := 2) (r := 0)
      (m₀ := 1) (m := m + 1) (by decide) le_rfl (by omega) hθ hdom
    rw [harg] at hlt
    convert hlt using 2
    push_cast; ring
  have hsum' : HasSum (fun m : ℕ ↦ ((1 : ℤ) : ℝ) * Real.artanh
      (sqrtDisc (2 * Real.sinh 1) ^ 3 * genFib (2 * Real.sinh 1) 2 ^ 2 *
        genFib (2 * Real.sinh 1) (4 * (m + 1)) /
        genLucas (2 * Real.sinh 1) (4 * (m + 1)) ^ 2)) 2 :=
    hsum.congr_fun fun m ↦ by push_cast; ring
  have hprod := hasProd_zpow_one_add_div_one_sub_of_hasSum_artanh (e := fun _ ↦ 1) hu hsum'
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at hprod
  refine hprod.congr_fun fun m ↦ ?_
  have hV_ne : genLucas (2 * Real.sinh 1) (4 * (m + 1)) ≠ 0 :=
    (genLucas_pos hx (by omega)).ne'
  rw [zpow_one]
  field_simp [hV_ne]

/-- **Explicit $N$-term remainder formula for the first $\pi / 4$ series (line 156).** For all
$x > 0$, $s \ge 1$, and $N \in \mathbb{N}$,
$\sum_{m=0}^{N-1} \arctan\!\left(\frac{U_{2s}(x)^2 V_{4s(m+1)}(x)}{U_{4s(m+1)}(x)^2}\right) +
\arctan\!\left(\frac{U_{2s}(x)}{U_{4sN + 2s}(x)}\right) = \frac{\pi}{4}$. -/
theorem sum_range_arctan_genFib_even_add_remainder {x : ℝ} (hx : 0 < x) {s : ℕ} (hs : 1 ≤ s)
    (N : ℕ) :
    ∑ m ∈ Finset.range N,
      Real.arctan (genFib x (2 * s) ^ 2 * genLucas x (4 * s * (m + 1)) /
        genFib x (4 * s * (m + 1)) ^ 2) +
      Real.arctan (genFib x (2 * s) / genFib x (4 * s * N + 2 * s)) = Real.pi / 4 := by
  have hθ : (-1 : ℤ) ^ (((2 * s : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      1 := by
    have h : (((2 * s : ℕ) : ℤ) + (0 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs = 2 * s := by omega
    rw [h, mul_one, Even.neg_one_pow ⟨s, by omega⟩]
  have hsum := sum_range_invTrig_seriesArgT3_from hx (Or.inl rfl) (Or.inl rfl) (s := 2 * s)
    (r := 0) (m₀ := 1) (by omega) le_rfl N (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at hsum
  rw [hθ, invTrig_one, invTrig_one] at hsum
  have hidx1 : (2 * ((1 : ℕ) : ℤ) - 1) * ((2 * s : ℕ) : ℤ) + (0 : ℕ) = ((2 * s : ℕ) : ℤ) := by
    push_cast; ring
  rw [hidx1, div_self (binetW_pos hx (by omega)).ne', Real.arctan_one] at hsum
  have hcongr :
      ∑ k ∈ Finset.range N, ((1 : ℤ) : ℝ) ^ (k + 1 - 1) *
          invTrig 1 (seriesArgT3 x 1 1 (2 * s) 0 (k + 1)) =
        ∑ m ∈ Finset.range N,
          Real.arctan (genFib x (2 * s) ^ 2 * genLucas x (4 * s * (m + 1)) /
            genFib x (4 * s * (m + 1)) ^ 2) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Int.cast_one, one_pow, one_mul, invTrig_one]
    rcases seriesArgT3_r_zero_eq_genFib_genLucas s (m + 1) hs (x := x) with ⟨harg, _, _⟩
    rw [harg]; push_cast; ring_nf
  have hrem :
      binetW x 1 (2 * s : ℕ) / binetW x 1 ((2 * ((N + 1 : ℕ) : ℤ) - 1) * ((2 * s : ℕ) : ℤ) +
        (0 : ℕ)) = genFib x (2 * s) / genFib x (4 * s * N + 2 * s) := by
    rw [show (2 * ((N + 1 : ℕ) : ℤ) - 1) * ((2 * s : ℕ) : ℤ) + (0 : ℕ) =
        4 * (s : ℤ) * N + 2 * s by push_cast; ring,
      binetW_one_eq_sqrtDisc_mul_genFib, binetW_one_eq_sqrtDisc_mul_genFib]
    have h1 : genFib x ((2 * s : ℕ) : ℤ) = genFib x (2 * (s : ℤ)) := by push_cast; rfl
    rw [h1]
    field_simp [sqrtDisc_ne_zero x]
  rw [hcongr, Int.cast_one, one_pow, one_mul, one_pow, one_mul, hrem] at hsum
  linarith

end Papers.arxiv_2610_24667
