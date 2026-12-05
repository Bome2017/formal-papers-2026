module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mujahid Abbas, Alemayehu G. Negash, Meaza
   F. Bogale, "Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces",
   arXiv:2606.30954, https://arxiv.org/abs/2606.30954. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2606_30954.Definitions

import PaperLib.Topology.FixedPoint.Edelstein
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-!
# The Shift Map Example on a Complete Power $b$-Metric Space

Formalization of the shift-map example on $X = \{x_n \mid n \in \mathbb{N}\}$ from
Abbas–Negash–Bogale (`arXiv:2606.30954`), verifying:

1. **Base metric and power $b$-metric**: `shiftDist` is a metric on `ℕ` (`isBMetric_one_shiftDist`),
   and for every $p \ge 1$, `shiftBMetric p x y = (shiftDist x y) ^ p` is a complete $b$-metric with
   constant $2^{p - 1}$ (`isBMetric_shiftBMetric`, `isComplete_shiftBMetric`), failing the
   ordinary triangle inequality at $p = 2$ (`not_isBMetric_one_shiftBMetric_two`).
2. **Shift dynamics**: `shiftMap` ($0 \mapsto 0$, $n + 1 \mapsto n$) has unique fixed point $0$ and
   no periodic points of prime period $2$ (`fixedPoints_shiftMap`, `minimalPeriod_ne_two_shiftMap`).
3. **MCPT vs graphic iterates**:
   - `shiftMap` and `shiftMap^[2]` are not graphic contractions for any $p > 0$
     (`not_isGraphicContraction_shiftMap`, `not_isGraphicContraction_shiftMap_sq`).
   - `shiftMap^[3]` is a graphic contraction with constant $(10 / 81)^p < 1$ for every $p > 0$
     (`isGraphicContractionWith_shiftMap_cube`).
   - `shiftMap` is an MCPT for all $p \ge 1$ satisfying $2 \cdot 14^p < 2 \cdot 10^p + 15^p$
     (`isMCPT_shiftBMetric_of_lt`), and in particular for every $p \in [1, 2]$
     (`isMCPT_shiftBMetric_of_mem_Icc`, with explicit $s = 1$ and $s = 2$ instantiations).

## Main declarations

- `Papers.arxiv_2606_30954.shiftDist`, `Papers.arxiv_2606_30954.isBMetric_one_shiftDist`,
  `Papers.arxiv_2606_30954.shiftBMetric`, `Papers.arxiv_2606_30954.isBMetric_shiftBMetric`,
  `Papers.arxiv_2606_30954.not_isBMetric_one_shiftBMetric_two`,
  `Papers.arxiv_2606_30954.isComplete_shiftBMetric`.
- `Papers.arxiv_2606_30954.shiftMap`, `Papers.arxiv_2606_30954.fixedPoints_shiftMap`,
  `Papers.arxiv_2606_30954.minimalPeriod_ne_two_shiftMap`.
- `Papers.arxiv_2606_30954.isMCPT_shiftBMetric_of_lt`,
  `Papers.arxiv_2606_30954.isMCPT_shiftBMetric_of_mem_Icc`,
  `Papers.arxiv_2606_30954.not_isGraphicContraction_shiftMap`,
  `Papers.arxiv_2606_30954.not_isGraphicContraction_shiftMap_sq`,
  `Papers.arxiv_2606_30954.isGraphicContractionWith_shiftMap_cube`.

## Source correspondence

- `\label{ex:shift_map}`:
  - Claim 1 (metric and power $b$-metric): `shiftDist`, `isBMetric_one_shiftDist`,
    `shiftBMetric`, `isBMetric_shiftBMetric`, `not_isBMetric_one_shiftBMetric_two`.
  - Claim 2 (completeness): `isComplete_shiftBMetric`.
  - Shift-map fixed/periodic structure: `shiftMap`, `fixedPoints_shiftMap`,
    `minimalPeriod_ne_two_shiftMap`.
  - Claim 3 (repaired for $p \ge 1$ with $2 \cdot 14^p < 2 \cdot 10^p + 15^p$, including
    $p \in [1, 2]$): `isMCPT_shiftBMetric_of_lt`, `isMCPT_shiftBMetric_of_mem_Icc`.
  - Claim 4 ($f$ and $f^2$ not graphic): `not_isGraphicContraction_shiftMap`,
    `not_isGraphicContraction_shiftMap_sq`.
  - Claim 5 ($f^3$ graphic with $\lambda_b = (10/81)^p$):
    `isGraphicContractionWith_shiftMap_cube`.

## Formalization Notes

Claim 3 of the source example fails at $p = 3$ on the triple $(0, 1, 3)$, where
$2 \cdot 14^3 = 5488 > 5375 = 2 \cdot 10^3 + 15^3$; see `ErrataCounterexamples.lean` for the
formal counterexample. This module proves the sharp repaired condition
$2 \cdot 14^p < 2 \cdot 10^p + 15^p$ (which holds for all $p \in [1, 2]$) alongside all
unrepaired Claims 1, 2, 4, and 5 for general $p \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2606_30954

open BMetric Function Set

/-! ### Base Metric and Power $b$-Metric -/

/-- The underlying discrete-growth metric $d$ on $\mathbb{N}$ in the shift-map example:
$d(i, j) = 3^{\max(i, j)}$ when $\max(i, j) \ge 4$ ($i \ne j$), with finite core values
$10, 14, 15$ on $\{0, 1, 2, 3\}$. -/
def shiftDist (i j : ℕ) : ℝ :=
  let a := min i j
  let b := max i j
  if a = b then 0
  else if 4 ≤ b then (3 : ℝ) ^ b
  else if a = 0 ∧ b = 2 then 14
  else if (a = 0 ∧ b = 3) ∨ (a = 2 ∧ b = 3) then 15
  else 10

/-- Definitional unfolding of `shiftDist`. -/
lemma shiftDist_def (i j : ℕ) :
    shiftDist i j =
      let a := min i j
      let b := max i j
      if a = b then 0
      else if 4 ≤ b then (3 : ℝ) ^ b
      else if a = 0 ∧ b = 2 then 14
      else if (a = 0 ∧ b = 3) ∨ (a = 2 ∧ b = 3) then 15
      else 10 := rfl

/-- Self-distance vanishes for `shiftDist`. -/
@[simp, grind =]
lemma shiftDist_self (i : ℕ) : shiftDist i i = 0 := by
  simp [shiftDist_def]

/-- Symmetry of `shiftDist`. -/
lemma shiftDist_symm (i j : ℕ) : shiftDist i j = shiftDist j i := by
  simp only [shiftDist_def, min_comm i j, max_comm i j]

private lemma shiftDist_lt_case {i j : ℕ} (hij : i < j) :
    shiftDist i j =
      if 4 ≤ j then (3 : ℝ) ^ j
      else if i = 0 ∧ j = 2 then 14
      else if (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3) then 15
      else 10 := by
  simp [shiftDist_def, min_eq_left hij.le, max_eq_right hij.le, hij.ne]

@[simp]
private lemma shiftDist_01 : shiftDist 0 1 = 10 := by
  rw [shiftDist_lt_case (by omega)]; norm_num

@[simp]
private lemma shiftDist_12 : shiftDist 1 2 = 10 := by
  rw [shiftDist_lt_case (by omega)]; norm_num

@[simp]
private lemma shiftDist_13 : shiftDist 1 3 = 10 := by
  rw [shiftDist_lt_case (by omega)]; norm_num

@[simp]
private lemma shiftDist_02 : shiftDist 0 2 = 14 := by
  rw [shiftDist_lt_case (by omega)]; norm_num

@[simp]
private lemma shiftDist_03 : shiftDist 0 3 = 15 := by
  rw [shiftDist_lt_case (by omega)]; norm_num

@[simp]
private lemma shiftDist_23 : shiftDist 2 3 = 15 := by
  rw [shiftDist_lt_case (by omega)]; norm_num

private lemma shiftDist_of_lt_ge_four {i j : ℕ} (hij : i < j) (hj : 4 ≤ j) :
    shiftDist i j = (3 : ℝ) ^ j := by
  simp [shiftDist_lt_case hij, hj]

private lemma shiftDist_le_three_pow_of_lt {i j : ℕ} (hij : i < j) (hj : 3 ≤ j) :
    shiftDist i j ≤ (3 : ℝ) ^ j := by
  by_cases hj4 : 4 ≤ j
  · rw [shiftDist_of_lt_ge_four hij hj4]
  · have hj3 : j = 3 := by omega
    subst hj3
    interval_cases i
    · rw [shiftDist_03]; norm_num
    · rw [shiftDist_13]; norm_num
    · rw [shiftDist_23]; norm_num

private lemma ten_le_shiftDist_of_ne {i j : ℕ} (hne : i ≠ j) : 10 ≤ shiftDist i j := by
  wlog hij : i < j generalizing i j
  · rw [shiftDist_symm]
    exact this hne.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  rw [shiftDist_lt_case hij]
  split_ifs with hj4
  · have h81 : (81 : ℝ) ≤ (3 : ℝ) ^ j := by
      calc
        (81 : ℝ) = (3 : ℝ) ^ 4 := by norm_num
        _ ≤ (3 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj4
    linarith
  · norm_num
  · norm_num
  · norm_num

private lemma shiftDist_le_fifteen_of_le_three {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) :
    shiftDist i j ≤ 15 := by
  wlog hij : i ≤ j
  · rw [shiftDist_symm]
    exact this hj hi (le_of_not_ge hij)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp
  · rw [shiftDist_lt_case hlt]
    split_ifs with hj4
    · omega
    all_goals norm_num

private lemma shiftDist_nonneg (i j : ℕ) : 0 ≤ shiftDist i j := by
  by_cases hij : i = j
  · subst hij; simp
  · linarith [ten_le_shiftDist_of_ne hij]

private lemma shiftDist_eq_zero_iff (i j : ℕ) : shiftDist i j = 0 ↔ i = j := by
  constructor
  · intro h
    by_contra hne
    linarith [ten_le_shiftDist_of_ne hne]
  · rintro rfl
    exact shiftDist_self i

private lemma shiftDist_triangle_of_lt {i j : ℕ} (hij : i < j) (k : ℕ) :
    shiftDist i j ≤ shiftDist i k + shiftDist k j := by
  by_cases hik : i = k
  · subst hik; simp
  by_cases hkj : k = j
  · subst hkj; simp
  rcases le_or_gt 4 j with hj4 | hj3
  · by_cases hjk : j < k
    · rw [shiftDist_of_lt_ge_four hij hj4, shiftDist_of_lt_ge_four (hij.trans hjk) (by omega)]
      have hpow : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hjk.le
      linarith [shiftDist_nonneg k j]
    · have hkj' : k < j := lt_of_le_of_ne (not_lt.mp hjk) hkj
      rw [shiftDist_of_lt_ge_four hij hj4, shiftDist_of_lt_ge_four hkj' hj4]
      linarith [shiftDist_nonneg i k]
  · have h1 : 10 ≤ shiftDist i k := ten_le_shiftDist_of_ne hik
    have h2 : 10 ≤ shiftDist k j := ten_le_shiftDist_of_ne (fun h ↦ hkj h)
    have hle : shiftDist i j ≤ 15 := shiftDist_le_fifteen_of_le_three (by omega) (by omega)
    linarith

/-- `shiftDist` satisfies the metric axioms (`IsBMetric 1 shiftDist`). -/
theorem isBMetric_one_shiftDist : IsBMetric 1 shiftDist := by
  refine isBMetric_one_iff.mpr ⟨shiftDist_nonneg, shiftDist_eq_zero_iff, shiftDist_symm, ?_⟩
  intro x y z
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact shiftDist_triangle_of_lt hxy z
  · rw [shiftDist_self]
    linarith [shiftDist_nonneg x z, shiftDist_nonneg z x]
  · rw [shiftDist_symm x y, shiftDist_symm x z, shiftDist_symm z y, add_comm (shiftDist z x)]
    exact shiftDist_triangle_of_lt hyx z

/-- The power distance $d_b(x_i, x_j) = (d(x_i, x_j))^p$ on $\mathbb{N}$. -/
noncomputable def shiftBMetric (p : ℝ) (i j : ℕ) : ℝ :=
  shiftDist i j ^ p

/-- Definitional unfolding of `shiftBMetric`. -/
lemma shiftBMetric_def (p : ℝ) (i j : ℕ) :
    shiftBMetric p i j = shiftDist i j ^ p := rfl

/-- Pointwise evaluation formula for `shiftBMetric`. -/
@[simp, grind =]
lemma shiftBMetric_apply (p : ℝ) (i j : ℕ) :
    shiftBMetric p i j = shiftDist i j ^ p := rfl

/-- Symmetry of `shiftBMetric`. -/
lemma shiftBMetric_symm (p : ℝ) (i j : ℕ) : shiftBMetric p i j = shiftBMetric p j i := by
  simp only [shiftBMetric_apply, shiftDist_symm]

/-- Self-distance vanishes for `shiftBMetric p` whenever $p > 0$. -/
lemma shiftBMetric_self {p : ℝ} (hp : 0 < p) (i : ℕ) : shiftBMetric p i i = 0 := by
  simp [shiftBMetric_apply, hp.ne']

/-- For every $p \ge 1$, `shiftBMetric p` is a $b$-metric with constant $2^{p - 1}$. -/
theorem isBMetric_shiftBMetric {p : ℝ} (hp : 1 ≤ p) :
    IsBMetric ((2 : ℝ) ^ (p - 1)) (shiftBMetric p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine isBMetric_iff.mpr ⟨Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp),
    fun x y ↦ Real.rpow_nonneg (shiftDist_nonneg x y) p, fun x y ↦ ?_,
    fun x y ↦ shiftBMetric_symm p x y, fun x y z ↦ ?_⟩
  · rw [shiftBMetric_apply, Real.rpow_eq_zero (shiftDist_nonneg x y) hp0.ne',
      shiftDist_eq_zero_iff]
  · have htri : shiftDist x y ≤ shiftDist x z + shiftDist z y := by
      simpa using isBMetric_one_shiftDist.triangle x y z
    have hpow_le : shiftDist x y ^ p ≤ (shiftDist x z + shiftDist z y) ^ p :=
      Real.rpow_le_rpow (shiftDist_nonneg x y) htri hp0.le
    let a : NNReal := ⟨shiftDist x z, shiftDist_nonneg x z⟩
    let b : NNReal := ⟨shiftDist z y, shiftDist_nonneg z y⟩
    have hnn : (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) :=
      NNReal.rpow_add_le_mul_rpow_add_rpow a b hp
    have hreal : (shiftDist x z + shiftDist z y) ^ p ≤
        (2 : ℝ) ^ (p - 1) * (shiftDist x z ^ p + shiftDist z y ^ p) := by
      exact_mod_cast hnn
    simpa only [shiftBMetric_apply] using hpow_le.trans hreal

/-- At $p = 2$, `shiftBMetric 2` violates the ordinary triangle inequality at $(1, 3, 2)$
($225 > 100 + 100$), confirming that it is a genuine $b$-metric with $s = 2 > 1$. -/
theorem not_isBMetric_one_shiftBMetric_two : ¬ IsBMetric 1 (shiftBMetric 2) := by
  intro h
  have htri := h.triangle 2 3 1
  rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_symm 2 1,
    shiftDist_23, shiftDist_12, shiftDist_13] at htri
  norm_num at htri

/-- For every $p > 0$, `(ℕ, shiftBMetric p)` is a complete $b$-metric space (every Cauchy sequence
is eventually constant). -/
theorem isComplete_shiftBMetric {p : ℝ} (hp : 0 < p) : IsComplete (shiftBMetric p) := by
  intro u hu
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  obtain ⟨N, hN⟩ := hu ((10 : ℝ) ^ p) h10_pos
  have hev : ∀ n ≥ N, u n = u N := by
    intro n hn
    by_contra hne
    have h10 : (10 : ℝ) ≤ shiftDist (u n) (u N) := ten_le_shiftDist_of_ne hne
    have hpow : (10 : ℝ) ^ p ≤ shiftBMetric p (u n) (u N) := by
      rw [shiftBMetric_apply]
      exact Real.rpow_le_rpow (by norm_num) h10 hp.le
    linarith [hN n hn N le_rfl]
  refine ⟨u N, ?_⟩
  rw [convergesTo_iff]
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  rw [hev n hn, shiftBMetric_self hp (u N)]

/-! ### Shift Map, Fixed/Periodic Points, and MCPT / Graphic Contraction Claims -/

/-- The left shift map on $\mathbb{N}$: $f(0) = 0$ and $f(n + 1) = n$. -/
def shiftMap (n : ℕ) : ℕ := n - 1

/-- Definitional unfolding of `shiftMap`. -/
lemma shiftMap_def (n : ℕ) : shiftMap n = n - 1 := rfl

/-- Pointwise evaluation formula for `shiftMap`. -/
@[simp, grind =]
lemma shiftMap_apply (n : ℕ) : shiftMap n = n - 1 := rfl

private lemma shiftMap_iterate (k n : ℕ) : shiftMap^[k] n = n - k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [shiftMap_apply]
      omega

/-- The unique fixed point of `shiftMap` is $0$. -/
theorem fixedPoints_shiftMap : fixedPoints shiftMap = {0} := by
  ext n
  simp [IsFixedPt, shiftMap_apply]
  omega

/-- `shiftMap` has no periodic points other than $0$, hence no periodic points of prime period
$2$. -/
theorem minimalPeriod_ne_two_shiftMap (n : ℕ) : minimalPeriod shiftMap n ≠ 2 := by
  intro h2
  have hper := (Function.minimalPeriod_eq_two_iff.mp h2).1
  have hne := (Function.minimalPeriod_eq_two_iff.mp h2).2
  simp only [shiftMap_apply] at hper hne
  omega

/-- For every $p \ge 1$ satisfying $2 \cdot 14^p < 2 \cdot 10^p + 15^p$, `shiftMap` is an MCPT on
`(ℕ, shiftBMetric p)`. -/
theorem isMCPT_shiftBMetric_of_lt {p : ℝ} (hp : 1 ≤ p)
    (hlt : 2 * (14 : ℝ) ^ p < 2 * (10 : ℝ) ^ p + (15 : ℝ) ^ p) :
    IsMCPT (shiftBMetric p) shiftMap := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let d10 : ℝ := 2 * (10 : ℝ) ^ p
  let d14 : ℝ := (14 : ℝ) ^ p
  let d15 : ℝ := (15 : ℝ) ^ p
  have hd10_pos : 0 < d10 := by positivity
  have hd14_pos : 0 < d14 := by positivity
  have hd15_pos : 0 < d15 := by positivity
  let q1 : ℝ := 1 / 2
  let q2 : ℝ := d10 / (d10 + d14)
  let q3 : ℝ := (d10 + d14) / (d10 + d15)
  let q4 : ℝ := (2 * d14) / (d10 + d15)
  let q : ℝ := max q1 (max q2 (max q3 q4))
  have hq0 : 0 ≤ q := le_trans (by norm_num) (le_max_left q1 _)
  have h10lt15 : d10 / 2 < d15 := by
    have hpow : (10 : ℝ) ^ p < (15 : ℝ) ^ p :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) hp0
    dsimp [d10, d15]
    linarith
  have h14lt15 : d14 < d15 := Real.rpow_lt_rpow (by norm_num) (by norm_num) hp0
  have hq2_lt : q2 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hq3_lt : q3 < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hq4_lt : q4 < 1 := (div_lt_one (by positivity)).mpr hlt
  have hq_lt : q < 1 := max_lt (by norm_num) (max_lt hq2_lt (max_lt hq3_lt hq4_lt))
  refine ⟨q, hq0, hq_lt, fun i j k hij hjk hik ↦ ?_⟩
  wlog hij_lt : i < j generalizing i j k
  · have hji := this j i k hij.symm hik hjk (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
    rw [← bTrianglePerimeter_comm_left (isBMetric_shiftBMetric hp) (shiftMap i) (shiftMap j),
      ← bTrianglePerimeter_comm_left (isBMetric_shiftBMetric hp) i j]
    exact hji
  wlog hjk_lt : j < k generalizing i j k
  · have hkj : k < j := lt_of_le_of_ne (not_lt.mp hjk_lt) hjk.symm
    rcases lt_trichotomy i k with hik_lt | rfl | hki_lt
    · have hikj := this i k j hik (fun h ↦ hjk h.symm) hij hik_lt hkj
      rw [← bTrianglePerimeter_comm_right (isBMetric_shiftBMetric hp) (shiftMap i) (shiftMap j),
        ← bTrianglePerimeter_comm_right (isBMetric_shiftBMetric hp) i j]
      exact hikj
    · exact absurd rfl hik
    · have hkij := this k i j hik.symm hij hjk.symm hki_lt hij_lt
      calc
        bTrianglePerimeter (shiftBMetric p) (shiftMap i) (shiftMap j) (shiftMap k)
          = bTrianglePerimeter (shiftBMetric p) (shiftMap k) (shiftMap i) (shiftMap j) :=
            bTrianglePerimeter_rotate (shiftBMetric p) (shiftMap k) (shiftMap i) (shiftMap j)
        _ ≤ q * bTrianglePerimeter (shiftBMetric p) k i j := hkij
        _ = q * bTrianglePerimeter (shiftBMetric p) i j k := by
            rw [(bTrianglePerimeter_rotate (shiftBMetric p) k i j).symm]
  have h12 : q1 ≤ q := le_max_left _ _
  have hq2_le : q2 ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hq3_le : q3 ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hq4_le : q4 ≤ q := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  by_cases hk5 : 5 ≤ k
  · have hk4 : 4 ≤ k := by omega
    have hfk_ge4 : 4 ≤ shiftMap k := by simp only [shiftMap_apply]; omega
    have hfi_lt : shiftMap i < shiftMap k := by simp only [shiftMap_apply]; omega
    have hfj_lt : shiftMap j < shiftMap k := by simp only [shiftMap_apply]; omega
    have hdik : shiftBMetric p i k = ((3 : ℝ) ^ k) ^ p := by
      rw [shiftBMetric_apply, shiftDist_of_lt_ge_four (hij_lt.trans hjk_lt) hk4]
    have hdjk : shiftBMetric p j k = ((3 : ℝ) ^ k) ^ p := by
      rw [shiftBMetric_apply, shiftDist_of_lt_ge_four hjk_lt hk4]
    have hdki : shiftBMetric p k i = ((3 : ℝ) ^ k) ^ p := by
      rw [shiftBMetric_symm, hdik]
    have hfik : shiftBMetric p (shiftMap i) (shiftMap k) = ((3 : ℝ) ^ (k - 1)) ^ p := by
      rw [shiftBMetric_apply, shiftDist_of_lt_ge_four hfi_lt hfk_ge4]; rfl
    have hfjk : shiftBMetric p (shiftMap j) (shiftMap k) = ((3 : ℝ) ^ (k - 1)) ^ p := by
      rw [shiftBMetric_apply, shiftDist_of_lt_ge_four hfj_lt hfk_ge4]; rfl
    have hfki : shiftBMetric p (shiftMap k) (shiftMap i) = ((3 : ℝ) ^ (k - 1)) ^ p := by
      rw [shiftBMetric_symm, hfik]
    have hpow_rel : ((3 : ℝ) ^ k) ^ p = (3 : ℝ) ^ p * ((3 : ℝ) ^ (k - 1)) ^ p := by
      have hk_eq : k = 1 + (k - 1) := by omega
      conv_lhs => rw [hk_eq, pow_add, pow_one, Real.mul_rpow (by positivity) (by positivity)]
    have h3p : (3 : ℝ) ≤ (3 : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hp
    have hu_nn : 0 ≤ ((3 : ℝ) ^ (k - 1)) ^ p := Real.rpow_nonneg (by positivity) p
    by_cases hj5 : 5 ≤ j
    · have hj4 : 4 ≤ j := by omega
      have hfj_ge4 : 4 ≤ shiftMap j := by simp only [shiftMap_apply]; omega
      have hfi_lt_j : shiftMap i < shiftMap j := by simp only [shiftMap_apply]; omega
      have hdij : shiftBMetric p i j = ((3 : ℝ) ^ j) ^ p := by
        rw [shiftBMetric_apply, shiftDist_of_lt_ge_four hij_lt hj4]
      have hfij : shiftBMetric p (shiftMap i) (shiftMap j) = ((3 : ℝ) ^ (j - 1)) ^ p := by
        rw [shiftBMetric_apply, shiftDist_of_lt_ge_four hfi_lt_j hfj_ge4]; rfl
      have hpow_j : ((3 : ℝ) ^ j) ^ p = (3 : ℝ) ^ p * ((3 : ℝ) ^ (j - 1)) ^ p := by
        have hj_eq : j = 1 + (j - 1) := by omega
        conv_lhs => rw [hj_eq, pow_add, pow_one, Real.mul_rpow (by positivity) (by positivity)]
      have hPlhs : bTrianglePerimeter (shiftBMetric p) (shiftMap i) (shiftMap j) (shiftMap k) =
          ((3 : ℝ) ^ (j - 1)) ^ p + 2 * ((3 : ℝ) ^ (k - 1)) ^ p := by
        rw [bTrianglePerimeter_apply, hfij, hfjk, hfki]; ring
      have hPrhs : bTrianglePerimeter (shiftBMetric p) i j k =
          (3 : ℝ) ^ p * (((3 : ℝ) ^ (j - 1)) ^ p + 2 * ((3 : ℝ) ^ (k - 1)) ^ p) := by
        rw [bTrianglePerimeter_apply, hdij, hdjk, hdki, hpow_j, hpow_rel]; ring
      have hP_nn : 0 ≤ bTrianglePerimeter (shiftBMetric p) i j k :=
        bTrianglePerimeter_nonneg (isBMetric_shiftBMetric hp) i j k
      have hle_half :
          bTrianglePerimeter (shiftBMetric p) (shiftMap i) (shiftMap j) (shiftMap k) ≤
            (1 / 2) * bTrianglePerimeter (shiftBMetric p) i j k := by
        rw [hPlhs, hPrhs]
        have hj_nn : 0 ≤ ((3 : ℝ) ^ (j - 1)) ^ p := Real.rpow_nonneg (by positivity) p
        nlinarith
      exact hle_half.trans (mul_le_mul_of_nonneg_right h12 hP_nn)
    · have hj4 : j ≤ 4 := by omega
      have hfi3 : shiftMap i ≤ 3 := by simp only [shiftMap_apply]; omega
      have hfj3 : shiftMap j ≤ 3 := by simp only [shiftMap_apply]; omega
      have hfij_le15 : shiftBMetric p (shiftMap i) (shiftMap j) ≤ (15 : ℝ) ^ p := by
        rw [shiftBMetric_apply]
        exact Real.rpow_le_rpow (shiftDist_nonneg _ _) (shiftDist_le_fifteen_of_le_three hfi3 hfj3)
          hp0.le
      have h81_le : (15 : ℝ) ^ p ≤ ((3 : ℝ) ^ (k - 1)) ^ p := by
        have h15_81 : (15 : ℝ) ≤ (3 : ℝ) ^ (k - 1) := by
          calc
            (15 : ℝ) ≤ (3 : ℝ) ^ 4 := by norm_num
            _ ≤ (3 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact Real.rpow_le_rpow (by norm_num) h15_81 hp0.le
      have hPlhs_le : bTrianglePerimeter (shiftBMetric p) (shiftMap i) (shiftMap j) (shiftMap k) ≤
          3 * ((3 : ℝ) ^ (k - 1)) ^ p := by
        rw [bTrianglePerimeter_apply, hfjk, hfki]
        linarith [hfij_le15.trans h81_le]
      have hdij_nn : 0 ≤ shiftBMetric p i j :=
        (isBMetric_shiftBMetric hp).nonneg i j
      have hPrhs_ge : 6 * ((3 : ℝ) ^ (k - 1)) ^ p ≤
          bTrianglePerimeter (shiftBMetric p) i j k := by
        rw [bTrianglePerimeter_apply, hdjk, hdki, hpow_rel]
        nlinarith
      have hP_nn : 0 ≤ bTrianglePerimeter (shiftBMetric p) i j k :=
        bTrianglePerimeter_nonneg (isBMetric_shiftBMetric hp) i j k
      have hle_half :
          bTrianglePerimeter (shiftBMetric p) (shiftMap i) (shiftMap j) (shiftMap k) ≤
            (1 / 2) * bTrianglePerimeter (shiftBMetric p) i j k := by
        linarith
      exact hle_half.trans (mul_le_mul_of_nonneg_right h12 hP_nn)
  · by_cases hk4 : k = 4
    · subst hk4
      have hfi3 : shiftMap i ≤ 3 := by simp only [shiftMap_apply]; omega
      have hfj3 : shiftMap j ≤ 3 := by simp only [shiftMap_apply]; omega
      have hfk3 : shiftMap 4 ≤ 3 := by norm_num [shiftMap_apply]
      have hfij_le : shiftBMetric p (shiftMap i) (shiftMap j) ≤ (15 : ℝ) ^ p := by
        rw [shiftBMetric_apply]
        exact Real.rpow_le_rpow (shiftDist_nonneg _ _) (shiftDist_le_fifteen_of_le_three hfi3 hfj3)
          hp0.le
      have hfjk_le : shiftBMetric p (shiftMap j) (shiftMap 4) ≤ (15 : ℝ) ^ p := by
        rw [shiftBMetric_apply]
        exact Real.rpow_le_rpow (shiftDist_nonneg _ _) (shiftDist_le_fifteen_of_le_three hfj3 hfk3)
          hp0.le
      have hfki_le : shiftBMetric p (shiftMap 4) (shiftMap i) ≤ (15 : ℝ) ^ p := by
        rw [shiftBMetric_apply]
        exact Real.rpow_le_rpow (shiftDist_nonneg _ _) (shiftDist_le_fifteen_of_le_three hfk3 hfi3)
          hp0.le
      have h3_le_5p : (3 : ℝ) ≤ (5 : ℝ) ^ p := by
        have h5 : (5 : ℝ) ≤ (5 : ℝ) ^ p := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5) hp
        linarith
      have h315 : 3 * (15 : ℝ) ^ p ≤ (81 : ℝ) ^ p := by
        calc
          3 * (15 : ℝ) ^ p ≤ (5 : ℝ) ^ p * (15 : ℝ) ^ p :=
            mul_le_mul_of_nonneg_right h3_le_5p (Real.rpow_nonneg (by positivity) p)
          _ = (75 : ℝ) ^ p := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            norm_num
          _ ≤ (81 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) (by norm_num) hp0.le
      have hdik : shiftBMetric p i 4 = (81 : ℝ) ^ p := by
        rw [shiftBMetric_apply, shiftDist_of_lt_ge_four (hij_lt.trans hjk_lt) le_rfl]
        norm_num
      have hdjk : shiftBMetric p j 4 = (81 : ℝ) ^ p := by
        rw [shiftBMetric_apply, shiftDist_of_lt_ge_four hjk_lt le_rfl]
        norm_num
      have hdki : shiftBMetric p 4 i = (81 : ℝ) ^ p := by rw [shiftBMetric_symm, hdik]
      have hdij_nn : 0 ≤ shiftBMetric p i j := (isBMetric_shiftBMetric hp).nonneg i j
      have hP_nn : 0 ≤ bTrianglePerimeter (shiftBMetric p) i j 4 :=
        bTrianglePerimeter_nonneg (isBMetric_shiftBMetric hp) i j 4
      have hle_half :
          bTrianglePerimeter (shiftBMetric p) (shiftMap i) (shiftMap j) (shiftMap 4) ≤
            (1 / 2) * bTrianglePerimeter (shiftBMetric p) i j 4 := by
        rw [bTrianglePerimeter_apply, bTrianglePerimeter_apply, hdjk, hdki]
        linarith
      exact hle_half.trans (mul_le_mul_of_nonneg_right h12 hP_nn)
    · have hk3 : k ≤ 3 := by omega
      have hP_nn : 0 ≤ bTrianglePerimeter (shiftBMetric p) i j k :=
        bTrianglePerimeter_nonneg (isBMetric_shiftBMetric hp) i j k
      have hd10_lt_14 : (10 : ℝ) ^ p < (14 : ℝ) ^ p :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) hp0
      interval_cases k <;> interval_cases j <;> interval_cases i
      · have hlhs : bTrianglePerimeter (shiftBMetric p) (shiftMap 0) (shiftMap 1) (shiftMap 2) =
            d10 := by
          change shiftBMetric p 0 0 + shiftBMetric p 0 1 + shiftBMetric p 1 0 = d10
          rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_self,
            shiftDist_symm 1 0, shiftDist_01, Real.zero_rpow hp0.ne']
          dsimp [d10]
          ring
        have hrhs : bTrianglePerimeter (shiftBMetric p) 0 1 2 = d10 + d14 := by
          change shiftBMetric p 0 1 + shiftBMetric p 1 2 + shiftBMetric p 2 0 = d10 + d14
          rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_symm 2 0,
            shiftDist_01, shiftDist_12, shiftDist_02]
          dsimp [d10, d14]
          ring
        rw [hlhs, hrhs]
        have hq2_eq : q2 * (d10 + d14) = d10 := div_mul_cancel₀ d10 (by positivity)
        calc
          d10 = q2 * (d10 + d14) := hq2_eq.symm
          _ ≤ q * (d10 + d14) := mul_le_mul_of_nonneg_right hq2_le (by positivity)
      · have hlhs : bTrianglePerimeter (shiftBMetric p) (shiftMap 0) (shiftMap 1) (shiftMap 3) =
            2 * d14 := by
          change shiftBMetric p 0 0 + shiftBMetric p 0 2 + shiftBMetric p 2 0 = 2 * d14
          rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_self,
            shiftDist_symm 2 0, shiftDist_02, Real.zero_rpow hp0.ne']
          dsimp [d14]
          ring
        have hrhs : bTrianglePerimeter (shiftBMetric p) 0 1 3 = d10 + d15 := by
          change shiftBMetric p 0 1 + shiftBMetric p 1 3 + shiftBMetric p 3 0 = d10 + d15
          rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_symm 3 0,
            shiftDist_01, shiftDist_13, shiftDist_03]
          dsimp [d10, d15]
          ring
        rw [hlhs, hrhs]
        have hq4_eq : q4 * (d10 + d15) = 2 * d14 := div_mul_cancel₀ (2 * d14) (by positivity)
        calc
          2 * d14 = q4 * (d10 + d15) := hq4_eq.symm
          _ ≤ q * (d10 + d15) := mul_le_mul_of_nonneg_right hq4_le (by positivity)
      · have hlhs : bTrianglePerimeter (shiftBMetric p) (shiftMap 0) (shiftMap 2) (shiftMap 3) =
            d10 + d14 := by
          change shiftBMetric p 0 1 + shiftBMetric p 1 2 + shiftBMetric p 2 0 = d10 + d14
          rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_symm 2 0,
            shiftDist_01, shiftDist_12, shiftDist_02]
          dsimp [d10, d14]
          ring
        have hrhs : bTrianglePerimeter (shiftBMetric p) 0 2 3 = d14 + 2 * d15 := by
          change shiftBMetric p 0 2 + shiftBMetric p 2 3 + shiftBMetric p 3 0 = d14 + 2 * d15
          rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_symm 3 0,
            shiftDist_02, shiftDist_23, shiftDist_03]
          dsimp [d14, d15]
          ring
        rw [hlhs, hrhs]
        have hq3_eq : q3 * (d10 + d15) = d10 + d14 :=
          div_mul_cancel₀ (d10 + d14) (by positivity)
        have hden : d10 + d15 ≤ d14 + 2 * d15 := by
          dsimp [d10, d14, d15]
          linarith
        have hq3_nn : 0 ≤ q3 := div_nonneg (by positivity) (by positivity)
        calc
          d10 + d14 = q3 * (d10 + d15) := hq3_eq.symm
          _ ≤ q3 * (d14 + 2 * d15) := mul_le_mul_of_nonneg_left hden hq3_nn
          _ ≤ q * (d14 + 2 * d15) := mul_le_mul_of_nonneg_right hq3_le (by positivity)
      · have hlhs : bTrianglePerimeter (shiftBMetric p) (shiftMap 1) (shiftMap 2) (shiftMap 3) =
            d10 + d14 := by
          change shiftBMetric p 0 1 + shiftBMetric p 1 2 + shiftBMetric p 2 0 = d10 + d14
          rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_symm 2 0,
            shiftDist_01, shiftDist_12, shiftDist_02]
          dsimp [d10, d14]
          ring
        have hrhs : bTrianglePerimeter (shiftBMetric p) 1 2 3 = d10 + d15 := by
          change shiftBMetric p 1 2 + shiftBMetric p 2 3 + shiftBMetric p 3 1 = d10 + d15
          rw [shiftBMetric_apply, shiftBMetric_apply, shiftBMetric_apply, shiftDist_symm 3 1,
            shiftDist_12, shiftDist_23, shiftDist_13]
          dsimp [d10, d15]
          ring
        rw [hlhs, hrhs]
        have hq3_eq : q3 * (d10 + d15) = d10 + d14 :=
          div_mul_cancel₀ (d10 + d14) (by positivity)
        calc
          d10 + d14 = q3 * (d10 + d15) := hq3_eq.symm
          _ ≤ q * (d10 + d15) := mul_le_mul_of_nonneg_right hq3_le (by positivity)

/-- In particular, `shiftMap` is an MCPT on `(ℕ, shiftBMetric p)` for every $p \in [1, 2]$. -/
theorem isMCPT_shiftBMetric_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (1 : ℝ) 2) :
    IsMCPT (shiftBMetric p) shiftMap := by
  have hp1 : 1 ≤ p := hp.1
  have hp2 : p ≤ 2 := hp.2
  have h14 : (14 / 15 : ℝ) ^ p ≤ (14 / 15 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hp1
  have h10 : (10 / 15 : ℝ) ^ (2 : ℝ) ≤ (10 / 15 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hp2
  have hdiv : 2 * (14 / 15 : ℝ) ^ p < 2 * (10 / 15 : ℝ) ^ p + 1 := by
    norm_num at h14 h10
    linarith
  have h15_pos : (0 : ℝ) < (15 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hlt : 2 * (14 : ℝ) ^ p < 2 * (10 : ℝ) ^ p + (15 : ℝ) ^ p := by
    have hmul := mul_lt_mul_of_pos_right hdiv h15_pos
    rw [add_mul, one_mul, mul_assoc, mul_assoc,
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)] at hmul
    norm_num at hmul
    exact hmul
  exact isMCPT_shiftBMetric_of_lt hp1 hlt

/-- Explicit $p = 1$ ($s = 1$) instance: `shiftMap` is an MCPT on `(ℕ, shiftBMetric 1)`. -/
theorem isMCPT_shiftBMetric_one : IsMCPT (shiftBMetric 1) shiftMap :=
  isMCPT_shiftBMetric_of_mem_Icc ⟨le_rfl, by norm_num⟩

/-- Explicit $p = 2$ ($s = 2$) instance: `shiftMap` is an MCPT on `(ℕ, shiftBMetric 2)`. -/
theorem isMCPT_shiftBMetric_two : IsMCPT (shiftBMetric 2) shiftMap :=
  isMCPT_shiftBMetric_of_mem_Icc ⟨by norm_num, le_rfl⟩

/-- Neither `shiftMap` nor `shiftMap^[2]` is a graphic contraction on `(ℕ, shiftBMetric p)`
for any $p \in \mathbb{R}$. -/
theorem not_isGraphicContraction_shiftMap (p : ℝ) :
    ¬ IsGraphicContraction (shiftBMetric p) shiftMap := by
  rintro ⟨q, _, hq_lt, hbound⟩
  have h2 := hbound 2
  change shiftBMetric p 0 1 ≤ q * shiftBMetric p 1 2 at h2
  rw [shiftBMetric_apply, shiftBMetric_apply, shiftDist_01, shiftDist_12] at h2
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  nlinarith

/-- The second iterate `shiftMap^[2]` is not a graphic contraction on `(ℕ, shiftBMetric p)`
for any $p \in \mathbb{R}$. -/
theorem not_isGraphicContraction_shiftMap_sq (p : ℝ) :
    ¬ IsGraphicContraction (shiftBMetric p) (shiftMap^[2]) := by
  rintro ⟨q, _, hq_lt, hbound⟩
  have h3 := hbound 3
  change shiftBMetric p 0 1 ≤ q * shiftBMetric p 1 3 at h3
  rw [shiftBMetric_apply, shiftBMetric_apply, shiftDist_01, shiftDist_13] at h3
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  nlinarith

/-- For every $p > 0$, the third iterate `shiftMap^[3]` is a graphic contraction on
`(ℕ, shiftBMetric p)` with exact constant $(10 / 81)^p < 1$. -/
theorem isGraphicContractionWith_shiftMap_cube {p : ℝ} (hp : 0 < p) :
    IsGraphicContractionWith (shiftBMetric p) ((10 / 81 : ℝ) ^ p) (shiftMap^[3]) := by
  have hq0 : 0 ≤ (10 / 81 : ℝ) ^ p := Real.rpow_nonneg (by positivity) p
  have hq_lt : (10 / 81 : ℝ) ^ p < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) hp
  refine ⟨hq0, hq_lt, fun n ↦ ?_⟩
  rw [shiftMap_iterate, shiftMap_iterate]
  rcases le_or_gt n 3 with hn3 | hn4
  · have hzero : n - 3 = 0 := Nat.sub_eq_zero_of_le hn3
    rw [hzero]
    simp only [Nat.zero_sub, shiftBMetric_apply, shiftDist_self, Real.zero_rpow hp.ne']
    exact mul_nonneg hq0 (Real.rpow_nonneg (shiftDist_nonneg _ _) p)
  · have hstep4 : n = 4 ∨ n = 5 ∨ 6 ≤ n := by omega
    rcases hstep4 with rfl | rfl | hn6
    · change shiftBMetric p 0 1 ≤ (10 / 81 : ℝ) ^ p * shiftBMetric p 1 4
      rw [shiftBMetric_apply, shiftBMetric_apply, shiftDist_01,
        shiftDist_of_lt_ge_four (by omega : 1 < 4) le_rfl]
      rw [show (3 : ℝ) ^ 4 = (81 : ℝ) by norm_num,
        show (10 / 81 : ℝ) ^ p = (10 : ℝ) ^ p / (81 : ℝ) ^ p from
          Real.div_rpow (by positivity) (by positivity) p,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) p).ne']
    · change shiftBMetric p 0 2 ≤ (10 / 81 : ℝ) ^ p * shiftBMetric p 2 5
      rw [shiftBMetric_apply, shiftBMetric_apply, shiftDist_02,
        shiftDist_of_lt_ge_four (by omega : 2 < 5) (by omega)]
      rw [show (3 : ℝ) ^ 5 = (243 : ℝ) by norm_num,
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by norm_num) hp.le
    · have hd1 : shiftDist (n - 3 - 3) (n - 3) ≤ (3 : ℝ) ^ (n - 3) :=
        shiftDist_le_three_pow_of_lt (by omega) (by omega)
      have hd2 : shiftDist (n - 3) n = (3 : ℝ) ^ n :=
        shiftDist_of_lt_ge_four (by omega) (by omega)
      have hratio : ((3 : ℝ) ^ (n - 3)) ^ p ≤ (10 / 81 : ℝ) ^ p * ((3 : ℝ) ^ n) ^ p := by
        have hn_eq : n = 3 + (n - 3) := by omega
        have h3n : (3 : ℝ) ^ n = 27 * (3 : ℝ) ^ (n - 3) := by
          conv_lhs => rw [hn_eq, pow_add, show (3 : ℝ) ^ 3 = 27 by norm_num]
        rw [h3n, ← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hp.le
        have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (n - 3) := by positivity
        nlinarith
      rw [shiftBMetric_apply, shiftBMetric_apply, hd2]
      calc
        shiftDist (n - 3 - 3) (n - 3) ^ p ≤ ((3 : ℝ) ^ (n - 3)) ^ p :=
          Real.rpow_le_rpow (shiftDist_nonneg _ _) hd1 hp.le
        _ ≤ (10 / 81 : ℝ) ^ p * ((3 : ℝ) ^ n) ^ p := hratio

end Papers.arxiv_2606_30954

