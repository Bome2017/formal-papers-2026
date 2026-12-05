module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.ErrataMellinBarnes
public import Papers.arxiv_2603_12438.ErrataQMellinBarnes
public import Papers.arxiv_2603_12438.GaussianAndMatrix
public import Papers.arxiv_2603_12438.QSklyaninDet

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples for Source Discrepancies in `arXiv:2603.12438v1`

This module formalizes concrete counterexamples on genuine carriers under all standing domain
hypotheses for the Sections 1–2 mathematical discrepancies in Taro Kimura, *"Determinantal
formulas for Sklyanin--Whittaker integrals"* (`arXiv:2603.12438v1`, `draft.v1.tex`) documented in
`Papers/arxiv_2603_12438/README.md`, and re-exports the Sections 3–4 counterexamples from
`Papers.arxiv_2603_12438.ErrataMellinBarnes` and
`Papers.arxiv_2603_12438.ErrataQMellinBarnes`, all verified under standard Lean axioms.

## Main declarations

* `erratum_lemma2_2_four_pi_sq`, `erratum_prop2_3_B2_gaussian`, `erratum_prop2_3_C2_gaussian`:
  Lemma 2.2 (Eq. (2.3) / Eq. (1.4)) prints $(4\pi)^{-N_G}$ instead of $(4\pi^2)^{-N_G}$, and
  Proposition 2.3 (Eqs. (2.7b)–(2.7c)) uses row-indexed shifts $i + \frac{1}{2}$ and $i + 1$
  rather than column-indexed shifts $n - \frac{1}{2} - j$ and $n - j$, causing the printed
  $2 \times 2$ determinants to vanish on the normalized Gaussian weight while
  $Z_{B_2}, Z_{C_2} > 0$.
* `printedNegThetaCoeff`, `erratum_lemma2_12_neg_coeff`, `printedQSWDetA`,
  `erratum_prop2_13_A2_sum_inside_det`, `printedQSWDetB`, `erratum_prop2_13_B1_period`:
  Lemma 2.12 (Eq. (2.34)) shifts the triangular/linear $q$-exponents for $m < 0$, causing the
  $n = 0$ and $n = 1$ summands at $m = -1$ to cancel
  (`printedNegThetaCoeff q (-1) = thetaInvCoeff q (-1)` for $\lVert q \rVert < 1$) while producing
  an unequal coefficient at $m = -2$, $q = 1/2$; Proposition 2.13 (Eq. (2.35a)) places
  $\sum_{k \in \mathbb{Z}} c_k t^k$ inside $\det_{1 \le i,j \le n}$ rather than outside (refuted
  against `qSklyaninWhittakerIntegral .A 2 (1 / 4) w` at $t \in \{1/2, -1/2\}$), and Eq. (2.35b)
  prints period $2n + 1$ instead of $2n - 1$ (refuted against
  `qSklyaninWhittakerIntegral .B 1 (1 / 4) w` for $w(z) = z^2 + z^{-2}$).
-/

public section

namespace Papers.arxiv_2603_12438

open Complex Matrix
open scoped BigOperators

private lemma three_lt_pi : (3 : ℝ) < Real.pi := by
  have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
  rw [Real.sin_pi_div_six] at h; linarith

/-! ### 1. Lemma 2.2 (Eq. 2.3) and Proposition 2.3 (Eqs. 2.7b–2.7c) -/

/-- **Counterexample to Lemma 2.2 (Eq. 2.3 / Eq. 1.4)**: at $y = 2\pi$,
$\lvert\Gamma(\mathrm{i})\rvert^{-2} = \frac{\sinh \pi}{\pi}$, whereas the printed formula
$\frac{1}{4\pi} y \, \mathrm{sh}(y)$ with $4\pi$ instead of $4\pi^2$ evaluates to
$\sinh \pi \neq \frac{\sinh \pi}{\pi}$. -/
theorem erratum_lemma2_2_four_pi_sq :
    sklyaninSingleFactor (2 * Real.pi) = Real.sinh Real.pi / Real.pi ∧
      (4 * Real.pi)⁻¹ * ((2 * Real.pi) * sh (2 * Real.pi)) = Real.sinh Real.pi ∧
      sklyaninSingleFactor (2 * Real.pi) ≠
        (4 * Real.pi)⁻¹ * ((2 * Real.pi) * sh (2 * Real.pi)) := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : 2 * Real.pi / 2 = Real.pi := by field_simp
  have htrue : sklyaninSingleFactor (2 * Real.pi) = Real.sinh Real.pi / Real.pi := by
    rw [sklyaninSingleFactor_eq, sh_eq_two_mul_sinh, harg]; field_simp [hpi0]; ring
  have hprinted : (4 * Real.pi)⁻¹ * ((2 * Real.pi) * sh (2 * Real.pi)) = Real.sinh Real.pi := by
    rw [sh_eq_two_mul_sinh, harg]; field_simp [hpi0]; ring
  refine ⟨htrue, hprinted, fun heq ↦ ?_⟩
  rw [htrue, hprinted] at heq
  have hsinh_pos : 0 < Real.sinh Real.pi := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (by linarith [Real.pi_pos] : -Real.pi < Real.pi)]
  have hmul : Real.sinh Real.pi * (Real.pi - 1) = 0 := by
    have h := congrArg (fun x : ℝ ↦ x * Real.pi) heq
    simp only [div_mul_cancel₀ _ hpi0] at h; linarith
  rcases mul_eq_zero.mp hmul with h0 | h1 <;> linarith [three_lt_pi]

/-- Printed determinant formula in Eq. (2.7b) of `arXiv:2603.12438v1` for type $B_n$, using the
row index $i$ instead of the column-dependent shift $n - \frac{1}{2} - j$. -/
noncomputable def printedSWDetB (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / (4 * Real.pi) ^ (n ^ 2)) *
    (Matrix.of fun i _j : Fin n ↦
      (1 / 2 : ℝ) *
        (sklyaninMoment w (2 * i.1 + 1) ((i.1 : ℝ) + 1 / 2) -
          sklyaninMoment w (2 * i.1 + 1) (-((i.1 : ℝ) + 1 / 2)))).det

/-- Definitional unfolding of `printedSWDetB`. -/
theorem printedSWDetB_def (w : ℝ → ℝ) (n : ℕ) :
    printedSWDetB w n =
      (1 / (4 * Real.pi) ^ (n ^ 2)) *
        (Matrix.of fun i _j : Fin n ↦
          (1 / 2 : ℝ) *
            (sklyaninMoment w (2 * i.1 + 1) ((i.1 : ℝ) + 1 / 2) -
              sklyaninMoment w (2 * i.1 + 1) (-((i.1 : ℝ) + 1 / 2)))).det := by rfl

/-- Printed determinant formula in Eq. (2.7c) of `arXiv:2603.12438v1` for type $C_n$, using the
row index $i$ instead of the column-dependent shift $n - j$. -/
noncomputable def printedSWDetC (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n / (4 * Real.pi) ^ (n ^ 2)) *
    (Matrix.of fun i _j : Fin n ↦
      (1 / 2 : ℝ) *
        (sklyaninMoment w (2 * i.1 + 1) ((i.1 : ℝ) + 1) -
          sklyaninMoment w (2 * i.1 + 1) (-((i.1 : ℝ) + 1)))).det

/-- Definitional unfolding of `printedSWDetC`. -/
theorem printedSWDetC_def (w : ℝ → ℝ) (n : ℕ) :
    printedSWDetC w n =
      ((2 : ℝ) ^ n / (4 * Real.pi) ^ (n ^ 2)) *
        (Matrix.of fun i _j : Fin n ↦
          (1 / 2 : ℝ) *
            (sklyaninMoment w (2 * i.1 + 1) ((i.1 : ℝ) + 1) -
              sklyaninMoment w (2 * i.1 + 1) (-((i.1 : ℝ) + 1)))).det := by rfl

private lemma prop2_3_gaussian_factor_ne_zero (c : ℝ) (k : ℕ) :
    Real.exp c / ((2 : ℝ) ^ k * Real.pi ^ (2 * (2 : ℝ) ^ 2 + (2 : ℝ) / 2)) *
      (Real.barnesG ((2 : ℝ) + 1) * Real.barnesG ((2 : ℝ) + 3 / 2) / Real.barnesG (3 / 2)) ≠ 0 :=
  mul_ne_zero
    (div_ne_zero (Real.exp_ne_zero _)
      (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos Real.pi_pos _).ne'))
    (div_ne_zero (mul_ne_zero (Real.barnesG_ne_zero_of_pos (by norm_num))
        (Real.barnesG_ne_zero_of_pos (by norm_num)))
      (Real.barnesG_ne_zero_of_pos (by norm_num)))

/-- **Counterexample to Eq. (2.7b)**: for $n = 2$ and the normalized Gaussian weight
`gaussianWeight`, the printed determinant `printedSWDetB gaussianWeight 2` vanishes because its
two columns are identical, whereas `sklyaninWhittakerIntegral .B 2 gaussianWeight ≠ 0`. -/
theorem erratum_prop2_3_B2_gaussian :
    printedSWDetB gaussianWeight 2 = 0 ∧
      sklyaninWhittakerIntegral .B 2 gaussianWeight ≠ printedSWDetB gaussianWeight 2 := by
  have hprinted : printedSWDetB gaussianWeight 2 = 0 := by
    rw [printedSWDetB, Matrix.det_fin_two]; simp only [Matrix.of_apply]; ring
  have hne : sklyaninWhittakerIntegral .B 2 gaussianWeight ≠ 0 := by
    rw [gaussian_sklyaninWhittakerIntegral_B (by omega : 1 ≤ 2)]
    exact prop2_3_gaussian_factor_ne_zero _ (2 * (2 + 1))
  exact ⟨hprinted, by rwa [hprinted]⟩

/-- **Counterexample to Eq. (2.7c)**: for $n = 2$ and `gaussianWeight`, the printed determinant
`printedSWDetC gaussianWeight 2` vanishes identically, whereas
`sklyaninWhittakerIntegral .C 2 gaussianWeight ≠ 0`. -/
theorem erratum_prop2_3_C2_gaussian :
    printedSWDetC gaussianWeight 2 = 0 ∧
      sklyaninWhittakerIntegral .C 2 gaussianWeight ≠ printedSWDetC gaussianWeight 2 := by
  have hprinted : printedSWDetC gaussianWeight 2 = 0 := by
    rw [printedSWDetC, Matrix.det_fin_two]; simp only [Matrix.of_apply]; ring
  have hne : sklyaninWhittakerIntegral .C 2 gaussianWeight ≠ 0 := by
    rw [gaussian_sklyaninWhittakerIntegral_C (by omega : 1 ≤ 2)]
    exact prop2_3_gaussian_factor_ne_zero _ (2 * (2 - 1))
  exact ⟨hprinted, by rwa [hprinted]⟩

/-! ### 2. Lemma 2.12 (Eq. 2.34) and Proposition 2.13 (Eqs. 2.35a–2.35b) -/

/-- $n$-th summand of the printed negative-index coefficient formula in Eq. (2.34) of
`arXiv:2603.12438v1` for $m < 0$. -/
noncomputable def printedNegThetaCoeffTerm (q : ℂ) (m : ℤ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n.choose 2) * q ^ ((Int.natAbs m - 1) * (n + 1))

/-- Definitional unfolding of `printedNegThetaCoeffTerm`. -/
theorem printedNegThetaCoeffTerm_def (q : ℂ) (m : ℤ) (n : ℕ) :
    printedNegThetaCoeffTerm q m n =
      (-1 : ℂ) ^ n * q ^ (n.choose 2) * q ^ ((Int.natAbs m - 1) * (n + 1)) := by rfl

/-- Printed negative-index coefficient $c_m$ in Eq. (2.34) of `arXiv:2603.12438v1` for $m < 0$. -/
noncomputable def printedNegThetaCoeff (q : ℂ) (m : ℤ) : ℂ :=
  (TauCeti.qPochhammerInf q q ^ 2)⁻¹ * ∑' n : ℕ, printedNegThetaCoeffTerm q m n

/-- Definitional unfolding of `printedNegThetaCoeff`. -/
theorem printedNegThetaCoeff_def (q : ℂ) (m : ℤ) :
    printedNegThetaCoeff q m =
      (TauCeti.qPochhammerInf q q ^ 2)⁻¹ * ∑' n : ℕ, printedNegThetaCoeffTerm q m n := by rfl

private lemma summable_norm_printedNegThetaCoeffTerm {q : ℂ} (hq : ‖q‖ < 1) (m : ℤ) :
    Summable (fun n : ℕ ↦ ‖printedNegThetaCoeffTerm q m n‖) := by
  rw [← summable_nat_add_iff 2]
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  simp only [printedNegThetaCoeffTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [← pow_add]
  have hc : k + 1 ≤ (k + 2).choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)

private lemma printedNegThetaCoeff_neg_one_eq {q : ℂ} (hq : ‖q‖ < 1) :
    printedNegThetaCoeff q (-1) = thetaInvCoeff q (-1) := by
  have hs := (summable_norm_printedNegThetaCoeffTerm hq (-1)).of_norm
  have hsplit : (∑' n : ℕ, printedNegThetaCoeffTerm q (-1) n) =
      ∑' k : ℕ, printedNegThetaCoeffTerm q (-1) (k + 2) := by
    have h := (hs.sum_add_tsum_nat_add 2).symm
    have h0 : ∑ i ∈ Finset.range 2, printedNegThetaCoeffTerm q (-1) i = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [printedNegThetaCoeffTerm]
    rw [h0, zero_add] at h; exact h
  have hshift : ∀ k : ℕ, printedNegThetaCoeffTerm q (-1) (k + 2) =
      (-1 : ℂ) ^ k * q ^ ((k + 1).choose 2 + (-(-1 : ℤ)).toNat * (k + 1)) := fun k ↦ by
    dsimp only [printedNegThetaCoeffTerm]
    have hch : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [show Int.natAbs (-1 : ℤ) - 1 = 0 by decide, show (-(-1 : ℤ)).toNat = 1 by decide,
      zero_mul, pow_zero, mul_one, show (-1 : ℂ) ^ (k + 2) = (-1 : ℂ) ^ k by rw [pow_add]; norm_num,
      hch, one_mul]
  rw [printedNegThetaCoeff, hsplit]; simp_rw [hshift]
  simp only [thetaInvCoeff_def, show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte]

private lemma tsum_geom_half_tail {f : ℕ → ℂ} (N : ℕ) {c : ℝ} (_hc : 0 ≤ c)
    (hle : ∀ k : ℕ, ‖f (k + N)‖ ≤ c * (1 / 2 : ℝ) ^ k) :
    Summable f ∧ ‖∑' k : ℕ, f (k + N)‖ ≤ 2 * c := by
  have hs_geom : Summable fun k : ℕ ↦ c * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left c
  have hs_tail : Summable fun k : ℕ ↦ ‖f (k + N)‖ :=
    hs_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine ⟨(summable_nat_add_iff N).mp hs_tail.of_norm, ?_⟩
  calc ‖∑' k : ℕ, f (k + N)‖ ≤ ∑' k : ℕ, ‖f (k + N)‖ := norm_tsum_le_tsum_norm hs_tail
    _ ≤ ∑' k : ℕ, c * (1 / 2 : ℝ) ^ k := hs_tail.tsum_le_tsum hle hs_geom
    _ = 2 * c := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private lemma printedNegThetaCoeff_neg_two_ne :
    printedNegThetaCoeff (1 / 2) (-2) ≠ thetaInvCoeff (1 / 2) (-2) := by
  let q : ℂ := 1 / 2
  have hq : ‖q‖ < 1 := by dsimp [q]; norm_num
  have hpref : (TauCeti.qPochhammerInf q q ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
  have ⟨hs_p, htail_p⟩ := tsum_geom_half_tail (f := printedNegThetaCoeffTerm q (-2)) 3
    (by norm_num : (0 : ℝ) ≤ 1 / 128) fun k ↦ by
      simp only [printedNegThetaCoeffTerm, q, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
        show Int.natAbs (-2 : ℤ) - 1 = 1 by decide, ← pow_add]
      have : 3 ≤ (k + 3).choose 2 :=
        le_trans (by decide : 3 ≤ Nat.choose 3 2) (Nat.choose_le_choose 2 (by omega))
      calc (1 / 2 : ℝ) ^ ((k + 3).choose 2 + (k + 3 + 1))
        _ ≤ (1 / 2 : ℝ) ^ (7 + k) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_add]; norm_num
  have hhead_p : (∑ n ∈ Finset.range 3, printedNegThetaCoeffTerm q (-2) n) = (5 / 16 : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [printedNegThetaCoeffTerm, q, show Int.natAbs (-2 : ℤ) - 1 = 1 by decide]
    norm_num [Nat.choose]
  have hre_p : 1 / 4 < (∑' n : ℕ, printedNegThetaCoeffTerm q (-2) n).re := by
    rw [← hs_p.sum_add_tsum_nat_add 3, hhead_p, Complex.add_re]
    have hre_tail := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_p)).1
    have : ((5 / 16 : ℂ)).re = (5 / 16 : ℝ) := by norm_num
    linarith
  let g : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (-(-2 : ℤ)).toNat * (n + 1))
  have ⟨hs_g, htail_g⟩ := tsum_geom_half_tail (f :=
    g) 2 (by norm_num : (0 : ℝ) ≤ 1 / 512) fun k ↦ by
    simp only [g, q, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, show (-(-2 : ℤ)).toNat = 2 by decide]
    have : 3 ≤ (k + 2 + 1).choose 2 :=
      le_trans (by decide : 3 ≤ Nat.choose 3 2) (Nat.choose_le_choose 2 (by omega))
    calc (1 / 2 : ℝ) ^ ((k + 2 + 1).choose 2 + 2 * (k + 2 + 1))
      _ ≤ (1 / 2 : ℝ) ^ (9 + k) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_add]; norm_num
  have hhead_g : (∑ n ∈ Finset.range 2, g n) = (7 / 32 : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [g, q, show (-(-2 : ℤ)).toNat = 2 by decide]; norm_num [Nat.choose]
  have hre_g : (∑' n : ℕ, g n).re < 1 / 4 := by
    rw [← hs_g.sum_add_tsum_nat_add 2, hhead_g, Complex.add_re]
    have hre_tail := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans htail_g)
    have : ((7 / 32 : ℂ)).re = (7 / 32 : ℝ) := by norm_num
    linarith
  intro heq
  change printedNegThetaCoeff q (-2) = thetaInvCoeff q (-2) at heq
  simp only [printedNegThetaCoeff, thetaInvCoeff_def, show ¬ (0 : ℤ) ≤ -2 by omega, ↓reduceIte]
    at heq
  have hre_eq := congrArg Complex.re (mul_left_cancel₀ hpref heq)
  linarith

/-- **Counterexample to Eq. (2.34)**: for every $\lVert q \rVert < 1$, the shifted series
`printedNegThetaCoeff q (-1)` agrees with `thetaInvCoeff q (-1)` because the $n = 0$ and $n = 1$
summands ($+1$ and $-1$) cancel, whereas at $m = -2$ and $q = 1/2$ the full series differ
(`printedNegThetaCoeff (1 / 2) (-2) ≠ thetaInvCoeff (1 / 2) (-2)`). -/
theorem erratum_lemma2_12_neg_coeff :
    (∀ {q : ℂ}, ‖q‖ < 1 → printedNegThetaCoeff q (-1) = thetaInvCoeff q (-1)) ∧
      printedNegThetaCoeff (1 / 2) (-2) ≠ thetaInvCoeff (1 / 2) (-2) ∧
      printedNegThetaCoeffTerm (1 / 2) (-1) 0 = 1 ∧
      printedNegThetaCoeffTerm (1 / 2) (-1) 1 = -1 ∧
      printedNegThetaCoeffTerm (1 / 2) (-2) 0 = 1 / 2 ∧
      thetaInvCoeff 0 (-1) = 0 := by
  refine ⟨fun hq ↦ printedNegThetaCoeff_neg_one_eq hq, printedNegThetaCoeff_neg_two_ne,
    by norm_num [printedNegThetaCoeffTerm], by norm_num [printedNegThetaCoeffTerm],
    by norm_num [printedNegThetaCoeffTerm], ?_⟩
  rw [thetaInvCoeff_neg_eq 0 (by omega : (-1 : ℤ) < 0)]; simp

/-- Printed type-$A_{n-1}$ Toeplitz--Hankel formula in Eq. (2.35a) of `arXiv:2603.12438v1` with
$\sum_{k \in \mathbb{Z}} c_k t^k$ placed inside $\det_{1 \le i,j \le n}$. -/
noncomputable def printedQSWDetA (wCoeff : ℤ → ℂ) (q t : ℂ) (n : ℕ) : ℂ :=
  (TauCeti.qPochhammerInf q q ^ n)⁻¹ *
    (Matrix.of fun i j : Fin n ↦
      ∑' k : ℤ, thetaInvCoeff q k * t ^ k *
        ∑' m : ℤ, (-1 : ℂ) ^ ((n : ℤ) * m) *
          q ^ ((j.1 : ℤ) * m + (n : ℤ) * (m * (m - 1) / 2)) * t ^ m *
          wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k)).det

/-- Definitional unfolding of `printedQSWDetA`. -/
theorem printedQSWDetA_def (wCoeff : ℤ → ℂ) (q t : ℂ) (n : ℕ) :
    printedQSWDetA wCoeff q t n =
      (TauCeti.qPochhammerInf q q ^ n)⁻¹ *
        (Matrix.of fun i j : Fin n ↦
          ∑' k : ℤ, thetaInvCoeff q k * t ^ k *
            ∑' m : ℤ, (-1 : ℂ) ^ ((n : ℤ) * m) *
              q ^ ((j.1 : ℤ) * m + (n : ℤ) * (m * (m - 1) / 2)) * t ^ m *
              wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (n : ℤ) * m - k)).det := by rfl

private def wA2Q (r : ℤ) : ℚ := if r = 1 ∨ r = -1 then 1 else 0

private noncomputable def thetaRawFourth (k : ℤ) : ℂ :=
  if 0 ≤ k then
    ∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + k.toNat * n)
  else
    ∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + (-k).toNat * (n + 1))

private def thetaRawFourthTruncQ (k : ℤ) : ℚ :=
  if 0 ≤ k then
    1 - (1 / 4 : ℚ) ^ (1 + k.toNat) + (1 / 4 : ℚ) ^ (3 + 2 * k.toNat)
  else
    (1 / 4 : ℚ) ^ (-k).toNat - (1 / 4 : ℚ) ^ (1 + 2 * (-k).toNat) +
      (1 / 4 : ℚ) ^ (3 + 3 * (-k).toNat)

private lemma summable_int_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℤ ↦ r ^ Int.natAbs k :=
  Summable.of_nat_of_neg_add_one (by simpa using summable_geometric_of_lt_one hr0 hr1)
    (((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 1)).congr
      fun n ↦ by dsimp; rw [show Int.natAbs (-((n : ℤ) + 1)) = n + 1 by omega])

private def natSumEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun := fun k ↦ match k with | Int.ofNat n => .inl n | Int.negSucc n => .inr n
  left_inv := by rintro (n | n) <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private lemma tsum_int_natAbs_tail_eq {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℤ, if Int.natAbs k < N then (0 : ℝ) else C * r ^ Int.natAbs k) =
      2 * (C * r ^ N / (1 - r)) := by
  let b : ℤ → ℝ := fun k ↦ if Int.natAbs k < N then 0 else C * r ^ Int.natAbs k
  have hb_nn : ∀ k : ℤ, 0 ≤ b k := fun k ↦ by dsimp [b]; split_ifs <;> positivity
  have hp_sum : Summable fun n : ℕ ↦ b (n : ℤ) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C).of_nonneg_of_le (fun n ↦ hb_nn n)
      fun n ↦ by dsimp only [b]; split_ifs <;> [positivity; exact le_rfl]
  have hn_sum : Summable fun n : ℕ ↦ b (-((n : ℤ) + 1)) :=
    (((summable_geometric_of_lt_one hr0 hr1).comp_injective
      (add_left_injective 1)).mul_left C).of_nonneg_of_le (fun n ↦ hb_nn _) fun n ↦ by
        dsimp only [Function.comp_apply, b]
        rw [show Int.natAbs (-((n : ℤ) + 1)) = n + 1 by omega]
        split_ifs <;> [positivity; exact le_rfl]
  have hp : (∑' n : ℕ, b (n : ℤ)) = C * r ^ N / (1 - r) := by
    have hpt : (fun k : ℕ ↦ b ((k + N : ℕ) : ℤ)) = fun k : ℕ ↦ (C * r ^ N) * r ^ k := by
      ext k; dsimp only [b]
      rw [show Int.natAbs ((k + N : ℕ) : ℤ) = k + N by omega,
        ite_eq_right_iff.mpr (by omega), pow_add]; ring
    rw [← hp_sum.sum_add_tsum_nat_add N, Finset.sum_eq_zero (fun x hx ↦ by
        simp only [Finset.mem_range] at hx; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h),
      zero_add, hpt, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hn : (∑' n : ℕ, b (-((n : ℤ) + 1))) = C * r ^ N / (1 - r) := by
    have hnt : (fun k : ℕ ↦ b (-(((k + (N - 1) : ℕ) : ℤ) + 1))) =
        fun k : ℕ ↦ (C * r ^ N) * r ^ k := by
      ext k; dsimp only [b]
      rw [show Int.natAbs (-(((k + (N - 1) : ℕ) : ℤ) + 1)) = k + N by omega,
        ite_eq_right_iff.mpr (by omega), pow_add]; ring
    rw [← hn_sum.sum_add_tsum_nat_add (N - 1), Finset.sum_eq_zero (fun x hx ↦ by
        simp only [Finset.mem_range] at hx; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h),
      zero_add, hnt, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hsplit : (∑' k : ℤ, b k) = (∑' n : ℕ, b (n : ℤ)) + ∑' n : ℕ, b (-((n : ℤ) + 1)) := by
    rw [← natSumEquivInt.tsum_eq b]
    have h2 : Summable ((fun c ↦ b (natSumEquivInt c)) ∘ Sum.inr) := by
      simpa [Function.comp_def, natSumEquivInt, Int.negSucc_eq] using hn_sum
    simpa [Function.comp_def, natSumEquivInt, Int.negSucc_eq] using Summable.tsum_sum hp_sum h2
  change (∑' k : ℤ, b k) = _; rw [hsplit, hp, hn]; ring

private lemma summable_thetaRawFourth (k : ℤ) :
    Summable fun n : ℕ ↦ ‖if 0 ≤ k then
        (-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + k.toNat * n)
      else (-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + (-k).toNat * (n + 1))‖ := by
  have h1 : ∀ n : ℕ, n ≤ (n + 1).choose 2 := fun n ↦ by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
  refine (summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 1)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  split_ifs <;> simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num] <;>
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := h1 n; omega)

private lemma norm_thetaRawFourth_le (k : ℤ) :
    ‖thetaRawFourth k‖ ≤ if 0 ≤ k then 4 / 3 else (1 / 4 : ℝ) ^ (-k).toNat * (4 / 3) := by
  have hq : (1 / 4 : ℝ) < 1 := by norm_num
  have h1 : ∀ n : ℕ, n ≤ (n + 1).choose 2 := fun n ↦ by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
  have hs := summable_thetaRawFourth k
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hs' : Summable fun n : ℕ ↦
        ‖(-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + m * n)‖ := by
      simpa [hk] using hs
    simp only [thetaRawFourth, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs'
      _ ≤ ∑' n : ℕ, (1 / 4 : ℝ) ^ n := hs'.tsum_le_tsum (fun n ↦ by
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := h1 n; omega))
          (summable_geometric_of_lt_one (by norm_num) hq)
      _ = 4 / 3 := by rw [tsum_geometric_of_lt_one (by norm_num) hq]; norm_num
  · have hs' : Summable fun n : ℕ ↦
        ‖(-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + (-k).toNat * (n + 1))‖ := by
      simpa [hk] using hs
    simp only [thetaRawFourth, hk, ↓reduceIte]
    calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hs'
      _ ≤ ∑' n : ℕ, (1 / 4 : ℝ) ^ (-k).toNat * (1 / 4 : ℝ) ^ n :=
          hs'.tsum_le_tsum (fun n ↦ by
            simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, ← pow_add]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (by have := h1 n; nlinarith))
            ((summable_geometric_of_lt_one (by norm_num) hq).mul_left _)
      _ = (1 / 4 : ℝ) ^ (-k).toNat * (4 / 3) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) hq]; norm_num

private lemma norm_thetaRawFourth_sub_trunc_mul_t_le {t : ℂ} (ht : ‖t‖ = 1 / 2) (k : ℤ) :
    ‖(thetaRawFourth k - (thetaRawFourthTruncQ k : ℂ)) * t ^ k‖ ≤ 1 / 3072 := by
  have hq : (1 / 4 : ℝ) < 1 := by norm_num
  have hch : ∀ r : ℕ, 6 + r ≤ (r + 3 + 1).choose 2 := fun r ↦ by
    have h2 : 2 * (r + 4).choose 2 = (r + 4) * (r + 3) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    nlinarith
  have htr : (thetaRawFourthTruncQ k : ℂ) = if 0 ≤ k then
      ∑ n ∈ Finset.range 3, (-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + k.toNat * n)
    else ∑ n ∈ Finset.range 3,
      (-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + (-k).toNat * (n + 1)) := by
    dsimp [thetaRawFourthTruncQ]
    split_ifs
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
      push_cast
      rw [show k.toNat * 0 = 0 by ring, show k.toNat * 1 = k.toNat by ring,
        show k.toNat * 2 = 2 * k.toNat by ring]
      simp only [pow_add, pow_mul]; ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
      push_cast
      rw [show (-k).toNat * (0 + 1) = (-k).toNat by ring,
        show (-k).toNat * (1 + 1) = 2 * (-k).toNat by ring,
        show (-k).toNat * (2 + 1) = 3 * (-k).toNat by ring]
      simp only [pow_add, pow_mul]; ring
  have hs := summable_thetaRawFourth k
  have hdiff : ‖thetaRawFourth k - (thetaRawFourthTruncQ k : ℂ)‖ ≤
      if 0 ≤ k then (1 / 3072 : ℝ) else (1 / 4 : ℝ) ^ (-k).toNat * (1 / 3072) := by
    rw [htr]; split_ifs with hk
    · have hs' : Summable fun n : ℕ ↦
          ‖(-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + k.toNat * n)‖ := by simpa [hk] using hs
      simp only [thetaRawFourth, hk, ↓reduceIte]
      rw [← hs'.of_norm.sum_add_tsum_nat_add 3, add_sub_cancel_left]
      have hst := (summable_nat_add_iff 3).mpr hs'
      calc ‖∑' r : ℕ, _‖ ≤ ∑' r : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hst
        _ ≤ ∑' r : ℕ, (1 / 4 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ r := hst.tsum_le_tsum (fun r ↦ by
            simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
              show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, ← pow_add]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (le_trans (hch r) (Nat.le_add_right _ _)))
            ((summable_geometric_of_lt_one (by norm_num) hq).mul_left _)
        _ = 1 / 3072 := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) hq]; norm_num
    · have hs' : Summable fun n : ℕ ↦
          ‖(-1 : ℂ) ^ n * (1 / 4 : ℂ) ^ ((n + 1).choose 2 + (-k).toNat * (n + 1))‖ := by
        simpa [hk] using hs
      simp only [thetaRawFourth, hk, ↓reduceIte]
      rw [← hs'.of_norm.sum_add_tsum_nat_add 3, add_sub_cancel_left]
      have hst := (summable_nat_add_iff 3).mpr hs'
      calc ‖∑' r : ℕ, _‖ ≤ ∑' r : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hst
        _ ≤ ∑' r : ℕ, ((1 / 4 : ℝ) ^ (-k).toNat * (1 / 4 : ℝ) ^ 6) * (1 / 4 : ℝ) ^ r :=
            hst.tsum_le_tsum (fun r ↦ by
              simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, ← pow_add]
              have hlin : (-k).toNat ≤ (-k).toNat * (r + 3 + 1) :=
                Nat.le_mul_of_pos_right _ (by omega)
              have := hch r
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
              ((summable_geometric_of_lt_one (by norm_num) hq).mul_left _)
        _ = (1 / 4 : ℝ) ^ (-k).toNat * (1 / 3072) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) hq]; ring_nf
  rw [norm_mul, norm_zpow, ht]
  split_ifs at hdiff with hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [zpow_natCast]
    exact (mul_le_mul hdiff (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      (by norm_num)).trans_eq (mul_one _)
  · have hneg : k = -((-k).toNat : ℤ) := by omega
    rw [show (1 / 2 : ℝ) ^ k = 2 ^ (-k).toNat by
      conv_lhs => rw [hneg, _root_.zpow_neg, zpow_natCast, ← inv_pow]
      norm_num]
    calc ‖thetaRawFourth k - (thetaRawFourthTruncQ k : ℂ)‖ * 2 ^ (-k).toNat
      _ ≤ ((1 / 4 : ℝ) ^ (-k).toNat * (1 / 3072)) * 2 ^ (-k).toNat := by gcongr
      _ = ((1 / 2 : ℝ) ^ (-k).toNat * ((1 / 2 : ℝ) ^ (-k).toNat * 2 ^ (-k).toNat)) *
            (1 / 3072) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]; ring
      _ = (1 / 2 : ℝ) ^ (-k).toNat * (1 / 3072) := by
          rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
      _ ≤ 1 * (1 / 3072) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 1 / 3072 := one_mul _

private noncomputable def qswTermA2 (t : ℂ) (j : Fin 2) (m : ℤ) : ℂ :=
  (-1 : ℂ) ^ ((2 : ℤ) * m) * (1 / 4 : ℂ) ^ ((j.1 : ℤ) * m + (2 : ℤ) * (m * (m - 1) / 2)) * t ^ m

private noncomputable def rawQSWEntryA2 (t : ℂ) (i j : Fin 2) : ℂ :=
  ∑' k : ℤ, thetaRawFourth k * t ^ k *
    ∑' m : ℤ, qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ)

private def rawQSWEntryA2TruncQ (t : ℚ) (i j : Fin 2) : ℚ :=
  ∑ k ∈ Finset.Icc (-5 : ℤ) 5, thetaRawFourthTruncQ k * t ^ k *
    ∑ m ∈ Finset.Icc (-3 : ℤ) 3, (-1 : ℚ) ^ ((2 : ℤ) * m) *
      (1 / 4 : ℚ) ^ ((j.1 : ℤ) * m + (2 : ℤ) * (m * (m - 1) / 2)) * t ^ m *
      wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k)

private lemma norm_qswTermA2_le {t : ℂ} (ht : ‖t‖ = 1 / 2) (j : Fin 2) (m : ℤ) :
    ‖qswTermA2 t j m‖ ≤
      if m = 0 then 1 else if Int.natAbs m = 1 then 1 / 2 else (1 / 8 : ℝ) ^ Int.natAbs m := by
  have hneg1 : (-1 : ℂ) ^ ((2 : ℤ) * m) = 1 := by rw [_root_.zpow_mul]; norm_num
  have hdiv : 2 * (m * (m - 1) / 2) = m * (m - 1) := Int.mul_ediv_cancel' (by
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r - 1), by ring⟩
    · exact ⟨(2 * r + 1) * r, by ring⟩)
  dsimp only [qswTermA2]
  rw [hneg1, one_mul, hdiv, norm_mul, norm_zpow, norm_zpow, ht,
    show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
  have hj1 : j.1 = 0 ∨ j.1 = 1 := by omega
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rcases eq_or_ne (Int.natAbs m) 1 with hm1 | hm2
    · simp only [hm0, ↓reduceIte, hm1]
      rcases (by omega : m = 1 ∨ m = -1) with rfl | rfl <;>
        rcases hj1 with hj | hj <;> simp [hj] <;> norm_num
    · simp only [hm0, ↓reduceIte, hm2]
      have hhalf_eq : (1 / 4 : ℝ) ^ ((j.1 : ℤ) * m + m * (m - 1)) * (1 / 2 : ℝ) ^ m =
          (1 / 2 : ℝ) ^ (2 * ((j.1 : ℤ) * m + m * (m - 1)) + m) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℤ) by norm_num, ← _root_.zpow_mul,
          ← _root_.zpow_add₀ (by norm_num)]
      have hexp : (3 * Int.natAbs m : ℤ) ≤ 2 * ((j.1 : ℤ) * m + m * (m - 1)) + m := by
        rcases lt_or_gt_of_ne hm0 with hlt | hgt
        · have hm_le : m ≤ -2 := by omega
          rw [show (Int.natAbs m : ℤ) = -m by omega]
          rcases hj1 with hj | hj <;> [rw [hj]; rw [hj]] <;> simp <;> nlinarith
        · have hm_ge : 2 ≤ m := by omega
          rw [show (Int.natAbs m : ℤ) = m by omega]
          rcases hj1 with hj | hj <;> [rw [hj]; rw [hj]] <;> simp <;> nlinarith
      rw [hhalf_eq]
      calc (1 / 2 : ℝ) ^ (2 * ((j.1 : ℤ) * m + m * (m - 1)) + m)
        _ ≤ (1 / 2 : ℝ) ^ (3 * Int.natAbs m : ℤ) :=
            zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num) hexp
        _ = (1 / 8 : ℝ) ^ Int.natAbs m := by
            rw [show (3 * Int.natAbs m : ℤ) = ((3 * Int.natAbs m : ℕ) : ℤ) by push_cast; ring,
              zpow_natCast, pow_mul]
            norm_num [show ((1 / 2 : ℝ) ^ 3) = 1 / 8 by norm_num]

private lemma norm_rawQSW_inner_le {t : ℂ} (ht : ‖t‖ = 1 / 2) (i j : Fin 2) (k : ℤ) :
    ‖∑' m : ℤ, qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ)‖ ≤
      if k ∈ Finset.Icc (-5 : ℤ) 5 then 3 else 1 / 16 := by
  let f : ℤ → ℂ := fun m ↦ qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ)
  have hw_le : ∀ r : ℤ, ‖(wA2Q r : ℂ)‖ ≤ 1 := fun r ↦ by
    dsimp only [wA2Q]; split_ifs <;> norm_num
  let b : ℤ → ℝ := fun m ↦ if Int.natAbs m < 2 then 0 else 1 * (1 / 8 : ℝ) ^ Int.natAbs m
  have hb_sum : Summable b :=
    (summable_int_pow_natAbs (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).of_nonneg_of_le
      (fun _ ↦ by dsimp [b]; split_ifs <;> positivity) fun m ↦ by dsimp [b]; split_ifs <;> simp
  have hb_le : (∑' m : ℤ, b m) ≤ 1 / 16 := by
    rw [tsum_int_natAbs_tail_eq zero_le_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)
      (by omega : 1 ≤ 2)]; norm_num
  let a : ℤ → ℝ := fun m ↦ if m = 0 then 1 else if Int.natAbs m = 1 then 1 / 2 else 0
  have ha_sum : Summable a := summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ))
    fun m hm ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
                  dsimp [a]; split_ifs <;> [omega; omega; rfl]
  have ha_le : (∑' m : ℤ, a m) = 2 := by
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ))]
    · simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
      norm_num [a]
    · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      dsimp [a]; split_ifs <;> [omega; omega; rfl]
  have hf_le : ∀ m : ℤ, ‖f m‖ ≤ a m + b m := fun m ↦ by
    have h1 : ‖f m‖ ≤ ‖qswTermA2 t j m‖ := by
      dsimp [f]; rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hw_le _) (norm_nonneg _)).trans_eq
        (mul_one _)
    refine (h1.trans (norm_qswTermA2_le ht j m)).trans ?_
    dsimp [a, b]
    by_cases hm0 : m = 0
    · simp [hm0]
    · by_cases hm1 : Int.natAbs m = 1
      · simp [hm0, hm1]
      · have hm2 : ¬ Int.natAbs m < 2 := by omega
        simp [hm0, hm1, hm2]
  have hs_f : Summable fun m : ℤ ↦ ‖f m‖ :=
    (ha_sum.add hb_sum).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_le
  split_ifs with hk
  · calc ‖∑' m : ℤ, f m‖ ≤ ∑' m : ℤ, ‖f m‖ := norm_tsum_le_tsum_norm hs_f
      _ ≤ ∑' m : ℤ, (a m + b m) := hs_f.tsum_le_tsum hf_le (ha_sum.add hb_sum)
      _ = (∑' m : ℤ, a m) + ∑' m : ℤ, b m := ha_sum.tsum_add hb_sum
      _ ≤ 3 := by linarith
  · have hfb : ∀ m : ℤ, ‖f m‖ ≤ b m := fun m ↦ by
      by_cases hm : Int.natAbs m < 2
      · have hw0 : wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) = 0 := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hk
          have hi : i.1 ≤ 1 := by omega
          have hj : j.1 ≤ 1 := by omega
          dsimp [wA2Q]; split_ifs with h <;> [omega; rfl]
        have hb0 : b m = 0 := by dsimp [b]; simp [hm]
        simp [f, hw0, hb0]
      · refine (hf_le m).trans ?_
        have ha0 : a m = 0 := by dsimp [a]; split_ifs <;> [omega; omega; rfl]
        rw [ha0, zero_add]
    exact (norm_tsum_le_tsum_norm hs_f).trans ((hs_f.tsum_le_tsum hfb hb_sum).trans hb_le)

private lemma rawQSWEntryA2_approx {t_q : ℚ} (ht : ‖(t_q : ℂ)‖ = 1 / 2) (i j : Fin 2) :
    ‖rawQSWEntryA2 (t_q : ℂ) i j - (rawQSWEntryA2TruncQ t_q i j : ℂ)‖ ≤ 1 / 32 := by
  let t : ℂ := (t_q : ℂ)
  let g : ℤ → ℂ := fun k ↦ thetaRawFourth k * t ^ k *
    ∑' m : ℤ, qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ)
  have hkt_le : ∀ k : ℤ, ‖thetaRawFourth k * t ^ k‖ ≤ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ Int.natAbs k := by
    intro k; rw [norm_mul, norm_zpow, ht]
    have h1 := norm_thetaRawFourth_le k
    split_ifs at h1 with hk
    · rw [show (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ Int.natAbs k by
        conv_lhs => rw [show k = (Int.natAbs k : ℤ) by omega, zpow_natCast]]
      gcongr
    · have hk_neg : k = -((-k).toNat : ℤ) := by omega
      rw [show Int.natAbs k = (-k).toNat by omega, show (1 / 2 : ℝ) ^ k = 2 ^ (-k).toNat by
        conv_lhs => rw [hk_neg, _root_.zpow_neg, zpow_natCast, ← inv_pow]
        norm_num]
      calc ‖thetaRawFourth k‖ * 2 ^ (-k).toNat
        _ ≤ ((1 / 4 : ℝ) ^ (-k).toNat * (4 / 3)) * 2 ^ (-k).toNat := by gcongr
        _ = (4 / 3 : ℝ) *
              ((1 / 2 : ℝ) ^ (-k).toNat * ((1 / 2 : ℝ) ^ (-k).toNat * 2 ^ (-k).toNat)) := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]; ring
        _ = (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (-k).toNat := by
            rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
  let b : ℤ → ℝ := fun k ↦
    if Int.natAbs k < 6 then 0 else (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ Int.natAbs k
  have hb_sum : Summable b :=
    ((summable_int_pow_natAbs (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 12)).of_nonneg_of_le (fun _ ↦ by dsimp [b]; split_ifs <;> positivity)
      fun k ↦ by dsimp [b]; split_ifs <;> [positivity; exact le_rfl]
  have hfin_eq : ∀ k ∈ Finset.Icc (-5 : ℤ) 5,
      (∑' m : ℤ, qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ)) =
        ∑ m ∈ Finset.Icc (-3 : ℤ) 3,
          qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ) := fun k hk ↦
    tsum_eq_sum fun m hm ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk hm
      have hi : i.1 ≤ 1 := by omega
      have hj : j.1 ≤ 1 := by omega
      have hw0 : wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) = 0 := by
        dsimp [wA2Q]; split_ifs with h <;> [omega; rfl]
      simp [hw0]
  let g₂ : ℤ → ℂ := fun k ↦ if k ∈ Finset.Icc (-5 : ℤ) 5 then 0 else g k
  have hg₂_le : ∀ k : ℤ, ‖g₂ k‖ ≤ b k := fun k ↦ by
    dsimp only [g₂, b]; split_ifs with hk hlt
    · simp
    · simp
    · exfalso; exact hk (Finset.mem_Icc.mpr (by omega))
    · have h2 := norm_rawQSW_inner_le ht i j k; simp only [hk, ↓reduceIte] at h2
      dsimp only [g]; rw [norm_mul]
      calc _ ≤ ((4 / 3 : ℝ) * (1 / 2 : ℝ) ^ Int.natAbs k) * (1 / 16) :=
            mul_le_mul (hkt_le k) h2 (norm_nonneg _) (by positivity)
        _ = (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ Int.natAbs k := by ring
  have hg_diff : rawQSWEntryA2 t i j - (rawQSWEntryA2TruncQ t_q i j : ℂ) =
      (∑ k ∈ Finset.Icc (-5 : ℤ) 5, (thetaRawFourth k - (thetaRawFourthTruncQ k : ℂ)) * t ^ k *
        ∑' m : ℤ, qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ)) +
      (∑' k : ℤ, g₂ k) := by
    have hs2 : Summable g₂ := (hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg₂_le).of_norm
    have hs1 : Summable fun k : ℤ ↦ if k ∈ Finset.Icc (-5 : ℤ) 5 then g k else 0 :=
      summable_of_ne_finset_zero (s := Finset.Icc (-5 : ℤ) 5) fun k hk ↦ by simp [hk]
    have hsplit : (∑' k : ℤ, g k) = (∑ k ∈ Finset.Icc (-5 : ℤ) 5, g k) + ∑' k : ℤ, g₂ k := by
      have hg_eq : ∀ k : ℤ, g k = (if k ∈ Finset.Icc (-5 : ℤ) 5 then g k else 0) + g₂ k :=
        fun k ↦ by dsimp only [g₂]; split_ifs <;> simp
      have h1 : (∑' k : ℤ, if k ∈ Finset.Icc (-5 : ℤ) 5 then g k else 0) =
          ∑ k ∈ Finset.Icc (-5 : ℤ) 5, g k := by
        rw [tsum_eq_sum (s := Finset.Icc (-5 : ℤ) 5) fun k hk ↦ by simp [hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [tsum_congr hg_eq, hs1.tsum_add hs2, h1]
    change (∑' k : ℤ, g k) - (rawQSWEntryA2TruncQ t_q i j : ℂ) = _
    rw [hsplit, add_sub_right_comm]; congr 1
    simp only [rawQSWEntryA2TruncQ, Rat.cast_sum, Rat.cast_mul, Rat.cast_zpow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_div, Rat.cast_ofNat]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsum_eq : (∑ m ∈ Finset.Icc (-3 : ℤ) 3, (-1 : ℂ) ^ ((2 : ℤ) * m) *
          ((1 : ℂ) / 4) ^ ((j.1 : ℤ) * m + (2 : ℤ) * (m * (m - 1) / 2)) * (t_q : ℂ) ^ m *
          (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ)) =
        ∑ m ∈ Finset.Icc (-3 : ℤ) 3,
          qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ) :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    dsimp only [g]; rw [hfin_eq k hk, hsum_eq]; dsimp only [t]; ring
  have hnorm1 :
      ‖∑ k ∈ Finset.Icc (-5 : ℤ) 5, (thetaRawFourth k - (thetaRawFourthTruncQ k : ℂ)) * t ^ k *
        ∑' m : ℤ, qswTermA2 t j m * (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ)‖ ≤
      11 / 1024 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Icc (-5 : ℤ) 5,
          ‖(thetaRawFourth k - (thetaRawFourthTruncQ k : ℂ)) * t ^ k * _‖
      _ ≤ ∑ k ∈ Finset.Icc (-5 : ℤ) 5, (1 / 3072 : ℝ) * 3 := Finset.sum_le_sum fun k hk ↦ by
          rw [norm_mul]
          have h2 := norm_rawQSW_inner_le ht i j k; simp only [hk, ↓reduceIte] at h2
          exact mul_le_mul (norm_thetaRawFourth_sub_trunc_mul_t_le ht k) h2
            (norm_nonneg _) (by positivity)
      _ = 11 / 1024 := by rw [Finset.sum_const, Int.card_Icc]; norm_num
  have hnorm2 : ‖∑' k : ℤ, g₂ k‖ ≤ 1 / 192 := by
    have hs2_norm := hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg₂_le
    calc ‖∑' k : ℤ, g₂ k‖ ≤ ∑' k : ℤ, ‖g₂ k‖ := norm_tsum_le_tsum_norm hs2_norm
      _ ≤ ∑' k : ℤ, b k := hs2_norm.tsum_le_tsum hg₂_le hb_sum
      _ = 1 / 192 := by
          rw [tsum_int_natAbs_tail_eq (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
            (by omega : 1 ≤ 6)]; norm_num
  rw [hg_diff]; exact (norm_add_le _ _).trans (by linarith)

private lemma norm_det_two_sub_le (A B : Matrix (Fin 2) (Fin 2) ℂ) {ε M : ℝ}
    (hε : ∀ i j : Fin 2, ‖A i j - B i j‖ ≤ ε) (hM : ∀ i j : Fin 2, ‖B i j‖ ≤ M) :
    ‖A.det - B.det‖ ≤ 2 * ε * (M + ε) + 2 * M * ε := by
  have hA : ∀ i j : Fin 2, ‖A i j‖ ≤ M + ε := fun i j ↦
    (show ‖A i j‖ = ‖B i j + (A i j - B i j)‖ by ring_nf) ▸
      (norm_add_le _ _).trans (add_le_add (hM i j) (hε i j))
  rw [show A.det - B.det = ((A 0 0 - B 0 0) * A 1 1 + B 0 0 * (A 1 1 - B 1 1)) -
      ((A 0 1 - B 0 1) * A 1 0 + B 0 1 * (A 1 0 - B 1 0)) by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]; ring]
  have hnn : 0 ≤ ε := (norm_nonneg _).trans (hε 0 0)
  have hnnM : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  calc ‖((A 0 0 - B 0 0) * A 1 1 + B 0 0 * (A 1 1 - B 1 1)) -
          ((A 0 1 - B 0 1) * A 1 0 + B 0 1 * (A 1 0 - B 1 0))‖
    _ ≤ (‖A 0 0 - B 0 0‖ * ‖A 1 1‖ + ‖B 0 0‖ * ‖A 1 1 - B 1 1‖) +
          (‖A 0 1 - B 0 1‖ * ‖A 1 0‖ + ‖B 0 1‖ * ‖A 1 0 - B 1 0‖) :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
          ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))))
    _ ≤ (ε * (M + ε) + M * ε) + (ε * (M + ε) + M * ε) := by
        gcongr <;> [exact hε 0 0; exact hA 1 1; exact hM 0 0; exact hε 1 1;
          exact hε 0 1; exact hA 1 0; exact hM 0 1; exact hε 1 0]
    _ = 2 * ε * (M + ε) + 2 * M * ε := by ring

private lemma rawQSWEntryA2TruncQ_eq_sum_m (t : ℚ) (i j : Fin 2) :
    rawQSWEntryA2TruncQ t i j =
      ∑ m ∈ Finset.Icc (-3 : ℤ) 3,
        (1 / 4 : ℚ) ^ ((j.1 : ℤ) * m + (2 : ℤ) * (m * (m - 1) / 2)) * t ^ m *
          ((if (i.1 : ℤ) - (j.1 : ℤ) - 2 * m - 1 ∈ Finset.Icc (-5 : ℤ) 5 then
              thetaRawFourthTruncQ ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - 1) *
                t ^ ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - 1) else 0) +
            (if (i.1 : ℤ) - (j.1 : ℤ) - 2 * m + 1 ∈ Finset.Icc (-5 : ℤ) 5 then
              thetaRawFourthTruncQ ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m + 1) *
                t ^ ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m + 1) else 0)) := by
  dsimp only [rawQSWEntryA2TruncQ]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hneg1 : (-1 : ℚ) ^ ((2 : ℤ) * m) = 1 := by rw [_root_.zpow_mul]; norm_num
  let c : ℚ := (1 / 4 : ℚ) ^ ((j.1 : ℤ) * m + (2 : ℤ) * (m * (m - 1) / 2)) * t ^ m
  let d : ℤ := (i.1 : ℤ) - (j.1 : ℤ) - 2 * m
  have hterm : ∀ k : ℤ,
      thetaRawFourthTruncQ k * t ^ k * (c * ((-1 : ℚ) ^ ((2 : ℤ) * m) * 1) * wA2Q (d - k)) =
        c * ((if k = d - 1 then thetaRawFourthTruncQ (d - 1) * t ^ (d - 1) else 0) +
          (if k = d + 1 then thetaRawFourthTruncQ (d + 1) * t ^ (d + 1) else 0)) := by
    intro k; rw [hneg1, mul_one]
    by_cases hk1 : k = d - 1
    · subst hk1; simp [c, wA2Q, show d - (d - 1) = 1 by omega, show d - 1 ≠ d + 1 by omega]; ring
    · by_cases hk2 : k = d + 1
      · subst hk2; simp [c, wA2Q, show d - (d + 1) = -1 by omega, hk1]; ring
      · simp [c, wA2Q, show d - k ≠ 1 by omega, show d - k ≠ -1 by omega, hk1, hk2]
  have hterm' : ∀ k : ℤ, thetaRawFourthTruncQ k * t ^ k *
      ((-1 : ℚ) ^ ((2 : ℤ) * m) * (1 / 4 : ℚ) ^ ((j.1 : ℤ) * m + (2 : ℤ) * (m * (m - 1) / 2)) *
        t ^ m * wA2Q (d - k)) =
      c * ((if k = d - 1 then thetaRawFourthTruncQ (d - 1) * t ^ (d - 1) else 0) +
        (if k = d + 1 then thetaRawFourthTruncQ (d + 1) * t ^ (d + 1) else 0)) := fun k ↦ by
    simpa [c, mul_assoc, mul_left_comm, mul_comm] using hterm k
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ hterm' k) ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

private lemma sum_Icc_neg3_3 {α : Type*} [AddCommMonoid α] (f : ℤ → α) :
    ∑ m ∈ Finset.Icc (-3 : ℤ) 3, f m =
      f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 := by
  have h : Finset.Icc (-3 : ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- **Counterexample to Proposition 2.13(a) (Eq. 2.35a)**: for $n = 2$, $q = 1/4$
($0 < \lVert q \rVert < 1$), and the Laurent polynomial weight $w(z) = z + z^{-1}$ ($w_{\pm 1} = 1$,
$w_r = 0$ otherwise), `qSklyaninWhittakerIntegral .A 2 (1 / 4) w` is independent of $t$, whereas
placing $\sum_{k \in \mathbb{Z}} c_k t^k$ inside $\det_{1 \le i,j \le 2}$ as printed in
Eq. (2.35a) (`printedQSWDetA`) produces distinct values at $t = 1/2$ and $t = -1/2$, refuting
Eq. (2.35a) for at least one $t \in \{1/2, -1/2\}$ satisfying
$\lVert q \rVert < \lVert t \rVert < 1$. -/
theorem erratum_prop2_13_A2_sum_inside_det :
    let w : ℂ → ℂ := fun z ↦ z + z⁻¹
    let wCoeff : ℤ → ℂ := fun r ↦ if r = 1 ∨ r = -1 then 1 else 0
    (0 < ‖(1 / 4 : ℂ)‖ ∧ ‖(1 / 4 : ℂ)‖ < 1) ∧
      (∀ θ : ℝ,
        HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
          (w (Complex.exp (Complex.I * (θ : ℂ))))) ∧
      (Summable fun r : ℤ ↦ ‖wCoeff r‖) ∧
      (∃ t ∈ ({(1 / 2 : ℂ), -(1 / 2 : ℂ)} : Set ℂ),
        ‖(1 / 4 : ℂ)‖ < ‖t‖ ∧ ‖t‖ < 1 ∧
        qSklyaninWhittakerIntegral .A 2 (1 / 4) w ≠ printedQSWDetA wCoeff (1 / 4) t 2) := by
  intro w wCoeff
  have hq_norm : 0 < ‖(1 / 4 : ℂ)‖ ∧ ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))) := fun θ ↦ by
    have hs : Summable fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) :=
      summable_of_ne_finset_zero (s := ({1, -1} : Finset ℤ)) fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [wCoeff, hr.1, hr.2]
    have hval : (∑' r : ℤ, wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))) =
        w (Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
      · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [wCoeff, w, ↓reduceIte, or_true, true_or, one_mul, Int.cast_one, Int.cast_neg,
          mul_one, mul_neg]
        rw [show -Complex.I * (θ : ℂ) = -(Complex.I * (θ : ℂ)) by ring, Complex.exp_neg]
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [wCoeff, hr.1, hr.2]
    rw [← hval]; exact hs.hasSum
  have hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖ :=
    summable_of_ne_finset_zero (s := ({1, -1} : Finset ℤ)) fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [wCoeff, hr.1, hr.2]
  refine ⟨hq_norm, hw_sum, hw_abs, ?_⟩
  have hqp : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4 : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm.2 hq_norm.2
  have hprinted_eq : ∀ t : ℂ, printedQSWDetA wCoeff (1 / 4) t 2 =
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4 : ℂ) ^ 2)⁻¹ *
        ((TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4 : ℂ) ^ 2)⁻¹ ^ 2 *
          (Matrix.of (rawQSWEntryA2 t)).det) := fun t ↦ by
    rw [printedQSWDetA_def]; simp only [Nat.cast_ofNat]; congr 1
    have hmat : (Matrix.of fun i j : Fin 2 ↦
          ∑' k : ℤ, thetaInvCoeff (1 / 4) k * t ^ k *
            ∑' m : ℤ, (-1 : ℂ) ^ ((2 : ℤ) * m) *
              (1 / 4 : ℂ) ^ ((j.1 : ℤ) * m + (2 : ℤ) * (m * (m - 1) / 2)) * t ^ m *
              wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (2 : ℤ) * m - k)) =
        Matrix.of fun i j : Fin 2 ↦
          (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4 : ℂ) ^ 2)⁻¹ * rawQSWEntryA2 t i j := by
      ext i j; simp only [Matrix.of_apply, rawQSWEntryA2]; rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hth : thetaInvCoeff (1 / 4) k =
          (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4 : ℂ) ^ 2)⁻¹ * thetaRawFourth k := by
        rw [thetaInvCoeff_def]; dsimp only [thetaRawFourth]
      have hw_eq : ∀ m : ℤ, wCoeff ((i.1 : ℤ) - (j.1 : ℤ) - (2 : ℤ) * m - k) =
          (wA2Q ((i.1 : ℤ) - (j.1 : ℤ) - 2 * m - k) : ℂ) := fun m ↦ by
        dsimp only [wCoeff, wA2Q]; split_ifs <;> simp
      rw [hth]; simp_rw [hw_eq]; dsimp only [qswTermA2]; ring
    have hdet_mul := Matrix.det_mul_column
      (fun _ : Fin 2 ↦ (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4 : ℂ) ^ 2)⁻¹)
      (Matrix.of (rawQSWEntryA2 t))
    simp only [Matrix.of_apply, Fin.prod_univ_two, ← sq] at hdet_mul
    rw [hmat, hdet_mul]
  have hdet_ne : (Matrix.of (rawQSWEntryA2 (1 / 2))).det ≠
      (Matrix.of (rawQSWEntryA2 (-(1 / 2)))).det := by
    let Bpos : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ (rawQSWEntryA2TruncQ (1 / 2) i j : ℂ)
    let Bneg : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ (rawQSWEntryA2TruncQ (-(1 / 2)) i j : ℂ)
    have hpos_det_err := norm_det_two_sub_le (M := 2) (Matrix.of (rawQSWEntryA2 (1 / 2))) Bpos
      (fun i j ↦ by simpa [Bpos] using rawQSWEntryA2_approx (t_q := 1 / 2) (by norm_num) i j)
      (fun i j ↦ by
        dsimp [Bpos]; rw [Complex.norm_ratCast, ← Rat.cast_abs]
        have hq : |rawQSWEntryA2TruncQ (1 / 2) i j| ≤ (2 : ℚ) := by
          fin_cases i <;> fin_cases j <;>
            rw [rawQSWEntryA2TruncQ_eq_sum_m, sum_Icc_neg3_3] <;>
            norm_num [thetaRawFourthTruncQ]
        exact (Rat.cast_le.mpr hq).trans_eq (by norm_num))
    have hneg_det_err :=
      norm_det_two_sub_le (M := 3 / 5) (Matrix.of (rawQSWEntryA2 (-(1 / 2)))) Bneg
      (fun i j ↦ by simpa [Bneg] using rawQSWEntryA2_approx (t_q := -(1 / 2)) (by norm_num) i j)
      (fun i j ↦ by
        dsimp [Bneg]; rw [Complex.norm_ratCast, ← Rat.cast_abs]
        have hq : |rawQSWEntryA2TruncQ (-(1 / 2)) i j| ≤ (3 / 5 : ℚ) := by
          fin_cases i <;> fin_cases j <;>
            rw [rawQSWEntryA2TruncQ_eq_sum_m, sum_Icc_neg3_3] <;>
            simp only [show -(1 / 2 : ℚ) = (-1 : ℚ) * (1 / 2 : ℚ) by norm_num, mul_zpow] <;>
            norm_num [thetaRawFourthTruncQ]
        exact (Rat.cast_le.mpr hq).trans_eq (by norm_num))
    have hpos_trunc_re : Bpos.det.re < -(7 / 10) := by
      rw [Matrix.det_fin_two]
      simp only [Bpos, Matrix.of_apply, ← Rat.cast_mul, ← Rat.cast_sub, Complex.ratCast_re]
      have hq : rawQSWEntryA2TruncQ (1 / 2) 0 0 * rawQSWEntryA2TruncQ (1 / 2) 1 1 -
          rawQSWEntryA2TruncQ (1 / 2) 0 1 * rawQSWEntryA2TruncQ (1 / 2) 1 0 < -(7 / 10 : ℚ) := by
        rw [rawQSWEntryA2TruncQ_eq_sum_m, rawQSWEntryA2TruncQ_eq_sum_m,
          rawQSWEntryA2TruncQ_eq_sum_m, rawQSWEntryA2TruncQ_eq_sum_m]
        simp only [sum_Icc_neg3_3]; norm_num [thetaRawFourthTruncQ]
      exact lt_of_lt_of_eq (Rat.cast_lt.mpr hq) (by norm_num)
    have hneg_trunc_re : (1 / 10 : ℝ) < Bneg.det.re := by
      rw [Matrix.det_fin_two]
      simp only [Bneg, Matrix.of_apply, ← Rat.cast_mul, ← Rat.cast_sub, Complex.ratCast_re]
      have hq : (1 / 10 : ℚ) <
          rawQSWEntryA2TruncQ (-(1 / 2)) 0 0 * rawQSWEntryA2TruncQ (-(1 / 2)) 1 1 -
          rawQSWEntryA2TruncQ (-(1 / 2)) 0 1 * rawQSWEntryA2TruncQ (-(1 / 2)) 1 0 := by
        rw [rawQSWEntryA2TruncQ_eq_sum_m, rawQSWEntryA2TruncQ_eq_sum_m,
          rawQSWEntryA2TruncQ_eq_sum_m, rawQSWEntryA2TruncQ_eq_sum_m]
        simp only [sum_Icc_neg3_3, show -(1 / 2 : ℚ) = (-1 : ℚ) * (1 / 2 : ℚ) by norm_num, mul_zpow]
        norm_num [thetaRawFourthTruncQ]
      exact lt_of_eq_of_lt (by norm_num) (Rat.cast_lt.mpr hq)
    have hpos_re : (Matrix.of (rawQSWEntryA2 (1 / 2))).det.re < 0 := by
      have hsub := (abs_le.mp ((Complex.abs_re_le_norm _).trans hpos_det_err)).2
      simp only [Complex.sub_re] at hsub; linarith
    have hneg_re : 0 < (Matrix.of (rawQSWEntryA2 (-(1 / 2)))).det.re := by
      have hsub := (abs_le.mp ((Complex.abs_re_le_norm _).trans hneg_det_err)).1
      simp only [Complex.sub_re] at hsub; linarith
    intro heq; have := congrArg Complex.re heq; linarith
  have hne : printedQSWDetA wCoeff (1 / 4) (1 / 2) 2 ≠
      printedQSWDetA wCoeff (1 / 4) (-(1 / 2)) 2 := by
    rw [hprinted_eq (1 / 2), hprinted_eq (-(1 / 2))]
    intro heq
    exact hdet_ne (mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (pow_ne_zero 2 hqp)))
      (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hqp)) heq))
  by_cases h1 : qSklyaninWhittakerIntegral .A 2 (1 / 4) w =
      printedQSWDetA wCoeff (1 / 4) (1 / 2) 2
  · refine ⟨-(1 / 2), by simp, by norm_num, by norm_num, ?_⟩; rw [h1]; exact hne
  · exact ⟨1 / 2, by simp, by norm_num, by norm_num, h1⟩

/-- Printed type-$B_n$ Toeplitz--Hankel formula in Eq. (2.35b) of `arXiv:2603.12438v1` with the
erroneous period $2n + 1$ in place of $2n - 1$. -/
noncomputable def printedQSWDetB (w : ℤ → ℂ) (q : ℂ) (n : ℕ) : ℂ :=
  (1 / (2 * (TauCeti.qPochhammerInf q q) ^ n)) *
    (Matrix.of fun i j : Fin n ↦
      ∑' m : ℤ,
        (-1 : ℂ) ^ m *
          q ^ ((j.1 : ℤ) * m + ((2 * n + 1 : ℕ) : ℤ) * (m * (m - 1) / 2)) *
          (w ((i.1 : ℤ) - (j.1 : ℤ) - m * ((2 * n + 1 : ℕ) : ℤ)) -
            w (((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - m * ((2 * n + 1 : ℕ) : ℤ)))).det

/-- Definitional unfolding of `printedQSWDetB`. -/
theorem printedQSWDetB_def (w : ℤ → ℂ) (q : ℂ) (n : ℕ) :
    printedQSWDetB w q n =
      (1 / (2 * (TauCeti.qPochhammerInf q q) ^ n)) *
        (Matrix.of fun i j : Fin n ↦
          ∑' m : ℤ,
            (-1 : ℂ) ^ m *
              q ^ ((j.1 : ℤ) * m + ((2 * n + 1 : ℕ) : ℤ) * (m * (m - 1) / 2)) *
              (w ((i.1 : ℤ) - (j.1 : ℤ) - m * ((2 * n + 1 : ℕ) : ℤ)) -
                w (((2 * n - 1 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) -
                  m * ((2 * n + 1 : ℕ) : ℤ)))).det := by rfl

/-- **Counterexample to Eq. (2.35b)**: for $n = 1$, $q = 1/4$ ($0 < \lVert q \rVert < 1$), and the
even Laurent polynomial weight $w(z) = z^2 + z^{-2}$ ($w_{\pm 2} = 1$ and $w_k = 0$ otherwise),
`qSklyaninWhittakerIntegral .B 1 (1 / 4) w` evaluates via `qSklyaninWhittakerIntegral_B_eq_det`
to $(2 (1/4; 1/4)_\infty)^{-1} \cdot \frac{17}{32}$, whereas `printedQSWDetB` with period
$2n + 1 = 3$ evaluates to $(2 (1/4; 1/4)_\infty)^{-1} \cdot 1$. -/
theorem erratum_prop2_13_B1_period :
    let w : ℂ → ℂ := fun z ↦ z ^ 2 + z ^ (-2 : ℤ)
    let wCoeff : ℤ → ℂ := fun r ↦ if r = 2 ∨ r = -2 then 1 else 0
    (0 < ‖(1 / 4 : ℂ)‖ ∧ ‖(1 / 4 : ℂ)‖ < 1) ∧
      (∀ r : ℤ, wCoeff (-r) = wCoeff r) ∧
      (∀ θ : ℝ,
        HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
          (w (Complex.exp (Complex.I * (θ : ℂ))))) ∧
      (Summable fun r : ℤ ↦ ‖wCoeff r‖) ∧
      qSklyaninWhittakerIntegral .B 1 (1 / 4) w =
        (1 / (2 * TauCeti.qPochhammerInf (1 / 4) (1 / 4))) * (17 / 32) ∧
      printedQSWDetB wCoeff (1 / 4) 1 =
        (1 / (2 * TauCeti.qPochhammerInf (1 / 4) (1 / 4))) * 1 ∧
      qSklyaninWhittakerIntegral .B 1 (1 / 4) w ≠ printedQSWDetB wCoeff (1 / 4) 1 := by
  intro w wCoeff
  have hq_norm : 0 < ‖(1 / 4 : ℂ)‖ ∧ ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hq0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hw_even : ∀ r : ℤ, wCoeff (-r) = wCoeff r := fun r ↦ by
    dsimp [wCoeff]; split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
  have hw_sum : ∀ θ : ℝ,
      HasSum (fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)))
        (w (Complex.exp (Complex.I * (θ : ℂ)))) := fun θ ↦ by
    have hs : Summable fun r : ℤ ↦ wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) :=
      summable_of_ne_finset_zero (s := ({2, -2} : Finset ℤ)) fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [wCoeff, hr.1, hr.2]
    have hval : (∑' r : ℤ, wCoeff r * Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))) =
        w (Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [tsum_eq_sum (s := ({2, -2} : Finset ℤ))]
      · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [wCoeff, w, ↓reduceIte, or_true, true_or, one_mul, Int.cast_ofNat, Int.cast_neg]
        rw [show (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 =
            Complex.exp (Complex.I * 2 * (θ : ℂ)) by
            rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
          show (Complex.exp (Complex.I * (θ : ℂ))) ^ (-2 : ℤ) =
            Complex.exp (Complex.I * (-2 : ℂ) * (θ : ℂ)) by
            rw [← Complex.exp_int_mul]; congr 1; push_cast; ring]
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [wCoeff, hr.1, hr.2]
    rw [← hval]; exact hs.hasSum
  have hw_abs : Summable fun r : ℤ ↦ ‖wCoeff r‖ :=
    summable_of_ne_finset_zero (s := ({2, -2} : Finset ℤ)) fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [wCoeff, hr.1, hr.2]
  have htrue : qSklyaninWhittakerIntegral .B 1 (1 / 4) w =
      (1 / (2 * TauCeti.qPochhammerInf (1 / 4) (1 / 4))) * (17 / 32) := by
    rw [qSklyaninWhittakerIntegral_B_eq_det (by omega : 1 ≤ 1) hq_norm.2 hq0 hw_even hw_sum hw_abs]
    simp only [pow_one, Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero, Nat.cast_zero,
      zero_mul, zero_add, show ((2 * 1 - 1 : ℕ) : ℤ) = 1 by norm_num]
    have hts : (∑' m : ℤ, (-1 : ℂ) ^ m * (1 / 4 : ℂ) ^ ((1 : ℤ) * (m * (m - 1) / 2)) *
          (wCoeff (0 - 0 - 1 * m) - wCoeff (1 - 0 - 0 - 1 * m))) = 17 / 32 := by
      rw [tsum_eq_sum (s := ({-2, -1, 2, 3} : Finset ℤ))]
      · norm_num [Finset.sum_insert, wCoeff]
      · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have h1 : wCoeff (0 - 0 - 1 * m) = 0 := by dsimp [wCoeff]; split_ifs with h <;> [omega; rfl]
        have h2 : wCoeff (1 - 0 - 0 - 1 * m) = 0 := by
          dsimp [wCoeff]; split_ifs with h <;> [omega; rfl]
        rw [h1, h2, sub_self, mul_zero]
    rw [hts]; ring
  have hprinted : printedQSWDetB wCoeff (1 / 4) 1 =
      (1 / (2 * TauCeti.qPochhammerInf (1 / 4) (1 / 4))) * 1 := by
    rw [printedQSWDetB_def]
    simp only [pow_one, Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero, Nat.cast_zero,
      zero_mul, zero_add, sub_zero, show ((2 * 1 + 1 : ℕ) : ℤ) = 3 by norm_num,
      show ((2 * 1 - 1 : ℕ) : ℤ) = 1 by norm_num]
    have hts : (∑' m : ℤ, (-1 : ℂ) ^ m * (1 / 4 : ℂ) ^ ((3 : ℤ) * (m * (m - 1) / 2)) *
          (wCoeff (0 - m * 3) - wCoeff (1 - m * 3))) = 1 := by
      rw [tsum_eq_single (1 : ℤ)]
      · norm_num [wCoeff]
      · intro m hm
        have h1 : wCoeff (0 - m * 3) = 0 := by dsimp [wCoeff]; split_ifs with h <;> [omega; rfl]
        have h2 : wCoeff (1 - m * 3) = 0 := by dsimp [wCoeff]; split_ifs with h <;> [omega; rfl]
        rw [h1, h2, sub_self, mul_zero]
    rw [hts]
  have hqp : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4 : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm.2 hq_norm.2
  refine ⟨hq_norm, hw_even, hw_sum, hw_abs, htrue, hprinted, ?_⟩
  rw [htrue, hprinted]; intro heq
  have h1 := mul_left_cancel₀ (one_div_ne_zero (mul_ne_zero (by norm_num) hqp)) heq
  norm_num at h1

end Papers.arxiv_2603_12438
