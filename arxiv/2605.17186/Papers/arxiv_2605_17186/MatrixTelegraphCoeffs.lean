module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2605_17186.MatrixTelegraphMultiplier
public import Papers.arxiv_2605_17186.Models
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Nat.Choose.Basic

/-!
# Matrix Telegraph Multiplier Power-Series Coefficients and Coupled ODEs

Power-series coefficients `K_t^{(k)} = [z^k] K_t(z)` of the repaired matrix multiplier
(`cor:matrix_recursion`, `sec:matrix`), summability bounds, and their lower-triangular and
PDE-coupled ODEs, from Joshua C. Chang, *"Solving linear-rate ODE hierarchies (like master
equations) using closures and operator splitting"* (`arXiv:2605.17186`).

## Main declarations

- **Matrix multiplier power-series coefficients**:
  `Papers.arxiv_2605_17186.telegraphMatKCoeff`,
  `Papers.arxiv_2605_17186.summable_telegraphDysonPolyCoeff`,
  `Papers.arxiv_2605_17186.norm_telegraphMatKCoeff_le`,
  `Papers.arxiv_2605_17186.telegraphMatKCoeff_zero_time`,
  `Papers.arxiv_2605_17186.hasDerivAt_telegraphMatKCoeff_lower`,
  `Papers.arxiv_2605_17186.telegraphMatK_eq_tsum`,
  `Papers.arxiv_2605_17186.summable_zpow_smul_telegraphMatKCoeff`,
  `Papers.arxiv_2605_17186.hasDerivAt_telegraphMatKCoeff_pde`.

## Formalization Notes

- **`cor:matrix_recursion` and `eq:telegraph_cm`**: this module uses the repaired right-multiplied
  matrix multiplier `telegraphMatK`; comparison with the printed left-multiplied ODE and the
  Peccoud–Ycart witness appear in `Papers.arxiv_2605_17186.MatrixTelegraphErratumAndSplit`.
-/

public section

namespace Papers.arxiv_2605_17186

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Matrix Multiplier Power-Series Coefficients and Coupled ODEs -/

section TelegraphCoeffODE

private lemma eq_of_tsum_zpow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∀ (k : ℕ) {a b : ℕ → E}, (Summable fun n ↦ ‖a n‖) → (Summable fun n ↦ ‖b n‖) →
      (∀ z : ℝ, |z| ≤ 1 → ∑' n, z ^ n • a n = ∑' n, z ^ n • b n) → a k = b k := by
  intro k
  induction k with
  | zero =>
    intro a b _ _ heq
    have h0 := heq 0 (by simp)
    have hta : ∑' n, (0 : ℝ) ^ n • a n = a 0 := by rw [tsum_eq_single 0] <;> simp +contextual
    have htb : ∑' n, (0 : ℝ) ^ n • b n = b 0 := by rw [tsum_eq_single 0] <;> simp +contextual
    rwa [hta, htb] at h0
  | succ k ih =>
    intro a b ha hb heq
    have ha0 : a 0 = b 0 := by
      have h0 := heq 0 (by simp)
      have hta : ∑' n, (0 : ℝ) ^ n • a n = a 0 := by rw [tsum_eq_single 0] <;> simp +contextual
      have htb : ∑' n, (0 : ℝ) ^ n • b n = b 0 := by rw [tsum_eq_single 0] <;> simp +contextual
      rwa [hta, htb] at h0
    let a' : ℕ → E := fun n ↦ a (n + 1)
    let b' : ℕ → E := fun n ↦ b (n + 1)
    have ha' : Summable fun n ↦ ‖a' n‖ := (summable_nat_add_iff 1).mpr ha
    have hb' : Summable fun n ↦ ‖b' n‖ := (summable_nat_add_iff 1).mpr hb
    have hnz : ∀ z : ℝ, |z| ≤ 1 → z ≠ 0 → ∑' n, z ^ n • a' n = ∑' n, z ^ n • b' n := by
      intro z hz hzne
      have hsub : ∀ {c : ℕ → E}, (Summable fun n ↦ ‖c n‖) → Summable fun n ↦ z ^ n • c n :=
        fun hc ↦ .of_norm_bounded hc fun n ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg z) hz)
      have hza : z • ∑' n, z ^ n • a' n = (∑' n, z ^ n • a n) - a 0 := by
        rw [← (hsub ha').tsum_const_smul, (hsub ha).tsum_eq_zero_add]
        simp only [pow_zero, one_smul, add_sub_cancel_left]
        exact tsum_congr fun n ↦ by rw [smul_smul, pow_succ']
      have hzb : z • ∑' n, z ^ n • b' n = (∑' n, z ^ n • b n) - b 0 := by
        rw [← (hsub hb').tsum_const_smul, (hsub hb).tsum_eq_zero_add]
        simp only [pow_zero, one_smul, add_sub_cancel_left]
        exact tsum_congr fun n ↦ by rw [smul_smul, pow_succ']
      have hmul : z • ∑' n, z ^ n • a' n = z • ∑' n, z ^ n • b' n := by
        rw [hza, hzb, heq z hz, ha0]
      exact inv_smul_smul₀ hzne (∑' n, z ^ n • a' n) ▸
        inv_smul_smul₀ hzne (∑' n, z ^ n • b' n) ▸ congrArg (z⁻¹ • ·) hmul
    refine ih ha' hb' fun z hz ↦ ?_
    by_cases hzne : z = 0
    · subst hzne
      have hc : ∀ {c : ℕ → E}, (Summable fun n ↦ ‖c n‖) →
          ContinuousOn (fun w : ℝ ↦ ∑' n, w ^ n • c n) (Set.Icc (-1 : ℝ) 1) := fun hc ↦
        continuousOn_tsum (fun n ↦ by fun_prop) hc fun n w hw ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg w) (abs_le.mpr hw))
      have hnh : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
      have ht : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htA := ((hc ha').continuousAt hnh).tendsto.comp ht
      have htB := ((hc hb').continuousAt hnh).tendsto.comp ht
      have hpt : (fun m : ℕ ↦ ∑' n, (1 / ((m : ℝ) + 2)) ^ n • a' n) =
          fun m : ℕ ↦ ∑' n, (1 / ((m : ℝ) + 2)) ^ n • b' n := funext fun m ↦ by
        refine hnz (1 / ((m : ℝ) + 2)) ?_ (by positivity)
        rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [Function.comp_def] at htA htB
      rw [hpt] at htA
      exact tendsto_nhds_unique htA htB
    · exact hnz z hz hzne

private lemma telegraphPhiCoeff_sum_mul {ι : Type*} (_A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t : ℝ)
    (F : ℕ → (ι → ℝ) →L[ℝ] (ι → ℝ)) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), telegraphPhiCoeff mu t j • (F (k - j) * B)) =
      (1 - Real.exp (-mu * t)) • (F k * B) +
        if 1 ≤ k then Real.exp (-mu * t) • (F (k - 1) * B) else 0 := by
  rcases k with _ | m
  · simp [telegraphPhiCoeff_zero]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∀ j ∈ Finset.range m,
        telegraphPhiCoeff mu t (j + 2) • (F (m + 1 - (j + 2)) * B) = 0 := fun j _ ↦ by
      rw [telegraphPhiCoeff_of_two_le mu t (by omega), zero_smul]
    rw [Finset.sum_eq_zero htail, zero_add, Nat.sub_zero, Nat.add_sub_cancel,
      telegraphPhiCoeff_zero, show (0 : ℕ) + 1 = 1 by rfl, telegraphPhiCoeff_one]
    simp only [Nat.le_add_left, ↓reduceIte]
    abel

variable {ι : Type*} [Fintype ι]

/-- Power-series coefficient `K_t^{(k)} = [z^k] K_t(z)` of the repaired matrix multiplier. -/
noncomputable def telegraphMatKCoeff (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (k : ℕ)
    (t : ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ∑' n, telegraphDysonPolyCoeff A B mu n k t

/-- Definitional expansion of `telegraphMatKCoeff`. -/
theorem telegraphMatKCoeff_def (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (k : ℕ) (t : ℝ) :
    telegraphMatKCoeff A B mu k t = ∑' n, telegraphDysonPolyCoeff A B mu n k t := (rfl)

private lemma norm_telegraphDysonPolyCoeff_split_le (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ)
    {R : ℝ} (n k : ℕ) {t : ℝ} (ht : |t| ≤ R) :
    ‖telegraphDysonPolyCoeff A B mu n k t‖ ≤
      if k ≤ n then
        ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
          ((telegraphGenBound A B mu R * |t|) ^ k / (k.factorial : ℝ)) *
          ((telegraphGenBound A B mu R * |t|) ^ (n - k) / ((n - k).factorial : ℝ))
      else 0 := by
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h]
    refine (norm_telegraphDysonPolyCoeff_le A B n k ht).trans_eq ?_
    have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hpow : (telegraphGenBound A B mu R * |t|) ^ n =
        (telegraphGenBound A B mu R * |t|) ^ k *
          (telegraphGenBound A B mu R * |t|) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hcp : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hpow, ← hch]
    field_simp [hcp, hk0, hnk0, hn0]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn,
      telegraphDysonPolyCoeff_eq_zero_of_lt A B mu hlt t, norm_zero]

/-- Absolute summability of `n ↦ telegraphDysonPolyCoeff A B mu n k t`. -/
theorem summable_telegraphDysonPolyCoeff (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (k : ℕ)
    (t : ℝ) : Summable fun n ↦ ‖telegraphDysonPolyCoeff A B mu n k t‖ := by
  let C : ℝ := ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
    ((telegraphGenBound A B mu |t| * |t|) ^ k / (k.factorial : ℝ))
  have hsum : Summable fun m : ℕ ↦
      C * ((telegraphGenBound A B mu |t| * |t|) ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (telegraphGenBound A B mu |t| * |t|)).mul_left C
  rw [← summable_nat_add_iff k]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum
  have h := norm_telegraphDysonPolyCoeff_split_le A B mu (m + k) k (t := t) le_rfl
  simpa [C, Nat.le_add_left k m, Nat.add_sub_cancel] using h

/-- Exponential-factorial bound on `‖telegraphMatKCoeff A B mu k t‖` for `|t| ≤ R`. -/
theorem norm_telegraphMatKCoeff_le (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) {mu R : ℝ} (k : ℕ)
    {t : ℝ} (ht : |t| ≤ R) :
    ‖telegraphMatKCoeff A B mu k t‖ ≤
      ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
        ((telegraphGenBound A B mu R * |t|) ^ k / (k.factorial : ℝ)) *
        Real.exp (telegraphGenBound A B mu R * |t|) := by
  have hs := summable_telegraphDysonPolyCoeff A B mu k t
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  let C : ℝ := ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
    ((telegraphGenBound A B mu R * |t|) ^ k / (k.factorial : ℝ))
  have hzero : ∀ n ∈ Finset.range k, ‖telegraphDysonPolyCoeff A B mu n k t‖ = 0 := fun n hn ↦ by
    rw [telegraphDysonPolyCoeff_eq_zero_of_lt A B mu (Finset.mem_range.mp hn) t, norm_zero]
  have htail : ∑' n, ‖telegraphDysonPolyCoeff A B mu n k t‖ =
      ∑' m, ‖telegraphDysonPolyCoeff A B mu (m + k) k t‖ := by
    rw [← hs.sum_add_tsum_nat_add k, Finset.sum_eq_zero hzero, zero_add]
  have hdom : Summable fun m : ℕ ↦
      C * ((telegraphGenBound A B mu R * |t|) ^ m / (m.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (telegraphGenBound A B mu R * |t|)).mul_left C
  rw [htail]
  refine (((hs.comp_injective (add_left_injective k)).congr
    (fun m ↦ by simp [add_comm])).tsum_le_tsum (fun m ↦ ?_) hdom).trans_eq ?_
  · have h := norm_telegraphDysonPolyCoeff_split_le A B mu (m + k) k ht
    simpa [C, Nat.le_add_left k m, Nat.add_sub_cancel] using h
  · rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Initial value `K_0^{(k)} = δ_{k, 0} 1`. -/
@[simp, grind =]
theorem telegraphMatKCoeff_zero_time (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (k : ℕ) :
    telegraphMatKCoeff A B mu k 0 = if k = 0 then 1 else 0 := by
  rw [telegraphMatKCoeff_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

private lemma choose_le_two_pow (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have hle : n.choose k ≤ 2 ^ n := by
    by_cases hk : k ≤ n
    · calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ n := Nat.sum_range_choose n
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]; exact Nat.zero_le _
  exact_mod_cast hle

/-- **Lower-triangular matrix ODE** for `telegraphMatKCoeff` (`cor:matrix_recursion`):
`(K_t^{(k)})' = K_t^{(k)} A + ∑_{j=0}^k φ_j(t) • (K_t^{(k-j)} B)`. -/
theorem hasDerivAt_telegraphMatKCoeff_lower (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (k : ℕ)
    (t : ℝ) :
    HasDerivAt (telegraphMatKCoeff A B mu k)
      (telegraphMatKCoeff A B mu k t * A +
        ∑ j ∈ Finset.range (k + 1),
          telegraphPhiCoeff mu t j • (telegraphMatKCoeff A B mu (k - j) t * B)) t := by
  set R : ℝ := |t| + 1
  set M : ℝ := telegraphGenBound A B mu R
  have hM0 : 0 ≤ M := telegraphGenBound_nonneg A B mu R
  have hR0 : 0 ≤ R := by positivity
  let f : ℕ → ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun n s ↦
    telegraphDysonPolyCoeff A B mu (n + 1) k s
  let f' : ℕ → ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun n s ↦
    telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s +
      if 1 ≤ k then telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s else 0
  let u : ℕ → ℝ := fun n ↦
    2 * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * M * ((2 * M * R) ^ n / (n.factorial : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial (2 * M * R)).mul_left _
  have hbound : ∀ (n : ℕ) (s : ℝ), s ∈ Metric.ball (0 : ℝ) R → ‖f' n s‖ ≤ u n := by
    intro n s hs
    have hsR : |s| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hs).le
    have hPQ := norm_telegraphGenPQ_le (A := A) (B := B) (mu := mu) hsR
    have hc1 : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := choose_le_two_pow n k
    have hc2 : (if 1 ≤ k then (n.choose (k - 1) : ℝ) else 0) ≤ (2 : ℝ) ^ n := by
      by_cases hk : 1 ≤ k
      · simpa [hk] using choose_le_two_pow n (k - 1)
      · simp [hk]
    have h1 : ‖telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s‖ ≤
        (n.choose k : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
          (M * R) ^ n / (n.factorial : ℝ) * M := by
      calc ‖telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s‖
          ≤ ‖telegraphDysonPolyCoeff A B mu n k s‖ * ‖telegraphGenP A B mu s‖ := norm_mul_le _ _
        _ ≤ ((n.choose k : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
            (M * |s|) ^ n / (n.factorial : ℝ)) * M :=
          mul_le_mul (norm_telegraphDysonPolyCoeff_le A B n k hsR) hPQ.1 (norm_nonneg _)
            (by positivity)
        _ ≤ _ := by gcongr
    have h2 : ‖if 1 ≤ k then
        telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s else 0‖ ≤
        (if 1 ≤ k then (n.choose (k - 1) : ℝ) else 0) *
          ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * R) ^ n / (n.factorial : ℝ) * M := by
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte]
        calc ‖telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s‖
            ≤ ‖telegraphDysonPolyCoeff A B mu n (k - 1) s‖ * ‖telegraphGenQ B mu s‖ :=
              norm_mul_le _ _
          _ ≤ ((n.choose (k - 1) : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
              (M * |s|) ^ n / (n.factorial : ℝ)) * M :=
            mul_le_mul (norm_telegraphDysonPolyCoeff_le A B n (k - 1) hsR) hPQ.2
              (norm_nonneg _) (by positivity)
          _ ≤ _ := by gcongr
      · simp [hk]
    calc ‖f' n s‖
        ≤ ‖telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s‖ +
          ‖if 1 ≤ k then
            telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s else 0‖ :=
          norm_add_le _ _
      _ ≤ ((n.choose k : ℝ) + if 1 ≤ k then (n.choose (k - 1) : ℝ) else 0) *
          ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * R) ^ n / (n.factorial : ℝ) * M :=
        (add_le_add h1 h2).trans_eq (by ring)
      _ ≤ (2 ^ n + 2 ^ n) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
          (M * R) ^ n / (n.factorial : ℝ) * M := by gcongr
      _ = u n := by
        have h2pow : ((2 : ℝ) ^ n + (2 : ℝ) ^ n) * (M * R) ^ n = 2 * (2 * M * R) ^ n := by
          rw [mul_pow, mul_pow]; ring
        simp only [u]
        calc ((2 : ℝ) ^ n + (2 : ℝ) ^ n) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
              (M * R) ^ n / (n.factorial : ℝ) * M
            = (((2 : ℝ) ^ n + (2 : ℝ) ^ n) * (M * R) ^ n) *
                ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * M / (n.factorial : ℝ) := by ring
          _ = (2 * (2 * M * R) ^ n) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * M / (n.factorial : ℝ) := by
            rw [h2pow]
          _ = _ := by ring
  have hsum_t : Summable fun n ↦ f n t :=
    (summable_nat_add_iff 1).mpr (summable_telegraphDysonPolyCoeff A B mu k t).of_norm
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun n s _ ↦ hasDerivAt_telegraphDysonPolyCoeff_succ A B mu n k s)
    hbound (by simp [R]) hsum_t (by simp [R] : t ∈ Metric.ball (0 : ℝ) R)
  have hsplit : telegraphMatKCoeff A B mu k =
      fun s ↦ (if k = 0 then 1 else 0) + ∑' n, f n s := funext fun s ↦ by
    rw [telegraphMatKCoeff_def,
      (summable_telegraphDysonPolyCoeff A B mu k s).of_norm.tsum_eq_zero_add,
      telegraphDysonPolyCoeff_zero]
  have hd : HasDerivAt (telegraphMatKCoeff A B mu k) (∑' n, f' n t) t := by
    rw [hsplit]; exact htsum.const_add _
  have hs1 : Summable fun n ↦
      telegraphDysonPolyCoeff A B mu n k t * telegraphGenP A B mu t :=
    (summable_telegraphDysonPolyCoeff A B mu k t).of_norm.mul_right _
  have hs2 : Summable fun n ↦ if 1 ≤ k then
      telegraphDysonPolyCoeff A B mu n (k - 1) t * telegraphGenQ B mu t else 0 := by
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      exact (summable_telegraphDysonPolyCoeff A B mu (k - 1) t).of_norm.mul_right _
    · simp only [hk, ↓reduceIte]; exact summable_zero
  have hsum_f' : ∑' n, f' n t =
      telegraphMatKCoeff A B mu k t * telegraphGenP A B mu t +
        if 1 ≤ k then telegraphMatKCoeff A B mu (k - 1) t * telegraphGenQ B mu t else 0 := by
    simp only [f']
    rw [hs1.tsum_add hs2,
      (summable_telegraphDysonPolyCoeff A B mu k t).of_norm.tsum_mul_right,
      ← telegraphMatKCoeff_def]
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [(summable_telegraphDysonPolyCoeff A B mu (k - 1) t).of_norm.tsum_mul_right,
        ← telegraphMatKCoeff_def]
    · simp [hk]
  refine hd.congr_deriv ?_
  rw [hsum_f', telegraphGenP_def, telegraphGenQ_def, mul_add, mul_smul_comm,
    telegraphPhiCoeff_sum_mul A B mu t (fun j ↦ telegraphMatKCoeff A B mu j t) k, mul_smul_comm,
    add_assoc]

/-- Convergent power series expansion `K_t(z) = ∑' k, z^k • K_t^{(k)}`. -/
theorem telegraphMatK_eq_tsum (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    telegraphMatK A B mu t z = ∑' k, z ^ k • telegraphMatKCoeff A B mu k t := by
  set M : ℝ := telegraphGenBound A B mu |t|
  have hM0 : 0 ≤ M := telegraphGenBound_nonneg A B mu |t|
  let g : ℕ → ℕ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun n k ↦
    z ^ k • telegraphDysonPolyCoeff A B mu n k t
  have hg_norm : Summable fun p : ℕ × ℕ ↦ ‖g p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
        have hlt : n < k := by have := Finset.mem_range.not.mp hk; omega
        simp [g, telegraphDysonPolyCoeff_eq_zero_of_lt A B mu hlt t]
    · have hdom : Summable fun n : ℕ ↦
          ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (((1 + |z|) * M * |t|) ^ n / (n.factorial : ℝ)) :=
        (Real.summable_pow_div_factorial ((1 + |z|) * M * |t|)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        hdom
      have hts : ∑' k, ‖g n k‖ = ∑ k ∈ Finset.range (n + 1),
          |z| ^ k * ‖telegraphDysonPolyCoeff A B mu n k t‖ := by
        rw [tsum_eq_sum (s := Finset.range (n + 1))]
        · exact Finset.sum_congr rfl fun k _ ↦ by simp [g, norm_smul, Real.norm_eq_abs]
        · intro k hk
          have hlt : n < k := by have := Finset.mem_range.not.mp hk; omega
          simp [g, telegraphDysonPolyCoeff_eq_zero_of_lt A B mu hlt t]
      rw [hts]
      calc ∑ k ∈ Finset.range (n + 1), |z| ^ k * ‖telegraphDysonPolyCoeff A B mu n k t‖
          ≤ ∑ k ∈ Finset.range (n + 1), |z| ^ k * ((n.choose k : ℝ) *
              ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) ^ n / (n.factorial : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (norm_telegraphDysonPolyCoeff_le A B n k le_rfl)
                (by positivity)
        _ = (∑ k ∈ Finset.range (n + 1), |z| ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ)) *
              (‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) ^ n / (n.factorial : ℝ)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one]; ring
        _ = ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
              (((1 + |z|) * M * |t|) ^ n / (n.factorial : ℝ)) := by
            rw [← add_pow |z| 1 n, add_comm |z| 1]
            simp only [mul_pow]; ring
  have hg : Summable (Function.uncurry g) := hg_norm.of_norm
  have hrow : ∀ n, Summable (g n) := fun n ↦
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hg_norm).1 n |>.of_norm
  have hcol : ∀ k, Summable (fun n ↦ g n k) := fun k ↦
    (summable_telegraphDysonPolyCoeff A B mu k t).of_norm.const_smul (z ^ k)
  have hcomm := hg.tsum_comm' hrow hcol
  have hlhs : (∑' n, ∑' k, g n k) = telegraphMatK A B mu t z := by
    rw [telegraphMatK_def,
      (TauCeti.hasSum_dysonSeries (continuous_telegraphGenCLM A B mu z) t).tsum_eq.symm]
    refine tsum_congr fun n ↦ ?_
    rw [dysonTerm_telegraphGen_eq_sum A B mu z n t, tsum_eq_sum (s := Finset.range (n + 1))]
    intro k hk
    have hlt : n < k := by have := Finset.mem_range.not.mp hk; omega
    simp [g, telegraphDysonPolyCoeff_eq_zero_of_lt A B mu hlt t]
  have hrhs : (∑' k, ∑' n, g n k) = ∑' k, z ^ k • telegraphMatKCoeff A B mu k t :=
    tsum_congr fun k ↦
      (summable_telegraphDysonPolyCoeff A B mu k t).of_norm.tsum_const_smul (z ^ k)
  rw [← hlhs, ← hrhs]
  exact hcomm.symm

/-- Summability of `k ↦ z ^ k • telegraphMatKCoeff A B mu k t`. -/
theorem summable_zpow_smul_telegraphMatKCoeff (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    Summable fun k ↦ z ^ k • telegraphMatKCoeff A B mu k t := by
  let C : ℝ := ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
    Real.exp (telegraphGenBound A B mu |t| * |t|)
  refine .of_norm_bounded ((Real.summable_pow_div_factorial
    (|z| * (telegraphGenBound A B mu |t| * |t|))).mul_left C) fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  calc |z| ^ k * ‖telegraphMatKCoeff A B mu k t‖
      ≤ |z| ^ k * (‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
          ((telegraphGenBound A B mu |t| * |t|) ^ k / (k.factorial : ℝ)) *
          Real.exp (telegraphGenBound A B mu |t| * |t|)) :=
        mul_le_mul_of_nonneg_left (norm_telegraphMatKCoeff_le A B k le_rfl) (by positivity)
    _ = C * ((|z| * (telegraphGenBound A B mu |t| * |t|)) ^ k / (k.factorial : ℝ)) := by
        simp only [C, mul_pow]; ring

private lemma summable_norm_telegraphMatKCoeff (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t : ℝ) :
    Summable fun k ↦ ‖telegraphMatKCoeff A B mu k t‖ := by
  let C : ℝ := ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * Real.exp (telegraphGenBound A B mu |t| * |t|)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((Real.summable_pow_div_factorial (telegraphGenBound A B mu |t| * |t|)).mul_left C)
  exact (norm_telegraphMatKCoeff_le A B k le_rfl).trans_eq (by simp only [C]; ring)

private lemma summable_nat_mul_norm_telegraphMatKCoeff (A B : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (mu t : ℝ) : Summable fun (k : ℕ) ↦ (k : ℝ) * ‖telegraphMatKCoeff A B mu k t‖ := by
  rw [← summable_nat_add_iff 1 (f := fun (k : ℕ) ↦ (k : ℝ) * ‖telegraphMatKCoeff A B mu k t‖)]
  let M := telegraphGenBound A B mu |t|
  let C : ℝ := ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * Real.exp (M * |t|) * (M * |t|)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial (M * |t|)).mul_left C)
  have h := norm_telegraphMatKCoeff_le A B (mu := mu) (m + 1) (t := t) le_rfl
  calc ((m + 1 : ℕ) : ℝ) * ‖telegraphMatKCoeff A B mu (m + 1) t‖
      ≤ ((m + 1 : ℕ) : ℝ) * (‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
          ((M * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.exp (M * |t|)) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = C * ((M * |t|) ^ m / (m.factorial : ℝ)) := by
        rw [Nat.factorial_succ, pow_succ']
        have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        push_cast; field_simp [hm0]; simp only [C]; ring

private lemma hasDerivAt_telegraphMatK_time_tsum (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ)
    (hz : |z| ≤ 1) :
    HasDerivAt (fun s ↦ telegraphMatK A B mu s z)
      (∑' m, z ^ m • (telegraphMatKCoeff A B mu m t * A +
        ∑ j ∈ Finset.range (m + 1),
          telegraphPhiCoeff mu t j • (telegraphMatKCoeff A B mu (m - j) t * B))) t := by
  set R : ℝ := |t| + 1
  set M : ℝ := telegraphGenBound A B mu R
  have hM0 : 0 ≤ M := telegraphGenBound_nonneg A B mu R
  let C : ℝ := ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * Real.exp (M * R)
  let u : ℕ → ℝ := fun m ↦
    C * (‖A‖ + (1 + 2 * Real.exp (|mu| * R)) * ‖B‖) * ((M * R) ^ m / (m.factorial : ℝ)) +
      if 1 ≤ m then C * Real.exp (|mu| * R) * ‖B‖ *
        ((M * R) ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0
  have hu : Summable u := by
    refine ((Real.summable_pow_div_factorial (M * R)).mul_left _).add ?_
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (M * R)).mul_left _
  have hb : ∀ (m : ℕ) (s : ℝ), s ∈ Metric.ball (0 : ℝ) R →
      ‖z ^ m • (telegraphMatKCoeff A B mu m s * A +
        ∑ j ∈ Finset.range (m + 1),
          telegraphPhiCoeff mu s j • (telegraphMatKCoeff A B mu (m - j) s * B))‖ ≤ u m := by
    intro m s hs
    have hsR : |s| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hs).le
    have hK : ∀ q, ‖telegraphMatKCoeff A B mu q s‖ ≤ C * ((M * R) ^ q / (q.factorial : ℝ)) :=
      fun q ↦ (norm_telegraphMatKCoeff_le A B q hsR).trans (by
        have h1 : (M * |s|) ^ q ≤ (M * R) ^ q := by gcongr
        have h2 : Real.exp (M * |s|) ≤ Real.exp (M * R) := Real.exp_le_exp.mpr (by gcongr)
        calc ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * ((M * |s|) ^ q / (q.factorial : ℝ)) *
              Real.exp (M * |s|)
            ≤ ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * ((M * R) ^ q / (q.factorial : ℝ)) *
                Real.exp (M * R) := by gcongr
          _ = C * ((M * R) ^ q / (q.factorial : ℝ)) := by simp only [C]; ring)
    have hexp : Real.exp (-mu * s) ≤ Real.exp (|mu| * R) := Real.exp_le_exp.mpr <| by
      calc -mu * s ≤ |-mu * s| := le_abs_self _
        _ = |mu| * |s| := by rw [abs_mul, abs_neg]
        _ ≤ |mu| * R := mul_le_mul_of_nonneg_left hsR (abs_nonneg mu)
    have h1exp : |1 - Real.exp (-mu * s)| ≤ 1 + 2 * Real.exp (|mu| * R) := by
      calc |1 - Real.exp (-mu * s)| ≤ |(1 : ℝ)| + |Real.exp (-mu * s)| := abs_sub _ _
        _ = 1 + Real.exp (-mu * s) := by rw [abs_one, abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 + 2 * Real.exp (|mu| * R) := by linarith [Real.exp_pos (|mu| * R)]
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg z) hz)).trans ?_
    rw [telegraphPhiCoeff_sum_mul A B mu s (fun q ↦ telegraphMatKCoeff A B mu q s) m]
    have hB1 : ‖if 1 ≤ m then
        Real.exp (-mu * s) • (telegraphMatKCoeff A B mu (m - 1) s * B) else 0‖ ≤
        if 1 ≤ m then C * Real.exp (|mu| * R) * ‖B‖ *
          ((M * R) ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0 := by
      by_cases hm : 1 ≤ m
      · simp only [hm, ↓reduceIte, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-mu * s) * ‖telegraphMatKCoeff A B mu (m - 1) s * B‖
            ≤ Real.exp (|mu| * R) * (‖telegraphMatKCoeff A B mu (m - 1) s‖ * ‖B‖) :=
              mul_le_mul hexp (norm_mul_le _ _) (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp (|mu| * R) * (C * ((M * R) ^ (m - 1) / ((m - 1).factorial : ℝ)) * ‖B‖) :=
              by gcongr; exact hK (m - 1)
          _ = _ := by ring
      · simp [hm]
    calc ‖telegraphMatKCoeff A B mu m s * A +
            ((1 - Real.exp (-mu * s)) • (telegraphMatKCoeff A B mu m s * B) +
              if 1 ≤ m then
                Real.exp (-mu * s) • (telegraphMatKCoeff A B mu (m - 1) s * B) else 0)‖
        ≤ ‖telegraphMatKCoeff A B mu m s‖ * ‖A‖ +
            (|1 - Real.exp (-mu * s)| * (‖telegraphMatKCoeff A B mu m s‖ * ‖B‖) +
              ‖if 1 ≤ m then
                Real.exp (-mu * s) • (telegraphMatKCoeff A B mu (m - 1) s * B) else 0‖) := by
          refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
      _ ≤ C * ((M * R) ^ m / (m.factorial : ℝ)) * ‖A‖ +
            ((1 + 2 * Real.exp (|mu| * R)) * (C * ((M * R) ^ m / (m.factorial : ℝ)) * ‖B‖) +
              if 1 ≤ m then C * Real.exp (|mu| * R) * ‖B‖ *
                ((M * R) ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0) := by
          have := hK m; gcongr
      _ = u m := by simp only [u]; ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun m s _ ↦ (hasDerivAt_telegraphMatKCoeff_lower A B mu m s).const_smul (z ^ m))
    hb (by simp [R]) (summable_zpow_smul_telegraphMatKCoeff A B mu t z)
    (by simp [R] : t ∈ Metric.ball (0 : ℝ) R)
  simp only [Pi.smul_apply] at hd
  have hKeq : (fun s ↦ ∑' m, z ^ m • telegraphMatKCoeff A B mu m s) =
      fun s ↦ telegraphMatK A B mu s z := funext fun s ↦ (telegraphMatK_eq_tsum A B mu s z).symm
  rwa [hKeq] at hd

private lemma hasDerivAt_telegraphMatK_space_tsum (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ)
    (hz : |z| ≤ 1) :
    HasDerivAt (fun w ↦ telegraphMatK A B mu t w)
      (∑' (m : ℕ), ((m : ℝ) * z ^ (m - 1)) • telegraphMatKCoeff A B mu m t) z := by
  let M₀ := telegraphGenBound A B mu |t|
  let C₀ : ℝ := ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * Real.exp (M₀ * |t|)
  let v : ℕ → ℝ := fun m ↦ (m : ℝ) * (2 : ℝ) ^ (m - 1) * C₀ * ((M₀ * |t|) ^ m / (m.factorial : ℝ))
  have hv : Summable v := by
    rw [← summable_nat_add_iff 1]
    have hM₀ : 0 ≤ M₀ := telegraphGenBound_nonneg A B mu |t|
    refine ((Real.summable_pow_div_factorial (2 * M₀ * |t|)).mul_left
      (C₀ * (M₀ * |t|))).congr fun m ↦ ?_
    simp only [v, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ', mul_pow]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    push_cast; field_simp [hm0]
  have hb : ∀ (m : ℕ) (w : ℝ), w ∈ Metric.ball (0 : ℝ) 2 →
      ‖((m : ℝ) * w ^ (m - 1)) • telegraphMatKCoeff A B mu m t‖ ≤ v m := by
    intro m w hw
    have hw2 : |w| ≤ 2 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hw).le
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    have hKm := norm_telegraphMatKCoeff_le A B (mu := mu) m (t := t) le_rfl
    calc (m : ℝ) * |w| ^ (m - 1) * ‖telegraphMatKCoeff A B mu m t‖
        ≤ (m : ℝ) * (2 : ℝ) ^ (m - 1) *
            (‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * ((M₀ * |t|) ^ m / (m.factorial : ℝ)) *
              Real.exp (M₀ * |t|)) := by gcongr
      _ = v m := by simp only [v, C₀]; ring
  have hzin : z ∈ Metric.ball (0 : ℝ) 2 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hv Metric.isOpen_ball
    (convex_ball (0 : ℝ) 2).isPreconnected
    (fun m w _ ↦ (hasDerivAt_pow m w).smul_const (telegraphMatKCoeff A B mu m t))
    hb hzin (summable_zpow_smul_telegraphMatKCoeff A B mu t z) hzin
  have hKeq : (fun w ↦ ∑' m, w ^ m • telegraphMatKCoeff A B mu m t) =
      fun w ↦ telegraphMatK A B mu t w := funext fun w ↦ (telegraphMatK_eq_tsum A B mu t w).symm
  rwa [hKeq] at hd

/-- PDE-induced coupled ODE for `telegraphMatKCoeff`:
`(K_t^{(k)})' = A K_t^{(k)} + B K_t^{(k-1)} + μ ((k + 1) K_t^{(k+1)} - k K_t^{(k)})`. -/
theorem hasDerivAt_telegraphMatKCoeff_pde (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (k : ℕ)
    (t : ℝ) :
    HasDerivAt (telegraphMatKCoeff A B mu k)
      (A * telegraphMatKCoeff A B mu k t +
        (if 1 ≤ k then B * telegraphMatKCoeff A B mu (k - 1) t else 0) +
        mu • (((k + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (k + 1) t -
          (k : ℝ) • telegraphMatKCoeff A B mu k t)) t := by
  let Lhs : ℕ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun m ↦
    telegraphMatKCoeff A B mu m t * A +
      ∑ j ∈ Finset.range (m + 1),
        telegraphPhiCoeff mu t j • (telegraphMatKCoeff A B mu (m - j) t * B)
  let Rhs : ℕ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun m ↦
    A * telegraphMatKCoeff A B mu m t +
      (if 1 ≤ m then B * telegraphMatKCoeff A B mu (m - 1) t else 0) +
      mu • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t -
        (m : ℝ) • telegraphMatKCoeff A B mu m t)
  have hKn := summable_norm_telegraphMatKCoeff A B mu t
  have hKm := summable_nat_mul_norm_telegraphMatKCoeff A B mu t
  have hLhs_sum : Summable fun m ↦ ‖Lhs m‖ := by
    have hA : Summable fun m ↦ ‖telegraphMatKCoeff A B mu m t * A‖ :=
      (hKn.mul_right ‖A‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ norm_mul_le _ _
    have hB0 : Summable fun m ↦ ‖(1 - Real.exp (-mu * t)) • (telegraphMatKCoeff A B mu m t * B)‖ :=
      ((hKn.mul_right ‖B‖).mul_left |1 - Real.exp (-mu * t)|).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
    have hB1 : Summable fun m ↦ ‖if 1 ≤ m then
        Real.exp (-mu * t) • (telegraphMatKCoeff A B mu (m - 1) t * B) else 0‖ := by
      rw [← summable_nat_add_iff 1]
      refine ((hKn.mul_right ‖B‖).mul_left (Real.exp (-mu * t))).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Real.exp_pos _).le
    refine (hA.add (hB0.add hB1)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    simp only [Lhs, telegraphPhiCoeff_sum_mul A B mu t (fun j ↦ telegraphMatKCoeff A B mu j t) m]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  have hRhs_sum : Summable fun m ↦ ‖Rhs m‖ := by
    have hA : Summable fun m ↦ ‖A * telegraphMatKCoeff A B mu m t‖ :=
      (hKn.mul_left ‖A‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ norm_mul_le _ _
    have hB : Summable fun m ↦ ‖if 1 ≤ m then B * telegraphMatKCoeff A B mu (m - 1) t else 0‖ := by
      rw [← summable_nat_add_iff 1]
      refine (hKn.mul_left ‖B‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      simp [norm_mul_le]
    have hS1 : Summable fun m ↦ ((m + 1 : ℕ) : ℝ) * ‖telegraphMatKCoeff A B mu (m + 1) t‖ :=
      (summable_nat_add_iff 1 (f := fun n ↦ (n : ℝ) * ‖telegraphMatKCoeff A B mu n t‖)).mpr hKm
    refine (hA.add (hB.add ((hS1.add hKm).mul_left |mu|))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    calc ‖Rhs m‖
        ≤ ‖A * telegraphMatKCoeff A B mu m t‖ +
            (‖if 1 ≤ m then B * telegraphMatKCoeff A B mu (m - 1) t else 0‖ +
              ‖mu • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t -
                (m : ℝ) • telegraphMatKCoeff A B mu m t)‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans_eq (by ring))
      _ ≤ _ := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg mu)
        calc ‖((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t -
                (m : ℝ) • telegraphMatKCoeff A B mu m t‖
            ≤ ‖((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t‖ +
                ‖(m : ℝ) • telegraphMatKCoeff A B mu m t‖ := norm_sub_le _ _
          _ = ((m + 1 : ℕ) : ℝ) * ‖telegraphMatKCoeff A B mu (m + 1) t‖ +
                (m : ℝ) * ‖telegraphMatKCoeff A B mu m t‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
                Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have heq : ∀ z : ℝ, |z| ≤ 1 → ∑' m, z ^ m • Lhs m = ∑' m, z ^ m • Rhs m := by
    intro z hz
    have hdt := (hasDerivAt_telegraphMatK_time_tsum A B mu t z hz).unique
      (telegraphMatK_pde A B mu t z)
    rw [(hasDerivAt_telegraphMatK_space_tsum A B mu t z hz).deriv,
      telegraphMatK_eq_tsum A B mu t z] at hdt
    have hzK := summable_zpow_smul_telegraphMatKCoeff A B mu t z
    have hsB : Summable fun m ↦
        z ^ m • (if 1 ≤ m then B * telegraphMatKCoeff A B mu (m - 1) t else 0) := by
      rw [← summable_nat_add_iff 1]
      exact ((hzK.mul_left B).const_smul z).congr fun m ↦ by
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_succ', smul_smul,
          mul_smul_comm]
    have hzdK : Summable fun (m : ℕ) ↦ ((m : ℝ) * z ^ (m - 1)) • telegraphMatKCoeff A B mu m t := by
      refine .of_norm_bounded hKm fun m ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
      calc (m : ℝ) * |z| ^ (m - 1) * ‖telegraphMatKCoeff A B mu m t‖
          ≤ (m : ℝ) * 1 * ‖telegraphMatKCoeff A B mu m t‖ := by
            gcongr; exact pow_le_one₀ (abs_nonneg z) hz
        _ = (m : ℝ) * ‖telegraphMatKCoeff A B mu m t‖ := by ring
    have hs1 : Summable fun m ↦
        z ^ m • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t) :=
      ((summable_nat_add_iff 1
        (f := fun (n : ℕ) ↦ ((n : ℝ) * z ^ (n - 1)) • telegraphMatKCoeff A B mu n t)).mpr
        hzdK).congr fun m ↦ by
        simp only [Nat.add_sub_cancel]; rw [smul_smul, mul_comm]
    have hs2 : Summable fun (m : ℕ) ↦ z ^ m • ((m : ℝ) • telegraphMatKCoeff A B mu m t) :=
      .of_norm_bounded hKm fun m ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, norm_smul,
          Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg z) hz)
    have hA_sum : A * (∑' m, z ^ m • telegraphMatKCoeff A B mu m t) =
        ∑' m, z ^ m • (A * telegraphMatKCoeff A B mu m t) :=
      (((ContinuousLinearMap.mul ℝ ((ι → ℝ) →L[ℝ] (ι → ℝ)) A).hasSum hzK.hasSum).tsum_eq.symm).trans
        (tsum_congr fun m ↦ mul_smul_comm _ _ _)
    have hB_sum : (z • B) * (∑' m, z ^ m • telegraphMatKCoeff A B mu m t) =
        ∑' m, z ^ m • (if 1 ≤ m then B * telegraphMatKCoeff A B mu (m - 1) t else 0) := by
      have hmulB : (z • B) * (∑' m, z ^ m • telegraphMatKCoeff A B mu m t) =
          ∑' m, (z • B) * (z ^ m • telegraphMatKCoeff A B mu m t) :=
        ((ContinuousLinearMap.mul ℝ ((ι → ℝ) →L[ℝ] (ι → ℝ)) (z • B)).hasSum hzK.hasSum).tsum_eq.symm
      rw [hsB.tsum_eq_zero_add, hmulB]
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, smul_zero, zero_add]
      refine tsum_congr fun m ↦ ?_
      rw [ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel, pow_succ', smul_mul_assoc,
        mul_smul_comm, smul_smul]
    have hD_sum : (mu * (1 - z)) •
        (∑' (m : ℕ), ((m : ℝ) * z ^ (m - 1)) • telegraphMatKCoeff A B mu m t) =
        ∑' m, z ^ m • (mu • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t -
          (m : ℝ) • telegraphMatKCoeff A B mu m t)) := by
      have hshift : (∑' (m : ℕ), ((m : ℝ) * z ^ (m - 1)) • telegraphMatKCoeff A B mu m t) =
          ∑' m, z ^ m • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t) := by
        rw [hzdK.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add, Nat.add_sub_cancel]
        exact tsum_congr fun m ↦ by rw [smul_smul, mul_comm ((m + 1 : ℕ) : ℝ) (z ^ m), ← smul_smul]
      have hsub : (1 - z) •
          (∑' m, z ^ m • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t)) =
          ∑' m, z ^ m • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t -
            (m : ℝ) • telegraphMatKCoeff A B mu m t) := by
        have h1z : (1 - z) •
            (∑' m, z ^ m • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t)) =
            (∑' m, z ^ m • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t)) -
              z • (∑' m, z ^ m • (((m + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (m + 1) t)) := by
          module
        have hstep : (∑' (i : ℕ),
            z • z ^ i • (((i + 1 : ℕ) : ℝ) • telegraphMatKCoeff A B mu (i + 1) t)) =
            ∑' (m : ℕ), z ^ m • ((m : ℝ) • telegraphMatKCoeff A B mu m t) := by
          rw [hs2.tsum_eq_zero_add]
          simp only [Nat.cast_zero, zero_smul, smul_zero, zero_add]
          exact tsum_congr fun m ↦ by rw [smul_smul, pow_succ', ← smul_smul]
        rw [h1z, ← hs1.tsum_const_smul z, hstep, ← hs1.tsum_sub hs2]
        exact tsum_congr fun m ↦ by rw [smul_sub]
      rw [hshift, mul_smul, hsub,
        ← ((hs1.sub hs2).congr fun m ↦ (smul_sub _ _ _).symm).tsum_const_smul mu]
      exact tsum_congr fun m ↦ by rw [smul_comm mu (z ^ m)]
    rw [hdt, add_mul, hA_sum, hB_sum, hD_sum,
      ← (hzK.mul_left A |>.congr fun m ↦ mul_smul_comm _ _ _).tsum_add hsB,
      ← ((hzK.mul_left A |>.congr fun m ↦ mul_smul_comm _ _ _).add hsB).tsum_add
        ((hs1.sub hs2).const_smul mu |>.congr fun m ↦ by
          rw [smul_sub, smul_comm mu (z ^ m), smul_comm mu (z ^ m)]; module)]
    exact tsum_congr fun m ↦ by simp only [Rhs, smul_add]
  have hcoeff := eq_of_tsum_zpow_eq k hLhs_sum hRhs_sum heq
  exact (hasDerivAt_telegraphMatKCoeff_lower A B mu k t).congr_deriv hcoeff

end TelegraphCoeffODE


end Papers.arxiv_2605_17186

end
