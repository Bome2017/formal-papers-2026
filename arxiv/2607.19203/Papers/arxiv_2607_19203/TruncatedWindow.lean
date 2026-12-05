module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, Henrique M.
   Oliveira, "Evolutionary Entropy Shapes Lifespan of the Greenland Shark", arXiv:2607.19203
   (v2), https://arxiv.org/abs/2607.19203. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19203.Basic
public import Papers.arxiv_2607_19203.CriticalThreshold
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Truncated Reproductive Windows and Critical Divergence

This module formalizes Subsection 4.2 and footnote `†` of *Evolutionary Entropy Shapes Lifespan of
the Greenland Shark* (`arXiv:2607.19203v2`), covering:

- `truncPMF`: finite-window truncated geometric reproductive-age distribution supported on
  `[A, A + n)` (`n = D - A + 1 ≥ 1`).
- `truncPsi`, `truncF`, `truncEntropy`, `truncFInf`: the auxiliary functions `Ψ(x, q)` and
  `F(x, q)`, the continuous truncated geometric entropy `H_trunc(A, x, q) = F(x, q) - log q`,
  and the asymptotic limit `F_∞(A, q)` (`\label{eq:Finfty}`).
- `truncEntropy_nat_eq_div_sum`: discrete identity equating `truncEntropy A n q` to the ratio
  of finite Shannon entropy to finite mean reproductive age for `truncPMF`.
- `hasDerivAt_truncF`, `hasDerivAt_truncEntropy`, and `deriv_truncEntropy_eq_zero_iff`:
  derivative with respect to continuous window length `x > 0` and the stationarity condition
  `Ψ(x, q) = F(x, q)`.
- `strictMonoOn_truncEntropy_of_le_criticalThreshold` and
  `not_isMaxOn_truncEntropy_of_le_criticalThreshold`: strict monotonicity and nonexistence of a
  finite maximizer in the subcritical and critical regimes `0 < q ≤ q_c(A)` (footnote `†`).
- `optimalWindowCont` and `optimalWindowNat`: existence, uniqueness, strict unimodality, and
  global maximality of the continuous and integer optimal window lengths for `q_c(A) < q < 1`.
- `truncFInf_isBigO_sub_sq`, `isEquivalent_optimalWindowCont_critical`,
  `isEquivalent_optimalWindowNat_critical`, `normalizedCriticalDistance`, `amplificationFactor`,
  and `isEquivalent_optimalWindowCont_amplification`: the critical-divergence proposition
  (`Proposition: Critical divergence of the optimal window`, `\label{eq:critical-divergence}`,
  `\label{eq:Finfty-expansion}`, `\label{eq:amplification-factor}`).

## Source correspondence

- `greenlandshark_EL.tex`, footnote `†` (Table 1) and
  Subsection 4.2 (`\label{eq:Finfty}`, `\label{eq:critical-divergence}`,
  `\label{eq:Finfty-expansion}`, `\label{eq:amplification-factor}`).
-/

public section

namespace Papers.arxiv_2607_19203

open Filter Topology

/-! ### Truncated Geometric Distribution and Continuous Window Functions -/

private lemma sum_Ico_shift (A n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico A (A + n), f (j - A)) = ∑ k ∈ Finset.range n, f k := by
  refine Finset.sum_bij (fun j _ ↦ j - A) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨A + k, Finset.mem_Ico.mpr ⟨Nat.le_add_right A k, by omega⟩,
      Nat.add_sub_cancel_left A k⟩
  · intro _ _; rfl

private lemma sum_truncPMF_weight (A n : ℕ) (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑ j ∈ Finset.Ico A (A + n), (1 - q) * q ^ (j - A) / (1 - q ^ n)) = 1 := by
  have hqn : 1 - q ^ n ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne'
  have hshift :
      (∑ j ∈ Finset.Ico A (A + n), (1 - q) * q ^ (j - A) / (1 - q ^ n)) =
        (∑ k ∈ Finset.range n, q ^ k) * (1 - q) / (1 - q ^ n) := by
    rw [sum_Ico_shift A n (fun k ↦ (1 - q) * q ^ k / (1 - q ^ n)),
      div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hshift, geom_sum_mul_neg, div_self hqn]

private lemma hasSum_ennreal_truncPMF (A n : ℕ) (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun j : ℕ ↦
      if j ∈ Finset.Ico A (A + n) then
        ENNReal.ofReal ((1 - q) * q ^ (j - A) / (1 - q ^ n))
      else 0) 1 := by
  have hqn : 0 < 1 - q ^ n := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  have hnonneg : ∀ j ∈ Finset.Ico A (A + n), 0 ≤ (1 - q) * q ^ (j - A) / (1 - q ^ n) :=
    fun j _ ↦ div_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0.le _)) hqn.le
  have hfin : (∑ j ∈ Finset.Ico A (A + n),
      ENNReal.ofReal ((1 - q) * q ^ (j - A) / (1 - q ^ n))) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, sum_truncPMF_weight A n hn hq0 hq1,
      ENNReal.ofReal_one]
  have hsum : HasSum (fun j : ℕ ↦
      if j ∈ Finset.Ico A (A + n) then
        ENNReal.ofReal ((1 - q) * q ^ (j - A) / (1 - q ^ n))
      else 0)
      (∑ j ∈ Finset.Ico A (A + n),
        if j ∈ Finset.Ico A (A + n) then
          ENNReal.ofReal ((1 - q) * q ^ (j - A) / (1 - q ^ n))
        else 0) :=
    hasSum_sum_of_ne_finset_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  convert hsum using 1
  rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h, hfin]

/-- Canonical `PMF ℕ` for the truncated geometric reproductive-age distribution supported on
`Finset.Ico A (A + n)` with mass `(1 - q) q^(j - A) / (1 - q^n)`. -/
noncomputable def truncPMF (A n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : PMF ℕ :=
  ⟨fun j ↦
    if j ∈ Finset.Ico A (A + n) then
      ENNReal.ofReal ((1 - q) * q ^ (j - A) / (1 - q ^ n))
    else 0,
    hasSum_ennreal_truncPMF A n hn hq0 hq1⟩

@[simp]
theorem truncPMF_apply_of_mem {A n j : ℕ} (hj : j ∈ Finset.Ico A (A + n))
    (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    truncPMF A n hn q hq0 hq1 j = ENNReal.ofReal ((1 - q) * q ^ (j - A) / (1 - q ^ n)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hj h

@[simp]
theorem truncPMF_apply_of_notMem {A n j : ℕ} (hj : j ∉ Finset.Ico A (A + n))
    (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    truncPMF A n hn q hq0 hq1 j = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- Real-valued probability mass of `truncPMF` at age `j ∈ [A, A + n)`. -/
theorem truncPMF_toReal_of_mem {A n j : ℕ} (hj : j ∈ Finset.Ico A (A + n))
    (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (truncPMF A n hn q hq0 hq1 j).toReal = (1 - q) * q ^ (j - A) / (1 - q ^ n) := by
  have hqn : 0 < 1 - q ^ n := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  rw [truncPMF_apply_of_mem hj,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0.le _))
      hqn.le)]

/-- Real-valued probability mass of `truncPMF` outside `[A, A + n)`. -/
theorem truncPMF_toReal_of_notMem {A n j : ℕ} (hj : j ∉ Finset.Ico A (A + n))
    (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (truncPMF A n hn q hq0 hq1 j).toReal = 0 := by
  simp [hj]

/-- Auxiliary function `Ψ(x, q) = (-log q (1 - q^x)) / (-log q · x - 1 + q^x)` appearing in the
stationarity equation for continuous truncated geometric entropy. -/
noncomputable def truncPsi (x q : ℝ) : ℝ :=
  (-Real.log q * (1 - q ^ x)) / (-Real.log q * x - 1 + q ^ x)

/-- Definitional expansion of `truncPsi`. -/
theorem truncPsi_def (x q : ℝ) :
    truncPsi x q = (-Real.log q * (1 - q ^ x)) / (-Real.log q * x - 1 + q ^ x) := by
  unfold truncPsi
  rfl

/-- Auxiliary function
`F(x, q) = (log((1 - q^x)/(1 - q)) + A log q) / (A + q/(1 - q) - x q^x/(1 - q^x))`
for continuous reproductive window length `x > 0`. -/
noncomputable def truncF (A x q : ℝ) : ℝ :=
  (Real.log ((1 - q ^ x) / (1 - q)) + A * Real.log q) /
    (A + q / (1 - q) - x * q ^ x / (1 - q ^ x))

/-- Definitional expansion of `truncF`. -/
theorem truncF_def (A x q : ℝ) :
    truncF A x q =
      (Real.log ((1 - q ^ x) / (1 - q)) + A * Real.log q) /
        (A + q / (1 - q) - x * q ^ x / (1 - q ^ x)) := by
  unfold truncF
  rfl

/-- Continuous truncated geometric evolutionary entropy `H_trunc(A, x, q) = F(x, q) - log q`. -/
noncomputable def truncEntropy (A x q : ℝ) : ℝ :=
  truncF A x q - Real.log q

/-- Definitional expansion of `truncEntropy`. -/
theorem truncEntropy_def (A x q : ℝ) :
    truncEntropy A x q = truncF A x q - Real.log q := by
  unfold truncEntropy
  rfl

/-- Asymptotic limit `F_∞(A, q) = (-log(1 - q) + A log q) / (A + q / (1 - q))` of `F(x, q)`
as `x → ∞` (`\label{eq:Finfty}`). -/
noncomputable def truncFInf (A q : ℝ) : ℝ :=
  (-Real.log (1 - q) + A * Real.log q) / (A + q / (1 - q))

/-- Definitional expansion of `truncFInf`. -/
theorem truncFInf_def (A q : ℝ) :
    truncFInf A q = (-Real.log (1 - q) + A * Real.log q) / (A + q / (1 - q)) := by
  unfold truncFInf
  rfl

/-! ### Discrete Connection for Finite Window Lengths -/

private lemma sum_range_nat_mul_pow (n : ℕ) {q : ℝ} (hq1 : q ≠ 1) :
    (∑ k ∈ Finset.range n, (k : ℝ) * q ^ k) =
      q * (1 - q ^ n) / (1 - q) ^ 2 - (n : ℝ) * q ^ n / (1 - q) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp [h1q]
    ring

/-- For integer maturity age `A ≥ 1` and window length `n ≥ 1`, `truncEntropy A n q` equals the
ratio of finite Shannon entropy to finite mean reproductive age for `truncPMF`. -/
theorem truncEntropy_nat_eq_div_sum {A n : ℕ} (hA : 1 ≤ A) (hn : 1 ≤ n)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    truncEntropy (A : ℝ) (n : ℝ) q =
      (∑ j ∈ Finset.Ico A (A + n),
        Real.negMulLog (truncPMF A n hn q hq0 hq1 j).toReal) /
      (∑ j ∈ Finset.Ico A (A + n),
        (j : ℝ) * (truncPMF A n hn q hq0 hq1 j).toReal) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hqn_lt : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have h1qn : 1 - q ^ n ≠ 0 := sub_ne_zero.mpr hqn_lt.ne'
  let Z : ℝ := (1 - q) / (1 - q ^ n)
  have hZ_pos : 0 < Z := div_pos (sub_pos.mpr hq1) (sub_pos.mpr hqn_lt)
  have hsum_Z : (∑ k ∈ Finset.range n, Z * q ^ k) = 1 := by
    have hmul : (∑ k ∈ Finset.range n, Z * q ^ k) =
        ((∑ k ∈ Finset.range n, q ^ k) * (1 - q)) / (1 - q ^ n) := by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Z]; ring
    rw [hmul, geom_sum_mul_neg, div_self h1qn]
  have hsum_kZ : (∑ k ∈ Finset.range n, (k : ℝ) * (Z * q ^ k)) =
      q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n) := by
    have h1 : (∑ k ∈ Finset.range n, (k : ℝ) * (Z * q ^ k)) =
        Z * ∑ k ∈ Finset.range n, (k : ℝ) * q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, sum_range_nat_mul_pow n hq1.ne]
    dsimp only [Z]
    field_simp [h1q, h1qn]
  set T : ℝ := (A : ℝ) + q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n)
  have hmean :
      (∑ j ∈ Finset.Ico A (A + n), (j : ℝ) * (truncPMF A n hn q hq0 hq1 j).toReal) = T := by
    have hshift :
        (∑ j ∈ Finset.Ico A (A + n), (j : ℝ) * (truncPMF A n hn q hq0 hq1 j).toReal) =
          ∑ k ∈ Finset.range n, ((A + k : ℕ) : ℝ) * (Z * q ^ k) := by
      rw [← sum_Ico_shift A n (fun k ↦ ((A + k : ℕ) : ℝ) * (Z * q ^ k))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [truncPMF_toReal_of_mem hj, Nat.add_sub_of_le (Finset.mem_Ico.mp hj).1]
      dsimp only [Z]; ring
    have hsplit : (∑ k ∈ Finset.range n, ((A + k : ℕ) : ℝ) * (Z * q ^ k)) =
        (A : ℝ) * (∑ k ∈ Finset.range n, Z * q ^ k) +
          ∑ k ∈ Finset.range n, (k : ℝ) * (Z * q ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [hshift, hsplit, hsum_Z, hsum_kZ, mul_one]
    dsimp only [T]; ring
  have hent :
      (∑ j ∈ Finset.Ico A (A + n),
        Real.negMulLog (truncPMF A n hn q hq0 hq1 j).toReal) =
        Real.log ((1 - q ^ n) / (1 - q)) + (A : ℝ) * Real.log q - T * Real.log q := by
    have hshift :
        (∑ j ∈ Finset.Ico A (A + n),
          Real.negMulLog (truncPMF A n hn q hq0 hq1 j).toReal) =
          ∑ k ∈ Finset.range n, Real.negMulLog (Z * q ^ k) := by
      rw [← sum_Ico_shift A n (fun k ↦ Real.negMulLog (Z * q ^ k))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [truncPMF_toReal_of_mem hj]
      dsimp only [Z]; ring_nf
    have hterm : (∑ k ∈ Finset.range n, Real.negMulLog (Z * q ^ k)) =
        -Real.log Z * (∑ k ∈ Finset.range n, Z * q ^ k) -
          Real.log q * ∑ k ∈ Finset.range n, (k : ℝ) * (Z * q ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Real.negMulLog]
      rw [Real.log_mul hZ_pos.ne' (pow_ne_zero k hq0.ne'), Real.log_pow]
      ring
    have hlogZ : -Real.log Z = Real.log ((1 - q ^ n) / (1 - q)) := by
      dsimp only [Z]; rw [← Real.log_inv, inv_div]
    rw [hshift, hterm, hsum_Z, hsum_kZ, hlogZ, mul_one]
    dsimp only [T]; ring
  have hden_pos : 0 < T := by
    have hA_ge : (1 : ℝ) ≤ (A : ℝ) := Nat.one_le_cast.mpr hA
    have hbeta : 1 - q < -Real.log q := by
      have := Real.log_lt_sub_one_of_pos hq0 hq1.ne; linarith
    have hexp_gt : (-Real.log q) * (n : ℝ) + 1 < Real.exp ((-Real.log q) * (n : ℝ)) := by
      refine Real.add_one_lt_exp ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (mul_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) hn_pos).ne'
    have hqn_eq : q ^ n = (Real.exp ((-Real.log q) * (n : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, ← Real.exp_neg]; congr 1; ring
    have hratio_lt : (n : ℝ) * q ^ n / (1 - q ^ n) < 1 / (1 - q) := by
      have hexp_pos : 0 < Real.exp ((-Real.log q) * (n : ℝ)) := Real.exp_pos _
      rw [div_lt_div_iff₀ (sub_pos.mpr hqn_lt) (sub_pos.mpr hq1)]
      have h1 : (n : ℝ) * q ^ n * (1 - q) < (n : ℝ) * q ^ n * (-Real.log q) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        exact mul_lt_mul_of_pos_left hbeta (mul_pos hn_pos (pow_pos hq0 n))
      have h2 : (n : ℝ) * q ^ n * (-Real.log q) < 1 - q ^ n := by
        rw [hqn_eq]; field_simp [hexp_pos.ne'] at hexp_gt ⊢; linarith
      linarith
    have h1q_id : 1 + q / (1 - q) = 1 / (1 - q) := by field_simp [h1q]; ring
    dsimp only [T]; linarith
  rw [hent, hmean, truncEntropy_def, truncF_def, Real.rpow_natCast]
  generalize Real.log ((1 - q ^ n) / (1 - q)) = L; generalize Real.log q = R
  have hT_eq : (A : ℝ) + q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n) = T := rfl
  rw [hT_eq]; generalize T = T' at hden_pos ⊢; field_simp [hden_pos.ne']

/-! ### Derivatives, Positivity, and Stationarity -/

private lemma neg_log_mul_sub_one_add_rpow_pos {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < -Real.log q * x - 1 + q ^ x := by
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlt := Real.add_one_lt_exp (mul_ne_zero hx.ne' hlog.ne)
  rw [Real.rpow_def_of_pos hq0, mul_comm (Real.log q)]
  linarith

private lemma rpow_mul_div_one_sub_rpow_lt_inv_neg_log {x q : ℝ} (hx : 0 < x)
    (hq0 : 0 < q) (hq1 : q < 1) :
    x * q ^ x / (1 - q ^ x) < 1 / (-Real.log q) := by
  have hlog_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have h1qx_pos : 0 < 1 - q ^ x := sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)
  have hexp_gt : -Real.log q * x + 1 < Real.exp (-Real.log q * x) :=
    Real.add_one_lt_exp (mul_pos hlog_pos hx).ne'
  have hqx_eq : q ^ x = (Real.exp (-Real.log q * x))⁻¹ := by
    rw [Real.rpow_def_of_pos hq0, ← Real.exp_neg]; congr 1; ring
  have hexp_pos : 0 < Real.exp (-Real.log q * x) := Real.exp_pos _
  rw [div_lt_div_iff₀ h1qx_pos hlog_pos, hqx_eq]
  field_simp [hexp_pos.ne'] at hexp_gt ⊢
  linarith

private lemma truncF_denom_pos {A x q : ℝ} (hA : 1 ≤ A) (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < A + q / (1 - q) - x * q ^ x / (1 - q ^ x) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hbeta : 1 - q < -Real.log q := by
    have := Real.log_lt_sub_one_of_pos hq0 hq1.ne; linarith
  have h1 : 1 / (-Real.log q) < 1 / (1 - q) :=
    one_div_lt_one_div_of_lt (sub_pos.mpr hq1) hbeta
  have h2 := rpow_mul_div_one_sub_rpow_lt_inv_neg_log hx hq0 hq1
  have h3 : 1 + q / (1 - q) = 1 / (1 - q) := by field_simp [h1q]; ring
  linarith

private lemma truncF_denom_deriv_pos {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < q ^ x * (-Real.log q * x - 1 + q ^ x) / (1 - q ^ x) ^ 2 :=
  div_pos
    (mul_pos (Real.rpow_pos_of_pos hq0 x) (neg_log_mul_sub_one_add_rpow_pos hx hq0 hq1))
    (sq_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)))

private lemma hasDerivAt_rpow_const_left {q x : ℝ} (hq0 : 0 < q) :
    HasDerivAt (fun t : ℝ ↦ q ^ t) (q ^ x * Real.log q) x := by
  have hd := ((hasDerivAt_id x).mul_const (Real.log q)).exp
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp [Real.rpow_def_of_pos hq0, mul_comm]
  · simp [Real.rpow_def_of_pos hq0, mul_comm]

/-- Derivative of `F(·, q)` with respect to continuous window length `x > 0`. -/
theorem hasDerivAt_truncF {A x q : ℝ} (hA : 1 ≤ A) (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun x ↦ truncF A x q)
      ((q ^ x * (-Real.log q * x - 1 + q ^ x) / (1 - q ^ x) ^ 2) /
        (A + q / (1 - q) - x * q ^ x / (1 - q ^ x)) *
        (truncPsi x q - truncF A x q)) x := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have h1qx : 1 - q ^ x ≠ 0 := sub_ne_zero.mpr (Real.rpow_lt_one hq0.le hq1 hx).ne'
  have hpos_psi := neg_log_mul_sub_one_add_rpow_pos hx hq0 hq1
  have hv_pos := truncF_denom_pos hA hx hq0 hq1
  have hq_hd : HasDerivAt (fun t : ℝ ↦ q ^ t) (q ^ x * Real.log q) x :=
    hasDerivAt_rpow_const_left hq0
  have h1q_hd : HasDerivAt (fun t : ℝ ↦ 1 - q ^ t) (-(q ^ x * Real.log q)) x :=
    hq_hd.const_sub 1
  have hratio_hd : HasDerivAt (fun t : ℝ ↦ (1 - q ^ t) / (1 - q))
      (-(q ^ x * Real.log q) / (1 - q)) x :=
    h1q_hd.div_const (1 - q)
  have hu_hd : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - q ^ t) / (1 - q)) + A * Real.log q)
      (-Real.log q * q ^ x / (1 - q ^ x)) x := by
    refine ((hratio_hd.log (div_ne_zero h1qx h1q)).add_const (A * Real.log q)).congr_deriv ?_
    field_simp [h1q, h1qx]
  have hnum_v : HasDerivAt (fun t : ℝ ↦ t * q ^ t) (q ^ x + x * (q ^ x * Real.log q)) x := by
    refine ((hasDerivAt_id x).mul hq_hd).congr_deriv ?_
    simp
  have hv_sub : HasDerivAt (fun t : ℝ ↦ t * q ^ t / (1 - q ^ t))
      (((q ^ x + x * (q ^ x * Real.log q)) * (1 - q ^ x) -
        (x * q ^ x) * (-(q ^ x * Real.log q))) / (1 - q ^ x) ^ 2) x :=
    hnum_v.div h1q_hd h1qx
  have hv_hd : HasDerivAt (fun t : ℝ ↦ A + q / (1 - q) - t * q ^ t / (1 - q ^ t))
      (q ^ x * (-Real.log q * x - 1 + q ^ x) / (1 - q ^ x) ^ 2) x := by
    refine (hv_sub.const_sub (A + q / (1 - q))).congr_deriv ?_
    field_simp [h1qx]; ring
  have hquot := hu_hd.div hv_hd hv_pos.ne'
  refine hquot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp [truncF_def]
  · simp only [truncF_def, truncPsi_def]
    generalize (Real.log ((1 - q ^ x) / (1 - q)) + A * Real.log q) = U
    generalize (A + q / (1 - q) - x * q ^ x / (1 - q ^ x)) = V at hv_pos ⊢
    generalize (-Real.log q * x - 1 + q ^ x) = D at hpos_psi ⊢
    field_simp [h1qx, hpos_psi.ne', hv_pos.ne']

/-- Derivative of continuous truncated geometric entropy `H_trunc(A, ·, q)` on `(0, ∞)`. -/
theorem hasDerivAt_truncEntropy {A x q : ℝ} (hA : 1 ≤ A) (hx : 0 < x)
    (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun x ↦ truncEntropy A x q)
      ((q ^ x * (-Real.log q * x - 1 + q ^ x) / (1 - q ^ x) ^ 2) /
        (A + q / (1 - q) - x * q ^ x / (1 - q ^ x)) *
        (truncPsi x q - truncF A x q)) x := by
  refine ((hasDerivAt_truncF hA hx hq0 hq1).sub_const (Real.log q)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)
  simp [truncEntropy_def]

/-- Stationarity equivalence for continuous truncated geometric entropy: for `A ≥ 1`, `x > 0`, and
`0 < q < 1`, `dH_trunc/dx = 0 ↔ Ψ(x, q) = F(x, q)`. -/
theorem deriv_truncEntropy_eq_zero_iff {A x q : ℝ} (hA : 1 ≤ A) (hx : 0 < x)
    (hq0 : 0 < q) (hq1 : q < 1) :
    deriv (fun x ↦ truncEntropy A x q) x = 0 ↔ truncPsi x q = truncF A x q := by
  have hfac : 0 < (q ^ x * (-Real.log q * x - 1 + q ^ x) / (1 - q ^ x) ^ 2) /
      (A + q / (1 - q) - x * q ^ x / (1 - q ^ x)) :=
    div_pos (truncF_denom_deriv_pos hx hq0 hq1) (truncF_denom_pos hA hx hq0 hq1)
  rw [(hasDerivAt_truncEntropy hA hx hq0 hq1).deriv, mul_eq_zero, or_iff_right hfac.ne',
    sub_eq_zero]

/-! ### Asymptotics as `x → ∞` (`\label{eq:Finfty}`) -/

private lemma tendsto_rpow_atTop_nhds_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun x : ℝ ↦ q ^ x) atTop (nhds 0) := by
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hmul : Tendsto (fun x : ℝ ↦ x * Real.log q) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg hlog tendsto_id
  refine (Real.tendsto_exp_atBot.comp hmul).congr fun x ↦ ?_
  simp [Real.rpow_def_of_pos hq0, mul_comm]

private lemma tendsto_self_mul_rpow_atTop_nhds_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun x : ℝ ↦ x * q ^ x) atTop (nhds 0) := by
  have hbeta : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have ht : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hid : Tendsto (id : ℝ → ℝ) atTop atTop := tendsto_id
  have hcomp : Tendsto (fun x : ℝ ↦ (-Real.log q * x) * Real.exp (-(-Real.log q * x)))
      atTop (nhds 0) :=
    ht.comp (Tendsto.const_mul_atTop hbeta hid)
  have hscale := hcomp.const_mul (-Real.log q)⁻¹
  rw [mul_zero] at hscale
  refine hscale.congr fun x ↦ ?_
  rw [Real.rpow_def_of_pos hq0]
  have hneg : -(-Real.log q * x) = Real.log q * x := by ring
  rw [hneg, ← mul_assoc, inv_mul_cancel_left₀ hbeta.ne']

/-- Asymptotic limit (`\label{eq:Finfty}`): `F(x, q) → F_∞(A, q)` as `x → ∞` for `A > 0` and
`0 < q < 1`. -/
theorem tendsto_truncF_atTop {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun x ↦ truncF A x q) atTop (nhds (truncFInf A q)) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hqx := tendsto_rpow_atTop_nhds_zero hq0 hq1
  have hxqx := tendsto_self_mul_rpow_atTop_nhds_zero hq0 hq1
  have h1qx : Tendsto (fun x : ℝ ↦ 1 - q ^ x) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hqx
  have hratio : Tendsto (fun x : ℝ ↦ (1 - q ^ x) / (1 - q)) atTop (nhds (1 / (1 - q))) :=
    h1qx.div_const (1 - q)
  have hlog_lim : Tendsto (fun x : ℝ ↦ Real.log ((1 - q ^ x) / (1 - q)) + A * Real.log q)
      atTop (nhds (-Real.log (1 - q) + A * Real.log q)) := by
    have hc := (Real.continuousAt_log (div_ne_zero one_ne_zero h1q)).tendsto.comp hratio
    have hadd := hc.add_const (A * Real.log q)
    rw [one_div, Real.log_inv] at hadd
    exact hadd
  have hden_lim : Tendsto (fun x : ℝ ↦ A + q / (1 - q) - x * q ^ x / (1 - q ^ x))
      atTop (nhds (A + q / (1 - q))) := by
    have hsub := hxqx.div h1qx one_ne_zero
    rw [zero_div] at hsub
    simpa using tendsto_const_nhds.sub hsub
  have hden_ne : A + q / (1 - q) ≠ 0 := by
    have := div_pos hq0 (sub_pos.mpr hq1)
    linarith
  exact hlog_lim.div hden_lim hden_ne

/-- Large-window asymptotic equivalence `Ψ(x, q) ~ 1 / x` as `x → ∞` for `0 < q < 1`. -/
theorem isEquivalent_truncPsi_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Asymptotics.IsEquivalent atTop (fun x ↦ truncPsi x q) (fun x ↦ 1 / x) := by
  have hbeta : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hqx := tendsto_rpow_atTop_nhds_zero hq0 hq1
    have h1qx : Tendsto (fun x : ℝ ↦ 1 - q ^ x) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hqx
    have hnum : Tendsto (fun x : ℝ ↦ -Real.log q * (1 - q ^ x)) atTop (nhds (-Real.log q)) := by
      simpa using h1qx.const_mul (-Real.log q)
    have hqx_div : Tendsto (fun x : ℝ ↦ q ^ x / x) atTop (nhds 0) := by
      simpa using hqx.div_atTop tendsto_id
    have hden : Tendsto (fun x : ℝ ↦ -Real.log q - 1 / x + q ^ x / x)
        atTop (nhds (-Real.log q)) := by
      have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
      have h1 : Tendsto (fun x : ℝ ↦ -Real.log q - x⁻¹) atTop (nhds (-Real.log q)) := by
        simpa using tendsto_const_nhds.sub hinv
      simpa [one_div] using h1.add hqx_div
    have hdiv := hnum.div hden hbeta.ne'
    rw [div_self hbeta.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Pi.div_apply, truncPsi]
    field_simp [hx.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_ne_zero one_ne_zero hx.ne'

/-! ### Subcritical/Critical Monotonicity and Supercritical Optimal Window -/

private lemma hasDerivAt_truncPsi {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun t ↦ truncPsi t q)
      ((-Real.log q) ^ 2 * q ^ x * (x * (-Real.log q) + 1 - q ^ (-x)) /
        (-Real.log q * x - 1 + q ^ x) ^ 2) x := by
  have hden_pos := neg_log_mul_sub_one_add_rpow_pos hx hq0 hq1
  have hq_hd : HasDerivAt (fun t : ℝ ↦ q ^ t) (q ^ x * Real.log q) x :=
    hasDerivAt_rpow_const_left hq0
  have hnum_hd : HasDerivAt (fun t : ℝ ↦ -Real.log q * (1 - q ^ t))
      (-Real.log q * -(q ^ x * Real.log q)) x :=
    (hq_hd.const_sub 1).const_mul (-Real.log q)
  have hden_hd : HasDerivAt (fun t : ℝ ↦ -Real.log q * t - 1 + q ^ t)
      (-Real.log q * 1 + q ^ x * Real.log q) x :=
    (((hasDerivAt_id x).const_mul (-Real.log q)).sub_const 1).add hq_hd
  have hquot := hnum_hd.div hden_hd hden_pos.ne'
  refine hquot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp [truncPsi_def]
  · have hmul_rpow : q ^ x * q ^ (-x) = 1 := by
      rw [← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero]
    field_simp [hden_pos.ne']
    congr 1
    calc Real.log q ^ 2 * (q ^ x * (-(Real.log q * x) - 1 + q ^ x) -
            -((1 - q ^ x) * (-1 + q ^ x)))
        = Real.log q ^ 2 * (q ^ x * x * (-Real.log q) + q ^ x - 1) := by ring
      _ = Real.log q ^ 2 * (q ^ x * x * (-Real.log q) + q ^ x - q ^ x * q ^ (-x)) := by
          rw [hmul_rpow]
      _ = Real.log q ^ 2 * q ^ x * (-(Real.log q * x) + 1 - q ^ (-x)) := by ring

private lemma deriv_truncPsi_neg {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    deriv (fun t ↦ truncPsi t q) x < 0 := by
  rw [(hasDerivAt_truncPsi hx hq0 hq1).deriv]
  have hlog_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hden_pos := neg_log_mul_sub_one_add_rpow_pos hx hq0 hq1
  have hexp_lt : x * (-Real.log q) + 1 < q ^ (-x) := by
    have hlt := Real.add_one_lt_exp (mul_ne_zero hx.ne' hlog_pos.ne')
    rw [Real.rpow_def_of_pos hq0]
    convert hlt using 2
    ring
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden_pos)
  exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hlog_pos) (Real.rpow_pos_of_pos hq0 x))
    (by linarith)

private lemma truncPsi_pos {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < truncPsi x q := by
  unfold truncPsi
  exact div_pos
    (mul_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)))
    (neg_log_mul_sub_one_add_rpow_pos hx hq0 hq1)

private lemma truncPsi_lt_of_le {A q x₀ x : ℝ} (hA : 1 ≤ A) (hq0 : 0 < q) (hq1 : q < 1)
    (hx₀ : 0 < x₀) (hx : x₀ < x) (hle : truncPsi x₀ q ≤ truncF A x₀ q) :
    truncPsi x q < truncF A x q := by
  let d : ℝ → ℝ := fun t ↦ truncPsi t q - truncF A t q
  have hd_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt d
      (deriv (fun s ↦ truncPsi s q) t -
        ((q ^ t * (-Real.log q * t - 1 + q ^ t) / (1 - q ^ t) ^ 2) /
          (A + q / (1 - q) - t * q ^ t / (1 - q ^ t)) * d t)) t := by
    intro t ht
    have hpsi := hasDerivAt_truncPsi ht hq0 hq1
    exact (hpsi.congr_deriv hpsi.deriv.symm).sub (hasDerivAt_truncF hA ht hq0 hq1)
  have hd_cont : ContinuousOn d (Set.Ioi 0) := fun t ht ↦
    (hd_deriv ht).continuousAt.continuousWithinAt
  have no_nonneg_max : ∀ {a b : ℝ}, 0 < a → a < b → d a < 0 → d b ≥ 0 → False := by
    intro a b ha hab hda hdb
    obtain ⟨c, hc_mem, hc_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le)
        (hd_cont.mono ((Set.Icc_subset_Ioi_iff hab.le).mpr ha))
    have hc_pos : 0 < c := lt_of_lt_of_le ha hc_mem.1
    have hdc_nonneg : 0 ≤ d c := le_trans hdb (hc_max ⟨hab.le, le_rfl⟩)
    have hc_ne_a : c ≠ a := by rintro rfl; linarith
    have hc_ne_b : c ≠ b := by
      intro hcb
      subst c
      have hfac : 0 < (q ^ b * (-Real.log q * b - 1 + q ^ b) / (1 - q ^ b) ^ 2) /
          (A + q / (1 - q) - b * q ^ b / (1 - q ^ b)) :=
        div_pos (truncF_denom_deriv_pos hc_pos hq0 hq1) (truncF_denom_pos hA hc_pos hq0 hq1)
      have hderiv_neg : deriv d b < 0 := by
        rw [(hd_deriv hc_pos).deriv]
        have := deriv_truncPsi_neg hc_pos hq0 hq1
        nlinarith
      have hlim := (hd_deriv hc_pos).tendsto_slope_zero
      rw [← (hd_deriv hc_pos).deriv] at hlim
      have hev := hlim.eventually (gt_mem_nhds hderiv_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      let t := b - min ((b - a) / 2) (r / 2)
      have ht_lt : t < b := by
        dsimp only [t]; linarith [lt_min (half_pos (sub_pos.mpr hab)) (half_pos hr)]
      have ht_gt : a < t := by
        dsimp only [t]; have := min_le_left ((b - a) / 2) (r / 2); linarith
      have hdist : dist (t - b) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
        have := min_le_right ((b - a) / 2) (r / 2); linarith
      have hslope := hball hdist (sub_ne_zero.mpr ht_lt.ne)
      simp only [smul_eq_mul, inv_mul_eq_div, add_sub_cancel] at hslope
      have hdt_gt : d b < d t := by
        rw [div_lt_iff_of_neg (by linarith)] at hslope; linarith
      exact not_lt_of_ge (hc_max ⟨ht_gt.le, ht_lt.le⟩) hdt_gt
    have hc_int : a < c ∧ c < b :=
      ⟨lt_of_le_of_ne hc_mem.1 hc_ne_a.symm, lt_of_le_of_ne hc_mem.2 hc_ne_b⟩
    have hloc : IsLocalMax d c := hc_max.isLocalMax (Icc_mem_nhds hc_int.1 hc_int.2)
    have hdc_zero := IsLocalExtr.hasDerivAt_eq_zero (Or.inr hloc) (hd_deriv hc_pos)
    have hfac : 0 < (q ^ c * (-Real.log q * c - 1 + q ^ c) / (1 - q ^ c) ^ 2) /
        (A + q / (1 - q) - c * q ^ c / (1 - q ^ c)) :=
      div_pos (truncF_denom_deriv_pos hc_pos hq0 hq1) (truncF_denom_pos hA hc_pos hq0 hq1)
    have := deriv_truncPsi_neg hc_pos hq0 hq1
    nlinarith
  by_contra hnot; push Not at hnot
  have hdx₀ : d x₀ ≤ 0 := sub_nonpos.mpr hle
  have hdx : 0 ≤ d x := sub_nonneg.mpr hnot
  rcases lt_or_eq_of_le hdx₀ with hlt | heq
  · exact no_nonneg_max hx₀ hx hlt hdx
  · have hderiv_neg : deriv d x₀ < 0 := by
      rw [(hd_deriv hx₀).deriv, heq, mul_zero, sub_zero]; exact deriv_truncPsi_neg hx₀ hq0 hq1
    have hlim := (hd_deriv hx₀).tendsto_slope_zero
    rw [← (hd_deriv hx₀).deriv] at hlim
    have hev := hlim.eventually (gt_mem_nhds hderiv_neg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hball⟩ := hev
    let x₁ := x₀ + min ((x - x₀) / 2) (r / 2)
    have hx₁_gt : x₀ < x₁ := by
      dsimp only [x₁]; linarith [lt_min (half_pos (sub_pos.mpr hx)) (half_pos hr)]
    have hx₁_lt : x₁ < x := by
      dsimp only [x₁]; have := min_le_left ((x - x₀) / 2) (r / 2); linarith
    have hdist : dist (x₁ - x₀) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      have := min_le_right ((x - x₀) / 2) (r / 2); linarith
    have hslope := hball hdist (sub_ne_zero.mpr hx₁_gt.ne')
    simp only [smul_eq_mul, inv_mul_eq_div, add_sub_cancel] at hslope
    have hdx₁ : d x₁ < 0 := by rw [div_lt_iff₀ (by linarith), heq] at hslope; linarith
    exact no_nonneg_max (lt_trans hx₀ hx₁_gt) hx₁_lt hdx₁ hdx

private lemma exists_small_truncF_lt_truncPsi {A q : ℝ} (hA : 1 ≤ A) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ x ∈ Set.Ioi (0 : ℝ), truncF A x q < truncPsi x q := by
  have hqx0 : Tendsto (fun x : ℝ ↦ q ^ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ q ^ x) 0 := Real.continuousAt_const_rpow hq0.ne'
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1qx0 : Tendsto (fun x : ℝ ↦ 1 - q ^ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      tendsto_const_nhds
    simpa using h1.sub hqx0
  have hratio0 : Tendsto (fun x : ℝ ↦ (1 - q ^ x) / (1 - q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using h1qx0.div_const (1 - q), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)) (sub_pos.mpr hq1)
  have hlog_bot : Tendsto (fun x : ℝ ↦ Real.log ((1 - q ^ x) / (1 - q)) + A * Real.log q)
      (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hratio0).atBot_add
      (tendsto_const_nhds (x := A * Real.log q))
  have hev_neg := hlog_bot.eventually (eventually_lt_atBot 0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨r, hr, hball⟩ := hev_neg
  let x := r / 2
  have hx : 0 < x := half_pos hr
  refine ⟨x, hx, ?_⟩
  have hnum_neg := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hx]; exact half_lt_self hr) hx
  have hF_neg : truncF A x q < 0 :=
    div_neg_of_neg_of_pos hnum_neg (truncF_denom_pos hA hx hq0 hq1)
  linarith [truncPsi_pos hx hq0 hq1]

private lemma truncFInf_pos_of_criticalThreshold_lt {A q : ℝ} (hA : 0 < A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    0 < truncFInf A q := by
  have hq0 : 0 < q := lt_trans (criticalThreshold_pos hA) hqc
  have hden_pos : 0 < A + q / (1 - q) := by
    have := div_pos hq0 (sub_pos.mpr hq1); linarith
  refine div_pos ?_ hden_pos
  have hlt : criticalThreshold A ^ A + criticalThreshold A - 1 < q ^ A + q - 1 := by
    have := Real.rpow_lt_rpow (criticalThreshold_pos hA).le hqc hA; linarith
  rw [criticalThreshold_spec hA] at hlt
  have hlog := Real.log_lt_log (sub_pos.mpr hq1) (by linarith : 1 - q < q ^ A)
  rw [Real.log_rpow hq0] at hlog; linarith

/-- In the subcritical and critical regimes `0 < q ≤ q_c(A)`, continuous truncated geometric
entropy `x ↦ truncEntropy A x q` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_truncEntropy_of_le_criticalThreshold {A q : ℝ} (hA : 1 ≤ A)
    (hq0 : 0 < q) (hqc : q ≤ criticalThreshold A) :
    StrictMonoOn (fun x ↦ truncEntropy A x q) (Set.Ioi 0) := by
  have hA_pos : 0 < A := by linarith
  have hq1 : q < 1 := lt_of_le_of_lt hqc (criticalThreshold_lt_one hA_pos)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_truncEntropy hA hx hq0 hq1).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_truncEntropy hA hx hq0 hq1).deriv]
  refine mul_pos (div_pos (truncF_denom_deriv_pos hx hq0 hq1) (truncF_denom_pos hA hx hq0 hq1)) ?_
  rw [sub_pos]
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hqc with hlt_qc | rfl
  · have hFinf_neg : truncFInf A q < 0 := by
      have hden_pos : 0 < A + q / (1 - q) := by
        have := div_pos hq0 (sub_pos.mpr hq1); linarith
      refine div_neg_of_neg_of_pos ?_ hden_pos
      have hlt : q ^ A + q - 1 < criticalThreshold A ^ A + criticalThreshold A - 1 := by
        have := Real.rpow_lt_rpow hq0.le hlt_qc hA_pos; linarith
      rw [criticalThreshold_spec hA_pos] at hlt
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hq0 A) (by linarith : q ^ A < 1 - q)
      rw [Real.log_rpow hq0] at hlog; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_truncF_atTop hA_pos hq0 hq1).eventually (gt_mem_nhds hFinf_neg))
    let y := max (x + 1) M
    have hy_gt : x < y := by dsimp only [y]; linarith [le_max_left (x + 1) M]
    have hFy : truncF A y q < 0 := hM y (le_max_right (x + 1) M)
    have hpsiy := truncPsi_lt_of_le hA hq0 hq1 hx hy_gt hle
    linarith [truncPsi_pos (lt_trans hx hy_gt) hq0 hq1]
  · have hF_neg : truncF A x (criticalThreshold A) < 0 := by
      unfold truncF
      refine div_neg_of_neg_of_pos ?_ (truncF_denom_pos hA hx hq0 hq1)
      have h1q : 1 - criticalThreshold A ≠ 0 := sub_ne_zero.mpr hq1.ne'
      rw [← criticalThreshold_log_eq hA_pos, ← Real.log_mul
        (div_ne_zero (sub_ne_zero.mpr (Real.rpow_lt_one hq0.le hq1 hx).ne') h1q) h1q,
        div_mul_cancel₀ _ h1q]
      exact Real.log_neg (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx))
        (sub_lt_self 1 (Real.rpow_pos_of_pos hq0 x))
    linarith [truncPsi_pos hx hq0 hq1]

/-- Footnote `†`: for `0 < q ≤ q_c(A)`, continuous truncated geometric entropy admits no finite
maximizer on `(0, ∞)`. -/
theorem not_isMaxOn_truncEntropy_of_le_criticalThreshold {A q x : ℝ} (hA : 1 ≤ A)
    (hq0 : 0 < q) (hqc : q ≤ criticalThreshold A) (hx : 0 < x) :
    ¬IsMaxOn (fun x ↦ truncEntropy A x q) (Set.Ioi 0) x := by
  intro hmax
  have hlt := strictMonoOn_truncEntropy_of_le_criticalThreshold hA hq0 hqc
    hx (show 0 < x + 1 by linarith) (by linarith)
  exact not_lt_of_ge (hmax (show x + 1 ∈ Set.Ioi (0 : ℝ) by simp; linarith)) hlt

private lemma exists_optimalWindowCont {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    ∃ x ∈ Set.Ioi (0 : ℝ), truncPsi x q = truncF A x q := by
  have hA_pos : 0 < A := by linarith
  have hq0 : 0 < q := lt_trans (criticalThreshold_pos hA_pos) hqc
  obtain ⟨x₁, hx₁, hlt₁⟩ := exists_small_truncF_lt_truncPsi hA hq0 hq1
  have hFinf := truncFInf_pos_of_criticalThreshold_lt hA_pos hqc hq1
  have hevF := (tendsto_truncF_atTop hA_pos hq0 hq1).eventually
    (lt_mem_nhds (half_lt_self hFinf))
  have hinv_zero : Tendsto (fun x : ℝ ↦ 1 / x) atTop (nhds 0) := by
    have h : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    simpa [one_div] using h
  have hpsi_zero : Tendsto (fun x : ℝ ↦ truncPsi x q) atTop (nhds 0) :=
    (isEquivalent_truncPsi_atTop hq0 hq1).symm.tendsto_nhds hinv_zero
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hevF
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hpsi_zero.eventually (gt_mem_nhds (half_pos hFinf)))
  let x₂ := max (max (x₁ + 1) M₁) M₂
  have hx₁_lt : x₁ < x₂ := by
    dsimp only [x₂]
    linarith [le_max_left (x₁ + 1) M₁, le_max_left (max (x₁ + 1) M₁) M₂]
  have hlt₂ : truncPsi x₂ q < truncF A x₂ q := by
    have h1 := hM₁ x₂ (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 := hM₂ x₂ (le_max_right _ _)
    linarith
  let d : ℝ → ℝ := fun t ↦ truncPsi t q - truncF A t q
  have hd_cont : ContinuousOn d (Set.Icc x₁ x₂) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hx₁ ht.1
    exact ((hasDerivAt_truncPsi ht_pos hq0 hq1).sub
      (hasDerivAt_truncF hA ht_pos hq0 hq1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc' hx₁_lt.le hd_cont
    ⟨sub_nonpos.mpr hlt₂.le, sub_nonneg.mpr hlt₁.le⟩
  exact ⟨x, lt_of_lt_of_le hx₁ hx_icc.1, sub_eq_zero.mp hx_eq⟩

/-- Unique continuous optimal reproductive window length `x^*(q) > 0` solving `Ψ(x, q) = F(x, q)`
in the supercritical regime `q_c(A) < q < 1`. -/
noncomputable def optimalWindowCont (A q : ℝ) : ℝ :=
  if h : 1 ≤ A ∧ criticalThreshold A < q ∧ q < 1 then
    Classical.choose (exists_optimalWindowCont h.1 h.2.1 h.2.2)
  else 0

/-- Positivity `0 < optimalWindowCont A q` for `1 ≤ A` and `q_c(A) < q < 1`. -/
theorem optimalWindowCont_pos {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    0 < optimalWindowCont A q := by
  have h : 1 ≤ A ∧ criticalThreshold A < q ∧ q < 1 := ⟨hA, hqc, hq1⟩
  simp only [optimalWindowCont, h, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_optimalWindowCont hA hqc hq1)).1

/-- Stationarity identity `Ψ(x^*(q), q) = F(x^*(q), q)` satisfied by `optimalWindowCont A q`. -/
theorem truncPsi_optimalWindowCont_eq {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    truncPsi (optimalWindowCont A q) q = truncF A (optimalWindowCont A q) q := by
  have h : 1 ≤ A ∧ criticalThreshold A < q ∧ q < 1 := ⟨hA, hqc, hq1⟩
  simp only [optimalWindowCont, h, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_optimalWindowCont hA hqc hq1)).2

/-- Uniqueness of the positive solution `x > 0` to `Ψ(x, q) = F(x, q)` for `q_c(A) < q < 1`. -/
theorem eq_optimalWindowCont_of_truncPsi_eq {A q x : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) (hx : 0 < x)
    (heq : truncPsi x q = truncF A x q) :
    x = optimalWindowCont A q := by
  have hA_pos : 0 < A := by linarith
  have hq0 : 0 < q := lt_trans (criticalThreshold_pos hA_pos) hqc
  have hx_star := optimalWindowCont_pos hA hqc hq1
  have heq_star := truncPsi_optimalWindowCont_eq hA hqc hq1
  rcases lt_trichotomy x (optimalWindowCont A q) with hlt | rfl | hgt
  · exfalso; have := truncPsi_lt_of_le hA hq0 hq1 hx hlt (le_of_eq heq); linarith [heq_star]
  · rfl
  · exfalso; have := truncPsi_lt_of_le hA hq0 hq1 hx_star hgt (le_of_eq heq_star); linarith [heq]

/-- In the supercritical regime `q_c(A) < q < 1`, continuous truncated geometric entropy is
strictly increasing on `(0, x^*(q)]`. -/
theorem strictMonoOn_truncEntropy_Ioc {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    StrictMonoOn (fun x ↦ truncEntropy A x q) (Set.Ioc 0 (optimalWindowCont A q)) := by
  have hA_pos : 0 < A := by linarith
  have hq0 : 0 < q := lt_trans (criticalThreshold_pos hA_pos) hqc
  have heq_star := truncPsi_optimalWindowCont_eq hA hqc hq1
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (optimalWindowCont A q))
    (fun _ hx ↦ (hasDerivAt_truncEntropy hA hx.1 hq0 hq1).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_truncEntropy hA hx.1 hq0 hq1).deriv]
  refine mul_pos (div_pos (truncF_denom_deriv_pos hx.1 hq0 hq1)
    (truncF_denom_pos hA hx.1 hq0 hq1)) ?_
  rw [sub_pos]
  by_contra hle; push Not at hle
  have := truncPsi_lt_of_le hA hq0 hq1 hx.1 hx.2 hle; linarith [heq_star]

/-- In the supercritical regime `q_c(A) < q < 1`, continuous truncated geometric entropy is
strictly decreasing on `[x^*(q), ∞)`. -/
theorem strictAntiOn_truncEntropy_Ici {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    StrictAntiOn (fun x ↦ truncEntropy A x q) (Set.Ici (optimalWindowCont A q)) := by
  have hA_pos : 0 < A := by linarith
  have hq0 : 0 < q := lt_trans (criticalThreshold_pos hA_pos) hqc
  have hx_star := optimalWindowCont_pos hA hqc hq1
  have heq_star := truncPsi_optimalWindowCont_eq hA hqc hq1
  refine strictAntiOn_of_deriv_neg (convex_Ici (optimalWindowCont A q))
    (fun _ hx ↦ (hasDerivAt_truncEntropy hA (lt_of_lt_of_le hx_star hx) hq0 hq1).continuousAt
      |>.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := lt_trans hx_star hx
  rw [(hasDerivAt_truncEntropy hA hx_pos hq0 hq1).deriv]
  refine mul_neg_of_pos_of_neg
    (div_pos (truncF_denom_deriv_pos hx_pos hq0 hq1) (truncF_denom_pos hA hx_pos hq0 hq1)) ?_
  rw [sub_neg]
  exact truncPsi_lt_of_le hA hq0 hq1 hx_star hx (le_of_eq heq_star)

/-- Global variational maximality of `optimalWindowCont A q` on `(0, ∞)` for `q_c(A) < q < 1`. -/
theorem isMaxOn_truncEntropy_optimalWindowCont {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    IsMaxOn (fun x ↦ truncEntropy A x q) (Set.Ioi 0) (optimalWindowCont A q) := by
  intro x hx
  have hx_star := optimalWindowCont_pos hA hqc hq1
  rcases le_total x (optimalWindowCont A q) with hle | hge
  · exact (strictMonoOn_truncEntropy_Ioc hA hqc hq1).monotoneOn ⟨hx, hle⟩ ⟨hx_star, le_rfl⟩ hle
  · exact (strictAntiOn_truncEntropy_Ici hA hqc hq1).antitoneOn le_rfl hge hge

/-- Integer optimal reproductive window length `n^*(q) ≥ 1` maximizing `truncEntropy A n q` over
positive integers `n ≥ 1` for `q_c(A) < q < 1`. -/
noncomputable def optimalWindowNat (A q : ℝ) : ℕ :=
  let x := optimalWindowCont A q
  if x ≤ 1 then 1
  else
    let m := ⌊x⌋₊
    if truncEntropy A (m + 1 : ℕ) q ≤ truncEntropy A (m : ℕ) q then m else m + 1

/-- Lower bound `1 ≤ optimalWindowNat A q` for `1 ≤ A` and `q_c(A) < q < 1`. -/
theorem one_le_optimalWindowNat {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    1 ≤ optimalWindowNat A q := by
  have _ := hA; have _ := hqc; have _ := hq1
  dsimp only [optimalWindowNat]
  split_ifs with hx hcmp
  · exact le_rfl
  · push Not at hx; exact Nat.le_floor (by exact_mod_cast hx.le)
  · omega

/-- Global optimality of `optimalWindowNat A q` among positive integers `n ≥ 1`. -/
theorem truncEntropy_le_optimalWindowNat {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) {n : ℕ} (hn : 1 ≤ n) :
    truncEntropy A (n : ℝ) q ≤ truncEntropy A (optimalWindowNat A q : ℝ) q := by
  have hx_star := optimalWindowCont_pos hA hqc hq1
  have hanti := strictAntiOn_truncEntropy_Ici hA hqc hq1
  have hmono := strictMonoOn_truncEntropy_Ioc hA hqc hq1
  dsimp only [optimalWindowNat]
  split_ifs with hx hcmp
  · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    simpa using hanti.antitoneOn hx (le_trans hx hn_ge) hn_ge
  · push Not at hx
    let m := ⌊optimalWindowCont A q⌋₊
    have hm_le : (m : ℝ) ≤ optimalWindowCont A q := Nat.floor_le hx_star.le
    have hlt_m1 : optimalWindowCont A q < ((m + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (optimalWindowCont A q)
    rcases le_or_gt n m with hle | hgt
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
      exact hmono.monotoneOn ⟨hn_pos, le_trans hnm hm_le⟩ ⟨lt_of_lt_of_le hn_pos hnm, hm_le⟩ hnm
    · have hm1_le_n : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      exact le_trans (hanti.antitoneOn hlt_m1.le (le_trans hlt_m1.le hm1_le_n) hm1_le_n) hcmp
  · push Not at hx hcmp
    let m := ⌊optimalWindowCont A q⌋₊
    have hm_le : (m : ℝ) ≤ optimalWindowCont A q := Nat.floor_le hx_star.le
    have hlt_m1 : optimalWindowCont A q < ((m + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (optimalWindowCont A q)
    rcases le_or_gt n m with hle | hgt
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
      exact le_trans
        (hmono.monotoneOn ⟨hn_pos, le_trans hnm hm_le⟩ ⟨lt_of_lt_of_le hn_pos hnm, hm_le⟩ hnm)
        hcmp.le
    · have hm1_le_n : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      exact hanti.antitoneOn hlt_m1.le (le_trans hlt_m1.le hm1_le_n) hm1_le_n

/-- Unit-distance bound `|n^*(q) - x^*(q)| ≤ 1` between the integer and continuous optimal
windows for `1 ≤ A` and `q_c(A) < q < 1`. -/
theorem abs_optimalWindowNat_sub_optimalWindowCont_le_one {A q : ℝ} (hA : 1 ≤ A)
    (hqc : criticalThreshold A < q) (hq1 : q < 1) :
    |(optimalWindowNat A q : ℝ) - optimalWindowCont A q| ≤ 1 := by
  have hx_star := optimalWindowCont_pos hA hqc hq1
  dsimp only [optimalWindowNat]
  split_ifs with hx hcmp
  · push_cast; rw [abs_of_nonneg (by linarith)]; linarith
  · push Not at hx
    have hm_le : (⌊optimalWindowCont A q⌋₊ : ℝ) ≤ optimalWindowCont A q := Nat.floor_le hx_star.le
    have hlt_m1 : optimalWindowCont A q < (⌊optimalWindowCont A q⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [abs_of_nonpos (by linarith)]; linarith
  · push Not at hx
    have hm_le : (⌊optimalWindowCont A q⌋₊ : ℝ) ≤ optimalWindowCont A q := Nat.floor_le hx_star.le
    have hlt_m1 : optimalWindowCont A q < (⌊optimalWindowCont A q⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    push_cast; rw [abs_of_nonneg (by linarith)]; linarith

/-! ### Critical Divergence of the Optimal Reproductive Window -/

/-- Taylor remainder bound (`\label{eq:Finfty-expansion}`): as `q → q_c(A)`,
`F_∞(A, q) - (q - q_c(A)) / q_c(A) = O((q - q_c(A))^2)`. -/
theorem truncFInf_isBigO_sub_sq {A : ℝ} (hA : 0 < A) :
    Asymptotics.IsBigO (nhds (criticalThreshold A))
      (fun q ↦ truncFInf A q - (q - criticalThreshold A) / criticalThreshold A)
      (fun q ↦ (q - criticalThreshold A) ^ 2) := by
  set qc := criticalThreshold A
  have hqc0 : 0 < qc := criticalThreshold_pos hA
  have hqc1 : qc < 1 := criticalThreshold_lt_one hA
  let r : ℝ := min (qc / 2) ((1 - qc) / 2)
  have hr : 0 < r := lt_min (half_pos hqc0) (half_pos (sub_pos.mpr hqc1))
  let s : Set ℝ := Set.Icc (qc - r) (qc + r)
  have hs_sub : s ⊆ Set.Ioo 0 1 := by
    intro q hq
    have h1 := min_le_left (qc / 2) ((1 - qc) / 2)
    have h2 := min_le_right (qc / 2) ((1 - qc) / 2)
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  let h : ℝ → ℝ := fun q ↦
    (-Real.log (1 - q) + A * Real.log q) - (A + q / (1 - q)) * ((q - qc) / qc)
  let h' : ℝ → ℝ := fun q ↦
    (1 / (1 - q) + A / q) -
      ((1 / (1 - q) ^ 2) * ((q - qc) / qc) + (A + q / (1 - q)) * (1 / qc))
  let h'' : ℝ → ℝ := fun q ↦
    (1 / (1 - q) ^ 2 - A / q ^ 2) -
      ((2 / (1 - q) ^ 3) * ((q - qc) / qc) + 2 / ((1 - q) ^ 2 * qc))
  have hD_deriv : ∀ {q : ℝ}, 0 < q → q < 1 →
      HasDerivAt (fun t : ℝ ↦ A + t / (1 - t)) (1 / (1 - q) ^ 2) q := by
    intro q _ hq1
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    refine (((hasDerivAt_id q).div ((hasDerivAt_id q).const_sub (1 : ℝ)) h1q).const_add
      A).congr_deriv ?_
    simp only [id_eq]; field_simp [h1q]; ring
  have hlin_deriv : ∀ q : ℝ, HasDerivAt (fun t : ℝ ↦ (t - qc) / qc) (1 / qc) q := by
    intro q
    refine (((hasDerivAt_id q).sub_const qc).div_const qc).congr_deriv ?_
    simp [one_div]
  have hh_deriv : ∀ {q : ℝ}, 0 < q → q < 1 → HasDerivAt h (h' q) q := by
    intro q hq0 hq1
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    have hN : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t) + A * Real.log t)
        (1 / (1 - q) + A / q) q := by
      have h1 := (((hasDerivAt_id q).const_sub (1 : ℝ)).log h1q).neg
      have h2 := (Real.hasDerivAt_log hq0.ne').const_mul A
      refine (h1.add h2).congr_deriv ?_
      simp only [id_eq]; field_simp [h1q, hq0.ne']
    exact hN.sub ((hD_deriv hq0 hq1).mul (hlin_deriv q))
  have hh'_deriv : ∀ {q : ℝ}, 0 < q → q < 1 → HasDerivAt h' (h'' q) q := by
    intro q hq0 hq1
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    have hN' : HasDerivAt (fun t : ℝ ↦ 1 / (1 - t) + A / t)
        (1 / (1 - q) ^ 2 - A / q ^ 2) q := by
      have h1 := ((hasDerivAt_id q).const_sub (1 : ℝ)).inv h1q
      have h2 := ((hasDerivAt_id q).inv hq0.ne').const_mul A
      refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        |>.congr_deriv ?_
      · simp [div_eq_mul_inv]
      · simp only [id_eq]; field_simp [h1q, hq0.ne']; ring
    have hD' : HasDerivAt (fun t : ℝ ↦ 1 / (1 - t) ^ 2) (2 / (1 - q) ^ 3) q := by
      have hd := (((hasDerivAt_id q).const_sub (1 : ℝ)).pow 2).inv (pow_ne_zero 2 h1q)
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [one_div])
        |>.congr_deriv ?_
      simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]; field_simp [h1q]; ring
    have hprod := (hD'.mul (hlin_deriv q)).add ((hD_deriv hq0 hq1).mul_const (1 / qc))
    refine (hN'.sub hprod).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      |>.congr_deriv ?_
    · dsimp only [h', Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    · dsimp only [h'']; field_simp [h1q, hqc0.ne']; ring
  have hh'_qc : h' qc = 0 := by
    dsimp only [h']
    have h1qc : 1 - qc ≠ 0 := sub_ne_zero.mpr hqc1.ne'
    field_simp [h1qc, hqc0.ne']; ring
  have hh_qc : h qc = 0 := by
    dsimp only [h]
    have hN_qc : -Real.log (1 - qc) + A * Real.log qc = 0 := by
      linarith [criticalThreshold_log_eq hA]
    rw [hN_qc, sub_self, zero_div, mul_zero, sub_zero]
  have hh''_cont : ContinuousOn h'' s := by
    have h1s : ContinuousOn (fun q : ℝ ↦ 1 - q) s :=
      (continuous_const.sub continuous_id).continuousOn
    refine ((continuousOn_const.div (h1s.pow 2) fun q hq ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (hs_sub hq).2.ne')).sub
      (continuousOn_const.div (continuousOn_id.pow 2) fun q hq ↦
        pow_ne_zero 2 (hs_sub hq).1.ne')).sub ?_
    refine ((continuousOn_const.div (h1s.pow 3) fun q hq ↦
      pow_ne_zero 3 (sub_ne_zero.mpr (hs_sub hq).2.ne')).mul
      ((continuousOn_id.sub continuousOn_const).div_const qc)).add ?_
    exact continuousOn_const.div ((h1s.pow 2).mul continuousOn_const) fun q hq ↦
      mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hs_sub hq).2.ne')) hqc0.ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh''_cont
  let C := max M 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hbound : ∀ q ∈ s, |truncFInf A q - (q - qc) / qc| ≤ (C / A) * (q - qc) ^ 2 := by
    intro q hq
    have hq_ioo := hs_sub hq
    have hqc_mem : qc ∈ s := ⟨by linarith, by linarith⟩
    have hseg_sub : segment ℝ qc q ⊆ s := (convex_Icc _ _).segment_subset hqc_mem hq
    have hh'_lip : ∀ t ∈ segment ℝ qc q, ‖h' t‖ ≤ C * ‖q - qc‖ := by
      intro t ht
      have hsub_seg : segment ℝ qc t ⊆ s :=
        (convex_Icc _ _).segment_subset hqc_mem (hseg_sub ht)
      have h1 := (convex_segment qc t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy ↦ (hh'_deriv (hs_sub (hsub_seg hy)).1
          (hs_sub (hsub_seg hy)).2).hasDerivWithinAt)
        (fun y hy ↦ le_trans (hM y (hsub_seg hy)) (le_max_left M 0))
        (left_mem_segment ℝ qc t) (right_mem_segment ℝ qc t)
      rw [hh'_qc, sub_zero] at h1
      have ht_dist : ‖t - qc‖ ≤ ‖q - qc‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total qc q with hle | hge
        · have ht_icc : t ∈ Set.Icc qc q := segment_eq_Icc hle ▸ ht
          rw [abs_of_nonneg (sub_nonneg.mpr ht_icc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [ht_icc.2]
        · have ht_icc : t ∈ Set.Icc q qc := by
            rw [← segment_eq_Icc hge, segment_symm]; exact ht
          rw [abs_of_nonpos (sub_nonpos.mpr ht_icc.2), abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith [ht_icc.1]
      exact le_trans h1 (mul_le_mul_of_nonneg_left ht_dist hC0)
    have h2 := (convex_segment qc q).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hh_deriv (hs_sub (hseg_sub hy)).1
        (hs_sub (hseg_sub hy)).2).hasDerivWithinAt)
      hh'_lip (left_mem_segment ℝ qc q) (right_mem_segment ℝ qc q)
    rw [hh_qc, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    have hD_ge : A ≤ A + q / (1 - q) := by
      have := div_nonneg hq_ioo.1.le (sub_nonneg.mpr hq_ioo.2.le); linarith
    have hD_pos : 0 < A + q / (1 - q) := lt_of_lt_of_le hA hD_ge
    have heq_div : truncFInf A q - (q - qc) / qc = h q / (A + q / (1 - q)) := by
      dsimp only [truncFInf, h]; field_simp [hD_pos.ne']
    rw [heq_div, abs_div, abs_of_pos hD_pos]
    calc |h q| / (A + q / (1 - q))
        ≤ (C * |q - qc| * |q - qc|) / A :=
          div_le_div₀ (mul_nonneg (mul_nonneg hC0 (abs_nonneg _)) (abs_nonneg _)) h2 hA hD_ge
      _ = (C / A) * (q - qc) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]; ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨C / A, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : qc - r < qc) (by linarith : qc < qc + r)] with q hq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (q - qc))]
  exact hbound q hq

private lemma isEquivalent_truncFInf_nhdsGT {A : ℝ} (hA : 0 < A) :
    Asymptotics.IsEquivalent (nhdsWithin (criticalThreshold A) (Set.Ioi (criticalThreshold A)))
      (truncFInf A) (fun q ↦ (q - criticalThreshold A) / criticalThreshold A) := by
  set qc := criticalThreshold A
  have hqc0 : 0 < qc := criticalThreshold_pos hA
  have hnhds : nhdsWithin qc (Set.Ioi qc) ≤ nhds qc := nhdsWithin_le_nhds
  have hbigO := (truncFInf_isBigO_sub_sq hA).mono hnhds
  have hlittleO : Asymptotics.IsLittleO (nhdsWithin qc (Set.Ioi qc))
      (fun q ↦ (q - qc) ^ 2) (fun q ↦ (q - qc) / qc) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hlim : Tendsto (fun q : ℝ ↦ qc * (q - qc)) (nhdsWithin qc (Set.Ioi qc)) (nhds 0) := by
        have hc : ContinuousAt (fun q : ℝ ↦ qc * (q - qc)) qc :=
          continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q (hq : qc < q)
      have hsub : q - qc ≠ 0 := sub_ne_zero.mpr hq.ne'
      field_simp [hqc0.ne', hsub]
    · filter_upwards [self_mem_nhdsWithin] with q (hq : qc < q) hzero
      exfalso; exact div_ne_zero (sub_ne_zero.mpr hq.ne') hqc0.ne' hzero
  exact (hbigO.trans_isLittleO hlittleO).isEquivalent

/-- Divergence `x^*(q) → +∞` as `q ↓ q_c(A)` for `A ≥ 1`. -/
theorem tendsto_optimalWindowCont_nhdsGT_criticalThreshold {A : ℝ} (hA : 1 ≤ A) :
    Tendsto (optimalWindowCont A)
      (nhdsWithin (criticalThreshold A) (Set.Ioi (criticalThreshold A))) atTop := by
  have hA_pos : 0 < A := by linarith
  set qc := criticalThreshold A
  have hqc0 : 0 < qc := criticalThreshold_pos hA_pos
  have hqc1 : qc < 1 := criticalThreshold_lt_one hA_pos
  rw [tendsto_atTop]; intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have h1qc : 1 - qc ≠ 0 := sub_ne_zero.mpr hqc1.ne'
  have h1qM : 1 - qc ^ M ≠ 0 := sub_ne_zero.mpr (Real.rpow_lt_one hqc0.le hqc1 hM_pos).ne'
  have hF_neg : truncF A M qc < 0 := by
    unfold truncF
    refine div_neg_of_neg_of_pos ?_ (truncF_denom_pos hA hM_pos hqc0 hqc1)
    rw [← criticalThreshold_log_eq hA_pos, ← Real.log_mul (div_ne_zero h1qM h1qc) h1qc,
      div_mul_cancel₀ _ h1qc]
    exact Real.log_neg (sub_pos.mpr (Real.rpow_lt_one hqc0.le hqc1 hM_pos))
      (sub_lt_self 1 (Real.rpow_pos_of_pos hqc0 M))
  have hpsi_pos : 0 < truncPsi M qc := truncPsi_pos hM_pos hqc0 hqc1
  have hq_rpow_cont : ContinuousAt (fun q : ℝ ↦ q ^ M) qc :=
    (Real.hasDerivAt_rpow_const (Or.inl hqc0.ne')).continuousAt
  have h1q_cont : ContinuousAt (fun q : ℝ ↦ 1 - q) qc := continuousAt_const.sub continuousAt_id
  have h1qM_cont : ContinuousAt (fun q : ℝ ↦ 1 - q ^ M) qc := continuousAt_const.sub hq_rpow_cont
  have hF_cont : ContinuousAt (fun q ↦ truncF A M q) qc := by
    have hdiv_cont : ContinuousAt (fun q : ℝ ↦ (1 - q ^ M) / (1 - q)) qc :=
      h1qM_cont.div h1q_cont h1qc
    have hlog_div_cont : ContinuousAt (fun q : ℝ ↦ Real.log ((1 - q ^ M) / (1 - q))) qc :=
      (Real.continuousAt_log (div_ne_zero h1qM h1qc)).comp
        (f := fun q : ℝ ↦ (1 - q ^ M) / (1 - q)) hdiv_cont
    have hnum_cont : ContinuousAt
        (fun q : ℝ ↦ Real.log ((1 - q ^ M) / (1 - q)) + A * Real.log q) qc :=
      hlog_div_cont.add (continuousAt_const.mul (Real.continuousAt_log (x := qc) hqc0.ne'))
    have hden_cont : ContinuousAt
        (fun q : ℝ ↦ A + q / (1 - q) - M * q ^ M / (1 - q ^ M)) qc :=
      (continuousAt_const.add (continuousAt_id.div h1q_cont h1qc)).sub
        ((continuousAt_const.mul hq_rpow_cont).div h1qM_cont h1qM)
    exact hnum_cont.div hden_cont (truncF_denom_pos hA hM_pos hqc0 hqc1).ne'
  have hpsi_cont : ContinuousAt (fun q ↦ truncPsi M q) qc := by
    have hlog_cont : ContinuousAt (fun q : ℝ ↦ -Real.log q) qc :=
      (Real.continuousAt_log (x := qc) hqc0.ne').neg
    exact (hlog_cont.mul (continuousAt_const.sub hq_rpow_cont)).div
      (((hlog_cont.mul continuousAt_const).sub continuousAt_const).add hq_rpow_cont)
      (neg_log_mul_sub_one_add_rpow_pos hM_pos hqc0 hqc1).ne'
  have hdiff_cont : ContinuousAt (fun q ↦ truncPsi M q - truncF A M q) qc :=
    hpsi_cont.sub hF_cont
  have hev_diff := hdiff_cont.eventually (lt_mem_nhds (sub_pos.mpr (lt_trans hF_neg hpsi_pos)))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1),
    nhdsWithin_le_nhds hev_diff] with q (hqc : qc < q) hq_ioo hdiff
  have hx_star := optimalWindowCont_pos hA hqc hq_ioo.2
  have heq_star := truncPsi_optimalWindowCont_eq hA hqc hq_ioo.2
  have hM_lt : M < optimalWindowCont A q := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := truncPsi_lt_of_le hA hq_ioo.1 hq_ioo.2 hx_star hlt (le_of_eq heq_star); linarith
    · rw [← heq, heq_star] at hdiff; linarith
  exact le_trans (le_max_left B 1) hM_lt.le

/-- Proposition (`Critical divergence of the optimal window`, `\label{eq:critical-divergence}`):
for fixed `A ≥ 1`, `x^*(q) ~ q_c(A) / (q - q_c(A))` as `q ↓ q_c(A)`. -/
theorem isEquivalent_optimalWindowCont_critical {A : ℝ} (hA : 1 ≤ A) :
    Asymptotics.IsEquivalent
      (nhdsWithin (criticalThreshold A) (Set.Ioi (criticalThreshold A)))
      (optimalWindowCont A)
      (fun q ↦ criticalThreshold A / (q - criticalThreshold A)) := by
  have hA_pos : 0 < A := by linarith
  set qc := criticalThreshold A
  have hqc0 : 0 < qc := criticalThreshold_pos hA_pos
  have hqc1 : qc < 1 := criticalThreshold_lt_one hA_pos
  have hbeta_qc : 0 < -Real.log qc := neg_pos.mpr (Real.log_neg hqc0 hqc1)
  let nhdsGT := nhdsWithin qc (Set.Ioi qc)
  have hx_top : Tendsto (optimalWindowCont A) nhdsGT atTop :=
    tendsto_optimalWindowCont_nhdsGT_criticalThreshold hA
  have hq_nhds : Tendsto (fun q : ℝ ↦ q) nhdsGT (nhds qc) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hbeta_lim : Tendsto (fun q : ℝ ↦ -Real.log q) nhdsGT (nhds (-Real.log qc)) :=
    (Real.continuousAt_log hqc0.ne').neg.tendsto.mono_left nhdsWithin_le_nhds
  have hbx_top : Tendsto (fun q : ℝ ↦ -Real.log q * optimalWindowCont A q) nhdsGT atTop :=
    Tendsto.pos_mul_atTop hbeta_qc hbeta_lim hx_top
  have hqx_zero : Tendsto (fun q : ℝ ↦ q ^ optimalWindowCont A q) nhdsGT (nhds 0) := by
    have hexp : Tendsto (fun q : ℝ ↦ Real.exp (-(-Real.log q * optimalWindowCont A q)))
        nhdsGT (nhds 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hbx_top)
    refine hexp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1)] with q hq
    rw [Real.rpow_def_of_pos hq.1]; congr 1; ring
  have hxqx_zero : Tendsto (fun q : ℝ ↦ optimalWindowCont A q * q ^ optimalWindowCont A q)
      nhdsGT (nhds 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hprod := (hbeta_lim.inv₀ hbeta_qc.ne').mul (ht.comp hbx_top)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1),
      hbeta_lim.eventually (lt_mem_nhds (half_lt_self hbeta_qc))] with q hq hb
    dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hq.1]
    have hb_ne : -Real.log q ≠ 0 := by linarith
    have hneg : -(-Real.log q * optimalWindowCont A q) =
        Real.log q * optimalWindowCont A q := by ring
    rw [hneg, ← mul_assoc, inv_mul_cancel_left₀ hb_ne]
  have hfac1 : Tendsto (fun q : ℝ ↦ optimalWindowCont A q * truncPsi (optimalWindowCont A q) q)
      nhdsGT (nhds 1) := by
    have h1qx : Tendsto (fun q : ℝ ↦ 1 - q ^ optimalWindowCont A q) nhdsGT (nhds 1) := by
      simpa using tendsto_const_nhds.sub hqx_zero
    have hden : Tendsto (fun q : ℝ ↦ 1 - (1 - q ^ optimalWindowCont A q) /
        (-Real.log q * optimalWindowCont A q)) nhdsGT (nhds 1) := by
      simpa using tendsto_const_nhds.sub (h1qx.div_atTop hbx_top)
    have hquot := h1qx.div hden one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1),
      hx_top.eventually (eventually_gt_atTop (0 : ℝ))] with q hq hx
    have hpos := neg_log_mul_sub_one_add_rpow_pos hx hq.1 hq.2
    have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq.1 hq.2).ne
    dsimp only [Pi.div_apply, truncPsi]
    field_simp [hx.ne', hlog_ne, hpos.ne']
    have hden_neg : Real.log q * optimalWindowCont A q - -(1 - q ^ optimalWindowCont A q) =
        -(-(Real.log q * optimalWindowCont A q) - 1 + q ^ optimalWindowCont A q) := by ring
    rw [hden_neg, div_neg]
  have hD_pos : 0 < A + qc / (1 - qc) := by
    have := div_pos hqc0 (sub_pos.mpr hqc1); linarith
  have hD_lim : Tendsto (fun q : ℝ ↦ A + q / (1 - q)) nhdsGT (nhds (A + qc / (1 - qc))) := by
    have hc : ContinuousAt (fun q : ℝ ↦ A + q / (1 - q)) qc :=
      continuousAt_const.add (continuousAt_id.div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hqc1.ne'))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hN_pos_of_gt : ∀ {q : ℝ}, qc < q → q < 1 → 0 < -Real.log (1 - q) + A * Real.log q := by
    intro q hqc hq1
    have hlt : qc ^ A + qc - 1 < q ^ A + q - 1 := by
      have := Real.rpow_lt_rpow hqc0.le hqc hA_pos; linarith
    rw [criticalThreshold_spec hA_pos] at hlt
    have hlog := Real.log_lt_log (sub_pos.mpr hq1) (by linarith : 1 - q < q ^ A)
    rw [Real.log_rpow (lt_trans hqc0 hqc)] at hlog; linarith
  have hN_lim : Tendsto (fun q : ℝ ↦
      (-Real.log (1 - q) + A * Real.log q) / ((A + qc / (1 - qc)) * ((q - qc) / qc)))
      nhdsGT (nhds 1) := by
    have hFinf_lim := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [self_mem_nhdsWithin] with q (hq : qc < q)
      exact div_ne_zero (sub_ne_zero.mpr hq.ne') hqc0.ne')).mp
      (isEquivalent_truncFInf_nhdsGT hA_pos)
    have hD_ratio : Tendsto (fun q : ℝ ↦ (A + q / (1 - q)) / (A + qc / (1 - qc)))
        nhdsGT (nhds 1) := by
      simpa [div_self hD_pos.ne'] using hD_lim.div_const (A + qc / (1 - qc))
    have hprod := hFinf_lim.mul hD_ratio
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1)] with q (hqc : qc < q) hq
    have hDq : A + q / (1 - q) ≠ 0 := by
      have := div_pos hq.1 (sub_pos.mpr hq.2); linarith
    have hsub : q - qc ≠ 0 := sub_ne_zero.mpr hqc.ne'
    dsimp only [Pi.mul_apply, Pi.div_apply, truncFInf, qc] at hsub ⊢
    field_simp [hDq, hD_pos.ne', hqc0.ne', hsub]
  have hfac2 : Tendsto (fun q : ℝ ↦ truncFInf A q / truncF A (optimalWindowCont A q) q)
      nhdsGT (nhds 1) := by
    have hden_lim : Tendsto (fun q : ℝ ↦
        A + q / (1 - q) - optimalWindowCont A q * q ^ optimalWindowCont A q /
          (1 - q ^ optimalWindowCont A q))
        nhdsGT (nhds (A + qc / (1 - qc))) := by
      have h1qx : Tendsto (fun q : ℝ ↦ 1 - q ^ optimalWindowCont A q) nhdsGT (nhds 1) := by
        simpa using tendsto_const_nhds.sub hqx_zero
      have hsub := hxqx_zero.div h1qx one_ne_zero
      rw [zero_div] at hsub; simpa using hD_lim.sub hsub
    let c₀ := qc / 8
    have hc₀ : 0 < c₀ := by dsimp only [c₀]; linarith
    have hx_lower : ∀ᶠ q in nhdsGT, c₀ / (q - qc) ≤ optimalWindowCont A q := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1),
        hfac1.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
        hN_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        hden_lim.eventually (lt_mem_nhds (half_lt_self hD_pos))] with
        q (hqc : qc < q) hq hf1 hN2 hv_half
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
      have hx_star := optimalWindowCont_pos hA hqc hq.2
      have h1qx_pos : 0 < 1 - q ^ optimalWindowCont A q :=
        sub_pos.mpr (Real.rpow_lt_one hq.1.le hq.2 hx_star)
      have hlog_neg : Real.log (1 - q ^ optimalWindowCont A q) < 0 :=
        Real.log_neg h1qx_pos (sub_lt_self 1 (Real.rpow_pos_of_pos hq.1 _))
      have hN_pos := hN_pos_of_gt hqc hq.2
      have hN_ub : -Real.log (1 - q) + A * Real.log q ≤
          2 * ((A + qc / (1 - qc)) * ((q - qc) / qc)) := by
        rw [div_lt_iff₀ (mul_pos hD_pos (div_pos (sub_pos.mpr hqc) hqc0))] at hN2; linarith
      have hF_ub : truncF A (optimalWindowCont A q) q ≤
          (-Real.log (1 - q) + A * Real.log q) / ((A + qc / (1 - qc)) / 2) := by
        unfold truncF
        have hnum_eq : Real.log ((1 - q ^ optimalWindowCont A q) / (1 - q)) + A * Real.log q =
            (-Real.log (1 - q) + A * Real.log q) + Real.log (1 - q ^ optimalWindowCont A q) := by
          rw [Real.log_div h1qx_pos.ne' h1q]; ring
        rw [hnum_eq]
        exact div_le_div₀ (by linarith) (by linarith) (half_pos hD_pos) hv_half.le
      rw [← truncPsi_optimalWindowCont_eq hA hqc hq.2] at hF_ub
      have hprod_lt : optimalWindowCont A q * truncPsi (optimalWindowCont A q) q ≤
          optimalWindowCont A q *
            ((2 * ((A + qc / (1 - qc)) * ((q - qc) / qc))) / ((A + qc / (1 - qc)) / 2)) :=
        mul_le_mul_of_nonneg_left
          (le_trans hF_ub (div_le_div_of_nonneg_right hN_ub (half_pos hD_pos).le)) hx_star.le
      have hbound4 :
          (2 * ((A + qc / (1 - qc)) * ((q - qc) / qc))) / ((A + qc / (1 - qc)) / 2) =
          (4 * (q - qc)) / qc := by
        field_simp [hD_pos.ne', hqc0.ne']; ring
      rw [hbound4, ← mul_div_assoc] at hprod_lt
      have hhalf_lt := lt_of_lt_of_le hf1 hprod_lt
      have hmul_gt : qc / 2 < optimalWindowCont A q * (4 * (q - qc)) := by
        rw [lt_div_iff₀ hqc0] at hhalf_lt; linarith
      dsimp only [c₀]; rw [div_le_iff₀ (sub_pos.mpr hqc)]; linarith
    have hlog_ratio : Tendsto (fun q : ℝ ↦
        Real.log (1 - q ^ optimalWindowCont A q) / (-Real.log (1 - q) + A * Real.log q))
        nhdsGT (nhds 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let k := (-Real.log qc / 2) * c₀
      have hk : 0 < k := mul_pos (half_pos hbeta_qc) hc₀
      have hexp_lim : Tendsto (fun q : ℝ ↦
          (2 * Real.exp (-k / (q - qc))) / (((A + qc / (1 - qc)) / 2) * ((q - qc) / qc)))
          nhdsGT (nhds 0) := by
        have ht1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hsub_gt : Tendsto (fun q : ℝ ↦ q - qc) nhdsGT (nhdsWithin 0 (Set.Ioi 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨tendsto_sub_nhds_zero_iff.mpr hq_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with q (hq : qc < q)
          exact sub_pos.mpr hq
        have hinv_top : Tendsto (fun q : ℝ ↦ k / (q - qc)) nhdsGT atTop := by
          simpa [div_eq_mul_inv] using
            Tendsto.const_mul_atTop hk (tendsto_inv_nhdsGT_zero.comp hsub_gt)
        have hcomp := (ht1.comp hinv_top).const_mul (4 * qc / (k * (A + qc / (1 - qc))))
        rw [mul_zero] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q (hqc : qc < q)
        change (4 * qc / (k * (A + qc / (1 - qc)))) *
            ((k / (q - qc)) * Real.exp (-(k / (q - qc)))) =
          (2 * Real.exp (-k / (q - qc))) / (((A + qc / (1 - qc)) / 2) * ((q - qc) / qc))
        have hsub : q - qc ≠ 0 := sub_ne_zero.mpr hqc.ne'
        clear_value qc; rw [neg_div]
        field_simp [hk.ne', hsub, hD_pos.ne', hqc0.ne']; ring
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1),
        hx_lower, hbeta_lim.eventually (lt_mem_nhds (half_lt_self hbeta_qc)),
        hqx_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hN_lim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
        hexp_lim.eventually (gt_mem_nhds hε)] with
        q (hqc : qc < q) hq hx_lb hb hqx_half hN_half hexp_small
      have hx_star := optimalWindowCont_pos hA hqc hq.2
      have h1qx_pos : 0 < 1 - q ^ optimalWindowCont A q :=
        sub_pos.mpr (Real.rpow_lt_one hq.1.le hq.2 hx_star)
      have hlog_neg : Real.log (1 - q ^ optimalWindowCont A q) < 0 :=
        Real.log_neg h1qx_pos (sub_lt_self 1 (Real.rpow_pos_of_pos hq.1 _))
      have hlog_abs :
          |Real.log (1 - q ^ optimalWindowCont A q)| ≤ 2 * q ^ optimalWindowCont A q := by
        rw [abs_of_neg hlog_neg, ← Real.log_inv]
        have hinv_le := Real.log_le_sub_one_of_pos (inv_pos.mpr h1qx_pos)
        have hsub_le : (1 - q ^ optimalWindowCont A q)⁻¹ - 1 ≤ 2 * q ^ optimalWindowCont A q := by
          have h1 : (1 - q ^ optimalWindowCont A q)⁻¹ - 1 =
              q ^ optimalWindowCont A q / (1 - q ^ optimalWindowCont A q) := by
            field_simp [h1qx_pos.ne']; ring
          rw [h1, div_le_iff₀ h1qx_pos]
          nlinarith [Real.rpow_pos_of_pos hq.1 (optimalWindowCont A q)]
        linarith
      have hqx_ub : q ^ optimalWindowCont A q ≤ Real.exp (-k / (q - qc)) := by
        rw [Real.rpow_def_of_pos hq.1, Real.exp_le_exp]
        have hmul_ge : (-Real.log qc / 2) * (c₀ / (q - qc)) ≤
            (-Real.log q) * optimalWindowCont A q :=
          mul_le_mul hb.le hx_lb (div_nonneg hc₀.le (sub_nonneg.mpr hqc.le))
            (neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2.le))
        have hring : -((-Real.log qc / 2) * c₀) / (q - qc) =
            -((-Real.log qc / 2) * (c₀ / (q - qc))) := by ring
        dsimp only [k]; linarith
      have hN_lb : ((A + qc / (1 - qc)) / 2) * ((q - qc) / qc) ≤
          -Real.log (1 - q) + A * Real.log q := by
        rw [lt_div_iff₀ (mul_pos hD_pos (div_pos (sub_pos.mpr hqc) hqc0))] at hN_half
        linarith
      have hN_lb_pos : 0 < ((A + qc / (1 - qc)) / 2) * ((q - qc) / qc) :=
        mul_pos (half_pos hD_pos) (div_pos (sub_pos.mpr hqc) hqc0)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (lt_of_lt_of_le hN_lb_pos hN_lb)]
      calc |Real.log (1 - q ^ optimalWindowCont A q)| / (-Real.log (1 - q) + A * Real.log q)
          ≤ (2 * Real.exp (-k / (q - qc))) / (((A + qc / (1 - qc)) / 2) * ((q - qc) / qc)) :=
            div_le_div₀ (mul_nonneg (by norm_num) (Real.exp_nonneg _))
              (le_trans hlog_abs (mul_le_mul_of_nonneg_left hqx_ub (by norm_num)))
              hN_lb_pos hN_lb
        _ < ε := hexp_small
    have hnum_ratio : Tendsto (fun q : ℝ ↦
        1 + Real.log (1 - q ^ optimalWindowCont A q) / (-Real.log (1 - q) + A * Real.log q))
        nhdsGT (nhds 1) := by
      simpa using tendsto_const_nhds.add hlog_ratio
    have hden_ratio : Tendsto (fun q : ℝ ↦
        (A + q / (1 - q) - optimalWindowCont A q * q ^ optimalWindowCont A q /
          (1 - q ^ optimalWindowCont A q)) / (A + q / (1 - q)))
        nhdsGT (nhds 1) := by
      have hdiv := hden_lim.div hD_lim hD_pos.ne'
      rwa [div_self hD_pos.ne'] at hdiv
    have hfull := (hnum_ratio.inv₀ one_ne_zero).mul hden_ratio
    rw [inv_one, one_mul] at hfull
    refine hfull.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1)] with q (hqc : qc < q) hq
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
    have hx_star := optimalWindowCont_pos hA hqc hq.2
    have h1qx_pos : 0 < 1 - q ^ optimalWindowCont A q :=
      sub_pos.mpr (Real.rpow_lt_one hq.1.le hq.2 hx_star)
    have hN_pos := hN_pos_of_gt hqc hq.2
    have hDq : 0 < A + q / (1 - q) := by
      have := div_pos hq.1 (sub_pos.mpr hq.2); linarith
    have hvq := truncF_denom_pos hA hx_star hq.1 hq.2
    dsimp only [Pi.inv_apply, Pi.mul_apply, truncFInf, truncF]
    have hnum_eq : Real.log ((1 - q ^ optimalWindowCont A q) / (1 - q)) + A * Real.log q =
        (-Real.log (1 - q) + A * Real.log q) + Real.log (1 - q ^ optimalWindowCont A q) := by
      rw [Real.log_div h1qx_pos.ne' h1q]; ring
    rw [hnum_eq]
    field_simp [hN_pos.ne', hDq.ne', hvq.ne']
  have hfac3 : Tendsto (fun q : ℝ ↦ ((q - qc) / qc) / truncFInf A q) nhdsGT (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1)] with q (hqc : qc < q) hq
      exact (truncFInf_pos_of_criticalThreshold_lt hA_pos hqc hq.2).ne')).mp
      (isEquivalent_truncFInf_nhdsGT hA_pos).symm
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hprod := (hfac1.mul hfac2).mul hfac3
    rw [one_mul, one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1)] with q (hqc : qc < q) hq
    have hF_ne : truncF A (optimalWindowCont A q) q ≠ 0 := by
      rw [← truncPsi_optimalWindowCont_eq hA hqc hq.2]
      exact (truncPsi_pos (optimalWindowCont_pos hA hqc hq.2) hq.1 hq.2).ne'
    have hFinf_ne : truncFInf A q ≠ 0 :=
      (truncFInf_pos_of_criticalThreshold_lt hA_pos hqc hq.2).ne'
    have hsub_ne : q - qc ≠ 0 := sub_ne_zero.mpr hqc.ne'
    dsimp only [Pi.div_apply]
    rw [truncPsi_optimalWindowCont_eq hA hqc hq.2]
    field_simp [hF_ne, hFinf_ne, hqc0.ne', hsub_ne]
  · filter_upwards [self_mem_nhdsWithin] with q (hqc : qc < q)
    exact div_ne_zero hqc0.ne' (sub_ne_zero.mpr hqc.ne')

/-- The integer optimal reproductive window length `n^*(q)` exhibits the same leading critical
divergence `n^*(q) ~ q_c(A) / (q - q_c(A))` as `q ↓ q_c(A)`. -/
theorem isEquivalent_optimalWindowNat_critical {A : ℝ} (hA : 1 ≤ A) :
    Asymptotics.IsEquivalent
      (nhdsWithin (criticalThreshold A) (Set.Ioi (criticalThreshold A)))
      (fun q ↦ (optimalWindowNat A q : ℝ))
      (fun q ↦ criticalThreshold A / (q - criticalThreshold A)) := by
  have hA_pos : 0 < A := by linarith
  set qc := criticalThreshold A
  have hqc0 : 0 < qc := criticalThreshold_pos hA_pos
  have hqc1 : qc < 1 := criticalThreshold_lt_one hA_pos
  let nhdsGT := nhdsWithin qc (Set.Ioi qc)
  have hx_top : Tendsto (optimalWindowCont A) nhdsGT atTop :=
    tendsto_optimalWindowCont_nhdsGT_criticalThreshold hA
  have hnat_cont : Asymptotics.IsEquivalent nhdsGT
      (fun q ↦ (optimalWindowNat A q : ℝ)) (optimalWindowCont A) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1),
        hx_top.eventually (eventually_gt_atTop (max 1 (1 / ε)))] with
        q (hqc : qc < q) hq hx_big
      have hx_pos : 0 < optimalWindowCont A q := optimalWindowCont_pos hA hqc hq.2
      have hx_gt : 1 / ε < optimalWindowCont A q :=
        lt_of_le_of_lt (le_max_right 1 (1 / ε)) hx_big
      have hdiff := abs_optimalWindowNat_sub_optimalWindowCont_le_one hA hqc hq.2
      rw [Real.dist_eq]; dsimp only [Pi.div_apply]
      calc |(optimalWindowNat A q : ℝ) / optimalWindowCont A q - 1|
          = |(optimalWindowNat A q : ℝ) - optimalWindowCont A q| / optimalWindowCont A q := by
            rw [div_sub_one hx_pos.ne', abs_div, abs_of_pos hx_pos]
        _ ≤ 1 / optimalWindowCont A q := div_le_div_of_nonneg_right hdiff hx_pos.le
        _ < ε := (div_lt_iff₀ hx_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hx_gt)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hqc0 hqc1)] with
        q (hqc : qc < q) hq
      exact (optimalWindowCont_pos hA hqc hq.2).ne'
  exact hnat_cont.trans (isEquivalent_optimalWindowCont_critical hA)

/-- Normalized distance `η = (q - q_c(A)) / (1 - q_c(A))` from the critical threshold. -/
noncomputable def normalizedCriticalDistance (A q : ℝ) : ℝ :=
  (q - criticalThreshold A) / (1 - criticalThreshold A)

/-- Definitional expansion of `normalizedCriticalDistance`. -/
theorem normalizedCriticalDistance_def (A q : ℝ) :
    normalizedCriticalDistance A q = (q - criticalThreshold A) / (1 - criticalThreshold A) := by
  unfold normalizedCriticalDistance; rfl

/-- Critical amplification factor `Γ(A) = q_c(A) / (1 - q_c(A))` governing optimal window scaling
(`\label{eq:amplification-factor}`). -/
noncomputable def amplificationFactor (A : ℝ) : ℝ :=
  criticalThreshold A / (1 - criticalThreshold A)

/-- Definitional expansion of `amplificationFactor`. -/
theorem amplificationFactor_def (A : ℝ) :
    amplificationFactor A = criticalThreshold A / (1 - criticalThreshold A) := by
  unfold amplificationFactor; rfl

/-- Normalized critical divergence (`\label{eq:amplification-factor}`): for `A ≥ 1`,
`x^*(q) ~ Γ(A) / η` as `q ↓ q_c(A)`. -/
theorem isEquivalent_optimalWindowCont_amplification {A : ℝ} (hA : 1 ≤ A) :
    Asymptotics.IsEquivalent
      (nhdsWithin (criticalThreshold A) (Set.Ioi (criticalThreshold A)))
      (optimalWindowCont A)
      (fun q ↦ amplificationFactor A / normalizedCriticalDistance A q) := by
  have h1qc : 1 - criticalThreshold A ≠ 0 :=
    sub_ne_zero.mpr (criticalThreshold_lt_one (by linarith)).ne'
  refine (isEquivalent_optimalWindowCont_critical hA).congr_right (Eventually.of_forall fun q ↦ ?_)
  simp only [amplificationFactor_def, normalizedCriticalDistance_def]; field_simp [h1qc]

/-- Normalized critical divergence for the integer optimal window: `n^*(q) ~ Γ(A) / η` as
`q ↓ q_c(A)`. -/
theorem isEquivalent_optimalWindowNat_amplification {A : ℝ} (hA : 1 ≤ A) :
    Asymptotics.IsEquivalent
      (nhdsWithin (criticalThreshold A) (Set.Ioi (criticalThreshold A)))
      (fun q ↦ (optimalWindowNat A q : ℝ))
      (fun q ↦ amplificationFactor A / normalizedCriticalDistance A q) := by
  have h1qc : 1 - criticalThreshold A ≠ 0 :=
    sub_ne_zero.mpr (criticalThreshold_lt_one (by linarith)).ne'
  refine (isEquivalent_optimalWindowNat_critical hA).congr_right (Eventually.of_forall fun q ↦ ?_)
  simp only [amplificationFactor_def, normalizedCriticalDistance_def]; field_simp [h1qc]

end Papers.arxiv_2607_19203
