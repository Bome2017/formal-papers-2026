module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Li, Yi Liu, Lin Wang, "Persistence of
   invariant graphs for twist maps under analytic perturbations", arXiv:2608.05239,
   https://arxiv.org/abs/2608.05239v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2608_05239.Defs
public import Papers.arxiv_2608_05239.StripAlg
public import Papers.arxiv_2608_05239.StripCohomology
public import Papers.arxiv_2608_05239.NewtonStep
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Newton Iteration and Existence Estimate

Convergence of the analytic Newton iteration on shrinking complex strips
$\mathbb{T}_{R_j}$ ($R_j = r + r \tau^j$) and existence of real-analytic zero-average
solutions to $\Delta_\omega u = f(\theta + u(\theta))$ under a stretched-exponential
small-divisor condition.

## Main declarations

- `newtonTau`, `newtonC1`, `newtonC0`, `analyticNewton_constants`: strip-shrinkage ratio
  $\tau = 2^{-1/(2\beta)}$ and stretched-exponential constants $C_0 > C_1 > 0$ depending only
  on $p, D, A$.
- `analyticNewton_existence`: existence of a real-analytic zero-average solution $u$ on
  `stripC r` satisfying $\Delta_\omega u = f(\mathrm{Id} + u)$ and the derivative bound
  $|u|_r + |u'|_r \le 2 \exp(C_1 r^{-\beta}) |f|_{4r} \le r / 8$.

## Source correspondence

From `Persistence_Analytic_IG_10.14.tex`:
- Proposition 3.2 (`\label{prop:analytic-newton}`, lines 869–888 & Step 3,
  lines 1041–1214): `newtonTau`, `newtonC1`, `newtonC0`, `analyticNewton_constants`,
  `analyticNewton_existence`.

## Formalization Notes

None.
-/

public section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2608_05239

/-! ### 1. Strip-shrinkage ratio and iteration constants -/

/-- Strip-shrinkage ratio $\tau = 2^{-1/(2\beta)}$ for the analytic Newton iteration, where
$\beta = p / (1 - p)$. -/
noncomputable def newtonTau (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (-1 / (2 * cohomologyExp p))

/-- Definitional formula for `newtonTau`. -/
theorem newtonTau_def (p : ℝ) :
    newtonTau p = (2 : ℝ) ^ (-1 / (2 * cohomologyExp p)) := by rfl

/-- Exponent constant $C_1 = B_1 (4 / (1 - \tau))^\beta$ appearing in the solution bound of
the analytic Newton iteration. -/
noncomputable def newtonC1 (p D A : ℝ) : ℝ :=
  newtonB1 p D A * (4 / (1 - newtonTau p)) ^ cohomologyExp p

/-- Definitional formula for `newtonC1`. -/
theorem newtonC1_def (p D A : ℝ) :
    newtonC1 p D A = newtonB1 p D A * (4 / (1 - newtonTau p)) ^ cohomologyExp p := by rfl

/-- Smallness threshold exponent $C_0 = 2 C_1 / (2 - \sqrt{2})$ for the analytic Newton
iteration. -/
noncomputable def newtonC0 (p D A : ℝ) : ℝ :=
  2 * newtonC1 p D A / (2 - Real.sqrt 2)

/-- Definitional formula for `newtonC0`. -/
theorem newtonC0_def (p D A : ℝ) :
    newtonC0 p D A = 2 * newtonC1 p D A / (2 - Real.sqrt 2) := by rfl

private lemma sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma newtonTau_pos (p : ℝ) : 0 < newtonTau p :=
  Real.rpow_pos_of_pos zero_lt_two _

private lemma newtonTau_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : newtonTau p < 1 := by
  have hβ := cohomologyExp_pos hp0 hp1
  rw [newtonTau_def]
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))

private lemma newtonTau_rpow_neg_beta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    newtonTau p ^ (-cohomologyExp p) = Real.sqrt 2 := by
  have hβ := cohomologyExp_pos hp0 hp1
  rw [newtonTau_def, ← Real.rpow_mul (by positivity)]
  have hexp : (-1 / (2 * cohomologyExp p)) * (-cohomologyExp p) = (1 / 2 : ℝ) := by
    field_simp [hβ.ne']
  rw [hexp, ← Real.sqrt_eq_rpow]

private lemma newtonC1_pos {p D A : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A) :
    0 < newtonC1 p D A := by
  have hB1 := newtonB1_pos (D := D) hp0 hp1 hA
  have hτ1 : newtonTau p < 1 := newtonTau_lt_one hp0 hp1
  have hbase : 0 < 4 / (1 - newtonTau p) := div_pos (by norm_num) (sub_pos.mpr hτ1)
  rw [newtonC1_def]
  exact mul_pos hB1 (Real.rpow_pos_of_pos hbase _)

private lemma newtonC1_lt_half_newtonC0 {p D A : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A) :
    newtonC1 p D A < newtonC0 p D A / 2 := by
  have hC1 : 0 < newtonC1 p D A := newtonC1_pos (D := D) hp0 hp1 hA
  have h1 : 1 < Real.sqrt 2 := sqrt_two_gt_one
  have h2 : Real.sqrt 2 < 2 := sqrt_two_lt_two
  have hden_pos : 0 < 2 - Real.sqrt 2 := by linarith
  have hden_lt : 2 - Real.sqrt 2 < 1 := by linarith
  have heq : newtonC0 p D A / 2 = newtonC1 p D A / (2 - Real.sqrt 2) := by
    rw [newtonC0_def]; ring
  rw [heq]
  exact lt_div_iff₀ hden_pos |>.mpr (by nlinarith)

private lemma newtonC1_eq_half_newtonC0_mul (p D A : ℝ) :
    newtonC1 p D A = (newtonC0 p D A / 2) * (2 - Real.sqrt 2) := by
  have h1 : 1 < Real.sqrt 2 := sqrt_two_gt_one
  have h2 : Real.sqrt 2 < 2 := sqrt_two_lt_two
  have hne : 2 - Real.sqrt 2 ≠ 0 := by linarith
  rw [newtonC0_def]
  field_simp [hne]

/-- Positivity and strict ordering $0 < C_1 < C_0$ for the analytic Newton constants depending
only on $p, D, A$. -/
theorem analyticNewton_constants {p D A : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A) :
    0 < newtonC1 p D A ∧ newtonC1 p D A < newtonC0 p D A := by
  have hC1 := newtonC1_pos (D := D) hp0 hp1 hA
  have hhalf := newtonC1_lt_half_newtonC0 (D := D) hp0 hp1 hA
  exact ⟨hC1, by linarith⟩

/-! ### 2. Inductive sequence on shrinking strips -/

private noncomputable def newtonR (r p : ℝ) (j : ℕ) : ℝ :=
  r + r * newtonTau p ^ j

private noncomputable def newtonT (r p : ℝ) (j : ℕ) : ℝ :=
  (newtonR r p j - newtonR r p (j + 1)) / 4

private lemma newtonR_zero (r p : ℝ) : newtonR r p 0 = 2 * r := by
  simp [newtonR]; ring

private lemma newtonR_succ (r p : ℝ) (j : ℕ) :
    newtonR r p (j + 1) = newtonR r p j - 4 * newtonT r p j := by
  simp [newtonT]; ring

private lemma newtonR_gt {r : ℝ} (hr0 : 0 < r) (p : ℝ) (j : ℕ) : r < newtonR r p j := by
  have hτ : 0 < newtonTau p ^ j := pow_pos (newtonTau_pos p) j
  dsimp only [newtonR]
  nlinarith

private lemma newtonR_le {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    newtonR r p j ≤ 2 * r := by
  have hτ1 : newtonTau p ^ j ≤ 1 :=
    pow_le_one₀ (newtonTau_pos p).le (newtonTau_lt_one hp0 hp1).le
  dsimp only [newtonR]
  nlinarith

private lemma newtonT_eq (r p : ℝ) (j : ℕ) :
    newtonT r p j = r * ((1 - newtonTau p) / 4) * newtonTau p ^ j := by
  dsimp only [newtonT, newtonR]
  rw [pow_succ']
  ring

private lemma newtonT_pos {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    0 < newtonT r p j := by
  rw [newtonT_eq]
  have h1 : 0 < 1 - newtonTau p := sub_pos.mpr (newtonTau_lt_one hp0 hp1)
  have h2 : 0 < newtonTau p ^ j := pow_pos (newtonTau_pos p) j
  positivity

private lemma newtonT_le_r {r p : ℝ} (hr0 : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    newtonT r p j ≤ r := by
  rw [newtonT_eq]
  have hτ0 : 0 ≤ newtonTau p := (newtonTau_pos p).le
  have hτ1 : newtonTau p ≤ 1 := (newtonTau_lt_one hp0 hp1).le
  have hpow : newtonTau p ^ j ≤ 1 := pow_le_one₀ hτ0 hτ1
  have hfrac : (1 - newtonTau p) / 4 ≤ 1 := by linarith
  have hfrac0 : 0 ≤ (1 - newtonTau p) / 4 := by linarith
  calc r * ((1 - newtonTau p) / 4) * newtonTau p ^ j
      ≤ r * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfrac hr0.le) hpow
          (pow_nonneg hτ0 j) (mul_nonneg hr0.le zero_le_one)
    _ = r := by ring

private lemma newtonB1_mul_newtonT_rpow {p D A r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r)
    (j : ℕ) :
    newtonB1 p D A * (newtonT r p j) ^ (-cohomologyExp p) =
      newtonC1 p D A * r ^ (-cohomologyExp p) * Real.sqrt 2 ^ j := by
  set β := cohomologyExp p
  have hτ0 : 0 < newtonTau p := newtonTau_pos p
  have h1τ : 0 < 1 - newtonTau p := sub_pos.mpr (newtonTau_lt_one hp0 hp1)
  have hfrac0 : 0 < (1 - newtonTau p) / 4 := by positivity
  have hpow0 : 0 < newtonTau p ^ j := pow_pos hτ0 j
  have hmul1 : (r * ((1 - newtonTau p) / 4) * newtonTau p ^ j) ^ (-β) =
      (r * ((1 - newtonTau p) / 4)) ^ (-β) * (newtonTau p ^ j) ^ (-β) :=
    Real.mul_rpow (by positivity) hpow0.le
  have hmul2 : (r * ((1 - newtonTau p) / 4)) ^ (-β) =
      r ^ (-β) * ((1 - newtonTau p) / 4) ^ (-β) :=
    Real.mul_rpow hr0.le hfrac0.le
  have hinv_rpow : ((1 - newtonTau p) / 4) ^ (-β) = (4 / (1 - newtonTau p)) ^ β := by
    rw [Real.rpow_neg hfrac0.le, ← Real.inv_rpow hfrac0.le, inv_div]
  have hpow_rpow : (newtonTau p ^ j) ^ (-β) = Real.sqrt 2 ^ j := by
    rw [← Real.rpow_natCast (newtonTau p) j, ← Real.rpow_mul hτ0.le, mul_comm (j : ℝ),
      Real.rpow_mul hτ0.le, newtonTau_rpow_neg_beta hp0 hp1, Real.rpow_natCast]
  rw [newtonT_eq, hmul1, hmul2, hinv_rpow, hpow_rpow, newtonC1_def]
  ring

private lemma j_le_two_pow_sub_one : ∀ j : ℕ, j ≤ 2 ^ j - 1
  | 0 => by norm_num
  | j + 1 => by
      have ih := j_le_two_pow_sub_one j
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [pow_succ']
      omega

private structure NewtonIter (p D A ω r : ℝ) (f : ℂ → ℂ) (j : ℕ) where
  u : ℂ → ℂ
  mem : MemStripAlg (newtonR r p j) u
  deriv_mem : MemStripAlg (newtonR r p j) (deriv u)
  real : IsRealOnCircleC u
  avg : stripAvg u = 0
  norm_bd : stripNorm (newtonR r p j) u + stripNorm (newtonR r p j) (deriv u) ≤
    (2 - 2 * (2⁻¹ : ℝ) ^ j) * Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) *
      stripNorm (2 * r) f
  res_bd : stripNorm (newtonR r p j) (fun ζ ↦ secondDiff ω u ζ - f (ζ + u ζ)) ≤
    stripNorm (2 * r) f ^ (2 ^ j) *
      Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p) *
        ((2 : ℝ) ^ j - Real.sqrt 2 ^ j))

private noncomputable def newtonZeroIter {p D A ω r : ℝ} (f : ℂ → ℂ) (hr0 : 0 < r) :
    NewtonIter p D A ω r f 0 where
  u := 0
  mem := MemStripAlg.zero (newtonR r p 0)
  deriv_mem := by simpa using MemStripAlg.zero (newtonR r p 0)
  real := IsRealOnCircleC.zero
  avg := stripAvg_zero
  norm_bd := by simp
  res_bd := by
    have hr2 : 0 < 2 * r := by linarith
    have heq : (fun ζ : ℂ ↦ secondDiff ω 0 ζ - f (ζ + (0 : ℂ → ℂ) ζ)) = fun ζ ↦ -f ζ := by
      ext ζ; simp [secondDiff_apply]
    rw [newtonR_zero, heq, stripNorm_neg]
    simp

private lemma smallness_consequences {p D A r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A)
    (hr0 : 0 < r) (hr8 : r ≤ 1 / 8) {f : ℂ → ℂ} (hf : MemStripAlg (4 * r) f)
    (hf_small : stripNorm (4 * r) f ≤
      (r / 16) * Real.exp (-newtonC0 p D A * r ^ (-cohomologyExp p))) :
    stripNorm (2 * r) f ≤ stripNorm (4 * r) f ∧
      stripNorm (4 * r) f ≤ 1 ∧
      2 * Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) * stripNorm (4 * r) f ≤ r / 8 ∧
      Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p)) * stripNorm (2 * r) f ≤ 1 / 2 := by
  set β := cohomologyExp p
  set C1 := newtonC1 p D A
  set C0 := newtonC0 p D A
  have hC1_pos : 0 < C1 := newtonC1_pos (D := D) hp0 hp1 hA
  have hC0_gt : C1 < C0 := (analyticNewton_constants (D := D) hp0 hp1 hA).2
  have hC0_pos : 0 < C0 := hC1_pos.trans hC0_gt
  have hrp_pos : 0 < r ^ (-β) := Real.rpow_pos_of_pos hr0 (-β)
  have hf_mono : stripNorm (2 * r) f ≤ stripNorm (4 * r) f := stripNorm_mono (by linarith) hf
  have hexp_le1 : Real.exp (-C0 * r ^ (-β)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hf_le1 : stripNorm (4 * r) f ≤ 1 := by
    have h1 : (r / 16) * Real.exp (-C0 * r ^ (-β)) ≤ r / 16 :=
      mul_le_of_le_one_right (by positivity) hexp_le1
    linarith
  have h2C1 : 2 * Real.exp (C1 * r ^ (-β)) * stripNorm (4 * r) f ≤ r / 8 := by
    have h1 : 2 * Real.exp (C1 * r ^ (-β)) * stripNorm (4 * r) f ≤
        2 * Real.exp (C1 * r ^ (-β)) * ((r / 16) * Real.exp (-C0 * r ^ (-β))) :=
      mul_le_mul_of_nonneg_left hf_small (by positivity)
    have hmul : 2 * Real.exp (C1 * r ^ (-β)) * ((r / 16) * Real.exp (-C0 * r ^ (-β))) =
        (r / 8) * Real.exp (-(C0 - C1) * r ^ (-β)) := by
      calc 2 * Real.exp (C1 * r ^ (-β)) * ((r / 16) * Real.exp (-C0 * r ^ (-β)))
          = (r / 8) * (Real.exp (C1 * r ^ (-β)) * Real.exp (-C0 * r ^ (-β))) := by ring
        _ = (r / 8) * Real.exp (-(C0 - C1) * r ^ (-β)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hexp_sub : Real.exp (-(C0 - C1) * r ^ (-β)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : (r / 8) * Real.exp (-(C0 - C1) * r ^ (-β)) ≤ r / 8 :=
      mul_le_of_le_one_right (by positivity) hexp_sub
    linarith
  have hhalf : Real.exp ((C0 / 2) * r ^ (-β)) * stripNorm (2 * r) f ≤ 1 / 2 := by
    have h1 : Real.exp ((C0 / 2) * r ^ (-β)) * stripNorm (2 * r) f ≤
        Real.exp ((C0 / 2) * r ^ (-β)) * ((r / 16) * Real.exp (-C0 * r ^ (-β))) :=
      mul_le_mul_of_nonneg_left (hf_mono.trans hf_small) (Real.exp_nonneg _)
    have hmul : Real.exp ((C0 / 2) * r ^ (-β)) * ((r / 16) * Real.exp (-C0 * r ^ (-β))) =
        (r / 16) * Real.exp (-(C0 / 2) * r ^ (-β)) := by
      rw [mul_left_comm _ (r / 16), ← Real.exp_add]
      congr 2; ring
    have hexp_half : Real.exp (-(C0 / 2) * r ^ (-β)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : (r / 16) * Real.exp (-(C0 / 2) * r ^ (-β)) ≤ r / 16 :=
      mul_le_of_le_one_right (by positivity) hexp_half
    linarith
  exact ⟨hf_mono, hf_le1, h2C1, hhalf⟩

private lemma newtonStep_corr_contract {p D A r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A)
    (hr0 : 0 < r) {f : ℂ → ℂ}
    (hm_half : Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p)) *
      stripNorm (2 * r) f ≤ 1 / 2)
    (j : ℕ) {nE : ℝ}
    (hnE : nE ≤ stripNorm (2 * r) f ^ (2 ^ j) *
      Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p) *
        ((2 : ℝ) ^ j - Real.sqrt 2 ^ j))) :
    Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p) * Real.sqrt 2 ^ j) * nE ≤
      (2⁻¹ : ℝ) ^ j * (Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) *
        stripNorm (2 * r) f) := by
  set β := cohomologyExp p
  set C1 := newtonC1 p D A
  set C0 := newtonC0 p D A
  set s2 := Real.sqrt 2
  set F := stripNorm (2 * r) f
  have hs2_ge : 1 ≤ s2 := sqrt_two_gt_one.le
  have hs2j_ge : 1 ≤ s2 ^ j := one_le_pow₀ hs2_ge
  have hC_le : C1 ≤ C0 / 2 := (newtonC1_lt_half_newtonC0 (D := D) hp0 hp1 hA).le
  have hrp_nonneg : 0 ≤ r ^ (-β) := (Real.rpow_pos_of_pos hr0 (-β)).le
  have hpow2_ge1 : 1 ≤ (2 ^ j : ℕ) := Nat.one_le_two_pow
  have hexp_le : C1 * r ^ (-β) * s2 ^ j + (C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j) ≤
      C1 * r ^ (-β) + (C0 / 2) * r ^ (-β) * (((2 ^ j - 1 : ℕ) : ℝ)) := by
    have hcast : ((2 ^ j - 1 : ℕ) : ℝ) = (2 : ℝ) ^ j - 1 := by
      rw [Nat.cast_sub hpow2_ge1]; norm_num
    rw [hcast]
    have hdiff : 0 ≤ ((C0 / 2) - C1) * (s2 ^ j - 1) * r ^ (-β) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hC_le) (sub_nonneg.mpr hs2j_ge)) hrp_nonneg
    linarith
  have hF_pow : F ^ (2 ^ j) = F * F ^ (2 ^ j - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpow2_ge1, pow_succ']
  have hM_nonneg : 0 ≤ Real.exp ((C0 / 2) * r ^ (-β)) * F :=
    mul_nonneg (Real.exp_nonneg _) (stripNorm_nonneg _ _)
  have hM_pow : (Real.exp ((C0 / 2) * r ^ (-β)) * F) ^ (2 ^ j - 1) ≤ (2⁻¹ : ℝ) ^ j := by
    have h1 : (Real.exp ((C0 / 2) * r ^ (-β)) * F) ^ (2 ^ j - 1) ≤ (2⁻¹ : ℝ) ^ (2 ^ j - 1) := by
      simpa only [one_div] using pow_le_pow_left₀ hM_nonneg hm_half (2 ^ j - 1)
    have h2 : (2⁻¹ : ℝ) ^ (2 ^ j - 1) ≤ (2⁻¹ : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (j_le_two_pow_sub_one j)
    exact h1.trans h2
  calc Real.exp (C1 * r ^ (-β) * s2 ^ j) * nE
      ≤ Real.exp (C1 * r ^ (-β) * s2 ^ j) *
          (F ^ (2 ^ j) * Real.exp ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j))) :=
        mul_le_mul_of_nonneg_left hnE (Real.exp_nonneg _)
    _ = F ^ (2 ^ j) *
          Real.exp (C1 * r ^ (-β) * s2 ^ j + (C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j)) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ ≤ F ^ (2 ^ j) *
          Real.exp (C1 * r ^ (-β) + (C0 / 2) * r ^ (-β) * (((2 ^ j - 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
          (pow_nonneg (stripNorm_nonneg _ _) _)
    _ = (Real.exp (C1 * r ^ (-β)) * F) *
          (Real.exp ((C0 / 2) * r ^ (-β)) * F) ^ (2 ^ j - 1) := by
        rw [hF_pow, Real.exp_add, mul_pow, ← Real.exp_nat_mul]
        ring_nf
    _ ≤ (Real.exp (C1 * r ^ (-β)) * F) * (2⁻¹ : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left hM_pow (mul_nonneg (Real.exp_nonneg _) (stripNorm_nonneg _ _))
    _ = (2⁻¹ : ℝ) ^ j * (Real.exp (C1 * r ^ (-β)) * F) := by ring

private lemma newtonStep_res_quad {p D A r : ℝ} (f : ℂ → ℂ) (j : ℕ) {nE : ℝ}
    (hnE_nonneg : 0 ≤ nE)
    (hnE : nE ≤ stripNorm (2 * r) f ^ (2 ^ j) *
      Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p) *
        ((2 : ℝ) ^ j - Real.sqrt 2 ^ j))) :
    Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p) * Real.sqrt 2 ^ j) * nE ^ 2 ≤
      stripNorm (2 * r) f ^ (2 ^ (j + 1)) *
        Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p) *
          ((2 : ℝ) ^ (j + 1) - Real.sqrt 2 ^ (j + 1))) := by
  set β := cohomologyExp p
  set C1 := newtonC1 p D A
  set C0 := newtonC0 p D A
  set s2 := Real.sqrt 2
  set F := stripNorm (2 * r) f
  have hnE2 :
      nE ^ 2 ≤ (F ^ (2 ^ j) * Real.exp ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j))) ^ 2 :=
    pow_le_pow_left₀ hnE_nonneg hnE 2
  have hexp_eq :
      C1 * r ^ (-β) * s2 ^ j + 2 * ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j)) =
        (C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ (j + 1) - s2 ^ (j + 1)) := by
    dsimp only [C1]
    rw [newtonC1_eq_half_newtonC0_mul p D A, pow_succ' (2 : ℝ) j, pow_succ' s2 j]
    ring
  have hpow_eq : (F ^ (2 ^ j)) ^ 2 = F ^ (2 ^ (j + 1)) := by
    rw [← pow_mul, pow_succ]
  calc Real.exp (C1 * r ^ (-β) * s2 ^ j) * nE ^ 2
      ≤ Real.exp (C1 * r ^ (-β) * s2 ^ j) *
          (F ^ (2 ^ j) * Real.exp ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j))) ^ 2 :=
        mul_le_mul_of_nonneg_left hnE2 (Real.exp_nonneg _)
    _ = (F ^ (2 ^ j)) ^ 2 * (Real.exp (C1 * r ^ (-β) * s2 ^ j) *
          Real.exp (2 * ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j)))) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        push_cast
        ring_nf
    _ = F ^ (2 ^ (j + 1)) * Real.exp
          (C1 * r ^ (-β) * s2 ^ j + 2 * ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j))) := by
        rw [hpow_eq, ← Real.exp_add]
    _ = F ^ (2 ^ (j + 1)) *
          Real.exp ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ (j + 1) - s2 ^ (j + 1))) := by
        rw [hexp_eq]

private lemma newtonStep_exists_update {p D A ω r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hD : 0 < D) (hA : 0 < A) (hω : StretchedDivisorBound ω p D A) (hr0 : 0 < r)
    (hr8 : r ≤ 1 / 8) {f : ℂ → ℂ} (hf : MemStripAlg (4 * r) f) (hf_real : IsRealOnCircleC f)
    (hf_avg : stripAvg f = 0)
    (hf_small : stripNorm (4 * r) f ≤
      (r / 16) * Real.exp (-newtonC0 p D A * r ^ (-cohomologyExp p)))
    (j : ℕ) (s : NewtonIter p D A ω r f j) :
    ∃ v : ℂ → ℂ,
      MemStripAlg (newtonR r p j - 2 * newtonT r p j) v ∧
      MemStripAlg (newtonR r p j - 3 * newtonT r p j) (deriv v) ∧
      stripAvg v = 0 ∧
      IsRealOnCircleC v ∧
      stripNorm (newtonR r p j - 2 * newtonT r p j) v +
        stripNorm (newtonR r p j - 3 * newtonT r p j) (deriv v) ≤
          (2⁻¹ : ℝ) ^ j * (Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) *
            stripNorm (2 * r) f) ∧
      MemStripAlg (newtonR r p (j + 1))
        (fun ζ ↦ secondDiff ω (fun ξ ↦ s.u ξ + v ξ) ζ - f (ζ + (s.u ζ + v ζ))) ∧
      stripNorm (newtonR r p (j + 1))
        (fun ζ ↦ secondDiff ω (fun ξ ↦ s.u ξ + v ξ) ζ - f (ζ + (s.u ζ + v ζ))) ≤
          stripNorm (2 * r) f ^ (2 ^ (j + 1)) *
            Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p) *
              ((2 : ℝ) ^ (j + 1) - Real.sqrt 2 ^ (j + 1))) := by
  set R := newtonR r p j
  set t := newtonT r p j
  set R' := newtonR r p (j + 1)
  have hR'_eq : R' = R - 4 * t := newtonR_succ r p j
  have hR_gt : r < R := newtonR_gt hr0 p j
  have hR_le : R ≤ 2 * r := newtonR_le hr0 hp0 hp1 j
  have ht_pos : 0 < t := newtonT_pos hr0 hp0 hp1 j
  have ht_le_r : t ≤ r := newtonT_le_r hr0 hp0 hp1 j
  have ht_le_1 : t ≤ 1 := ht_le_r.trans (hr8.trans (by norm_num))
  have hR'_gt : r < R' := newtonR_gt hr0 p (j + 1)
  have htR : r ≤ R - 4 * t := hR'_eq ▸ hR'_gt.le
  obtain ⟨_hf_mono, hf_norm1, h2C1, hm_half⟩ :=
    smallness_consequences hp0 hp1 hA hr0 hr8 hf hf_small
  set K : ℝ := Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) * stripNorm (2 * r) f
  have hK_bd : 2 * K ≤ r / 8 := by
    have hK_le : K ≤ Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) * stripNorm (4 * r) f :=
      mul_le_mul_of_nonneg_left _hf_mono (Real.exp_nonneg _)
    linarith
  have hnorm_sum_bd : stripNorm R s.u + stripNorm R (deriv s.u) ≤ r / 8 := by
    have h2 : (2 - 2 * (2⁻¹ : ℝ) ^ j) ≤ 2 := by
      have hpow : 0 ≤ (2⁻¹ : ℝ) ^ j := by positivity
      linarith
    have hK0 : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) (stripNorm_nonneg _ _)
    have hsn : stripNorm R s.u + stripNorm R (deriv s.u) ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * K := by
      dsimp only [R, K]
      rw [← mul_assoc]
      exact s.norm_bd
    calc stripNorm R s.u + stripNorm R (deriv s.u)
        ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * K := hsn
      _ ≤ 2 * K := mul_le_mul_of_nonneg_right h2 hK0
      _ ≤ r / 8 := hK_bd
  have hu_norm : stripNorm R s.u ≤ r / 2 := by
    have hd0 : 0 ≤ stripNorm R (deriv s.u) := stripNorm_nonneg _ _
    linarith
  have hdu_norm : stripNorm R (deriv s.u) ≤ 1 / 4 := by
    have hu0 : 0 ≤ stripNorm R s.u := stripNorm_nonneg _ _
    linarith
  obtain ⟨v, _w, _hw_alg, hv_alg, hdv_alg, hv_avg, _hw_real, hv_real, _hvw_eq, _hlin_def,
    _hw_norm, _hv_norm, _hdv_norm, hv_b1, hv_quad_imp⟩ :=
    newtonOneStepCorrection hp0 hp1 hD hA hω hr0 hR_gt hR_le ht_pos ht_le_r ht_le_1
      htR hf hf_real hf_avg hf_norm1 s.mem s.real s.avg hu_norm s.deriv_mem hdu_norm
  have hexp_b1 : newtonB1 p D A * t ^ (-cohomologyExp p) =
      newtonC1 p D A * r ^ (-cohomologyExp p) * Real.sqrt 2 ^ j :=
    newtonB1_mul_newtonT_rpow hp0 hp1 hr0 j
  have hc_step : stripNorm (R - 2 * t) v + stripNorm (R - 3 * t) (deriv v) ≤ (2⁻¹ : ℝ) ^ j * K := by
    have h1 := hv_b1
    rw [hexp_b1] at h1
    exact h1.trans (newtonStep_corr_contract (D := D) hp0 hp1 hA hr0 hm_half j s.res_bd)
  have hv_small : stripNorm (R - 2 * t) v ≤ r / 2 := by
    have hdv0 : 0 ≤ stripNorm (R - 3 * t) (deriv v) := stripNorm_nonneg _ _
    have hpow : (2⁻¹ : ℝ) ^ j ≤ (1 : ℝ) := pow_le_one₀ (by norm_num) (by norm_num)
    have hK0 : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) (stripNorm_nonneg _ _)
    have hle : (2⁻¹ : ℝ) ^ j * K ≤ 1 * K := mul_le_mul_of_nonneg_right hpow hK0
    linarith
  obtain ⟨hres_alg, _hquad_id, hquad_bd⟩ := hv_quad_imp hv_small
  have hres_alg' : MemStripAlg R'
      (fun ζ ↦ secondDiff ω (fun ξ ↦ s.u ξ + v ξ) ζ - f (ζ + (s.u ζ + v ζ))) := by
    rw [hR'_eq]
    simpa [add_assoc] using hres_alg
  have hres_bd' : stripNorm R'
      (fun ζ ↦ secondDiff ω (fun ξ ↦ s.u ξ + v ξ) ζ - f (ζ + (s.u ζ + v ζ))) ≤
        stripNorm (2 * r) f ^ (2 ^ (j + 1)) *
          Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p) *
            ((2 : ℝ) ^ (j + 1) - Real.sqrt 2 ^ (j + 1))) := by
    have h1 : stripNorm R'
        (fun ζ ↦ secondDiff ω (fun ξ ↦ s.u ξ + v ξ) ζ - f (ζ + (s.u ζ + v ζ))) ≤
        Real.exp (newtonB1 p D A * t ^ (-cohomologyExp p)) *
          (stripNorm R (fun ζ ↦ secondDiff ω s.u ζ - f (ζ + s.u ζ))) ^ 2 := by
      rw [hR'_eq]
      simpa [add_assoc] using hquad_bd
    rw [hexp_b1] at h1
    exact h1.trans (newtonStep_res_quad f j (stripNorm_nonneg _ _) s.res_bd)
  exact ⟨v, hv_alg, hdv_alg, hv_avg, hv_real, hc_step, hres_alg', hres_bd'⟩

private noncomputable def newtonNextIter {p D A ω r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hD : 0 < D) (hA : 0 < A) (hω : StretchedDivisorBound ω p D A) (hr0 : 0 < r)
    (hr8 : r ≤ 1 / 8) {f : ℂ → ℂ} (hf : MemStripAlg (4 * r) f) (hf_real : IsRealOnCircleC f)
    (hf_avg : stripAvg f = 0)
    (hf_small : stripNorm (4 * r) f ≤
      (r / 16) * Real.exp (-newtonC0 p D A * r ^ (-cohomologyExp p)))
    (j : ℕ) (s : NewtonIter p D A ω r f j) :
    NewtonIter p D A ω r f (j + 1) :=
  let hex := newtonStep_exists_update hp0 hp1 hD hA hω hr0 hr8 hf hf_real hf_avg hf_small j s
  let v : ℂ → ℂ := Classical.choose hex
  let hv_spec := Classical.choose_spec hex
  { u := fun ζ ↦ s.u ζ + v ζ
    mem := by
      rw [newtonR_succ]
      exact (s.mem.mono (by linarith [newtonT_pos hr0 hp0 hp1 j])).add
        (hv_spec.1.mono (by linarith [newtonT_pos hr0 hp0 hp1 j]))
    deriv_mem := by
      have h1 : MemStripAlg (newtonR r p j - 3 * newtonT r p j)
          (deriv (fun ζ ↦ s.u ζ + v ζ)) := by
        simpa [show newtonR r p j - 2 * newtonT r p j - newtonT r p j =
          newtonR r p j - 3 * newtonT r p j by ring] using
          ((s.mem.mono (by linarith [newtonT_pos hr0 hp0 hp1 j])).add hv_spec.1).deriv
            (newtonT_pos hr0 hp0 hp1 j)
      rw [newtonR_succ]
      exact h1.mono (by linarith [newtonT_pos hr0 hp0 hp1 j])
    real := s.real.add hv_spec.2.2.2.1
    avg := by
      have hR'0 : 0 < newtonR r p (j + 1) := hr0.trans (newtonR_gt hr0 p (j + 1))
      rw [stripAvg_add hR'0
          (s.mem.mono (by rw [newtonR_succ]; linarith [newtonT_pos hr0 hp0 hp1 j]))
          (hv_spec.1.mono (by rw [newtonR_succ]; linarith [newtonT_pos hr0 hp0 hp1 j])),
        s.avg, hv_spec.2.2.1, add_zero]
    norm_bd := by
      set R := newtonR r p j
      set t := newtonT r p j
      set R' := newtonR r p (j + 1)
      have hR'_eq : R' = R - 4 * t := newtonR_succ r p j
      have ht_pos : 0 < t := newtonT_pos hr0 hp0 hp1 j
      set K : ℝ := Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) * stripNorm (2 * r) f
      have hnorm_u' : stripNorm R' (fun ζ ↦ s.u ζ + v ζ) ≤
          stripNorm R s.u + stripNorm (R - 2 * t) v := by
        have h1 : stripNorm R' (fun ζ ↦ s.u ζ + v ζ) ≤ stripNorm R' s.u + stripNorm R' v :=
          stripNorm_add_le (s.mem.mono (by rw [hR'_eq]; linarith))
            (hv_spec.1.mono (by rw [hR'_eq]; linarith))
        have h2 : stripNorm R' s.u ≤ stripNorm R s.u :=
          stripNorm_mono (by rw [hR'_eq]; linarith) s.mem
        have h3 : stripNorm R' v ≤ stripNorm (R - 2 * t) v :=
          stripNorm_mono (by rw [hR'_eq]; linarith) hv_spec.1
        linarith
      have hnorm_du' : stripNorm R' (deriv (fun ζ ↦ s.u ζ + v ζ)) ≤
          stripNorm R (deriv s.u) + stripNorm (R - 3 * t) (deriv v) := by
        have hcongr : stripNorm R' (deriv (fun ζ ↦ s.u ζ + v ζ)) =
            stripNorm R' (fun ζ ↦ deriv s.u ζ + deriv v ζ) := by
          refine stripNorm_congr fun ζ hζ ↦ ?_
          have hζ_R : ζ ∈ stripC R := stripC_mono (by rw [hR'_eq]; linarith) hζ
          have hζ_2t : ζ ∈ stripC (R - 2 * t) := stripC_mono (by rw [hR'_eq]; linarith) hζ
          exact deriv_add (s.mem.differentiableAt hζ_R) (hv_spec.1.differentiableAt hζ_2t)
        have h1 : stripNorm R' (fun ζ ↦ deriv s.u ζ + deriv v ζ) ≤
            stripNorm R' (deriv s.u) + stripNorm R' (deriv v) :=
          stripNorm_add_le (s.deriv_mem.mono (by rw [hR'_eq]; linarith))
            (hv_spec.2.1.mono (by rw [hR'_eq]; linarith))
        have h2 : stripNorm R' (deriv s.u) ≤ stripNorm R (deriv s.u) :=
          stripNorm_mono (by rw [hR'_eq]; linarith) s.deriv_mem
        have h3 : stripNorm R' (deriv v) ≤ stripNorm (R - 3 * t) (deriv v) :=
          stripNorm_mono (by rw [hR'_eq]; linarith) hv_spec.2.1
        linarith
      have hcoeff : (2 - 2 * (2⁻¹ : ℝ) ^ j) * K + (2⁻¹ : ℝ) ^ j * K =
          (2 - 2 * (2⁻¹ : ℝ) ^ (j + 1)) * K := by
        rw [pow_succ']
        ring
      have hsn : stripNorm R s.u + stripNorm R (deriv s.u) ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * K := by
        dsimp only [R, K]
        rw [← mul_assoc]
        exact s.norm_bd
      have hc : stripNorm (R - 2 * t) v + stripNorm (R - 3 * t) (deriv v) ≤
          (2⁻¹ : ℝ) ^ j * K := hv_spec.2.2.2.2.1
      have htot : stripNorm R' (fun ζ ↦ s.u ζ + v ζ) +
          stripNorm R' (deriv (fun ζ ↦ s.u ζ + v ζ)) ≤
          (2 - 2 * (2⁻¹ : ℝ) ^ (j + 1)) * Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) *
            stripNorm (2 * r) f := by
        dsimp only [K] at hcoeff hsn hc
        rw [mul_assoc]
        linarith
      exact htot
    res_bd := hv_spec.2.2.2.2.2.2 }

private lemma newtonNextIter_diff {p D A ω r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hD : 0 < D) (hA : 0 < A) (hω : StretchedDivisorBound ω p D A) (hr0 : 0 < r)
    (hr8 : r ≤ 1 / 8) {f : ℂ → ℂ} (hf : MemStripAlg (4 * r) f) (hf_real : IsRealOnCircleC f)
    (hf_avg : stripAvg f = 0)
    (hf_small : stripNorm (4 * r) f ≤
      (r / 16) * Real.exp (-newtonC0 p D A * r ^ (-cohomologyExp p)))
    (j : ℕ) (s : NewtonIter p D A ω r f j) :
    let s' := newtonNextIter hp0 hp1 hD hA hω hr0 hr8 hf hf_real hf_avg hf_small j s
    MemStripAlg (newtonR r p j - 2 * newtonT r p j) (fun ζ ↦ s'.u ζ - s.u ζ) ∧
    MemStripAlg (newtonR r p j - 3 * newtonT r p j) (deriv (fun ζ ↦ s'.u ζ - s.u ζ)) ∧
    stripNorm (newtonR r p j - 2 * newtonT r p j) (fun ζ ↦ s'.u ζ - s.u ζ) +
      stripNorm (newtonR r p j - 3 * newtonT r p j) (deriv (fun ζ ↦ s'.u ζ - s.u ζ)) ≤
        (2⁻¹ : ℝ) ^ j * (Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) *
          stripNorm (2 * r) f) := by
  let hex := newtonStep_exists_update hp0 hp1 hD hA hω hr0 hr8 hf hf_real hf_avg hf_small j s
  let v : ℂ → ℂ := Classical.choose hex
  have hv_spec := Classical.choose_spec hex
  have hdiff_eq :
      (fun ζ ↦ (newtonNextIter hp0 hp1 hD hA hω hr0 hr8 hf hf_real hf_avg hf_small j s).u ζ -
        s.u ζ) = v := by
    ext ζ
    dsimp only [newtonNextIter, v, hex]
    ring
  dsimp only
  rw [hdiff_eq]
  exact ⟨hv_spec.1, hv_spec.2.1, hv_spec.2.2.2.2.1⟩

/-! ### 3. Cauchy convergence in `StripAlg r` and Proposition 3.2 -/

private lemma residual_tendsto_zero {p D A r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hA : 0 < A)
    (hr0 : 0 < r) {f : ℂ → ℂ}
    (hm_half : Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p)) *
      stripNorm (2 * r) f ≤ 1 / 2) :
    Tendsto (fun j : ℕ ↦ stripNorm (2 * r) f ^ (2 ^ j) *
      Real.exp ((newtonC0 p D A / 2) * r ^ (-cohomologyExp p) *
        ((2 : ℝ) ^ j - Real.sqrt 2 ^ j))) atTop (𝓝 0) := by
  set β := cohomologyExp p
  set C0 := newtonC0 p D A
  set s2 := Real.sqrt 2
  set F := stripNorm (2 * r) f
  have hC1_pos : 0 < newtonC1 p D A := newtonC1_pos (D := D) hp0 hp1 hA
  have hC0_pos : 0 < C0 := hC1_pos.trans (analyticNewton_constants (D := D) hp0 hp1 hA).2
  have hrp_pos : 0 < r ^ (-β) := Real.rpow_pos_of_pos hr0 (-β)
  have h_le : ∀ j : ℕ,
      F ^ (2 ^ j) * Real.exp ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j)) ≤
        (2⁻¹ : ℝ) ^ j := fun j ↦ by
    have hsplit : F ^ (2 ^ j) * Real.exp ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j)) =
        (Real.exp ((C0 / 2) * r ^ (-β)) * F) ^ (2 ^ j) *
          Real.exp (-((C0 / 2) * r ^ (-β) * s2 ^ j)) := by
      calc F ^ (2 ^ j) * Real.exp ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j))
          = F ^ (2 ^ j) * (Real.exp ((C0 / 2) * r ^ (-β) * (2 : ℝ) ^ j) *
              Real.exp (-((C0 / 2) * r ^ (-β) * s2 ^ j))) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = (Real.exp ((C0 / 2) * r ^ (-β)) * F) ^ (2 ^ j) *
              Real.exp (-((C0 / 2) * r ^ (-β) * s2 ^ j)) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            push_cast
            rw [mul_comm ((2 : ℝ) ^ j)]
            ring
    have hexp_le1 : Real.exp (-((C0 / 2) * r ^ (-β) * s2 ^ j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hs2j : 0 ≤ s2 ^ j := pow_nonneg (Real.sqrt_nonneg 2) j
        have hpos : 0 ≤ (C0 / 2) * r ^ (-β) * s2 ^ j :=
          mul_nonneg (mul_nonneg (half_pos hC0_pos).le hrp_pos.le) hs2j
        linarith)
    have hM_nonneg : 0 ≤ Real.exp ((C0 / 2) * r ^ (-β)) * F :=
      mul_nonneg (Real.exp_nonneg _) (stripNorm_nonneg _ _)
    have hM_pow : (Real.exp ((C0 / 2) * r ^ (-β)) * F) ^ (2 ^ j) ≤ (2⁻¹ : ℝ) ^ (2 ^ j) := by
      simpa only [one_div] using pow_le_pow_left₀ hM_nonneg hm_half (2 ^ j)
    have hj_le : j ≤ 2 ^ j := (j_le_two_pow_sub_one j).trans (Nat.sub_le _ _)
    have h2_pow : (2⁻¹ : ℝ) ^ (2 ^ j) ≤ (2⁻¹ : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_le
    rw [hsplit]
    calc (Real.exp ((C0 / 2) * r ^ (-β)) * F) ^ (2 ^ j) *
            Real.exp (-((C0 / 2) * r ^ (-β) * s2 ^ j))
        ≤ (Real.exp ((C0 / 2) * r ^ (-β)) * F) ^ (2 ^ j) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (pow_nonneg hM_nonneg _)
      _ ≤ (2⁻¹ : ℝ) ^ j := by linarith [hM_pow, h2_pow]
  have hnonneg : ∀ j : ℕ, 0 ≤ F ^ (2 ^ j) *
      Real.exp ((C0 / 2) * r ^ (-β) * ((2 : ℝ) ^ j - s2 ^ j)) := fun j ↦
    mul_nonneg (pow_nonneg (stripNorm_nonneg _ _) _) (Real.exp_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) hnonneg h_le

private lemma tendstoUniformlyOn_stripAlg {r : ℝ} {U : ℕ → StripAlg r} {Ulim : StripAlg r}
    (hU : Tendsto U atTop (𝓝 Ulim)) :
    TendstoUniformlyOn (fun n z ↦ (U n : ℂ → ℂ) z) (Ulim : ℂ → ℂ) atTop (stripC r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at hU
  obtain ⟨N, hN⟩ := hU ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn z hz ↦ ?_⟩
  have hdist : dist (U n) Ulim < ε := hN n hn
  rw [dist_eq_norm, StripAlg.norm_def] at hdist
  have hpt : ‖Ulim z - U n z‖ ≤ stripNorm r (U n - Ulim) := by
    rw [norm_sub_rev]
    exact norm_le_stripNorm (U n - Ulim).mem_alg hz
  rw [dist_eq_norm]
  exact hpt.trans_lt hdist

private lemma norm_comp_sub_comp_le {r : ℝ} (hr0 : 0 < r) {f u₁ u₂ : ℂ → ℂ}
    (hf : MemStripAlg (4 * r) f) (hu₁ : MemStripAlg r u₁) (hu₂ : MemStripAlg r u₂)
    (hu₁_bd : stripNorm r u₁ ≤ r / 8) (hu₂_bd : stripNorm r u₂ ≤ r / 8) {z : ℂ}
    (hz : z ∈ stripC r) :
    ‖f (z + u₁ z) - f (z + u₂ z)‖ ≤ r⁻¹ * stripNorm (4 * r) f * ‖u₁ z - u₂ z‖ := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      z + u₂ z + (s : ℂ) * (u₁ z - u₂ z) ∈ stripC (3 * r) := by
    intro s hs
    rw [mem_stripC_iff] at hz ⊢
    have h1 : ‖u₁ z‖ ≤ r / 8 := (norm_le_stripNorm hu₁ hz).trans hu₁_bd
    have h2 : ‖u₂ z‖ ≤ r / 8 := (norm_le_stripNorm hu₂ hz).trans hu₂_bd
    have him1 : |(u₁ z).im| ≤ r / 8 := (Complex.abs_im_le_norm (u₁ z)).trans h1
    have him2 : |(u₂ z).im| ≤ r / 8 := (Complex.abs_im_le_norm (u₂ z)).trans h2
    have him_eq : (z + u₂ z + (s : ℂ) * (u₁ z - u₂ z)).im =
        z.im + (1 - s) * (u₂ z).im + s * (u₁ z).im := by
      simp [Complex.mul_im]; ring
    rw [him_eq]
    have htri : |z.im + (1 - s) * (u₂ z).im + s * (u₁ z).im| ≤
        |z.im| + (1 - s) * |(u₂ z).im| + s * |(u₁ z).im| := by
      have ha := abs_add_le (z.im + (1 - s) * (u₂ z).im) (s * (u₁ z).im)
      have hb := abs_add_le z.im ((1 - s) * (u₂ z).im)
      rw [abs_mul s ((u₁ z).im), abs_of_nonneg hs.1] at ha
      rw [abs_mul (1 - s) ((u₂ z).im), abs_of_nonneg (show 0 ≤ 1 - s by linarith [hs.2])] at hb
      linarith
    have hc1 : (1 - s) * |(u₂ z).im| ≤ (1 - s) * (r / 8) :=
      mul_le_mul_of_nonneg_left him2 (by linarith [hs.2])
    have hc2 : s * |(u₁ z).im| ≤ s * (r / 8) :=
      mul_le_mul_of_nonneg_left him1 hs.1
    linarith
  let γ : ℝ → ℂ := fun s ↦ z + u₂ z + (s : ℂ) * (u₁ z - u₂ z)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (u₁ z - u₂ z) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * (u₁ z - u₂ z)) (u₁ z - u₂ z) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const (u₁ z - u₂ z)
    simpa [γ] using h1.const_add (z + u₂ z)
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ f (γ x)) (deriv f (γ s) * (u₁ z - u₂ z)) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hγs : γ s ∈ stripC (4 * r) := stripC_mono (by linarith) (hseg s hs)
    exact (hf.differentiableAt hγs).hasDerivAt.comp s (hγ_deriv s)
  have hdf_alg : MemStripAlg (3 * r) (deriv f) := by
    simpa [show 4 * r - r = 3 * r by ring] using hf.deriv hr0
  have hdf_norm : stripNorm (3 * r) (deriv f) ≤ r⁻¹ * stripNorm (4 * r) f := by
    simpa [show 4 * r - r = 3 * r by ring] using stripNorm_deriv_le hr0 hf
  have hγ_cont : Continuous γ :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hint : IntervalIntegrable (fun s : ℝ ↦ deriv f (γ s) * (u₁ z - u₂ z)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    have hc : ContinuousOn (fun s : ℝ ↦ deriv f (γ s)) (Set.Icc 0 1) :=
      hdf_alg.continuousOn.comp hγ_cont.continuousOn fun s hs ↦ hseg s hs
    exact hc.mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hγ1 : γ 1 = z + u₁ z := by simp [γ]
  have hγ0 : γ 0 = z + u₂ z := by simp [γ]
  rw [hγ1, hγ0] at hftc
  rw [← hftc]
  have hconst : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖deriv f (γ s) * (u₁ z - u₂ z)‖ ≤ r⁻¹ * stripNorm (4 * r) f * ‖u₁ z - u₂ z‖ := by
    intro s hs
    have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact Set.Ioc_subset_Icc_self hs
    have hd_bd : ‖deriv f (γ s)‖ ≤ r⁻¹ * stripNorm (4 * r) f :=
      (norm_le_stripNorm hdf_alg (hseg s hs_cc)).trans hdf_norm
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hd_bd (norm_nonneg _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hconst
  simpa using hle

/-- Analytic Newton existence theorem: assuming a
stretched-exponential small-divisor bound on $\omega$ with $0 < p < 1$, $D, A > 0$, there exist
constants $C_0 > C_1 > 0$ depending only on $p, D, A$ such that for every $0 < r \le 1/8$ and
every $1$-periodic real-analytic zero-average forcing $f \in \mathcal{A}_{4r}$ satisfying the
smallness condition $|f|_{4r} \le \frac{r}{16} \exp(-C_0 r^{-\beta})$, the scalar conjugacy
equation $\Delta_\omega u = f(\mathrm{Id} + u)$ has a real-analytic zero-average solution
$u \in \mathcal{A}_r$ with $u' \in \mathcal{A}_r$ and
$|u|_r + |u'|_r \le 2 \exp(C_1 r^{-\beta}) |f|_{4r} \le r / 8$. -/
theorem analyticNewton_existence {p D A : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < D)
    (hA : 0 < A) :
    ∃ C₀ C₁ : ℝ, 0 < C₁ ∧ C₁ < C₀ ∧
      ∀ (ω r : ℝ), StretchedDivisorBound ω p D A → 0 < r → r ≤ 1 / 8 →
        ∀ {f : ℂ → ℂ}, MemStripAlg (4 * r) f → IsRealOnCircleC f → stripAvg f = 0 →
          stripNorm (4 * r) f ≤ (r / 16) * Real.exp (-C₀ * r ^ (-cohomologyExp p)) →
          ∃ u : ℂ → ℂ, MemStripAlg r u ∧ MemStripAlg r (deriv u) ∧
            IsRealOnCircleC u ∧ stripAvg u = 0 ∧
            (∀ z ∈ stripC r, secondDiff ω u z = f (z + u z)) ∧
            stripNorm r u + stripNorm r (deriv u) ≤
              2 * Real.exp (C₁ * r ^ (-cohomologyExp p)) * stripNorm (4 * r) f ∧
            2 * Real.exp (C₁ * r ^ (-cohomologyExp p)) * stripNorm (4 * r) f ≤ r / 8 := by
  refine ⟨newtonC0 p D A, newtonC1 p D A,
    (analyticNewton_constants (D := D) hp0 hp1 hA).1,
    (analyticNewton_constants (D := D) hp0 hp1 hA).2, ?_⟩
  intro ω r hω hr0 hr8 f hf hf_real hf_avg hf_small
  obtain ⟨hf_mono, _hf_norm1, h2C1, hm_half⟩ :=
    smallness_consequences hp0 hp1 hA hr0 hr8 hf hf_small
  let iterRec : ∀ j : ℕ, NewtonIter p D A ω r f j :=
    Nat.rec (newtonZeroIter f hr0) fun j s ↦
      newtonNextIter hp0 hp1 hD hA hω hr0 hr8 hf hf_real hf_avg hf_small j s
  have hstep_prop : ∀ j : ℕ,
      MemStripAlg (newtonR r p j - 2 * newtonT r p j)
          (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ) ∧
      MemStripAlg (newtonR r p j - 3 * newtonT r p j)
          (deriv (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ)) ∧
      stripNorm (newtonR r p j - 2 * newtonT r p j)
          (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ) +
        stripNorm (newtonR r p j - 3 * newtonT r p j)
          (deriv (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ)) ≤
          (2⁻¹ : ℝ) ^ j * (Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) *
            stripNorm (2 * r) f) :=
    fun j ↦ newtonNextIter_diff hp0 hp1 hD hA hω hr0 hr8 hf hf_real hf_avg hf_small j
      (iterRec j)
  let U : ℕ → StripAlg r := fun j ↦
    StripAlg.ofFun r (iterRec j).u ((iterRec j).mem.mono (newtonR_gt hr0 p j).le)
  let DU : ℕ → StripAlg r := fun j ↦
    StripAlg.ofFun r (deriv (iterRec j).u) ((iterRec j).deriv_mem.mono (newtonR_gt hr0 p j).le)
  set K : ℝ := Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) * stripNorm (2 * r) f
  have hK_pos_bd : 2 * K ≤ r / 8 := by
    have hK_le : K ≤ Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) * stripNorm (4 * r) f :=
      mul_le_mul_of_nonneg_left hf_mono (Real.exp_nonneg _)
    linarith
  have hU_cauchy_bd : ∀ j : ℕ, dist (U j) (U (j + 1)) ≤ K * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [dist_comm, dist_eq_norm, StripAlg.norm_def]
    obtain ⟨hv_mem, _, hv_sum⟩ := hstep_prop j
    have hR_le_2t : r ≤ newtonR r p j - 2 * newtonT r p j := by
      have h1 := (newtonR_gt hr0 p (j + 1)).le
      have h2 := newtonR_succ r p j
      have ht0 := (newtonT_pos hr0 hp0 hp1 j).le
      linarith
    have hcongr : stripNorm r (U (j + 1) - U j).toFun =
        stripNorm r (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ) := by
      refine stripNorm_congr fun ζ hζ ↦ ?_
      change U (j + 1) ζ - U j ζ = (iterRec (j + 1)).u ζ - (iterRec j).u ζ
      rw [StripAlg.ofFun_apply_of_mem _ hζ, StripAlg.ofFun_apply_of_mem _ hζ]
    rw [hcongr]
    have hmono : stripNorm r (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ) ≤
        stripNorm (newtonR r p j - 2 * newtonT r p j)
          (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ) :=
      stripNorm_mono hR_le_2t hv_mem
    have hdv0 : 0 ≤ stripNorm (newtonR r p j - 3 * newtonT r p j)
        (deriv (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ)) := stripNorm_nonneg _ _
    have h12 : (1 / 2 : ℝ) ^ j = (2⁻¹ : ℝ) ^ j := by norm_num
    rw [h12]
    linarith
  have hDU_cauchy_bd : ∀ j : ℕ, dist (DU j) (DU (j + 1)) ≤ K * (1 / 2 : ℝ) ^ j := by
    intro j
    rw [dist_comm, dist_eq_norm, StripAlg.norm_def]
    obtain ⟨hv_mem, hdv_mem, hv_sum⟩ := hstep_prop j
    have hR_le_3t : r ≤ newtonR r p j - 3 * newtonT r p j := by
      have h1 := (newtonR_gt hr0 p (j + 1)).le
      have h2 := newtonR_succ r p j
      have ht0 := (newtonT_pos hr0 hp0 hp1 j).le
      linarith
    have hcongr : stripNorm r (DU (j + 1) - DU j).toFun =
        stripNorm r (deriv (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ)) := by
      refine stripNorm_congr fun ζ hζ ↦ ?_
      change DU (j + 1) ζ - DU j ζ = _
      rw [StripAlg.ofFun_apply_of_mem _ hζ, StripAlg.ofFun_apply_of_mem _ hζ]
      have hζ_Rj : ζ ∈ stripC (newtonR r p j) := stripC_mono (newtonR_gt hr0 p j).le hζ
      have hζ_Rjp : ζ ∈ stripC (newtonR r p (j + 1)) :=
        stripC_mono (newtonR_gt hr0 p (j + 1)).le hζ
      have hd_sub : deriv (fun ξ ↦ (iterRec (j + 1)).u ξ - (iterRec j).u ξ) ζ =
          deriv (iterRec (j + 1)).u ζ - deriv (iterRec j).u ζ :=
        deriv_sub ((iterRec (j + 1)).mem.differentiableAt hζ_Rjp)
          ((iterRec j).mem.differentiableAt hζ_Rj)
      exact hd_sub.symm
    rw [hcongr]
    have hmono : stripNorm r (deriv (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ)) ≤
        stripNorm (newtonR r p j - 3 * newtonT r p j)
          (deriv (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ)) :=
      stripNorm_mono hR_le_3t hdv_mem
    have hv0 : 0 ≤ stripNorm (newtonR r p j - 2 * newtonT r p j)
        (fun ζ ↦ (iterRec (j + 1)).u ζ - (iterRec j).u ζ) := stripNorm_nonneg _ _
    have h12 : (1 / 2 : ℝ) ^ j = (2⁻¹ : ℝ) ^ j := by norm_num
    rw [h12]
    linarith
  obtain ⟨Ulim, hU_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) K (by norm_num) hU_cauchy_bd)
  obtain ⟨DUlim, hDU_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) K (by norm_num) hDU_cauchy_bd)
  let u : ℂ → ℂ := Ulim.toFun
  have hu_mem : MemStripAlg r u := Ulim.mem_alg
  have hU_unif : TendstoUniformlyOn (fun n z ↦ (U n : ℂ → ℂ) z) u atTop (stripC r) :=
    tendstoUniformlyOn_stripAlg hU_lim
  have hDU_unif : TendstoUniformlyOn (fun n z ↦ (DU n : ℂ → ℂ) z) (DUlim : ℂ → ℂ) atTop
      (stripC r) :=
    tendstoUniformlyOn_stripAlg hDU_lim
  have hder_eq : ∀ z ∈ stripC r, deriv u z = DUlim z := by
    intro z hz
    have hder_loc : TendstoLocallyUniformlyOn (deriv ∘ fun n ↦ (U n : ℂ → ℂ))
        (deriv u) atTop (stripC r) :=
      hU_unif.tendstoLocallyUniformlyOn.deriv
        (Eventually.of_forall fun n ↦ (U n).mem_alg.differentiableOn) (isOpen_stripC r)
    have ht1 : Tendsto (fun n ↦ deriv (U n : ℂ → ℂ) z) atTop (𝓝 (deriv u z)) :=
      hder_loc.tendsto_at hz
    have h_ev : ∀ n : ℕ, deriv (U n : ℂ → ℂ) z = (DU n : ℂ → ℂ) z := fun n ↦ by
      have heq_nhds : (U n : ℂ → ℂ) =ᶠ[𝓝 z] (iterRec n).u := by
        filter_upwards [(isOpen_stripC r).mem_nhds hz] with w hw
        exact StripAlg.ofFun_apply_of_mem _ hw
      rw [heq_nhds.deriv_eq, StripAlg.ofFun_apply_of_mem _ hz]
    have ht1' : Tendsto (fun n ↦ (DU n : ℂ → ℂ) z) atTop (𝓝 (deriv u z)) :=
      ht1.congr h_ev
    have ht2 : Tendsto (fun n ↦ (DU n : ℂ → ℂ) z) atTop (𝓝 (DUlim z)) :=
      hDU_unif.tendstoLocallyUniformlyOn.tendsto_at hz
    exact tendsto_nhds_unique ht1' ht2
  have hdu_mem : MemStripAlg r (deriv u) := by
    refine MemStripAlg.of_bound hu_mem.periodic.deriv ?_ (M := ‖DUlim‖) ?_
    · exact DUlim.mem_alg.differentiableOn.congr fun z hz ↦ hder_eq z hz
    · intro z hz
      rw [hder_eq z hz, StripAlg.norm_def]
      exact norm_le_stripNorm DUlim.mem_alg hz
  have hu_real : IsRealOnCircleC u := by
    refine isRealOnCircleC_of_tendsto (p := (atTop : Filter ℕ))
      (gn := fun n z ↦ (U n : ℂ → ℂ) z)
      (Eventually.of_forall fun n : ℕ ↦ ?_) fun x ↦ ?_
    · intro x
      have hx : (x : ℂ) ∈ stripC r := ofReal_mem_stripC hr0 x
      change ((U n : ℂ → ℂ) x).im = 0
      rw [StripAlg.ofFun_apply_of_mem _ hx]
      exact (iterRec n).real x
    · exact hU_unif.tendstoLocallyUniformlyOn.tendsto_at (ofReal_mem_stripC hr0 x)
  have hu_avg : stripAvg u = 0 := by
    have ht : Tendsto (fun n ↦ stripAvg (U n : ℂ → ℂ)) atTop (𝓝 (stripAvg u)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendsto_atTop] at hU_lim
      obtain ⟨N, hN⟩ := hU_lim ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hsub : (U n : ℂ → ℂ) - u = fun z ↦ (U n - Ulim) z := rfl
      have havg_eq : stripAvg (U n : ℂ → ℂ) - stripAvg u =
          stripAvg (fun z ↦ (U n - Ulim) z) := by
        rw [← stripAvg_sub hr0 (U n).mem_alg hu_mem]
        rfl
      rw [havg_eq]
      have hle : ‖stripAvg (fun z ↦ (U n - Ulim) z)‖ ≤ ‖U n - Ulim‖ := by
        rw [StripAlg.norm_def]
        exact norm_stripAvg_le_stripNorm hr0 (U n - Ulim).mem_alg
      exact hle.trans_lt (by simpa [dist_eq_norm] using hN n hn)
    have hzero : ∀ n : ℕ, stripAvg (U n : ℂ → ℂ) = 0 := fun n ↦ by
      have hcongr : stripAvg (U n : ℂ → ℂ) = stripAvg (iterRec n).u := by
        rw [stripAvg_def, stripAvg_def]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        exact StripAlg.ofFun_apply_of_mem _ (ofReal_mem_stripC hr0 x)
      rw [hcongr, (iterRec n).avg]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
      (hzero n).symm))
  have hnorm_sum_j : ∀ j : ℕ, ‖U j‖ + ‖DU j‖ ≤ 2 * K := fun j ↦ by
    have h1 : ‖U j‖ ≤ stripNorm (newtonR r p j) (iterRec j).u := by
      rw [StripAlg.norm_def]
      have hcongr : stripNorm r (U j : ℂ → ℂ) = stripNorm r (iterRec j).u :=
        stripNorm_congr fun z hz ↦ StripAlg.ofFun_apply_of_mem _ hz
      rw [hcongr]
      exact stripNorm_mono (newtonR_gt hr0 p j).le (iterRec j).mem
    have h2 : ‖DU j‖ ≤ stripNorm (newtonR r p j) (deriv (iterRec j).u) := by
      rw [StripAlg.norm_def]
      have hcongr : stripNorm r (DU j : ℂ → ℂ) = stripNorm r (deriv (iterRec j).u) :=
        stripNorm_congr fun z hz ↦ StripAlg.ofFun_apply_of_mem _ hz
      rw [hcongr]
      exact stripNorm_mono (newtonR_gt hr0 p j).le (iterRec j).deriv_mem
    have h3 : (2 - 2 * (2⁻¹ : ℝ) ^ j) * K ≤ 2 * K := by
      have hK0 : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) (stripNorm_nonneg _ _)
      have hpow : 0 ≤ (2⁻¹ : ℝ) ^ j := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hK0
    linarith [(iterRec j).norm_bd]
  have hnorm_lim : ‖Ulim‖ + ‖DUlim‖ ≤ 2 * K :=
    le_of_tendsto (hU_lim.norm.add hDU_lim.norm) (Eventually.of_forall hnorm_sum_j)
  have hnorm_u_du : stripNorm r u + stripNorm r (deriv u) ≤
      2 * Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) * stripNorm (4 * r) f := by
    have h1 : stripNorm r u = ‖Ulim‖ := (StripAlg.norm_def Ulim).symm
    have h2 : stripNorm r (deriv u) = ‖DUlim‖ := by
      rw [StripAlg.norm_def]
      exact stripNorm_congr fun z hz ↦ hder_eq z hz
    have h3 : 2 * K ≤ 2 * Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) *
        stripNorm (4 * r) f := by
      have hexp0 : 0 ≤ Real.exp (newtonC1 p D A * r ^ (-cohomologyExp p)) := Real.exp_nonneg _
      nlinarith
    linarith
  have hu_bd8 : stripNorm r u ≤ r / 8 := by
    have hdu0 : 0 ≤ stripNorm r (deriv u) := stripNorm_nonneg _ _
    linarith
  have hu_sol : ∀ z ∈ stripC r, secondDiff ω u z = f (z + u z) := by
    intro z hz
    have hsd_tend : Tendsto (fun j ↦ secondDiff ω (iterRec j).u z) atTop
        (𝓝 (secondDiff ω u z)) := by
      have hpt : ∀ w ∈ stripC r, Tendsto (fun j ↦ (iterRec j).u w) atTop (𝓝 (u w)) :=
        fun w hw ↦ (hU_unif.tendstoLocallyUniformlyOn.tendsto_at hw).congr fun j ↦
          StripAlg.ofFun_apply_of_mem _ hw
      have hp := hpt (z + (ω : ℂ)) (add_ofReal_mem_stripC hz ω)
      have hz' := hpt z hz
      have hm := hpt (z - (ω : ℂ)) (sub_ofReal_mem_stripC hz ω)
      simpa only [secondDiff_apply] using (hp.sub (hz'.const_mul 2)).add hm
    have hf_tend : Tendsto (fun j ↦ f (z + (iterRec j).u z)) atTop (𝓝 (f (z + u z))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C : ℝ := r⁻¹ * stripNorm (4 * r) f + 1
      have hC : 0 < C := by
        have hinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
        have hsn0 : 0 ≤ stripNorm (4 * r) f := stripNorm_nonneg _ _
        dsimp only [C]
        nlinarith
      rw [Metric.tendsto_atTop] at hU_lim
      obtain ⟨N, hN⟩ := hU_lim (ε / C) (div_pos hε hC)
      refine ⟨N, fun j hj ↦ ?_⟩
      have hj_bd : stripNorm r (iterRec j).u ≤ r / 8 := by
        have h1 : stripNorm r (iterRec j).u ≤ stripNorm (newtonR r p j) (iterRec j).u :=
          stripNorm_mono (newtonR_gt hr0 p j).le (iterRec j).mem
        have h2 : stripNorm (newtonR r p j) (iterRec j).u ≤ 2 * K := by
          have h3 := (iterRec j).norm_bd
          have hd0 : 0 ≤ stripNorm (newtonR r p j) (deriv (iterRec j).u) := stripNorm_nonneg _ _
          have hpow : 0 ≤ (2⁻¹ : ℝ) ^ j := by positivity
          have hK0 : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) (stripNorm_nonneg _ _)
          nlinarith
        linarith
      have hcomp := norm_comp_sub_comp_le hr0 hf ((iterRec j).mem.mono (newtonR_gt hr0 p j).le)
        hu_mem hj_bd hu_bd8 hz
      have hdiff_norm : ‖(iterRec j).u z - u z‖ ≤ dist (U j) Ulim := by
        have hUj : U j z = (iterRec j).u z :=
          StripAlg.ofFun_apply_of_mem ((iterRec j).mem.mono (newtonR_gt hr0 p j).le) hz
        rw [dist_eq_norm, StripAlg.norm_def, ← hUj]
        exact norm_le_stripNorm (U j - Ulim).mem_alg hz
      have hdist_lt : dist (U j) Ulim < ε / C := hN j hj
      rw [dist_eq_norm]
      calc ‖f (z + (iterRec j).u z) - f (z + u z)‖
          ≤ r⁻¹ * stripNorm (4 * r) f * ‖(iterRec j).u z - u z‖ := hcomp
        _ ≤ C * ‖(iterRec j).u z - u z‖ := by
            refine mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ C * dist (U j) Ulim := mul_le_mul_of_nonneg_left hdiff_norm hC.le
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_lt hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    have hres_tend : Tendsto (fun j ↦ secondDiff ω (iterRec j).u z - f (z + (iterRec j).u z))
        atTop (𝓝 0) := by
      have hlim0 := residual_tendsto_zero (D := D) hp0 hp1 hA hr0 hm_half
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds hlim0 (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
      have hz_Rj : z ∈ stripC (newtonR r p j) := stripC_mono (newtonR_gt hr0 p j).le hz
      have hmem_res : MemStripAlg (newtonR r p j)
          (fun ζ ↦ secondDiff ω (iterRec j).u ζ - f (ζ + (iterRec j).u ζ)) := by
        have hR_pos : 0 < newtonR r p j := hr0.trans (newtonR_gt hr0 p j)
        have hdom : newtonR r p j + stripNorm (newtonR r p j) (iterRec j).u < 4 * r := by
          have h1 : newtonR r p j ≤ 2 * r := newtonR_le hr0 hp0 hp1 j
          have h2 : stripNorm (newtonR r p j) (iterRec j).u ≤ r / 8 := by
            have h3 := (iterRec j).norm_bd
            have hd0 : 0 ≤ stripNorm (newtonR r p j) (deriv (iterRec j).u) := stripNorm_nonneg _ _
            have hpow : 0 ≤ (2⁻¹ : ℝ) ^ j := by positivity
            have hK0 : 0 ≤ K := mul_nonneg (Real.exp_nonneg _) (stripNorm_nonneg _ _)
            nlinarith
          linarith
        have hmem_comp : MemStripAlg (newtonR r p j) (fun ζ ↦ f (ζ + (iterRec j).u ζ)) := by
          refine MemStripAlg.of_bound (M := stripNorm (4 * r) f) ?_ ?_ ?_
          · intro ζ
            change f (ζ + 1 + (iterRec j).u (ζ + 1)) = f (ζ + (iterRec j).u ζ)
            rw [(iterRec j).mem.periodic ζ, show ζ + 1 + (iterRec j).u ζ =
              (ζ + (iterRec j).u ζ) + 1 by ring, hf.periodic]
          · intro ζ hζ
            have him_in : ζ + (iterRec j).u ζ ∈ stripC (4 * r) := by
              rw [mem_stripC_iff] at hζ ⊢
              have hu_le : |((iterRec j).u ζ).im| ≤ stripNorm (newtonR r p j) (iterRec j).u :=
                (Complex.abs_im_le_norm _).trans (norm_le_stripNorm (iterRec j).mem hζ)
              have htri : |(ζ + (iterRec j).u ζ).im| ≤ |ζ.im| + |((iterRec j).u ζ).im| := by
                simpa using abs_add_le ζ.im ((iterRec j).u ζ).im
              linarith
            have hd_comp : DifferentiableAt ℂ (fun ξ ↦ f (ξ + (iterRec j).u ξ)) ζ :=
              (hf.differentiableAt him_in).comp ζ
                (differentiableAt_id.add ((iterRec j).mem.differentiableAt hζ))
            exact hd_comp.differentiableWithinAt
          · intro ζ hζ
            have him_in : ζ + (iterRec j).u ζ ∈ stripC (4 * r) := by
              rw [mem_stripC_iff] at hζ ⊢
              have hu_le : |((iterRec j).u ζ).im| ≤ stripNorm (newtonR r p j) (iterRec j).u :=
                (Complex.abs_im_le_norm _).trans (norm_le_stripNorm (iterRec j).mem hζ)
              have htri : |(ζ + (iterRec j).u ζ).im| ≤ |ζ.im| + |((iterRec j).u ζ).im| := by
                simpa using abs_add_le ζ.im ((iterRec j).u ζ).im
              linarith
            exact norm_le_stripNorm hf him_in
        exact ((iterRec j).mem.secondDiff ω).sub hmem_comp
      exact (norm_le_stripNorm hmem_res hz_Rj).trans (iterRec j).res_bd
    have hdiff_tend : Tendsto (fun j ↦ secondDiff ω (iterRec j).u z - f (z + (iterRec j).u z))
        atTop (𝓝 (secondDiff ω u z - f (z + u z))) := hsd_tend.sub hf_tend
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_tend hres_tend)
  exact ⟨u, hu_mem, hdu_mem, hu_real, hu_avg, hu_sol, hnorm_u_du, h2C1⟩

end Papers.arxiv_2608_05239
