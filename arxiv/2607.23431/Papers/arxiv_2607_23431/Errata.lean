module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import Papers.arxiv_2607_23431.LinearSemigroup
public import Papers.arxiv_2607_23431.LinearEstimates
public import Papers.arxiv_2607_23431.Multilinear

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counterexamples to Manuscript Statement Discrepancies

Counterexamples on the canonical periodic Sobolev spaces `HPer` and `HPerZero` documenting seven
statement discrepancies in the manuscript under all standing and local hypotheses, proved under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology

/-! ### Trigonometric mode helpers and Section 5 $I$-operator interface -/

section HelpersAndIOp

private def cosMode (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) : HPerZero ℓ :=
  HPerZero.single n hn (1 / 2 : ℂ) + HPerZero.single (-n) (neg_ne_zero.2 hn) (1 / 2 : ℂ)

private theorem coeff_cosMode (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) (k : ℤ) :
    (cosMode ℓ n hn).1.coeff k = if k = n ∨ k = -n then (1 / 2 : ℂ) else 0 := by
  simp only [cosMode, Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply,
    HPerZero.coe_single, PeriodicSobolev.coeff_single, Pi.single_apply]
  split_ifs <;> first | omega | norm_num

private theorem cosMode_isReal (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) : (cosMode ℓ n hn).IsReal := by
  rw [HPerZero.isReal_iff]; intro k; rw [coeff_cosMode, coeff_cosMode]
  split_ifs <;> first | omega | norm_num

private def sinMode (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) : HPerZero ℓ :=
  HPerZero.single n hn (-Complex.I / 2) + HPerZero.single (-n) (neg_ne_zero.2 hn) (Complex.I / 2)

private theorem coeff_sinMode (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) (k : ℤ) :
    (sinMode ℓ n hn).1.coeff k =
      if k = n then -Complex.I / 2 else if k = -n then Complex.I / 2 else 0 := by
  simp only [sinMode, Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply,
    HPerZero.coe_single, PeriodicSobolev.coeff_single, Pi.single_apply]
  split_ifs <;> first | omega | simp

private theorem sinMode_isReal (ℓ : ℝ) (n : ℤ) (hn : n ≠ 0) : (sinMode ℓ n hn).IsReal := by
  rw [HPerZero.isReal_iff]; intro k; rw [coeff_sinMode, coeff_sinMode]
  split_ifs <;> first | omega | simp [Complex.conj_I]

private theorem norm_sq_ge_coeff_sq {s : ℝ} (u : HPer s) (k : ℤ) :
    besselWeight k ^ s * ‖u.coeff k‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  le_hasSum (hPer_hasSum_norm_sq_bessel u) k fun _ _ ↦
    mul_nonneg (besselWeight_rpow_nonneg _ _) (sq_nonneg _)

private theorem norm_pos_of_coeff_ne_zero {ℓ : ℝ} {u : HPerZero ℓ} {k : ℤ}
    (hk : u.1.coeff k ≠ 0) : 0 < ‖u‖ := by
  have hsq : 0 < ‖u.1‖ ^ 2 :=
    (mul_pos (besselWeight_rpow_pos k ℓ) (sq_pos_of_pos (norm_pos_iff.2 hk))).trans_le
      (norm_sq_ge_coeff_sq u.1 k)
  rw [HPerZero.norm_eq]; nlinarith [norm_nonneg u.1]

/-- Frequency multiplier specification for the Section 5 $I$-operator $I_N$: equal to $1$ on
$|k| \le N$, equal to $(|k|/N)^{\ell - 1}$ on $|k| \ge 2N$, even, and valued in $[0, 1]$. -/
def IsPaperIMultiplier (ℓ N : ℝ) (m : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, |(k : ℝ)| ≤ N → m k = 1) ∧
  (∀ k : ℤ, 2 * N ≤ |(k : ℝ)| → m k = (|(k : ℝ)| / N) ^ (ℓ - 1)) ∧
  (∀ k : ℤ, m (-k) = m k) ∧ (∀ k : ℤ, 0 ≤ m k ∧ m k ≤ 1)

@[simp, grind =] theorem isPaperIMultiplier_iff (ℓ N : ℝ) (m : ℤ → ℝ) :
    IsPaperIMultiplier ℓ N m ↔
      (∀ k : ℤ, |(k : ℝ)| ≤ N → m k = 1) ∧
      (∀ k : ℤ, 2 * N ≤ |(k : ℝ)| → m k = (|(k : ℝ)| / N) ^ (ℓ - 1)) ∧
      (∀ k : ℤ, m (-k) = m k) ∧ (∀ k : ℤ, 0 ≤ m k ∧ m k ≤ 1) := by rfl

/-- Canonical piecewise frequency multiplier satisfying `IsPaperIMultiplier ℓ N`. -/
def paperStdIMultiplier (ℓ N : ℝ) (k : ℤ) : ℝ :=
  if |(k : ℝ)| ≤ N then 1 else (|(k : ℝ)| / N) ^ (ℓ - 1)

theorem paperStdIMultiplier_def (ℓ N : ℝ) :
    paperStdIMultiplier ℓ N = fun k : ℤ ↦
      if |(k : ℝ)| ≤ N then 1 else (|(k : ℝ)| / N) ^ (ℓ - 1) := by rfl

@[simp, grind =] theorem paperStdIMultiplier_apply (ℓ N : ℝ) (k : ℤ) :
    paperStdIMultiplier ℓ N k =
      if |(k : ℝ)| ≤ N then 1 else (|(k : ℝ)| / N) ^ (ℓ - 1) := by rfl

theorem isPaperIMultiplier_paperStdIMultiplier {ℓ N : ℝ} (hℓ1 : ℓ ≤ 1) (hN : 0 < N) :
    IsPaperIMultiplier ℓ N (paperStdIMultiplier ℓ N) := by
  refine ⟨fun k hk ↦ by simp [hk],
    fun k hk ↦ by simp [not_le.2 (by linarith : N < |(k : ℝ)|)], fun k ↦ by simp, fun k ↦ ?_⟩
  rw [paperStdIMultiplier_apply]; split_ifs with hk
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨Real.rpow_nonneg (by positivity) _,
      Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hN).2 (le_of_not_ge hk)) (by linarith)⟩

private theorem paperIMultiplier_weight_le {ℓ N : ℝ} {m : ℤ → ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N) (hm : IsPaperIMultiplier ℓ N m) (k : ℤ) :
    besselWeight k ^ (1 - ℓ) * (m k) ^ 2 ≤ 1 + (4 * Real.pi * N) ^ 2 := by
  have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hm01 := hm.2.2.2 k
  by_cases hk : |(k : ℝ)| < 2 * N
  · have h1 : besselWeight k ^ (1 - ℓ) ≤ besselWeight k := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (one_le_besselWeight k) (by linarith : 1 - ℓ ≤ 1)
    have hsq : (k : ℝ) ^ 2 ≤ (2 * N) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk.le 2
    have h2 : besselWeight k ≤ 1 + (4 * Real.pi * N) ^ 2 := by
      rw [besselWeight_apply]; nlinarith [sq_nonneg Real.pi]
    have hm2 : (m k) ^ 2 ≤ 1 := by nlinarith
    nlinarith [besselWeight_rpow_nonneg k (1 - ℓ)]
  · push Not at hk
    have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
    have hbw_le : besselWeight k ≤ (1 + 4 * Real.pi ^ 2) * (k : ℝ) ^ 2 := by
      rw [besselWeight_apply]; nlinarith [sq_nonneg Real.pi]
    have hmsq : (m k) ^ 2 = (N ^ 2 / (k : ℝ) ^ 2) ^ (1 - ℓ) := by
      rw [hm.2.1 k hk, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
        ← Real.rpow_mul (by positivity : 0 ≤ |(k : ℝ)| / N),
        show (ℓ - 1) * 2 = -(2 * (1 - ℓ)) by ring, Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), inv_div,
        show (2 : ℝ) * (1 - ℓ) = (2 : ℕ) * (1 - ℓ) by norm_num,
        Real.rpow_mul (by positivity), Real.rpow_natCast, div_pow, sq_abs]
    have hprod : besselWeight k ^ (1 - ℓ) * (m k) ^ 2 ≤
        ((1 + 4 * Real.pi ^ 2) * N ^ 2) ^ (1 - ℓ) := by
      rw [hmsq, ← Real.mul_rpow (besselWeight_nonneg k) (by positivity)]
      refine Real.rpow_le_rpow (mul_nonneg (besselWeight_nonneg k) (by positivity))
        ((mul_le_mul_of_nonneg_right hbw_le (by positivity)).trans_eq <| by
          rw [mul_assoc, mul_div_cancel₀ _ (by positivity : (k : ℝ) ^ 2 ≠ 0)]) (by linarith)
    have hle1 : ((1 + 4 * Real.pi ^ 2) * N ^ 2) ^ (1 - ℓ) ≤ (1 + 4 * Real.pi ^ 2) * N ^ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by nlinarith : 1 ≤ (1 + 4 * Real.pi ^ 2) * N ^ 2) (by linarith : 1 - ℓ ≤ 1)
    exact hprod.trans (hle1.trans (by nlinarith))

private def hPerRealMult {s t : ℝ} (m : ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ k : ℤ, besselWeight k ^ t * (m k) ^ 2 ≤ C ^ 2 * besselWeight k ^ s) :
    HPer s →L[ℂ] HPer t := by
  have henergy (u : HPer s) (k : ℤ) :
      besselWeight k ^ t * ‖(m k : ℂ) * u.coeff k‖ ^ 2 ≤
        C ^ 2 * (besselWeight k ^ s * ‖u.coeff k‖ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd k) (sq_nonneg _)
  let toFun (u : HPer s) : HPer t := HPer.mkOfCoeff (fun k ↦ (m k : ℂ) * u.coeff k) <|
    ((hPer_hasSum_norm_sq_bessel u).summable.mul_left (C ^ 2)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k t) (sq_nonneg _)) (henergy u)
  exact LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [toFun, HPer.coeff_mkOfCoeff, PeriodicSobolev.coeff_add, Pi.add_apply]; ring)
      map_smul' := fun c u ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [toFun, HPer.coeff_mkOfCoeff, PeriodicSobolev.coeff_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring) }
    C fun u ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg u)) two_ne_zero).1 ?_
      rw [mul_pow]
      exact hasSum_le (fun k ↦ by simpa only [toFun, HPer.coeff_mkOfCoeff] using henergy u k)
        (hPer_hasSum_norm_sq_bessel (toFun u)) ((hPer_hasSum_norm_sq_bessel u).mul_left (C ^ 2))

private theorem coeff_hPerRealMult {s t : ℝ} (m : ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ k : ℤ, besselWeight k ^ t * (m k) ^ 2 ≤ C ^ 2 * besselWeight k ^ s)
    (u : HPer s) (k : ℤ) : (hPerRealMult m C hC hbd u).coeff k = (m k : ℂ) * u.coeff k :=
  HPer.coeff_mkOfCoeff _ _ k

private def hPerZeroRealMult {s t : ℝ} (m : ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ k : ℤ, besselWeight k ^ t * (m k) ^ 2 ≤ C ^ 2 * besselWeight k ^ s) :
    HPerZero s →L[ℂ] HPerZero t := by
  let L := hPerRealMult m C hC hbd
  exact LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨L u.1, (mem_hPerZeroSubmodule_iff _).2 (by
        rw [coeff_hPerRealMult, u.coeff_zero_mode, mul_zero])⟩
      map_add' := fun u v ↦ Subtype.ext (map_add L u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul L c u.1) }
    ‖L‖ fun u ↦ L.le_opNorm u.1

private theorem paperIMultiplier_shift_sq (s t : ℝ) {ℓ N : ℝ} {m : ℤ → ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N) (hm : IsPaperIMultiplier ℓ N m)
    (hst : t - s = 1 - ℓ) (k : ℤ) :
    besselWeight k ^ t * (m k) ^ 2 ≤
      Real.sqrt (1 + (4 * Real.pi * N) ^ 2) ^ 2 * besselWeight k ^ s := by
  rw [Real.sq_sqrt (by positivity), mul_comm (1 + (4 * Real.pi * N) ^ 2),
    show besselWeight k ^ t = besselWeight k ^ s * besselWeight k ^ (1 - ℓ) by
      rw [← Real.rpow_add (besselWeight_pos k)]; congr 1; linarith, mul_assoc]
  exact mul_le_mul_of_nonneg_left (paperIMultiplier_weight_le hℓ0 hℓ1 hN hm k)
    (besselWeight_rpow_nonneg k s)

/-- Section 5 smoothing operator $I_N : H^\ell_{\mathrm{per}}(\mathbb{T}) \to
H^1_{\mathrm{per}}(\mathbb{T})$ for any multiplier satisfying `IsPaperIMultiplier ℓ N`. -/
def paperIOp {ℓ N : ℝ} {m : ℤ → ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N)
    (hm : IsPaperIMultiplier ℓ N m) : HPer ℓ →L[ℂ] HPer 1 :=
  hPerRealMult m (Real.sqrt (1 + (4 * Real.pi * N) ^ 2)) (Real.sqrt_nonneg _)
    (paperIMultiplier_shift_sq ℓ 1 hℓ0 hℓ1 hN hm rfl)

@[simp, grind =] theorem coeff_paperIOp {ℓ N : ℝ} {m : ℤ → ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N) (hm : IsPaperIMultiplier ℓ N m)
    (u : HPer ℓ) (k : ℤ) : (paperIOp hℓ0 hℓ1 hN hm u).coeff k = (m k : ℂ) * u.coeff k :=
  coeff_hPerRealMult _ _ _ _ u k

/-- Restriction of `paperIOp` to zero-mean spaces
$H^\ell_{\mathrm{per},0}(\mathbb{T}) \to H^1_{\mathrm{per},0}(\mathbb{T})$. -/
def paperIOpZero {ℓ N : ℝ} {m : ℤ → ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N)
    (hm : IsPaperIMultiplier ℓ N m) : HPerZero ℓ →L[ℂ] HPerZero 1 :=
  hPerZeroRealMult m (Real.sqrt (1 + (4 * Real.pi * N) ^ 2)) (Real.sqrt_nonneg _)
    (paperIMultiplier_shift_sq ℓ 1 hℓ0 hℓ1 hN hm rfl)

@[simp, grind =] theorem coeff_paperIOpZero {ℓ N : ℝ} {m : ℤ → ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N) (hm : IsPaperIMultiplier ℓ N m)
    (u : HPerZero ℓ) (k : ℤ) :
    (paperIOpZero hℓ0 hℓ1 hN hm u).1.coeff k = (m k : ℂ) * u.1.coeff k :=
  coeff_hPerRealMult _ _ _ _ u.1 k

/-- Shifted $I$-operator $I_N : H^{\ell-2}_{\mathrm{per},0}(\mathbb{T}) \to
H^{1-2}_{\mathrm{per},0}(\mathbb{T})$ acting on forcing terms. -/
def paperIOpZeroSubTwo {ℓ N : ℝ} {m : ℤ → ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N)
    (hm : IsPaperIMultiplier ℓ N m) : HPerZero (ℓ - 2) →L[ℂ] HPerZero (1 - 2) :=
  hPerZeroRealMult m (Real.sqrt (1 + (4 * Real.pi * N) ^ 2)) (Real.sqrt_nonneg _)
    (paperIMultiplier_shift_sq (ℓ - 2) (1 - 2) hℓ0 hℓ1 hN hm (by ring))

@[simp, grind =] theorem coeff_paperIOpZeroSubTwo {ℓ N : ℝ} {m : ℤ → ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N) (hm : IsPaperIMultiplier ℓ N m)
    (u : HPerZero (ℓ - 2)) (k : ℤ) :
    (paperIOpZeroSubTwo hℓ0 hℓ1 hN hm u).1.coeff k = (m k : ℂ) * u.1.coeff k :=
  coeff_hPerRealMult _ _ _ _ u.1 k

/-- Contractive realization of a paper $I$-multiplier on `HPer s →L[ℂ] HPer s` for any $s$. -/
def paperIOpSame (s : ℝ) {ℓ N : ℝ} {m : ℤ → ℝ} (hm : IsPaperIMultiplier ℓ N m) :
    HPer s →L[ℂ] HPer s :=
  hPerRealMult m 1 zero_le_one fun k ↦ by
    have hm01 := hm.2.2.2 k
    rw [one_pow, one_mul]
    exact mul_le_of_le_one_right (besselWeight_rpow_nonneg k s) (by nlinarith)

@[simp, grind =] theorem coeff_paperIOpSame (s : ℝ) {ℓ N : ℝ} {m : ℤ → ℝ}
    (hm : IsPaperIMultiplier ℓ N m) (u : HPer s) (k : ℤ) :
    (paperIOpSame s hm u).coeff k = (m k : ℂ) * u.coeff k :=
  coeff_hPerRealMult _ _ _ _ u k

end HelpersAndIOp

/-! ### Errata 1–3 (Section 3: Proposition 3.1, Lemma 3.2, and Proposition 3.7) -/

section Section3Errata

/-- Erratum 1 (Proposition 3.1): $\gamma > \min\{0, -\beta/(4\pi^2)\}$ does not imply exponential
decay of $e^{At}$ on $H^\ell_{\mathrm{per},0}(\mathbb{T})$. At $\beta = -8\pi^2, \gamma = 1$,
the real-valued zero-mean mode $\cos(2\pi x)$ grows as $e^{\frac{4\pi^2}{1+4\pi^2}t}$. -/
theorem erratum1_prop3_1_counterexample (ℓ : ℝ) :
    ∃ β γ : ℝ, min 0 (-β / (4 * Real.pi ^ 2)) < γ ∧
      (∃ u : HPerZero ℓ, u.IsReal ∧ u ≠ 0 ∧
        ∀ t : ℝ, 0 < t → ‖u‖ < ‖(bbmSemigroup β γ ℓ).realOperator t u‖) ∧
      ¬ ∃ ω > 0, ∀ t : ℝ, 0 ≤ t →
        ‖(bbmSemigroup β γ ℓ).realOperator t‖ ≤ Real.exp (-ω * t) := by
  let u : HPerZero ℓ := cosMode ℓ 1 (by decide)
  have hu_pos : 0 < ‖u‖ := norm_pos_of_coeff_ne_zero (k := 1) (by simp [u, coeff_cosMode])
  have hre (k : ℤ) (hk : k = 1 ∨ k = -1) :
      (bbmSymbol (-8 * Real.pi ^ 2) 1 k).re = 4 * Real.pi ^ 2 / (1 + 4 * Real.pi ^ 2) := by
    rcases hk with rfl | rfl <;> (rw [bbmSymbol_re, besselWeight_apply]; push_cast; ring)
  have hgrowth : ∀ t : ℝ, 0 < t →
      ‖u‖ < ‖(bbmSemigroup (-8 * Real.pi ^ 2) 1 ℓ).realOperator t u‖ := fun t ht ↦ by
    rw [bbmSemigroup_realOperator_apply _ _ _ ht.le]
    have hexp := Real.one_lt_exp_iff.2 (mul_pos (by positivity : 0 < 4 * Real.pi ^ 2 /
      (1 + 4 * Real.pi ^ 2)) ht)
    have hnorm : ‖bbmSemigroupOp (-8 * Real.pi ^ 2) 1 ℓ t u‖ =
        Real.exp ((4 * Real.pi ^ 2 / (1 + 4 * Real.pi ^ 2)) * t) * ‖u‖ := by
      refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, HPerZero.norm_eq, HPerZero.norm_eq]
      refine (hPer_hasSum_norm_sq_bessel _).unique ?_
      convert (hPer_hasSum_norm_sq_bessel u.1).mul_left
        (Real.exp ((4 * Real.pi ^ 2 / (1 + 4 * Real.pi ^ 2)) * t) ^ 2) using 2 with k
      rw [coeff_bbmSemigroupOp, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, mul_pow]
      by_cases hk : k = 1 ∨ k = -1
      · rw [hre k hk]; ring
      · simp [u, coeff_cosMode, hk]
    rw [hnorm]; nlinarith
  refine ⟨-8 * Real.pi ^ 2, 1, ?_,
    ⟨u, cosMode_isReal ℓ 1 (by decide), fun h0 ↦ by rw [h0, norm_zero] at hu_pos; linarith,
      hgrowth⟩, ?_⟩
  · rw [show -(-8 * Real.pi ^ 2) / (4 * Real.pi ^ 2) = 2 from
      (div_eq_iff (by positivity : 4 * Real.pi ^ 2 ≠ 0)).2 (by ring)]; norm_num
  · rintro ⟨ω, hω, hbd⟩
    have h3 := (((bbmSemigroup (-8 * Real.pi ^ 2) 1 ℓ).realOperator 1).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hbd 1 zero_le_one) (norm_nonneg u))
    nlinarith [hgrowth 1 zero_lt_one, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hω)]

/-- Erratum 2 (Lemma 3.2): bounding $\|v_t\|_{Y^\ell_{0,T}}^2$ by
$\|\phi\|_{H^\ell}^2 + \int_0^T \|f(t)\|_{H^{\ell-2}}^2\,dt$ fails for every $(\beta, \gamma)$,
$\ell \in \mathbb{R}$, and $T > 0$, witnessed by $\phi = 0$ and $f_n(t) = e^{-nt}\cos(2\pi x)$. -/
theorem erratum2_lemma3_2_counterexample {β γ ℓ T : ℝ} (hT : 0 < T) :
    ¬ ∃ C > 0, ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)),
      ϕ.IsReal → Continuous f → (∀ t : ℝ, (f t).IsReal) →
        yNorm 0 T (linearMildSol β γ ℓ ϕ f) ^ 2 +
            yNorm 0 T (linearMildSolDeriv β γ ℓ ϕ f) ^ 2 ≤
          C * (‖ϕ‖ ^ 2 + ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  rintro ⟨C, hC, hbd⟩
  let u₀ : HPerZero (ℓ - 2) := cosMode (ℓ - 2) 1 (by decide)
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_of_coeff_ne_zero (k := 1) (by simp [u₀, coeff_cosMode])
  set n : ℕ := Nat.floor C + 1
  have hC_lt : C < (n : ℝ) := by dsimp only [n]; push_cast; exact Nat.lt_floor_add_one C
  let f : ℝ → HPerZero (ℓ - 2) := fun t ↦ Real.exp (-((n : ℝ) * t)) • u₀
  have hf_cont : Continuous f := by fun_prop
  have hineq := hbd 0 f HPerZero.isReal_zero hf_cont fun _ ↦
    (cosMode_isReal (ℓ - 2) 1 (by decide)).smul_real _
  have hvt_ge : ‖u₀‖ ≤ yNorm 0 T (linearMildSolDeriv β γ ℓ 0 f) := by
    have hvt0 : linearMildSolDeriv β γ ℓ 0 f 0 = invHelmholtzSubTwo ℓ u₀ := by
      rw [linearMildSolDeriv_def]; simp [f]
    calc ‖u₀‖ = ‖linearMildSolDeriv β γ ℓ 0 f 0‖ := by rw [hvt0, norm_invHelmholtzSubTwo]
      _ ≤ yNorm 0 T (linearMildSolDeriv β γ ℓ 0 f) := norm_le_yNorm
          (by rw [zero_add]; exact linearMildSolDeriv_continuousOn hT.le 0 hf_cont.continuousOn)
          ⟨le_rfl, by linarith⟩
  have hint_le : ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 ≤ (1 / (2 * (n : ℝ))) * ‖u₀‖ ^ 2 := by
    have hfn : (fun t : ℝ ↦ ‖f t‖ ^ 2) = fun t ↦ Real.exp (-(2 * (n : ℝ)) * t) * ‖u₀‖ ^ 2 := by
      funext t; dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq (Real.exp _),
        ← Real.exp_add]; congr 2; ring
    rw [hfn, intervalIntegral.integral_mul_const,
      TauCeti.integral_exp_mul (neg_ne_zero.2 (by positivity)),
      mul_zero, Real.exp_zero, div_neg, ← neg_div, neg_sub]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(2 * (n : ℝ)) * T)]) (by positivity))
      (sq_nonneg _)
  rw [norm_zero, zero_pow two_ne_zero, zero_add] at hineq
  have h1 : ‖u₀‖ ^ 2 ≤ (C / (2 * (n : ℝ))) * ‖u₀‖ ^ 2 :=
    (show ‖u₀‖ ^ 2 ≤ C * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 by
      nlinarith [pow_le_pow_left₀ (norm_nonneg u₀) hvt_ge 2,
        sq_nonneg (yNorm 0 T (linearMildSol β γ ℓ 0 f))]).trans
      ((mul_le_mul_of_nonneg_left hint_le hC.le).trans_eq (by ring))
  have h2 : 1 ≤ C / (2 * (n : ℝ)) := by nlinarith [sq_pos_of_pos hu₀_pos]
  rw [one_le_div (by positivity)] at h2; linarith

/-- Erratum 3 (Proposition 3.7): the strict inequality
$\|w\|_{Y^\ell_{\tau,T}} < K(\|w(\tau)\|_{H^\ell}^2 + \|v\|_{Y^\ell_{\tau,T}}^2)^{1/2}$
fails at $\phi = 0, f = 0$ ($v \equiv 0$, $w \equiv 0$) for every $K > 1$. -/
theorem erratum3_prop3_7_strict_ineq_counterexample (β γ ℓ τ T : ℝ) :
    let v : ℝ → HPerZero ℓ := linearMildSol β γ ℓ 0 0
    let w : ℝ → HPerZero ℓ := 0
    (∀ t : ℝ, v t = 0) ∧
    (∀ δ > 0, Real.sqrt (‖w τ‖ ^ 2 + yNorm τ T v ^ 2) < δ) ∧
    ∀ K : ℝ, 1 < K → ¬ (yNorm τ T w < K * Real.sqrt (‖w τ‖ ^ 2 + yNorm τ T v ^ 2)) := by
  have hv0 : ∀ t : ℝ, linearMildSol β γ ℓ 0 (0 : ℝ → HPerZero (ℓ - 2)) t = 0 := fun t ↦ by
    simp [linearMildSol_def, duhamelInt_def]
  have hyv : yNorm τ T (linearMildSol β γ ℓ 0 (0 : ℝ → HPerZero (ℓ - 2))) = 0 := by
    rw [yNorm_congr (v := 0) fun s _ ↦ hv0 s, yNorm_zero]
  exact ⟨hv0, fun δ hδ ↦ by simpa [hyv] using hδ, fun K _ hlt ↦ by simp [hyv] at hlt⟩

end Section3Errata

/-! ### Errata 4–5 (Section 5: Lemma 5.1 non-divergence bound and Lemma 5.2 shifted bound) -/

section Section5LemmasErrata

private theorem norm_sq_paperIOp_two_mode {ℓ N : ℝ} {m : ℤ → ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N) (hm : IsPaperIMultiplier ℓ N m)
    {n : ℕ} (hn_ge : 2 * N ≤ (n : ℝ)) {u : HPerZero 1}
    (hsupp : ∀ k : ℤ, k ≠ (n : ℤ) → k ≠ -(n : ℤ) → u.1.coeff k = 0)
    (hnorm_p : ‖u.1.coeff (n : ℤ)‖ = 1 / 2) (hnorm_m : ‖u.1.coeff (-(n : ℤ))‖ = 1 / 2) :
    ‖paperIOp hℓ0 hℓ1 hN hm (PeriodicSobolev.inclusion hℓ1 u.1)‖ ^ 2 ≤
      ((1 + 4 * Real.pi ^ 2) / 2) * N ^ (2 * (1 - ℓ)) * (n : ℝ) ^ (2 * ℓ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hne : (n : ℤ) ≠ -(n : ℤ) := by
    have : n ≠ 0 := fun h ↦ by subst h; norm_num at hn_pos
    omega
  rw [hPer_norm_sq_eq_tsum, tsum_eq_sum (s := {(n : ℤ), -(n : ℤ)}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [coeff_paperIOp, PeriodicSobolev.coeff_inclusion, hsupp k hk.1 hk.2]; simp,
    Finset.sum_pair hne]
  simp only [Real.rpow_one, ← besselWeight_apply, besselWeight_neg]
  simp only [coeff_paperIOp, PeriodicSobolev.coeff_inclusion, hm.2.2.1 (n : ℤ), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_p, hnorm_m]
  rw [hm.2.1 (n : ℤ) (by rw [Int.cast_natCast, abs_of_nonneg hn_pos.le]; exact hn_ge),
    Int.cast_natCast, abs_of_nonneg hn_pos.le]
  have hbw : besselWeight (n : ℤ) ≤ (1 + 4 * Real.pi ^ 2) * (n : ℝ) ^ 2 := by
    rw [besselWeight_apply, Int.cast_natCast]; nlinarith [sq_nonneg Real.pi]
  have hpow : (((n : ℝ) / N) ^ (ℓ - 1)) ^ 2 = N ^ (2 * (1 - ℓ)) * (n : ℝ) ^ (2 * (ℓ - 1)) := by
    rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
      Real.div_rpow hn_pos.le (by linarith), div_eq_mul_inv, ← Real.rpow_neg (by linarith),
      mul_comm ((n : ℝ) ^ _)]
    congr 1 <;> (congr 1; ring)
  have hcomb : (n : ℝ) ^ 2 * (N ^ (2 * (1 - ℓ)) * (n : ℝ) ^ (2 * (ℓ - 1))) =
      N ^ (2 * (1 - ℓ)) * (n : ℝ) ^ (2 * ℓ) := by
    rw [mul_left_comm, ← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat, ← Real.rpow_add hn_pos]
    congr 2; ring
  calc _ = (besselWeight (n : ℤ) / 2) * (N ^ (2 * (1 - ℓ)) * (n : ℝ) ^ (2 * (ℓ - 1))) := by
        rw [hpow]; ring
    _ ≤ (((1 + 4 * Real.pi ^ 2) * (n : ℝ) ^ 2) / 2) *
          (N ^ (2 * (1 - ℓ)) * (n : ℝ) ^ (2 * (ℓ - 1))) := by gcongr
    _ = _ := by rw [mul_assoc ((1 + 4 * Real.pi ^ 2) / 2), ← hcomb]; ring

/-- Erratum 4 (Lemma 5.1): for every $0 \le \ell < 1/2$, $T > 0$, $N \ge 1$, and Section 5
frequency multiplier $m_N$, the non-divergence bound
$\int_0^T \|(I - \partial_x^2)^{-1} I_N(u v_x)\|_{H^1}\,ds \le C_T \|I_N u\|_{H^1} \|I_N v\|_{H^1}$
fails on $u_M(x) = \cos(2\pi M x)$, $v_M(x) = \sin(2\pi(M+1)x)$ as $M \to \infty$. -/
theorem erratum4_lemma5_1_nondiv_counterexample {ℓ T N : ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓhalf : ℓ < 1 / 2) (hT : 0 < T) (hN : 1 ≤ N)
    {m : ℤ → ℝ} (hm : IsPaperIMultiplier ℓ N m) :
    ¬ ∃ C > 0, ∀ (u v : HPerZero 1), u.IsReal → v.IsReal →
      (∫ _ in (0 : ℝ)..T,
        ‖PeriodicSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
          (invHelmholtz 0 (paperIOpSame 0 hm
            (hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1) le_rfl (by norm_num) u.1
              (PeriodicSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
                (PeriodicSobolev.deriv v.1)))))‖) ≤
        C * ‖paperIOp hℓ0 (by linarith) hN hm (PeriodicSobolev.inclusion (by linarith) u.1)‖ *
          ‖paperIOp hℓ0 (by linarith) hN hm (PeriodicSobolev.inclusion (by linarith) v.1)‖ := by
  have hℓ1 : ℓ ≤ 1 := by linarith
  rintro ⟨C, hC, hbd⟩
  have hexp_pos : 0 < 1 - 2 * ℓ := by linarith
  set B : ℝ := (2 * C * (1 + 4 * Real.pi ^ 2) * N ^ (2 * (1 - ℓ)) *
      Real.sqrt (besselWeight 1)) / (T * Real.pi) + 1
  have hB_pos : 0 < B := by have := Real.sqrt_pos.2 (besselWeight_pos 1); dsimp only [B]; positivity
  set M : ℕ := max 2 (max (Nat.ceil (2 * N)) (Nat.ceil (B ^ ((1 - 2 * ℓ)⁻¹)) + 1))
  have hM2 : (2 : ℕ) ≤ M := le_max_left _ _
  have hM_ge2N : 2 * N ≤ (M : ℝ) :=
    (Nat.le_ceil (2 * N)).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
  have hM_gtB : B ^ ((1 - 2 * ℓ)⁻¹) < (M : ℝ) := by
    have : (Nat.ceil (B ^ ((1 - 2 * ℓ)⁻¹)) : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    linarith [Nat.le_ceil (B ^ ((1 - 2 * ℓ)⁻¹))]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let u : HPerZero 1 := cosMode 1 (M : ℤ) (by omega)
  let v : HPerZero 1 := sinMode 1 ((M + 1 : ℕ) : ℤ) (by omega)
  have hineq := hbd u v (cosMode_isReal 1 _ _) (sinMode_isReal 1 _ _)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hineq
  have hIu_sq := norm_sq_paperIOp_two_mode hℓ0 hℓ1 hN hm hM_ge2N (u := u)
    (fun k hk1 hk2 ↦ by simp [u, coeff_cosMode, hk1, hk2])
    (by simp [u, coeff_cosMode]) (by simp [u, coeff_cosMode])
  have hIv_sq := norm_sq_paperIOp_two_mode hℓ0 hℓ1 hN hm (n := M + 1)
    (by push_cast; linarith) (u := v)
    (fun k hk1 hk2 ↦ by dsimp only [v]; rw [coeff_sinMode]; split_ifs <;> first | rfl | omega)
    (by dsimp only [v]; rw [coeff_sinMode]; simp)
    (by dsimp only [v]; rw [coeff_sinMode]; split_ifs <;> first | omega | norm_num)
  have hprod_rhs : ‖paperIOp hℓ0 hℓ1 hN hm (PeriodicSobolev.inclusion hℓ1 u.1)‖ *
        ‖paperIOp hℓ0 hℓ1 hN hm (PeriodicSobolev.inclusion hℓ1 v.1)‖ ≤
      (1 + 4 * Real.pi ^ 2) * N ^ (2 * (1 - ℓ)) * (M : ℝ) ^ (2 * ℓ) := by
    have hM1_le : ((M + 1 : ℕ) : ℝ) ^ (2 * ℓ) ≤ 2 * (M : ℝ) ^ (2 * ℓ) :=
      (Real.rpow_le_rpow (y := 2 * (M : ℝ)) (by positivity)
        (by push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by omega : 1 ≤ M)])
        (by linarith)).trans <| by
        rw [Real.mul_rpow zero_le_two hM_pos.le]
        exact mul_le_mul_of_nonneg_right (by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 2 * ℓ ≤ 1))
          (by positivity)
    have hIv2 := (hIv_sq.trans (mul_le_mul_of_nonneg_left hM1_le (by positivity))).trans_eq
      (show ((1 + 4 * Real.pi ^ 2) / 2) * N ^ (2 * (1 - ℓ)) * (2 * (M : ℝ) ^ (2 * ℓ)) =
        (1 + 4 * Real.pi ^ 2) * N ^ (2 * (1 - ℓ)) * (M : ℝ) ^ (2 * ℓ) by ring)
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow]
    exact (mul_le_mul hIu_sq hIv2 (sq_nonneg _) (by positivity)).trans
      (by nlinarith [sq_nonneg ((1 + 4 * Real.pi ^ 2) * N ^ (2 * (1 - ℓ)) * (M : ℝ) ^ (2 * ℓ))])
  set w : HPer 1 := PeriodicSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 0 + 2)
    (invHelmholtz 0 (paperIOpSame 0 hm
      (hPerMulRight (by norm_num : (1 / 2 : ℝ) < 1) le_rfl (by norm_num) u.1
        (PeriodicSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
          (PeriodicSobolev.deriv v.1)))))
  have hw1 : w.coeff 1 =
      (besselWeight 1 : ℂ)⁻¹ * (((Real.pi / 2) * ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp only [w, PeriodicSobolev.coeff_inclusion, coeff_invHelmholtz, coeff_paperIOpSame,
      hm.1 1 (by simpa using hN), Complex.ofReal_one, one_mul, coeff_hPerMulRight]
    congr 1
    rw [tsum_eq_sum (s := {(M : ℤ), -(M : ℤ)}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [u, coeff_cosMode, hj.1, hj.2], Finset.sum_pair (by omega : (M : ℤ) ≠ -(M : ℤ))]
    simp only [u, v, coeff_cosMode, true_or, or_true, ↓reduceIte, PeriodicSobolev.coeff_deriv,
      scaledFreq_bbmScale, coeff_sinMode, show (1 - (M : ℤ)) ≠ ((M + 1 : ℕ) : ℤ) by omega,
      show (1 - (M : ℤ)) ≠ -((M + 1 : ℕ) : ℤ) by omega,
      show (1 - -(M : ℤ)) = ((M + 1 : ℕ) : ℤ) by omega, mul_zero, zero_add]
    push_cast; linear_combination -(((Real.pi : ℂ) * ((M : ℂ) + 1)) / 2) * Complex.I_mul_I
  have hw_ge : Real.pi / 2 * (M : ℝ) ≤ Real.sqrt (besselWeight 1) * ‖w‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow (Real.sqrt _), Real.sq_sqrt (besselWeight_nonneg 1)]
    have hc := mul_le_mul_of_nonneg_left (norm_sq_ge_coeff_sq w 1) (besselWeight_nonneg 1)
    rw [Real.rpow_one, hw1, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_nonneg 1), Real.norm_of_nonneg (by positivity),
      mul_pow, inv_pow, ← mul_assoc, ← mul_assoc, ← sq,
      mul_inv_cancel₀ (pow_ne_zero 2 (besselWeight_pos 1).ne'), one_mul] at hc
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by push_cast; linarith : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ)) (by positivity)) 2).trans hc
  have hcomb : (T * Real.pi / 2) * ((M : ℝ) ^ (2 * ℓ) * (M : ℝ) ^ (1 - 2 * ℓ)) ≤
      C * (1 + 4 * Real.pi ^ 2) * N ^ (2 * (1 - ℓ)) * Real.sqrt (besselWeight 1) *
        (M : ℝ) ^ (2 * ℓ) := by
    rw [← Real.rpow_add hM_pos, add_sub_cancel, Real.rpow_one]
    have h1 := mul_le_mul_of_nonneg_left hw_ge hT.le
    have h2 := mul_le_mul_of_nonneg_left
      (hineq.trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hprod_rhs hC.le)))
      (Real.sqrt_nonneg (besselWeight 1))
    linarith
  have hleB0 : (M : ℝ) ^ (1 - 2 * ℓ) ≤
      (2 * C * (1 + 4 * Real.pi ^ 2) * N ^ (2 * (1 - ℓ)) *
        Real.sqrt (besselWeight 1)) / (T * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [Real.rpow_pos_of_pos hM_pos (2 * ℓ)]
  have hMpow_gt : B < (M : ℝ) ^ (1 - 2 * ℓ) :=
    (show B = (B ^ ((1 - 2 * ℓ)⁻¹)) ^ (1 - 2 * ℓ) by
      rw [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one]).trans_lt
      (Real.rpow_lt_rpow (by positivity) hM_gtB hexp_pos)
  linarith

/-- Erratum 5 (Lemma 5.2): both shifted linear $I$-operator bounds fail for every valid damping
$(\beta, \gamma)$, $0 \le \ell \le 1$, and $N \ge 1$ when $\tau > 0$ because forcing history on
$[0, \tau]$ is omitted. Taking $\tau = 2$, $T = 1$, $\phi = 0$, and
$f(t) = \max(0, 1 - t)\cos(2\pi x)$ gives $I_N f \equiv 0$ on $[2, 3]$ while $I_N v(2) \neq 0$. -/
theorem erratum5_lemma5_2_counterexample {β γ ℓ N : ℝ}
    (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N)
    {m : ℤ → ℝ} (hm : IsPaperIMultiplier ℓ N m) :
    let τ : ℝ := 2
    let T : ℝ := 1
    ∃ f : ℝ → HPerZero (ℓ - 2), Continuous f ∧ (∀ t : ℝ, (f t).IsReal) ∧
      (∀ t ∈ Set.Icc τ (τ + T), paperIOpZeroSubTwo hℓ0 hℓ1 hN hm (f t) = 0) ∧
      (let Iv := linearMildSol β γ 1 (paperIOpZero hℓ0 hℓ1 hN hm 0)
        (fun s ↦ paperIOpZeroSubTwo hℓ0 hℓ1 hN hm (f s))
      0 < supNormIcc τ T Iv ∧ 0 < yNorm τ T Iv ∧
      (¬ ∃ C > 0, supNormIcc τ T Iv ≤
        ‖paperIOpZero hℓ0 hℓ1 hN hm 0‖ +
          C * supNormIcc τ T (fun s ↦ paperIOpZeroSubTwo hℓ0 hℓ1 hN hm (f s))) ∧
      (¬ ∃ C > 0, yNorm τ T Iv ≤
        C * ‖paperIOpZero hℓ0 hℓ1 hN hm 0‖ +
          C * supNormIcc τ T (fun s ↦ paperIOpZeroSubTwo hℓ0 hℓ1 hN hm (f s)))) := by
  let u₀ : HPerZero (ℓ - 2) := cosMode (ℓ - 2) 1 (by decide)
  let ψ : ℝ → ℝ := fun t ↦ max 0 (1 - t)
  let f : ℝ → HPerZero (ℓ - 2) := fun t ↦ ψ t • u₀
  have hψ_cont : Continuous ψ := by fun_prop
  have hf_cont : Continuous f := hψ_cont.smul continuous_const
  have hf_zero : ∀ t ∈ Set.Icc (2 : ℝ) (2 + 1),
      paperIOpZeroSubTwo hℓ0 hℓ1 hN hm (f t) = 0 := fun t ht ↦ by
    simp [f, show ψ t = 0 from max_eq_left (by linarith [ht.1])]
  set g : ℝ → HPerZero (1 - 2) := fun s ↦ paperIOpZeroSubTwo hℓ0 hℓ1 hN hm (f s)
  set Iv : ℝ → HPerZero 1 := linearMildSol β γ 1 (paperIOpZero hℓ0 hℓ1 hN hm 0) g
  have hIv_cont : ContinuousOn Iv (Set.Icc (2 : ℝ) (2 + 1)) :=
    (linearMildSol_continuousOn (by norm_num : (0 : ℝ) ≤ 3) _
      ((paperIOpZeroSubTwo hℓ0 hℓ1 hN hm).continuous.comp hf_cont).continuousOn).mono
      (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hre_pos : 0 < ((Iv 2).1.coeff 1).re := by
    let eval1 : HPerZero 1 →L[ℂ] ℂ :=
      (HPer.coeffCLM (ℓ := 1) 1).comp (hPerZeroSubmodule 1).subtypeL
    have heval1 (x : HPerZero 1) : eval1 x = x.1.coeff 1 := by simp [eval1]
    have hg_cont : Continuous (fun s ↦ bbmSemigroupOp β γ 1 (2 - s)
        (invHelmholtzSubTwo 1 (g s))) :=
      ((continuous_bbmSemigroupOp β γ 1).comp (continuous_const.sub continuous_id)).clm_apply
        ((invHelmholtzSubTwo 1).continuous.comp
          ((paperIOpZeroSubTwo hℓ0 hℓ1 hN hm).continuous.comp hf_cont))
    set F : ℝ → ℂ := fun s ↦ Complex.exp (((2 - s : ℝ) : ℂ) * bbmSymbol β γ 1) *
      ((besselWeight 1 : ℂ)⁻¹ * (((ψ s : ℝ) : ℂ) * (1 / 2 : ℂ)))
    set G : ℝ → ℂ := fun s ↦ Complex.exp (((2 - s : ℝ) : ℂ) * bbmSymbol β γ 1) *
      ((besselWeight 1 : ℂ)⁻¹ * (((1 - s : ℝ) : ℂ) * (1 / 2 : ℂ)))
    have hcoeff_s (s : ℝ) :
        (bbmSemigroupOp β γ 1 (2 - s) (invHelmholtzSubTwo 1 (g s))).1.coeff 1 = F s := by
      rw [coeff_bbmSemigroupOp, coeff_invHelmholtzSubTwo, coeff_paperIOpZeroSubTwo,
        hm.1 1 (by simpa using hN), Complex.ofReal_one, one_mul]
      change _ * (_ * (((ψ s : ℂ) • u₀.1).coeff 1)) = _
      rw [PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, coeff_cosMode]; simp [F]
    have hsplit : (Iv 2).1.coeff 1 = ∫ s in (0 : ℝ)..1, G s := by
      rw [← heval1, show Iv 2 = duhamelInt β γ 1 0 (fun s ↦ invHelmholtzSubTwo 1 (g s)) 2 by
          simp [Iv, linearMildSol_def], duhamelInt_def,
        ← ContinuousLinearMap.intervalIntegral_comp_comm eval1 (hg_cont.intervalIntegrable 0 2)]
      simp_rw [heval1, hcoeff_s]
      have hF : Continuous F := by dsimp only [F]; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable 0 1) (hF.intervalIntegrable 1 2),
        (intervalIntegral.integral_congr (a := (1 : ℝ)) (b := 2) fun s hs ↦ by
          rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
          simp [F, show ψ s = 0 from max_eq_left (by linarith [hs.1])]).trans
          intervalIntegral.integral_zero, add_zero]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        simp [F, G, show ψ s = 1 - s from max_eq_right (by linarith [hs.2])]
    set a : ℝ := (bbmSymbol β γ 1).re
    set b : ℝ := (bbmSymbol β γ 1).im
    have hre_int : ((Iv 2).1.coeff 1).re =
        (2 * besselWeight 1)⁻¹ * ∫ s in (0 : ℝ)..1,
          Real.exp ((2 - s) * a) * Real.cos ((2 - s) * b) * (1 - s) := by
      rw [hsplit, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
          ((by dsimp only [G]; fun_prop : Continuous G).intervalIntegrable 0 1),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [Function.comp_def, Complex.reCLM_apply, G]
      rw [show ((besselWeight 1 : ℂ)⁻¹ * (((1 - s : ℝ) : ℂ) * (1 / 2 : ℂ))) =
          ((((2 * besselWeight 1)⁻¹ * (1 - s) : ℝ) : ℂ)) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      dsimp only [a, b]; ring
    rw [hre_int]
    have ha_neg : a < 0 :=
      (bbmSymbol_re_le_neg_decayRate β γ (by decide : (1 : ℤ) ≠ 0)).trans_lt
        (neg_lt_zero.2 (bbmDecayRate_pos hγ))
    have hb_eq : b = -(2 * Real.pi / (1 + 4 * Real.pi ^ 2)) := by
      dsimp only [b]; rw [bbmSymbol_im, besselWeight_apply]; push_cast; ring
    have hmono : (∫ s in (0 : ℝ)..1, (Real.exp (2 * a) / 2) * (1 - s)) ≤
        ∫ s in (0 : ℝ)..1, Real.exp ((2 - s) * a) * Real.cos ((2 - s) * b) * (1 - s) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun s : ℝ ↦ (Real.exp (2 * a) / 2) * (1 - s)).intervalIntegrable
          0 1)
        ((by fun_prop : Continuous fun s : ℝ ↦
          Real.exp ((2 - s) * a) * Real.cos ((2 - s) * b) * (1 - s)).intervalIntegrable 0 1)
        fun s hs ↦ ?_
      set η : ℝ := 2 * Real.pi / (1 + 4 * Real.pi ^ 2)
      have hη_lt : η < 1 / 6 := by
        dsimp only [η]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_gt_three]
      have hcos : (1 / 2 : ℝ) ≤ Real.cos ((2 - s) * b) := by
        rw [hb_eq, mul_neg, Real.cos_neg, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi
          (mul_nonneg (by linarith [hs.2]) (by dsimp only [η]; positivity))
          (by nlinarith [hs.1, hs.2, Real.pi_gt_three])
          (by nlinarith [hs.1, hs.2, Real.pi_gt_three])
      have hexp := Real.exp_le_exp.2 (show 2 * a ≤ (2 - s) * a by nlinarith [hs.1, ha_neg])
      exact mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le]) (by linarith [hs.2])
    have hint_lin : ∫ s in (0 : ℝ)..1, (Real.exp (2 * a) / 2) * (1 - s) =
        Real.exp (2 * a) / 4 := by
      have h1x : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
        rw [show (fun x : ℝ ↦ 1 - x) = fun x ↦ 1 - id x from rfl,
          intervalIntegral.integral_sub intervalIntegrable_const
            (continuous_id.intervalIntegrable 0 1), intervalIntegral.integral_const]
        simp only [id_eq, integral_id]; norm_num
      rw [intervalIntegral.integral_const_mul, h1x]; ring
    exact mul_pos (inv_pos.2 (mul_pos two_pos (besselWeight_pos 1)))
      (lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num)) (hint_lin ▸ hmono))
  have hsup_pos : 0 < supNormIcc (2 : ℝ) 1 Iv :=
    (norm_pos_of_coeff_ne_zero fun hz ↦ by rw [hz, Complex.zero_re] at hre_pos; linarith).trans_le
      (norm_le_supNormIcc hIv_cont ⟨le_rfl, by norm_num⟩)
  have hy_pos : 0 < yNorm (2 : ℝ) 1 Iv := hsup_pos.trans_le (supNormIcc_le_yNorm (2 : ℝ) 1 Iv)
  have hsup_g : supNormIcc (2 : ℝ) 1 g = 0 := by
    rw [supNormIcc_congr (v := 0) fun s hs ↦ hf_zero s hs, supNormIcc_zero]
  have h0n : ‖paperIOpZero hℓ0 hℓ1 hN hm 0‖ = 0 := by simp
  refine ⟨f, hf_cont, fun _ ↦ (cosMode_isReal (ℓ - 2) 1 (by decide)).smul_real _, hf_zero,
    hsup_pos, hy_pos, ?_, ?_⟩
  · rintro ⟨C, _, hbd⟩
    change supNormIcc (2 : ℝ) 1 Iv ≤ ‖paperIOpZero hℓ0 hℓ1 hN hm 0‖ +
      C * supNormIcc (2 : ℝ) 1 g at hbd
    rw [h0n, hsup_g, mul_zero, add_zero] at hbd; linarith
  · rintro ⟨C, _, hbd⟩
    change yNorm (2 : ℝ) 1 Iv ≤ C * ‖paperIOpZero hℓ0 hℓ1 hN hm 0‖ +
      C * supNormIcc (2 : ℝ) 1 g at hbd
    rw [h0n, hsup_g, mul_zero, add_zero] at hbd; linarith

end Section5LemmasErrata

/-! ### Errata 6a–6b (Section 5: Eq. (5.7) and Lemma 5.5) -/

section Section5DecayErrata

/-- Erratum 6a (Eq. (5.7)): the claimed decay $|(I_N(a w)_x, I_N w)| \le
C N^{-3/2} \|I_N a\|_{H^1} \|I_N w\|_{H^1}^2$ fails for every $0 \le \ell \le 1$, family of
Section 5 frequency multipliers, and decay exponent $\alpha > 0$, witnessed by
$a(x) = \cos(2\pi x)$ and $w(x) = \cos(2\pi x) + \sin(4\pi x)$. -/
theorem erratum6a_eq5_7_counterexample {ℓ α : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hα : 0 < α)
    (m : ℝ → ℤ → ℝ) (hm : ∀ N : ℝ, 1 ≤ N → IsPaperIMultiplier ℓ N (m N)) :
    ¬ ∃ C > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (a w : HPerZero 1), a.IsReal → w.IsReal →
      ‖inner ℂ
          (paperIOpSame 0 (hm N hN)
            (PeriodicSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
              (PeriodicSobolev.deriv (hPerMul (by norm_num : (1 / 2 : ℝ) < 1) a.1 w.1))))
          (PeriodicSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (paperIOp hℓ0 hℓ1 hN (hm N hN) (PeriodicSobolev.inclusion hℓ1 w.1)))‖ ≤
        C * N ^ (-α) *
          ‖paperIOp hℓ0 hℓ1 hN (hm N hN) (PeriodicSobolev.inclusion hℓ1 a.1)‖ *
          ‖paperIOp hℓ0 hℓ1 hN (hm N hN) (PeriodicSobolev.inclusion hℓ1 w.1)‖ ^ 2 := by
  rintro ⟨C, hC, hbd⟩
  let a : HPerZero 1 := cosMode 1 1 (by decide)
  let w : HPerZero 1 := cosMode 1 1 (by decide) + sinMode 1 2 (by decide)
  set B : ℝ := 2 * C * ‖a.1‖ * ‖w.1‖ ^ 2 / Real.pi + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set N : ℝ := max 3 (B ^ (α⁻¹) + 1)
  have hN3 : (3 : ℝ) ≤ N := le_max_left _ _
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hineq := hbd N hN1 a w (cosMode_isReal 1 1 (by decide))
    ((cosMode_isReal 1 1 (by decide)).add (sinMode_isReal 1 2 (by decide)))
  have hm_low : ∀ k : ℤ, k ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) → m N k = 1 := fun k hk ↦ by
    refine (hm N hN1).1 k ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> linarith
  have hw_eval (k : ℤ) :
      w.1.coeff k = (if k = 1 ∨ k = -1 then (1 / 2 : ℂ) else 0) +
        (if k = 2 then -Complex.I / 2 else if k = -2 then Complex.I / 2 else 0) := by
    simp only [w, Submodule.coe_add, PeriodicSobolev.coeff_add, Pi.add_apply,
      coeff_cosMode, coeff_sinMode]
  have hIa : paperIOp hℓ0 hℓ1 hN1 (hm N hN1) (PeriodicSobolev.inclusion hℓ1 a.1) = a.1 := by
    refine PeriodicSobolev.ext (funext fun k ↦ ?_)
    rw [coeff_paperIOp, PeriodicSobolev.coeff_inclusion]
    by_cases hk : k = 1 ∨ k = -1
    · simp [hm_low k (by rcases hk with rfl | rfl <;> decide)]
    · simp [a, coeff_cosMode, hk]
  have hIw : paperIOp hℓ0 hℓ1 hN1 (hm N hN1) (PeriodicSobolev.inclusion hℓ1 w.1) = w.1 := by
    refine PeriodicSobolev.ext (funext fun k ↦ ?_)
    rw [coeff_paperIOp, PeriodicSobolev.coeff_inclusion]
    by_cases hk : k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2
    · simp [hm_low k (by rcases hk with rfl | rfl | rfl | rfl <;> decide)]
    · push Not at hk; simp [hw_eval, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
  have haw_coeff (k : ℤ) :
      (hPerMul (by norm_num : (1 / 2 : ℝ) < 1) a.1 w.1).coeff k =
        (1 / 2 : ℂ) * w.1.coeff (k - 1) + (1 / 2 : ℂ) * w.1.coeff (k + 1) := by
    rw [coeff_hPerMul, tsum_eq_sum (s := {(1 : ℤ), -1}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [a, coeff_cosMode, hj.1, hj.2], Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
    simp only [a, coeff_cosMode, true_or, or_true, ↓reduceIte, sub_neg_eq_add]
  have hinner : inner ℂ
      (paperIOpSame 0 (hm N hN1)
        (PeriodicSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
          (PeriodicSobolev.deriv (hPerMul (by norm_num : (1 / 2 : ℝ) < 1) a.1 w.1))))
      (PeriodicSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (paperIOp hℓ0 hℓ1 hN1 (hm N hN1) (PeriodicSobolev.inclusion hℓ1 w.1))) =
      -((Real.pi : ℂ) / 2) := by
    rw [hIw, hPer_inner_eq_tsum, tsum_eq_sum (s := {(1 : ℤ), -1, 2, -2}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [PeriodicSobolev.coeff_inclusion, hw_eval]; simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]]
    simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1, 2, -2} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({2, -2} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({-2} : Finset ℤ)),
      Finset.sum_singleton, Real.rpow_zero, Complex.ofReal_one, one_mul, coeff_paperIOpSame,
      PeriodicSobolev.coeff_inclusion, PeriodicSobolev.coeff_deriv, scaledFreq_bbmScale,
      hm_low 1 (by decide), hm_low (-1) (by decide), hm_low 2 (by decide), hm_low (-2) (by decide),
      haw_coeff, hw_eval]
    norm_num [RCLike.inner_apply, map_ofNat, map_inv₀, Complex.conj_I]
    linear_combination ((Real.pi : ℂ) / 2) * Complex.I_mul_I
  rw [hinner, hIa, hIw, norm_neg, norm_div, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le] at hineq
  have hcancel : N ^ (-α) * N ^ α = 1 := by
    rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
  have hNpow_le : N ^ α ≤ 2 * C * ‖a.1‖ * ‖w.1‖ ^ 2 / Real.pi := by
    have hmul := mul_le_mul_of_nonneg_right hineq (Real.rpow_nonneg hN_pos.le α)
    rw [show C * N ^ (-α) * ‖a.1‖ * ‖w.1‖ ^ 2 * N ^ α = C * ‖a.1‖ * ‖w.1‖ ^ 2 by
      linear_combination (C * ‖a.1‖ * ‖w.1‖ ^ 2) * hcancel] at hmul
    rw [le_div_iff₀ Real.pi_pos]; linarith
  have hNpow_gt : B < N ^ α :=
    (show B = (B ^ (α⁻¹)) ^ α by
      rw [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]).trans_lt
      (Real.rpow_lt_rpow (by positivity)
        (by linarith [le_max_right (3 : ℝ) (B ^ (α⁻¹) + 1)]) hα)
  linarith

private def err6bR : ℝ := (7 - 2 * Real.sqrt 10) / 3

private theorem err6bR_quad : 3 * err6bR ^ 2 - 14 * err6bR + 3 = 0 := by
  dsimp only [err6bR]; linear_combination (4 / 3 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)

private theorem err6bR_bounds : 0 < err6bR ∧ err6bR < 1 / 3 := by
  dsimp only [err6bR]
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10); have := Real.sqrt_nonneg 10
  constructor <;> nlinarith

private def err6bACoeff (k : ℤ) : ℂ :=
  if k % 2 = 0 ∧ k ≠ 0 then
    if 0 < k then -(17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) ^ (k.natAbs / 2)
    else (17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) ^ (k.natAbs / 2)
  else 0

private theorem err6bACoeff_even_pos {m : ℕ} (hm : 1 ≤ m) :
    err6bACoeff (2 * (m : ℤ)) =
      -(17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) ^ m := by
  simp [err6bACoeff, show (2 * (m : ℤ)) % 2 = 0 by omega, show (2 * (m : ℤ)) ≠ 0 by omega,
    show (0 : ℤ) < 2 * (m : ℤ) by omega, show (2 * (m : ℤ)).natAbs / 2 = m by omega]

private theorem err6bACoeff_summable :
    Summable (fun k : ℤ ↦ besselWeight k ^ (1 : ℝ) * ‖err6bACoeff k‖ ^ 2) := by
  have hsq_nat : ∀ n : ℕ, n ^ 2 ≤ 3 ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | _ | n
      · norm_num
      · norm_num
      · rw [pow_succ]
        exact (show (n + 3) ^ 2 ≤ (n + 2) ^ 2 * 3 by zify; nlinarith [Int.natCast_nonneg n]).trans
          (Nat.mul_le_mul_right 3 ih)
  have hnorm_k (k : ℤ) : ‖err6bACoeff k‖ ≤ (17 * Real.pi / 3) * err6bR ^ (k.natAbs / 2) := by
    dsimp only [err6bACoeff]
    split_ifs
    · simp [abs_of_pos Real.pi_pos, abs_of_pos err6bR_bounds.1]
    · simp [abs_of_pos Real.pi_pos, abs_of_pos err6bR_bounds.1]
    · rw [norm_zero]; exact mul_nonneg (by positivity) (pow_nonneg err6bR_bounds.1.le _)
  have hsum_even : Summable (fun m : ℕ ↦
      besselWeight ((2 * m : ℕ) : ℤ) ^ (1 : ℝ) * ‖err6bACoeff ((2 * m : ℕ) : ℤ)‖ ^ 2) := by
    refine ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left
      ((1 + 16 * Real.pi ^ 2) * (17 * Real.pi / 3) ^ 2)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (besselWeight_rpow_nonneg _ _) (sq_nonneg _)) fun m ↦ ?_
    have hbw : besselWeight ((2 * m : ℕ) : ℤ) ^ (1 : ℝ) ≤ (1 + 16 * Real.pi ^ 2) * 3 ^ m := by
      rw [Real.rpow_one, besselWeight_apply, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      have : (m : ℝ) ^ 2 ≤ 3 ^ m := by exact_mod_cast hsq_nat m
      have : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg Real.pi]
    have hnr : ‖err6bACoeff ((2 * m : ℕ) : ℤ)‖ ^ 2 ≤ (17 * Real.pi / 3) ^ 2 * (1 / 9 : ℝ) ^ m := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_k ((2 * m : ℕ) : ℤ)) 2
      rw [Int.natAbs_natCast, Nat.mul_div_right m two_pos, mul_pow, ← pow_mul, mul_comm m 2,
        pow_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
        (by nlinarith [err6bR_bounds.1, err6bR_bounds.2]) m) (sq_nonneg _))
    exact (mul_le_mul hbw hnr (sq_nonneg _) (by positivity)).trans_eq <| by
      rw [show (1 / 3 : ℝ) ^ m = (3 : ℝ) ^ m * (1 / 9 : ℝ) ^ m by rw [← mul_pow]; norm_num]; ring
  have hsum_nat : Summable (fun n : ℕ ↦
      besselWeight (n : ℤ) ^ (1 : ℝ) * ‖err6bACoeff (n : ℤ)‖ ^ 2) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp only at h; omega
    refine (Function.Injective.summable_iff hinj fun n hn ↦ ?_).1 hsum_even
    simp [err6bACoeff, show (n : ℤ) % 2 ≠ 0 from fun h ↦ hn ⟨n / 2, by dsimp only; omega⟩]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hsum_nat, hsum_nat.congr fun n ↦ ?_⟩
  rw [besselWeight_neg]; congr 2; dsimp only [err6bACoeff]; rw [Int.natAbs_neg]
  split_ifs <;> first | rfl | omega | rw [neg_mul, norm_neg]

/-- Erratum 6b (Lemma 5.5): mere boundedness of $\|I_N a\|_{Y^1_{\tau,T}}$ does not imply
exponential decay of solutions $w$ to Eq. (5.6) or $I_N w$ to Eq. (5.7). At
$\beta = -2\pi^2, \gamma = 1$, the smooth real-valued zero-mean pair
$a(x) = \frac{17\pi\sin(4\pi x)}{7 - 3\cos(4\pi x)}$ and
$w(x) = \sin(2\pi x) - \frac{3}{17}\sin(6\pi x) \neq 0$ satisfies
$\beta w - \gamma w_{xx} + (a w)_x = 0$, giving a non-decaying stationary solution. -/
theorem erratum6b_lemma5_5_counterexample :
    let β : ℝ := -2 * Real.pi ^ 2
    let γ : ℝ := 1
    max 0 (-β / (4 * Real.pi ^ 2)) < γ ∧
    ∃ a w : HPerZero 1, a.IsReal ∧ w.IsReal ∧ w ≠ 0 ∧
      ((β : ℂ) • PeriodicSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1) w.1 -
        (γ : ℂ) • PeriodicSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1 - 1 - 1)
          (PeriodicSobolev.deriv (PeriodicSobolev.deriv w.1)) +
        PeriodicSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1 - 1)
          (PeriodicSobolev.deriv (hPerMul (by norm_num : (1 / 2 : ℝ) < 1) a.1 w.1)) = 0) ∧
      (∀ (ℓ N T : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hN : 1 ≤ N) (hT : 0 < T)
          {m : ℤ → ℝ} (hm : IsPaperIMultiplier ℓ N m),
        (∃ M_a : ℝ, ∀ τ : ℝ, 0 ≤ τ →
          yNorm τ T (fun _ ↦ paperIOpZero hℓ0 hℓ1 hN hm (HPerZero.inclusion hℓ1 a)) ≤ M_a) ∧
        ¬ ∃ C > 0, ∃ γ₀ > 0, ∀ τ : ℝ, 0 ≤ τ →
          yNorm τ T (fun _ ↦ paperIOpZero hℓ0 hℓ1 hN hm (HPerZero.inclusion hℓ1 w)) ≤
            C * Real.exp (-2 * γ₀ * τ)) := by
  refine ⟨by rw [show -(-2 * Real.pi ^ 2) / (4 * Real.pi ^ 2) = 1 / 2 from
    (div_eq_iff (by positivity : 4 * Real.pi ^ 2 ≠ 0)).2 (by ring)]; norm_num, ?_⟩
  let a : HPerZero 1 := HPerZero.mkOfCoeff err6bACoeff (by simp [err6bACoeff]) err6bACoeff_summable
  let w : HPerZero 1 := sinMode 1 1 (by decide) - ((3 / 17 : ℝ) • sinMode 1 3 (by decide))
  have ha_coeff (k : ℤ) : a.1.coeff k = err6bACoeff k := HPerZero.coeff_mkOfCoeff _ _ _ k
  have ha_real : a.IsReal := by
    rw [HPerZero.isReal_iff]; intro k; rw [ha_coeff, ha_coeff]
    dsimp only [err6bACoeff]; rw [Int.natAbs_neg]
    split_ifs <;> first | omega | simp [Complex.conj_I, neg_div, neg_mul]
  have hw_real : w.IsReal :=
    (sinMode_isReal 1 1 (by decide)).sub ((sinMode_isReal 1 3 (by decide)).smul_real _)
  have hw_coeff (k : ℤ) :
      w.1.coeff k =
        (if k = 1 then -Complex.I / 2 else if k = -1 then Complex.I / 2 else 0) -
        ((3 / 17 : ℝ) : ℂ) *
          (if k = 3 then -Complex.I / 2 else if k = -3 then Complex.I / 2 else 0) := by
    change (sinMode 1 1 (by decide)).1.coeff k -
      (((3 / 17 : ℝ) : ℂ) • (sinMode 1 3 (by decide)).1).coeff k = _
    rw [PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, coeff_sinMode, coeff_sinMode]
  have haw_pos_coeff (k : ℤ) (hk : 0 ≤ k) :
      (hPerMul (by norm_num : (1 / 2 : ℝ) < 1) a.1 w.1).coeff k =
        if k = 1 then (Real.pi : ℂ) / 2 else if k = 3 then -((Real.pi : ℂ) / 2) else 0 := by
    rw [hPerMul_comm, coeff_hPerMul, tsum_eq_sum (s := {(1 : ℤ), -1, 3, -3}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hw_coeff]; simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]]
    simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({-1, 3, -3} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({3, -3} : Finset ℤ)),
      Finset.sum_insert (by decide : (3 : ℤ) ∉ ({-3} : Finset ℤ)),
      Finset.sum_singleton, hw_coeff, sub_neg_eq_add, ha_coeff]
    have hquadC : 3 * (err6bR : ℂ) ^ 2 - 14 * (err6bR : ℂ) + 3 = 0 := by exact_mod_cast err6bR_quad
    by_cases heven : k % 2 = 0
    · simp [show k ≠ 1 by omega, show k ≠ 3 by omega, err6bACoeff,
        show (k - 1) % 2 ≠ 0 by omega, show (k + 1) % 2 ≠ 0 by omega,
        show (k - 3) % 2 ≠ 0 by omega, show (k + 3) % 2 ≠ 0 by omega]
    · by_cases hk1 : k = 1
      · subst hk1; norm_num
        rw [show err6bACoeff 0 = 0 by simp [err6bACoeff],
          show err6bACoeff 2 = -(17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) by
            simpa using err6bACoeff_even_pos (m := 1) (by omega),
          show err6bACoeff (-2) = (17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) by
            simp [err6bACoeff],
          show err6bACoeff 4 = -(17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) ^ 2 by
            simpa using err6bACoeff_even_pos (m := 2) (by omega)]
        ring_nf; simp only [Complex.I_sq]; linear_combination -((Real.pi : ℂ) / 6) * hquadC
      · by_cases hk3 : k = 3
        · subst hk3; norm_num
          rw [show err6bACoeff 0 = 0 by simp [err6bACoeff],
            show err6bACoeff 2 = -(17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) by
              simpa using err6bACoeff_even_pos (m := 1) (by omega),
            show err6bACoeff 4 = -(17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) ^ 2 by
              simpa using err6bACoeff_even_pos (m := 2) (by omega),
            show err6bACoeff 6 = -(17 * (Real.pi : ℂ) * Complex.I / 3) * (err6bR : ℂ) ^ 3 by
              simpa using err6bACoeff_even_pos (m := 3) (by omega)]
          ring_nf; simp only [Complex.I_sq]
          linear_combination ((Real.pi : ℂ) * (1 - (err6bR : ℂ)) / 6) * hquadC
        · set m : ℕ := ((k - 3) / 2).toNat
          simp only [hk1, hk3, ↓reduceIte]; norm_num
          rw [show k - 3 = 2 * (m : ℤ) by omega,
            show k - 1 = 2 * ((m + 1 : ℕ) : ℤ) by omega,
            show k + 1 = 2 * ((m + 2 : ℕ) : ℤ) by omega,
            show k + 3 = 2 * ((m + 3 : ℕ) : ℤ) by omega,
            err6bACoeff_even_pos (by omega : 1 ≤ m),
            err6bACoeff_even_pos (by omega : 1 ≤ m + 1),
            err6bACoeff_even_pos (by omega : 1 ≤ m + 2),
            err6bACoeff_even_pos (by omega : 1 ≤ m + 3)]
          simp only [pow_succ]
          linear_combination
            ((Real.pi : ℂ) * Complex.I ^ 2 * (err6bR : ℂ) ^ m * ((err6bR : ℂ) - 1) / 6) * hquadC
  have haw_coeff (k : ℤ) :
      (hPerMul (by norm_num : (1 / 2 : ℝ) < 1) a.1 w.1).coeff k =
        if k = 1 ∨ k = -1 then (Real.pi : ℂ) / 2
        else if k = 3 ∨ k = -3 then -((Real.pi : ℂ) / 2) else 0 := by
    rcases le_or_gt 0 k with hk | hk
    · rw [haw_pos_coeff k hk]; split_ifs <;> first | rfl | omega
    · have hreal := (PeriodicSobolev.isRealValued_iff _).1
        (hPerMul_isReal (by norm_num : (1 / 2 : ℝ) < 1)
          ((PeriodicSobolev.isRealValued_iff a.1).2 ((HPerZero.isReal_iff a).1 ha_real))
          ((PeriodicSobolev.isRealValued_iff w.1).2 ((HPerZero.isReal_iff w).1 hw_real))) (-k)
      rw [neg_neg] at hreal; rw [hreal, haw_pos_coeff (-k) (by omega)]
      split_ifs <;> first | omega | simp
  have hpde : ((-2 * Real.pi ^ 2 : ℝ) : ℂ) •
        PeriodicSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1) w.1 -
      ((1 : ℝ) : ℂ) • PeriodicSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1 - 1 - 1)
        (PeriodicSobolev.deriv (PeriodicSobolev.deriv w.1)) +
      PeriodicSobolev.inclusion (by norm_num : (-1 : ℝ) ≤ 1 - 1)
        (PeriodicSobolev.deriv (hPerMul (by norm_num : (1 / 2 : ℝ) < 1) a.1 w.1)) = 0 := by
    refine PeriodicSobolev.ext (funext fun k ↦ ?_)
    simp only [PeriodicSobolev.coeff_add, PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_smul,
      PeriodicSobolev.coeff_inclusion, PeriodicSobolev.coeff_deriv, PeriodicSobolev.coeff_zero,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, scaledFreq_bbmScale,
      hw_coeff, haw_coeff]
    by_cases hk : k = 1 ∨ k = -1 ∨ k = 3 ∨ k = -3
    · rcases hk with rfl | rfl | rfl | rfl
      · norm_num; linear_combination (2 * (Real.pi : ℂ) ^ 2 * Complex.I) * Complex.I_mul_I
      · norm_num; linear_combination -(2 * (Real.pi : ℂ) ^ 2 * Complex.I) * Complex.I_mul_I
      · norm_num; linear_combination -(54 / 17 * (Real.pi : ℂ) ^ 2 * Complex.I) * Complex.I_mul_I
      · norm_num; linear_combination (54 / 17 * (Real.pi : ℂ) ^ 2 * Complex.I) * Complex.I_mul_I
    · push Not at hk; simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
  refine ⟨a, w, ha_real, hw_real,
    fun h0 ↦ by have hc1 : w.1.coeff 1 = 0 := by rw [h0]; simp;
                rw [hw_coeff] at hc1; norm_num at hc1,
    hpde, fun ℓ N T hℓ0 hℓ1 hN hT m hm ↦ ?_⟩
  set Ia := paperIOpZero hℓ0 hℓ1 hN hm (HPerZero.inclusion hℓ1 a)
  set Iw := paperIOpZero hℓ0 hℓ1 hN hm (HPerZero.inclusion hℓ1 w)
  refine ⟨⟨(1 + Real.sqrt T) * ‖Ia‖, fun τ _ ↦
    (yNorm_le_one_add_sqrt_mul_supNormIcc continuousOn_const).trans
      (mul_le_mul_of_nonneg_left (supNormIcc_le (norm_nonneg Ia) fun _ _ ↦ le_rfl)
        (by positivity))⟩, ?_⟩
  rintro ⟨C, hC, γ₀, hγ₀, hdec⟩
  have hIw_pos : 0 < ‖Iw‖ := norm_pos_of_coeff_ne_zero (k := 1) (by
    simp only [Iw, coeff_paperIOpZero, HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion,
      hm.1 1 (by simpa using hN), Complex.ofReal_one, one_mul, hw_coeff]; norm_num)
  set τ : ℝ := max 0 (Real.log (2 * C / ‖Iw‖) / (2 * γ₀))
  have hmul : -2 * γ₀ * τ ≤ -Real.log (2 * C / ‖Iw‖) := by
    have hτ : Real.log (2 * C / ‖Iw‖) / (2 * γ₀) ≤ τ := le_max_right _ _
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * γ₀)).1 hτ]
  have hexp_le : C * Real.exp (-2 * γ₀ * τ) ≤ ‖Iw‖ / 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmul) hC.le).trans_eq <| by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, mul_div_assoc', mul_comm C ‖Iw‖,
        mul_div_mul_right ‖Iw‖ 2 hC.ne']
  linarith [hdec τ (le_max_left _ _),
    norm_le_yNorm (u := fun _ ↦ Iw) continuousOn_const
      (show τ ∈ Set.Icc τ (τ + T) from ⟨le_rfl, by linarith⟩)]

end Section5DecayErrata

/-! ### Erratum 7 (Remark 5.6: cubic generalized BBM $p = 3$, $\ell = 1/6$) -/

section Remark56Erratum

private def err7UCoeff (k : ℤ) : ℂ :=
  if k = 0 then 0
  else if k.natAbs = 2 ^ (Nat.log 2 k.natAbs) then
    ((((2 : ℝ) ^ (-(Nat.log 2 k.natAbs : ℝ) / 6) / ((Nat.log 2 k.natAbs : ℝ) + 1) : ℝ)) : ℂ)
  else 0

private theorem err7UCoeff_summable :
    Summable (fun k : ℤ ↦ besselWeight k ^ (1 / 6 : ℝ) * ‖err7UCoeff k‖ ^ 2) := by
  have hp : Summable (fun m : ℕ ↦ (1 + 4 * Real.pi ^ 2) ^ (1 / 6 : ℝ) *
      (1 / ((m : ℝ) + 1) ^ 2)) :=
    (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))).congr
      fun m ↦ by push_cast; rfl).mul_left _
  have hsum_pow : Summable (fun m : ℕ ↦
      besselWeight ((2 ^ m : ℕ) : ℤ) ^ (1 / 6 : ℝ) * ‖err7UCoeff ((2 ^ m : ℕ) : ℤ)‖ ^ 2) := by
    refine hp.of_nonneg_of_le (fun _ ↦ mul_nonneg (besselWeight_rpow_nonneg _ _) (sq_nonneg _))
      fun m ↦ ?_
    rw [show err7UCoeff ((2 ^ m : ℕ) : ℤ) =
        ((((2 : ℝ) ^ (-(m : ℝ) / 6) / ((m : ℝ) + 1) : ℝ)) : ℂ) by simp [err7UCoeff],
      Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow]
    have hbw : besselWeight ((2 ^ m : ℕ) : ℤ) ≤ (1 + 4 * Real.pi ^ 2) * ((2 : ℝ) ^ m) ^ 2 := by
      rw [besselWeight_apply, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      have : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
      nlinarith [sq_nonneg Real.pi]
    have hbw_r : besselWeight ((2 ^ m : ℕ) : ℤ) ^ (1 / 6 : ℝ) ≤
        (1 + 4 * Real.pi ^ 2) ^ (1 / 6 : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 3) := by
      refine (Real.rpow_le_rpow (besselWeight_nonneg _) hbw (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast ((2 : ℝ) ^ m) 2,
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      congr 2; push_cast; ring
    have hcancel : (2 : ℝ) ^ ((m : ℝ) / 3) * ((2 : ℝ) ^ (-(m : ℝ) / 6)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add two_pos, show (m : ℝ) / 3 + -(m : ℝ) / 6 * 2 = 0 by ring, Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_right hbw_r (by positivity)).trans_eq <| by
      rw [mul_assoc, ← mul_div_assoc, hcancel]
  have hsum_nat : Summable (fun n : ℕ ↦
      besselWeight (n : ℤ) ^ (1 / 6 : ℝ) * ‖err7UCoeff (n : ℤ)‖ ^ 2) := by
    refine (Function.Injective.summable_iff (Nat.pow_right_injective le_rfl) fun n hn ↦ ?_).1
      hsum_pow
    have hnot : n ≠ 2 ^ (Nat.log 2 n) := fun h ↦ hn ⟨Nat.log 2 n, h.symm⟩
    have hc0 : err7UCoeff (n : ℤ) = 0 := by
      dsimp only [err7UCoeff]; split_ifs with _ h2
      · rfl
      · exact absurd (by simpa using h2) hnot
      · rfl
    simp [hc0]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hsum_nat, hsum_nat.congr fun n ↦ ?_⟩
  rw [besselWeight_neg]; congr 2; dsimp only [err7UCoeff]; rw [Int.natAbs_neg]
  split_ifs <;> first | rfl | omega

private theorem two_rpow_div_six_ge (m : ℕ) :
    ((m : ℝ) + 1) / 27000 ≤ (2 : ℝ) ^ ((m : ℝ) / 6) / ((m : ℝ) + 1) ^ 2 := by
  have hbase : (31 / 30 : ℝ) ≤ (2 : ℝ) ^ (1 / 18 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity)
      (by norm_num : (31 / 30 : ℝ) ^ (18 : ℕ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 18)
    rwa [← Real.rpow_natCast (31 / 30 : ℝ) 18, ← Real.rpow_mul (by positivity),
      show ((18 : ℕ) : ℝ) * (1 / 18 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hbern : ((m : ℝ) + 1) / 30 ≤ (2 : ℝ) ^ ((m : ℝ) / 18) := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 30) m
    have h2 : (1 + (1 / 30 : ℝ)) ^ m ≤ (2 : ℝ) ^ ((m : ℝ) / 18) :=
      (pow_le_pow_left₀ (by positivity) (by norm_num; exact hbase) m).trans_eq <| by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul zero_le_two]; congr 1; ring
    linarith
  have hcube : (((m : ℝ) + 1) / 30) ^ 3 ≤ (2 : ℝ) ^ ((m : ℝ) / 6) :=
    (pow_le_pow_left₀ (by positivity) hbern 3).trans_eq <| by
      rw [← Real.rpow_natCast _ 3, Nat.cast_ofNat, ← Real.rpow_mul zero_le_two]; congr 1; ring
  rw [le_div_iff₀ (by positivity), div_pow, show (30 : ℝ) ^ 3 = 27000 by norm_num] at *
  linarith

/-- Erratum 7 (Remark 5.6): for cubic generalized BBM ($p = 3$) at $\ell = 1/6 \in [1/2 - 1/p, 1)$,
choosing $N \in \mathbb{N}$ large cannot make
$\gamma_1 = \gamma' - \frac{1}{8\pi^2} - C N^{-3/2+\varepsilon} \|I_N u\|_{H^1}^2$ positive.
There exists a real-valued zero-mean $u \in H^{1/6}_{\mathrm{per},0}(\mathbb{T})$ with
$N^{-3/2} \|I_N u\|_{H^1}^2 \to +\infty$, and for every $\gamma' \in \mathbb{R}$, $C > 0$, and
$\varepsilon \ge 0$, a real scaling of $u$ makes $\gamma_1 \le 0$ for every $N \ge 1$. -/
theorem erratum7_remark5_6_p3_counterexample
    (m : ℕ → ℤ → ℝ) (hm : ∀ N : ℕ, 1 ≤ N → IsPaperIMultiplier (1 / 6) (N : ℝ) (m N)) :
    (∃ u : HPerZero (1 / 6), u.IsReal ∧
      Tendsto (fun N : ℕ ↦
        if hN : 1 ≤ N then
          (N : ℝ) ^ (-(3 / 2 : ℝ)) *
            ‖paperIOpZero (by norm_num) (by norm_num) (by exact_mod_cast hN) (hm N hN) u‖ ^ 2
        else 0) atTop atTop) ∧
    (∀ (γ' C ε : ℝ), 0 < C → 0 ≤ ε →
      ∃ u : HPerZero (1 / 6), u.IsReal ∧
        ∀ (N : ℕ) (hN : 1 ≤ N),
          γ' - 1 / (8 * Real.pi ^ 2) -
            C * (N : ℝ) ^ (-(3 / 2 : ℝ) + ε) *
              ‖paperIOpZero (by norm_num) (by norm_num)
                (by exact_mod_cast hN) (hm N hN) u‖ ^ 2 ≤ 0) := by
  let u : HPerZero (1 / 6) :=
    HPerZero.mkOfCoeff err7UCoeff (by simp [err7UCoeff]) err7UCoeff_summable
  have hu_coeff (k : ℤ) : u.1.coeff k = err7UCoeff k := HPerZero.coeff_mkOfCoeff _ _ _ k
  have hu_real : u.IsReal := by
    rw [HPerZero.isReal_iff]; intro k; rw [hu_coeff, hu_coeff]
    dsimp only [err7UCoeff]; rw [Int.natAbs_neg]; split_ifs <;> first | omega | simp
  have hlower : ∀ (N : ℕ) (hN : 1 ≤ N),
      (Real.sqrt 2 * Real.pi ^ 2 / 27000) * ((Nat.log 2 N : ℝ) + 1) ≤
        (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          ‖paperIOpZero (by norm_num) (by norm_num) (by exact_mod_cast hN) (hm N hN) u‖ ^ 2 := by
    intro N hN
    set Iu := paperIOpZero (by norm_num) (by norm_num) (by exact_mod_cast hN) (hm N hN) u
    set j : ℕ := Nat.log 2 N
    set k : ℤ := ((2 ^ j : ℕ) : ℤ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hIu_ge : 4 * Real.pi ^ 2 * (2 : ℝ) ^ (5 * (j : ℝ) / 3) / ((j : ℝ) + 1) ^ 2 ≤ ‖Iu‖ ^ 2 := by
      have hm_k : m N k = 1 := (hm N hN).1 k (by
        rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
        exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      have hc := norm_sq_ge_coeff_sq Iu.1 k
      rw [Real.rpow_one, ← HPerZero.norm_eq, coeff_paperIOpZero, hm_k,
        Complex.ofReal_one, one_mul, hu_coeff,
        show err7UCoeff k = ((((2 : ℝ) ^ (-(j : ℝ) / 6) / ((j : ℝ) + 1) : ℝ)) : ℂ) by
          simp [k, err7UCoeff],
        Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow] at hc
      have hbw_ge : 4 * Real.pi ^ 2 * ((2 : ℝ) ^ j) ^ 2 ≤ besselWeight k := by
        rw [besselWeight_apply, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith [sq_nonneg Real.pi]
      have hpow53 : ((2 : ℝ) ^ j) ^ 2 * ((2 : ℝ) ^ (-(j : ℝ) / 6)) ^ 2 =
          (2 : ℝ) ^ (5 * (j : ℝ) / 3) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 2, ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(j : ℝ) / 6)) 2,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
      exact ((show _ = (4 * Real.pi ^ 2 * ((2 : ℝ) ^ j) ^ 2) *
          (((2 : ℝ) ^ (-(j : ℝ) / 6)) ^ 2 / ((j : ℝ) + 1) ^ 2) by rw [← hpow53]; ring).le.trans
        (mul_le_mul_of_nonneg_right hbw_ge (by positivity))).trans hc
    have hNrpow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (-(3 * (j : ℝ) / 2)) ≤
        (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hle : (N : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
        have h : (N : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
        simpa [pow_succ, mul_comm] using h
      refine le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_nonpos hN_pos hle (by norm_num))
      rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul zero_le_two]; congr 2; ring
    have h4sqrt : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * 4 = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add two_pos]; norm_num
    have hexp_sub : (2 : ℝ) ^ (-(3 * (j : ℝ) / 2)) * (2 : ℝ) ^ (5 * (j : ℝ) / 3) =
        (2 : ℝ) ^ ((j : ℝ) / 6) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    calc (Real.sqrt 2 * Real.pi ^ 2 / 27000) * ((j : ℝ) + 1)
        = (Real.sqrt 2 * Real.pi ^ 2) * (((j : ℝ) + 1) / 27000) := by ring
      _ ≤ (Real.sqrt 2 * Real.pi ^ 2) * ((2 : ℝ) ^ ((j : ℝ) / 6) / ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (two_rpow_div_six_ge j) (by positivity)
      _ = ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (-(3 * (j : ℝ) / 2))) *
            (4 * Real.pi ^ 2 * (2 : ℝ) ^ (5 * (j : ℝ) / 3) / ((j : ℝ) + 1) ^ 2) := by
          rw [← h4sqrt, ← hexp_sub]; ring
      _ ≤ _ := mul_le_mul hNrpow hIu_ge (by positivity) (by positivity)
  set c : ℝ := Real.sqrt 2 * Real.pi ^ 2 / 27000
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨⟨u, hu_real, ?_⟩, fun γ' C ε hC hε ↦ ?_⟩
  · rw [Filter.tendsto_atTop_atTop]; intro M
    refine ⟨2 ^ Nat.ceil (M / c), fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (Nat.one_le_two_pow).trans hN
    simp only [hN1, ↓reduceDIte]
    have hlog : (Nat.ceil (M / c) : ℝ) ≤ (Nat.log 2 N : ℝ) := by
      exact_mod_cast (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 hN
    have hMle : M ≤ c * ((Nat.log 2 N : ℝ) + 1) := by
      linarith [(div_le_iff₀ hc_pos).1 (show M / c ≤ (Nat.log 2 N : ℝ) + 1 by
        linarith [Nat.le_ceil (M / c)])]
    exact hMle.trans (hlower N hN1)
  · set lam : ℝ := Real.sqrt (max 0 (γ' / (C * c)))
    refine ⟨lam • u, hu_real.smul_real lam, fun N hN ↦ ?_⟩
    set I_N := paperIOpZero (by norm_num) (by norm_num) (by exact_mod_cast hN) (hm N hN)
    have hNeps : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(3 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
    have hnorm_smul : ‖I_N (lam • u)‖ ^ 2 = lam ^ 2 * ‖I_N u‖ ^ 2 := by
      have hsmul : (lam • u : HPerZero (1 / 6)) = (lam : ℂ) • u := rfl
      rw [hsmul, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    have hlam2 : γ' / (C * c) ≤ lam ^ 2 := by
      dsimp only [lam]; rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
    have hlow1 : c ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) * ‖I_N u‖ ^ 2 :=
      (le_mul_of_one_le_right hc_pos.le
        (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)])).trans (hlower N hN)
    have hterm_ge : γ' ≤ C * (N : ℝ) ^ (-(3 / 2 : ℝ) + ε) * ‖I_N (lam • u)‖ ^ 2 := by
      rw [hnorm_smul]
      calc γ' = C * c * (γ' / (C * c)) := by rw [mul_div_cancel₀ _ (by positivity : C * c ≠ 0)]
        _ ≤ C * c * lam ^ 2 := mul_le_mul_of_nonneg_left hlam2 (by positivity)
        _ = C * lam ^ 2 * c := by ring
        _ ≤ C * lam ^ 2 * ((N : ℝ) ^ (-(3 / 2 : ℝ)) * ‖I_N u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlow1 (by positivity)
        _ ≤ C * lam ^ 2 * ((N : ℝ) ^ (-(3 / 2 : ℝ) + ε) * ‖I_N u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNeps (sq_nonneg _))
              (by positivity)
        _ = _ := by ring
    linarith [show (0 : ℝ) < 1 / (8 * Real.pi ^ 2) by positivity]

/-- Direct negation form of Erratum 7 (Remark 5.6, `BBM_new_T-2.tex:1389-1390`): for every
admissible $I$-multiplier family on $H^{1/6}_{\mathrm{per},0}(\mathbb{T})$ and every
$\gamma' \in \mathbb{R}$, $C > 0$, $\varepsilon \ge 0$, it is false that every real-valued
zero-mean $u \in H^{1/6}_{\mathrm{per},0}(\mathbb{T})$ admits $N \ge 1$ making
$\gamma' - \frac{1}{8\pi^2} - C N^{-3/2+\varepsilon} \|I_N u\|_{H^1}^2 > 0$. -/
theorem erratum7_remark5_6_p3_refutation
    (m : ℕ → ℤ → ℝ) (hm : ∀ N : ℕ, 1 ≤ N → IsPaperIMultiplier (1 / 6) (N : ℝ) (m N))
    (γ' C ε : ℝ) (hC : 0 < C) (hε : 0 ≤ ε) :
    ¬ ∀ u : HPerZero (1 / 6), u.IsReal →
        ∃ (N : ℕ) (hN : 1 ≤ N),
          0 < γ' - 1 / (8 * Real.pi ^ 2) -
            C * (N : ℝ) ^ (-(3 / 2 : ℝ) + ε) *
              ‖paperIOpZero (by norm_num) (by norm_num)
                (by exact_mod_cast hN) (hm N hN) u‖ ^ 2 := by
  intro hall
  obtain ⟨u, hu_real, hle⟩ := (erratum7_remark5_6_p3_counterexample m hm).2 γ' C ε hC hε
  obtain ⟨N, hN, hpos⟩ := hall u hu_real
  linarith [hle N hN]

end Remark56Erratum

end Papers.arxiv_2607_23431
