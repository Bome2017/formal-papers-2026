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

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Smoothing $I$-Operator, Bilinear Estimates, and Cubic Commutator Bounds

Formalization of the Colliander–Keel–Staffilani–Takaoka–Tao $I$-operator $I_N$ on periodic
Sobolev spaces $H^\ell_{\mathrm{per}}(\mathbb{T})$ ($0 \le \ell \le 1$, $N \ge 1$), its norm
equivalences, commutation with the damped BBM semigroup and mild solutions, the $N$-uniform
bilinear estimate (repaired Lemma 5.1), repaired Lemma 5.2, and the sharp $N^{-3/2}$ cubic
commutator bound under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology

/-! ### Section 1: Frequency multiplier $m_N$ and weight comparisons -/

section IMultiplier

/-- The smoothing frequency multiplier $m_N(k) = \min(1, (N / |k|)^{1 - \ell})$ on $\mathbb{Z}$. -/
def iMultiplier (N ℓ : ℝ) (k : ℤ) : ℝ :=
  if |(k : ℝ)| ≤ N then 1 else (N / |(k : ℝ)|) ^ (1 - ℓ)

theorem iMultiplier_def (N ℓ : ℝ) :
    iMultiplier N ℓ = fun k : ℤ ↦ if |(k : ℝ)| ≤ N then 1 else (N / |(k : ℝ)|) ^ (1 - ℓ) := by rfl

@[grind =] theorem iMultiplier_apply (N ℓ : ℝ) (k : ℤ) :
    iMultiplier N ℓ k = if |(k : ℝ)| ≤ N then 1 else (N / |(k : ℝ)|) ^ (1 - ℓ) := by rfl

@[grind =] theorem iMultiplier_of_le {N ℓ : ℝ} {k : ℤ} (hk : |(k : ℝ)| ≤ N) :
    iMultiplier N ℓ k = 1 := by
  rw [iMultiplier_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

theorem iMultiplier_of_gt {N ℓ : ℝ} {k : ℤ} (hk : N < |(k : ℝ)|) :
    iMultiplier N ℓ k = (N / |(k : ℝ)|) ^ (1 - ℓ) := by
  rw [iMultiplier_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hk)

@[simp, grind =] theorem iMultiplier_zero {N : ℝ} (hN : 0 ≤ N) (ℓ : ℝ) :
    iMultiplier N ℓ 0 = 1 := iMultiplier_of_le (by simpa using hN)

@[simp, grind =] theorem iMultiplier_neg (N ℓ : ℝ) (k : ℤ) :
    iMultiplier N ℓ (-k) = iMultiplier N ℓ k := by simp [iMultiplier_apply]

theorem iMultiplier_pos {N : ℝ} (hN : 0 < N) (ℓ : ℝ) (k : ℤ) : 0 < iMultiplier N ℓ k := by
  rw [iMultiplier_apply]; split_ifs with hk
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (div_pos hN (hN.trans (not_le.1 hk))) (1 - ℓ)

theorem iMultiplier_nonneg {N : ℝ} (hN : 0 < N) (ℓ : ℝ) (k : ℤ) : 0 ≤ iMultiplier N ℓ k :=
  (iMultiplier_pos hN ℓ k).le

theorem iMultiplier_le_one {N ℓ : ℝ} (hN : 0 < N) (hℓ1 : ℓ ≤ 1) (k : ℤ) :
    iMultiplier N ℓ k ≤ 1 := by
  rw [iMultiplier_apply]; split_ifs with hk
  · exact le_rfl
  · have hlt := not_le.1 hk
    exact Real.rpow_le_one (div_nonneg hN.le (hN.trans hlt).le)
      ((div_le_one (hN.trans hlt)).2 hlt.le) (by linarith)

theorem iMultiplier_anti {N ℓ : ℝ} (hN : 0 < N) (hℓ1 : ℓ ≤ 1) {k₁ k₂ : ℤ}
    (h : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)|) : iMultiplier N ℓ k₂ ≤ iMultiplier N ℓ k₁ := by
  by_cases h1 : |(k₁ : ℝ)| ≤ N
  · rw [iMultiplier_of_le h1]; exact iMultiplier_le_one hN hℓ1 k₂
  · push Not at h1; have h2 : N < |(k₂ : ℝ)| := h1.trans_le h
    rw [iMultiplier_of_gt h1, iMultiplier_of_gt h2]
    exact Real.rpow_le_rpow (div_nonneg hN.le (hN.trans h2).le)
      (div_le_div_of_nonneg_left hN.le (hN.trans h1) h) (by linarith)

private theorem iMultiplier_sq_of_gt {N ℓ : ℝ} (hN : 0 < N) {k : ℤ} (hk : N < |(k : ℝ)|) :
    iMultiplier N ℓ k ^ 2 = (N / |(k : ℝ)|) ^ (2 * (1 - ℓ)) := by
  rw [iMultiplier_of_gt hk, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
    ← Real.rpow_mul (div_nonneg hN.le (hN.trans hk).le), mul_comm (1 - ℓ) 2]

private theorem abs_sq_rpow_mul_div {N ℓ x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    (x ^ 2) ^ (1 - ℓ) * (N / x) ^ (2 * (1 - ℓ)) = N ^ (2 * (1 - ℓ)) := by
  rw [← Real.rpow_natCast x 2, Nat.cast_ofNat, ← Real.rpow_mul hx.le,
    ← Real.mul_rpow hx.le (div_nonneg hN.le hx.le), mul_div_cancel₀ _ hx.ne']

private theorem besselWeight_mul_iMultiplier_sq_bounds {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (k : ℤ) :
    1 ≤ besselWeight k ^ (1 - ℓ) * iMultiplier N ℓ k ^ 2 ∧
      besselWeight k ^ (1 - ℓ) * iMultiplier N ℓ k ^ 2 ≤
        (1 + 4 * Real.pi ^ 2) * N ^ (2 * (1 - ℓ)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hCrpow : (1 + 4 * Real.pi ^ 2) ^ (1 - ℓ) ≤ 1 + 4 * Real.pi ^ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by nlinarith [sq_nonneg Real.pi] : (1 : ℝ) ≤ 1 + 4 * Real.pi ^ 2) (by linarith : 1 - ℓ ≤ 1)
  by_cases hk : |(k : ℝ)| ≤ N
  · rw [iMultiplier_of_le hk, one_pow, mul_one]
    have hbw : besselWeight k ≤ (1 + 4 * Real.pi ^ 2) * N ^ 2 := by
      rw [besselWeight_apply]
      have : (k : ℝ) ^ 2 ≤ N ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
      nlinarith [sq_nonneg Real.pi]
    refine ⟨Real.one_le_rpow (one_le_besselWeight k) (by linarith),
      (Real.rpow_le_rpow (besselWeight_nonneg k) hbw (by linarith : 0 ≤ 1 - ℓ)).trans ?_⟩
    rw [Real.mul_rpow (by positivity) (sq_nonneg N), ← Real.rpow_natCast N 2, Nat.cast_ofNat,
      ← Real.rpow_mul hN0.le]
    exact mul_le_mul_of_nonneg_right hCrpow (Real.rpow_nonneg hN0.le _)
  · push Not at hk; have hk0 : 0 < |(k : ℝ)| := hN0.trans hk
    rw [iMultiplier_sq_of_gt hN0 hk]
    have hlow : |(k : ℝ)| ^ 2 ≤ besselWeight k := by
      rw [besselWeight_apply, sq_abs]
      have : (2 * Real.pi * (k : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by ring
      nlinarith [sq_nonneg (Real.pi - 3), Real.pi_gt_three, sq_nonneg (k : ℝ)]
    have hup : besselWeight k ≤ (1 + 4 * Real.pi ^ 2) * |(k : ℝ)| ^ 2 := by
      rw [besselWeight_apply, sq_abs]
      have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hN.trans hk.le]
      nlinarith [sq_nonneg Real.pi]
    have h1 := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (besselWeight_nonneg k) hup (by linarith : 0 ≤ 1 - ℓ))
      (Real.rpow_nonneg (div_nonneg hN0.le hk0.le) (2 * (1 - ℓ)))
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), mul_assoc, abs_sq_rpow_mul_div hN0 hk0] at h1
    exact ⟨(Real.one_le_rpow hN (by linarith)).trans <| (abs_sq_rpow_mul_div hN0 hk0).symm.trans_le
      <| mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg _) hlow (by linarith))
        (by positivity),
      h1.trans (mul_le_mul_of_nonneg_right hCrpow (Real.rpow_nonneg hN0.le _))⟩

private theorem iOp_energy_bounds {N : ℝ} (hN : 1 ≤ N) {s t ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hst : t = s + 1 - ℓ) (u : HPer s) (k : ℤ) :
    besselWeight k ^ s * ‖u.coeff k‖ ^ 2 ≤
        besselWeight k ^ t * ‖((iMultiplier N ℓ k : ℝ) : ℂ) * u.coeff k‖ ^ 2 ∧
      besselWeight k ^ t * ‖((iMultiplier N ℓ k : ℝ) : ℂ) * u.coeff k‖ ^ 2 ≤
        (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ)) ^ 2 *
          (besselWeight k ^ s * ‖u.coeff k‖ ^ 2) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hnn : 0 ≤ besselWeight k ^ s * ‖u.coeff k‖ ^ 2 :=
    mul_nonneg (besselWeight_rpow_nonneg k s) (sq_nonneg _)
  have hbd := besselWeight_mul_iMultiplier_sq_bounds hN hℓ0 hℓ1 k
  rw [show besselWeight k ^ t * ‖((iMultiplier N ℓ k : ℝ) : ℂ) * u.coeff k‖ ^ 2 =
      (besselWeight k ^ (1 - ℓ) * iMultiplier N ℓ k ^ 2) * (besselWeight k ^ s * ‖u.coeff k‖ ^ 2) by
      rw [hst, show s + 1 - ℓ = s + (1 - ℓ) by ring, Real.rpow_add (besselWeight_pos k), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (iMultiplier_nonneg hN0 ℓ k), mul_pow]; ring,
    show (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ)) ^ 2 =
      (1 + 4 * Real.pi ^ 2) * N ^ (2 * (1 - ℓ)) by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (N ^ (1 - ℓ)) 2,
        Nat.cast_ofNat, ← Real.rpow_mul hN0.le, mul_comm (1 - ℓ) 2]]
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hbd.1 hnn,
    mul_le_mul_of_nonneg_right hbd.2 hnn⟩

end IMultiplier

/-! ### Section 2: The $I$-operator on `HPer` and `HPerZero`, Lemma 5.1 (norm), and Lemma 5.2 -/

section IOperatorDefs

private def iOpHPerAux (N : ℝ) (hN : 1 ≤ N) (s t ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hst : t = s + 1 - ℓ) : HPer s →L[ℂ] HPer t :=
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let f (u : HPer s) : HPer t :=
    HPer.mkOfCoeff (fun k ↦ ((iMultiplier N ℓ k : ℝ) : ℂ) * u.coeff k) <|
      ((hPer_hasSum_norm_sq_bessel u).summable.mul_left _).of_nonneg_of_le
        (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k t) (sq_nonneg _))
        fun k ↦ (iOp_energy_bounds hN hℓ0 hℓ1 hst u k).2
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [f, HPer.coeff_mkOfCoeff, PeriodicSobolev.coeff_add, Pi.add_apply]; ring)
      map_smul' := fun c u ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [f, HPer.coeff_mkOfCoeff, PeriodicSobolev.coeff_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; ring) }
    (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ)) fun u ↦
      (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg u))
        two_ne_zero).1 <| (hasSum_le (fun k ↦ by
          change besselWeight k ^ t * ‖(f u).coeff k‖ ^ 2 ≤ _
          rw [HPer.coeff_mkOfCoeff]; exact (iOp_energy_bounds hN hℓ0 hℓ1 hst u k).2)
        (hPer_hasSum_norm_sq_bessel _) ((hPer_hasSum_norm_sq_bessel u).mul_left _)).trans_eq
        (mul_pow _ _ 2).symm

private theorem iOpHPerAux_coeff (N : ℝ) (hN : 1 ≤ N) (s t ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hst : t = s + 1 - ℓ) (u : HPer s) (k : ℤ) :
    (iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst u).coeff k = ((iMultiplier N ℓ k : ℝ) : ℂ) * u.coeff k :=
  HPer.coeff_mkOfCoeff _ _ k

private theorem iOpHPerAux_norm_bounds (N : ℝ) (hN : 1 ≤ N) (s t ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (hst : t = s + 1 - ℓ) (u : HPer s) :
    ‖u‖ ≤ ‖iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst u‖ ∧
      ‖iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst u‖ ≤
        Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ) * ‖u‖ :=
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  ⟨(pow_le_pow_iff_left₀ (norm_nonneg u) (norm_nonneg _) two_ne_zero).1 <|
    hasSum_le (fun k ↦ by rw [iOpHPerAux_coeff]; exact (iOp_energy_bounds hN hℓ0 hℓ1 hst u k).1)
      (hPer_hasSum_norm_sq_bessel u) (hPer_hasSum_norm_sq_bessel _),
   (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg u))
      two_ne_zero).1 <| (hasSum_le (fun k ↦ by
        rw [iOpHPerAux_coeff]; exact (iOp_energy_bounds hN hℓ0 hℓ1 hst u k).2)
      (hPer_hasSum_norm_sq_bessel _) ((hPer_hasSum_norm_sq_bessel u).mul_left _)).trans_eq
      (mul_pow _ _ 2).symm⟩

private def iOpZeroAux (N : ℝ) (hN : 1 ≤ N) (s t ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hst : t = s + 1 - ℓ) : HPerZero s →L[ℂ] HPerZero t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst u.1, by
        rw [mem_hPerZeroSubmodule_iff, iOpHPerAux_coeff, u.coeff_zero_mode, mul_zero]⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst) c u.1) }
    (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ))
    fun u ↦ (iOpHPerAux_norm_bounds N hN s t ℓ hℓ0 hℓ1 hst u.1).2

/-- Shifted $I$-operator $I_N : H^s_{\mathrm{per}} \to H^{s + 1 - \ell}_{\mathrm{per}}$. -/
def iOpShift (N : ℝ) (hN : 1 ≤ N) (s ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    HPer s →L[ℂ] HPer (s + 1 - ℓ) := iOpHPerAux N hN s (s + 1 - ℓ) ℓ hℓ0 hℓ1 rfl
/-- Shifted $I$-operator on zero-mean periodic Sobolev spaces. -/
def iOpZeroShift (N : ℝ) (hN : 1 ≤ N) (s ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    HPerZero s →L[ℂ] HPerZero (s + 1 - ℓ) := iOpZeroAux N hN s (s + 1 - ℓ) ℓ hℓ0 hℓ1 rfl
/-- The smoothing $I$-operator $I_N : H^\ell_{\mathrm{per}} \to H^1_{\mathrm{per}}$. -/
def iOp (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    HPer ℓ →L[ℂ] HPer 1 := iOpHPerAux N hN ℓ 1 ℓ hℓ0 hℓ1 (by ring)
/-- Restriction of $I_N$ to zero-mean spaces $H^\ell_{\mathrm{per},0} \to H^1_{\mathrm{per},0}$. -/
def iOpZero (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    HPerZero ℓ →L[ℂ] HPerZero 1 := iOpZeroAux N hN ℓ 1 ℓ hℓ0 hℓ1 (by ring)
/-- Cast-free $I$-operator $H^{\ell - 2}_{\mathrm{per},0} \to H^{1 - 2}_{\mathrm{per},0}$
compatible with `invHelmholtzSubTwo`. -/
def iOpZeroSubTwo (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    HPerZero (ℓ - 2) →L[ℂ] HPerZero (1 - 2) := iOpZeroAux N hN (ℓ - 2) (1 - 2) ℓ hℓ0 hℓ1 (by ring)

@[simp, grind =] theorem iOpShift_coeff (N : ℝ) (hN : 1 ≤ N) (s ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (u : HPer s) (k : ℤ) :
    (iOpShift N hN s ℓ hℓ0 hℓ1 u).coeff k = ((iMultiplier N ℓ k : ℝ) : ℂ) * u.coeff k :=
  iOpHPerAux_coeff N hN s (s + 1 - ℓ) ℓ hℓ0 hℓ1 rfl u k
@[simp, grind =] theorem iOpZeroShift_coeff (N : ℝ) (hN : 1 ≤ N) (s ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (u : HPerZero s) (k : ℤ) :
    (iOpZeroShift N hN s ℓ hℓ0 hℓ1 u).1.coeff k = ((iMultiplier N ℓ k : ℝ) : ℂ) * u.1.coeff k :=
  iOpHPerAux_coeff N hN s (s + 1 - ℓ) ℓ hℓ0 hℓ1 rfl u.1 k
@[simp, grind =] theorem iOp_coeff (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u : HPer ℓ) (k : ℤ) :
    (iOp N hN ℓ hℓ0 hℓ1 u).coeff k = ((iMultiplier N ℓ k : ℝ) : ℂ) * u.coeff k :=
  iOpHPerAux_coeff N hN ℓ 1 ℓ hℓ0 hℓ1 (by ring) u k
theorem iOpZero_coe (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (u : HPerZero ℓ) :
    (iOpZero N hN ℓ hℓ0 hℓ1 u).1 = iOp N hN ℓ hℓ0 hℓ1 u.1 := by rfl
@[simp, grind =] theorem iOpZero_coeff (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u : HPerZero ℓ) (k : ℤ) :
    (iOpZero N hN ℓ hℓ0 hℓ1 u).1.coeff k = ((iMultiplier N ℓ k : ℝ) : ℂ) * u.1.coeff k :=
  iOpHPerAux_coeff N hN ℓ 1 ℓ hℓ0 hℓ1 (by ring) u.1 k
@[simp, grind =] theorem iOpZeroSubTwo_coeff (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (g : HPerZero (ℓ - 2)) (k : ℤ) :
    (iOpZeroSubTwo N hN ℓ hℓ0 hℓ1 g).1.coeff k = ((iMultiplier N ℓ k : ℝ) : ℂ) * g.1.coeff k :=
  iOpHPerAux_coeff N hN (ℓ - 2) (1 - 2) ℓ hℓ0 hℓ1 (by ring) g.1 k

theorem norm_iOpZeroSubTwo_eq_shift (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (g : HPerZero (ℓ - 2)) :
    ‖iOpZeroSubTwo N hN ℓ hℓ0 hℓ1 g‖ = ‖iOpZeroShift N hN (ℓ - 2) ℓ hℓ0 hℓ1 g‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [HPerZero.norm_eq, HPerZero.norm_eq]
  refine (hPer_hasSum_norm_sq_bessel (iOpZeroSubTwo N hN ℓ hℓ0 hℓ1 g).1).unique ?_
  convert hPer_hasSum_norm_sq_bessel (iOpZeroShift N hN (ℓ - 2) ℓ hℓ0 hℓ1 g).1 using 2 with k
  rw [iOpZeroSubTwo_coeff, iOpZeroShift_coeff, show ℓ - 2 + 1 - ℓ = 1 - 2 by ring]

private theorem iOpHPerAux_isReal (N : ℝ) (hN : 1 ≤ N) (s t ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hst : t = s + 1 - ℓ) {u : HPer s} (hu : u.IsRealValued) :
    (iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst u).IsRealValued := by
  rw [PeriodicSobolev.isRealValued_iff] at hu ⊢; intro k
  simp only [iOpHPerAux_coeff, iMultiplier_neg, hu k, map_mul, Complex.star_def,
    Complex.conj_ofReal]
private theorem iOpZeroAux_isReal (N : ℝ) (hN : 1 ≤ N) (s t ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hst : t = s + 1 - ℓ) {u : HPerZero s} (hu : u.IsReal) :
    (iOpZeroAux N hN s t ℓ hℓ0 hℓ1 hst u).IsReal := by
  rw [HPerZero.isReal_iff] at hu ⊢; intro k
  change (iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst u.1).coeff (-k) =
    star ((iOpHPerAux N hN s t ℓ hℓ0 hℓ1 hst u.1).coeff k)
  simp only [iOpHPerAux_coeff, iMultiplier_neg, hu k, map_mul, Complex.star_def,
    Complex.conj_ofReal]

theorem iOpShift_isReal (N : ℝ) (hN : 1 ≤ N) (s ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {u : HPer s} (hu : u.IsRealValued) : (iOpShift N hN s ℓ hℓ0 hℓ1 u).IsRealValued :=
  iOpHPerAux_isReal N hN s (s + 1 - ℓ) ℓ hℓ0 hℓ1 rfl hu
theorem iOpZeroShift_isReal (N : ℝ) (hN : 1 ≤ N) (s ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {u : HPerZero s} (hu : u.IsReal) : (iOpZeroShift N hN s ℓ hℓ0 hℓ1 u).IsReal :=
  iOpZeroAux_isReal N hN s (s + 1 - ℓ) ℓ hℓ0 hℓ1 rfl hu
theorem iOp_isReal (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {u : HPer ℓ} (hu : u.IsRealValued) : (iOp N hN ℓ hℓ0 hℓ1 u).IsRealValued :=
  iOpHPerAux_isReal N hN ℓ 1 ℓ hℓ0 hℓ1 (by ring) hu
theorem iOpZero_isReal (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {u : HPerZero ℓ} (hu : u.IsReal) : (iOpZero N hN ℓ hℓ0 hℓ1 u).IsReal :=
  iOpZeroAux_isReal N hN ℓ 1 ℓ hℓ0 hℓ1 (by ring) hu
theorem iOpZeroSubTwo_isReal (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {g : HPerZero (ℓ - 2)} (hg : g.IsReal) : (iOpZeroSubTwo N hN ℓ hℓ0 hℓ1 g).IsReal :=
  iOpZeroAux_isReal N hN (ℓ - 2) (1 - 2) ℓ hℓ0 hℓ1 (by ring) hg

private theorem iOpZeroInv_energy_le {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (v : HPerZero 1) (k : ℤ) :
    besselWeight k ^ ℓ * ‖((iMultiplier N ℓ k : ℝ) : ℂ)⁻¹ * v.1.coeff k‖ ^ 2 ≤
      besselWeight k ^ (1 : ℝ) * ‖v.1.coeff k‖ ^ 2 := by
  have hm := iMultiplier_pos (zero_lt_one.trans_le hN) ℓ k
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hm.le, mul_pow, inv_pow,
    show besselWeight k ^ (1 : ℝ) = besselWeight k ^ ℓ * besselWeight k ^ (1 - ℓ) by
      rw [← Real.rpow_add (besselWeight_pos k)]; ring_nf]
  have hinv : (iMultiplier N ℓ k ^ 2)⁻¹ ≤ besselWeight k ^ (1 - ℓ) := by
    rw [inv_le_iff_one_le_mul₀' (sq_pos_of_pos hm), mul_comm]
    exact (besselWeight_mul_iMultiplier_sq_bounds hN hℓ0 hℓ1 k).1
  nlinarith [mul_le_mul_of_nonneg_right hinv
    (mul_nonneg (besselWeight_rpow_nonneg k ℓ) (sq_nonneg ‖v.1.coeff k‖))]

private def iOpZeroInv (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    HPerZero 1 →L[ℂ] HPerZero ℓ :=
  let f (v : HPerZero 1) : HPerZero ℓ :=
    HPerZero.mkOfCoeff (fun k ↦ ((iMultiplier N ℓ k : ℝ) : ℂ)⁻¹ * v.1.coeff k)
      (by simp [v.coeff_zero_mode]) <|
      (hPer_hasSum_norm_sq_bessel v.1).summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k ℓ) (sq_nonneg _))
        (iOpZeroInv_energy_le hN hℓ0 hℓ1 v)
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ HPerZero.ext fun k ↦ by
        simp only [f, HPerZero.coeff_mkOfCoeff, Submodule.coe_add, PeriodicSobolev.coeff_add,
          Pi.add_apply]; ring
      map_smul' := fun c u ↦ HPerZero.ext fun k ↦ by
        simp only [f, HPerZero.coeff_mkOfCoeff, RingHom.id_apply, Submodule.coe_smul,
          PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun v ↦ by
      rw [one_mul, HPerZero.norm_eq, HPerZero.norm_eq]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <|
        hasSum_le (fun k ↦ by
            change besselWeight k ^ ℓ * ‖(f v).1.coeff k‖ ^ 2 ≤ _
            simp only [f, HPerZero.coeff_mkOfCoeff]; exact iOpZeroInv_energy_le hN hℓ0 hℓ1 v k)
          (hPer_hasSum_norm_sq_bessel _) (hPer_hasSum_norm_sq_bessel v.1)

/-- Continuous linear equivalence $I_N : H^\ell_{\mathrm{per},0}(\mathbb{T}) \xrightarrow{\sim}
H^1_{\mathrm{per},0}(\mathbb{T})$ for fixed $N \ge 1$ and $0 \le \ell \le 1$. -/
def iOpZeroEquiv (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    HPerZero ℓ ≃L[ℂ] HPerZero 1 :=
  have hne (k : ℤ) : ((iMultiplier N ℓ k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (iMultiplier_pos (zero_lt_one.trans_le hN) ℓ k).ne'
  have hinv_c (v : HPerZero 1) (k : ℤ) :
      (iOpZeroInv N hN ℓ hℓ0 hℓ1 v).1.coeff k = ((iMultiplier N ℓ k : ℝ) : ℂ)⁻¹ * v.1.coeff k :=
    HPerZero.coeff_mkOfCoeff _ _ _ k
  ContinuousLinearEquiv.equivOfInverse (iOpZero N hN ℓ hℓ0 hℓ1) (iOpZeroInv N hN ℓ hℓ0 hℓ1)
    (fun u ↦ HPerZero.ext fun k ↦ by
      rw [hinv_c, iOpZero_coeff, ← mul_assoc, inv_mul_cancel₀ (hne k), one_mul])
    (fun v ↦ HPerZero.ext fun k ↦ by
      rw [iOpZero_coeff, hinv_c, ← mul_assoc, mul_inv_cancel₀ (hne k), one_mul])

@[simp, grind =] theorem iOpZeroEquiv_apply (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (u : HPerZero ℓ) :
    iOpZeroEquiv N hN ℓ hℓ0 hℓ1 u = iOpZero N hN ℓ hℓ0 hℓ1 u := by rfl
@[simp, grind =] theorem iOpZeroEquiv_symm_coeff (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (v : HPerZero 1) (k : ℤ) :
    ((iOpZeroEquiv N hN ℓ hℓ0 hℓ1).symm v).1.coeff k =
      ((iMultiplier N ℓ k : ℝ) : ℂ)⁻¹ * v.1.coeff k := HPerZero.coeff_mkOfCoeff _ _ _ k
theorem iOpZeroEquiv_symm_isReal (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {v : HPerZero 1} (hv : v.IsReal) : ((iOpZeroEquiv N hN ℓ hℓ0 hℓ1).symm v).IsReal := by
  rw [HPerZero.isReal_iff] at hv ⊢; intro k
  simp only [iOpZeroEquiv_symm_coeff, iMultiplier_neg, hv k, map_mul, map_inv₀, Complex.star_def,
    Complex.conj_ofReal]

/-- Repaired Lemma 5.1, norm equivalence:
$\|g\|_{H^\ell} \le \|I_N g\|_{H^1} \le \sqrt{1 + 4\pi^2}\, N^{1-\ell} \|g\|_{H^\ell}$. -/
theorem lemma5_1_norm_equiv (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (g : HPer ℓ) :
    ‖g‖ ≤ ‖iOp N hN ℓ hℓ0 hℓ1 g‖ ∧
      ‖iOp N hN ℓ hℓ0 hℓ1 g‖ ≤ Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ) * ‖g‖ :=
  iOpHPerAux_norm_bounds N hN ℓ 1 ℓ hℓ0 hℓ1 (by ring) g

/-- Zero-mean counterpart of `lemma5_1_norm_equiv`. -/
theorem lemma5_1_norm_equiv_zero (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (g : HPerZero ℓ) :
    ‖g‖ ≤ ‖iOpZero N hN ℓ hℓ0 hℓ1 g‖ ∧
      ‖iOpZero N hN ℓ hℓ0 hℓ1 g‖ ≤ Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ) * ‖g‖ :=
  lemma5_1_norm_equiv N hN ℓ hℓ0 hℓ1 g.1

/-- Commutation of $I_N$ with the linear damped BBM operator $A$. -/
theorem iOpZero_comm_bbmLinearOp (N : ℝ) (hN : 1 ≤ N) (β γ ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u : HPerZero ℓ) :
    iOpZero N hN ℓ hℓ0 hℓ1 (bbmLinearOp β γ ℓ u) =
      bbmLinearOp β γ 1 (iOpZero N hN ℓ hℓ0 hℓ1 u) :=
  HPerZero.ext fun k ↦ by simp only [iOpZero_coeff, coeff_bbmLinearOp]; ring
/-- Commutation of $I_N$ with the damped BBM semigroup $e^{tA}$. -/
theorem iOpZero_comm_bbmSemigroupOp (N : ℝ) (hN : 1 ≤ N) (β γ ℓ t : ℝ) (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1) (u : HPerZero ℓ) :
    iOpZero N hN ℓ hℓ0 hℓ1 (bbmSemigroupOp β γ ℓ t u) =
      bbmSemigroupOp β γ 1 t (iOpZero N hN ℓ hℓ0 hℓ1 u) :=
  HPerZero.ext fun k ↦ by simp only [iOpZero_coeff, coeff_bbmSemigroupOp]; ring
/-- Commutation of $I_N$ with the inverse Helmholtz operator $(I - \Delta)^{-1}$. -/
theorem iOpZero_comm_invHelmholtzSubTwo (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (g : HPerZero (ℓ - 2)) :
    iOpZero N hN ℓ hℓ0 hℓ1 (invHelmholtzSubTwo ℓ g) =
      invHelmholtzSubTwo 1 (iOpZeroSubTwo N hN ℓ hℓ0 hℓ1 g) :=
  HPerZero.ext fun k ↦ by
    simp only [iOpZero_coeff, coeff_invHelmholtzSubTwo, iOpZeroSubTwo_coeff]; ring

/-- Commutation of $I_N$ with the linear mild solution operator `linearMildSol`. -/
theorem iOpZero_linearMildSol (N : ℝ) (hN : 1 ≤ N) (β γ ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (ϕ : HPerZero ℓ) {f : ℝ → HPerZero (ℓ - 2)} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    iOpZero N hN ℓ hℓ0 hℓ1 (linearMildSol β γ ℓ ϕ f t) =
      linearMildSol β γ 1 (iOpZero N hN ℓ hℓ0 hℓ1 ϕ)
        (fun s ↦ iOpZeroSubTwo N hN ℓ hℓ0 hℓ1 (f s)) t := by
  have hint : IntervalIntegrable
      (fun s ↦ bbmSemigroupOp β γ ℓ (t - s) (invHelmholtzSubTwo ℓ (f s))) volume 0 t :=
    ((((continuous_bbmSemigroupOp β γ ℓ).comp
      (continuous_const.sub continuous_id)).continuousOn).clm_apply
      ((invHelmholtzSubTwo ℓ).continuous.comp_continuousOn hf)).intervalIntegrable_of_Icc ht
  rw [linearMildSol_def, linearMildSol_def, map_add, iOpZero_comm_bbmSemigroupOp, duhamelInt_def,
    duhamelInt_def, ← ContinuousLinearMap.intervalIntegral_comp_comm (iOpZero N hN ℓ hℓ0 hℓ1) hint]
  congr 2; funext s; rw [iOpZero_comm_bbmSemigroupOp, iOpZero_comm_invHelmholtzSubTwo]

/-- Repaired Lemma 5.2: uniform-in-$\tau$ and uniform-in-$N$ space-time
estimates for $I_N v$ where $v = \mathrm{linearMildSol}\,\beta\,\gamma\,\ell\,\phi\,f$. -/
theorem lemma5_2_linear_iOp {β γ ℓ T : ℝ} (hγ : max 0 (-β / (4 * Real.pi ^ 2)) < γ)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (τ : ℝ), 0 ≤ τ →
      ∀ (ϕ : HPerZero ℓ) (f : ℝ → HPerZero (ℓ - 2)) (M_f : ℝ),
        0 ≤ M_f → ContinuousOn f (Set.Icc 0 (τ + T)) →
        (∀ s ∈ Set.Icc 0 (τ + T), ‖iOpZeroShift N hN (ℓ - 2) ℓ hℓ0 hℓ1 (f s)‖ ≤ M_f) →
          supNormIcc τ T (fun t ↦ iOpZero N hN ℓ hℓ0 hℓ1 (linearMildSol β γ ℓ ϕ f t)) ≤
              ‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ + (1 / bbmDecayRate β γ) * M_f ∧
            yNorm τ T (fun t ↦ iOpZero N hN ℓ hℓ0 hℓ1 (linearMildSol β γ ℓ ϕ f t)) ≤
              C * (‖iOpZero N hN ℓ hℓ0 hℓ1 ϕ‖ + M_f) := by
  obtain ⟨C, hC, hrem⟩ := remark3_4_linfty (β := β) (γ := γ) (ℓ := 1) hγ hT
  have hω : 0 < bbmDecayRate β γ := bbmDecayRate_pos hγ
  refine ⟨C, hC, fun N hN τ hτ ϕ f M_f hM hf_cont hf_bd ↦ ?_⟩
  let g : ℝ → HPerZero (1 - 2) := fun s ↦ iOpZeroSubTwo N hN ℓ hℓ0 hℓ1 (f s)
  have hg_cont := (iOpZeroSubTwo N hN ℓ hℓ0 hℓ1).continuous.comp_continuousOn hf_cont
  have hg_bd : ∀ s ∈ Set.Icc 0 (τ + T), ‖g s‖ ≤ M_f := fun s hs ↦ by
    dsimp only [g]; rw [norm_iOpZeroSubTwo_eq_shift]; exact hf_bd s hs
  have heq : ∀ t ∈ Set.Icc τ (τ + T),
      iOpZero N hN ℓ hℓ0 hℓ1 (linearMildSol β γ ℓ ϕ f t) =
        linearMildSol β γ 1 (iOpZero N hN ℓ hℓ0 hℓ1 ϕ) g t := fun t ht ↦
    iOpZero_linearMildSol N hN β γ ℓ hℓ0 hℓ1 ϕ (hτ.trans ht.1)
      (hf_cont.mono (Set.Icc_subset_Icc_right ht.2))
  refine ⟨?_, by rw [yNorm_congr heq]; exact hrem τ hτ _ g M_f hM hg_cont hg_bd⟩
  rw [supNormIcc_congr heq]; refine supNormIcc_le (by positivity) fun t ht ↦ ?_
  have hpt := remark3_4_linfty_pointwise (β := β) (γ := γ) hγ (hτ.trans ht.1) hM
    (iOpZero N hN ℓ hℓ0 hℓ1 ϕ) (hg_cont.mono (Set.Icc_subset_Icc_right ht.2))
    fun s hs ↦ hg_bd s (Set.Icc_subset_Icc_right ht.2 hs)
  have hexp : Real.exp (-bbmDecayRate β γ * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hτ.trans ht.1])
  exact hpt.trans <| add_le_add
    ((mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (one_mul _)) le_rfl

end IOperatorDefs

/-! ### Section 3: The $I$-operator bilinear map and $N$-uniform bilinear estimate (Lemma 5.1) -/

section BilinearEstimate

private def jWeight (k : ℤ) : ℝ := Real.sqrt (besselWeight k)
private theorem jWeight_pos (k : ℤ) : 0 < jWeight k := Real.sqrt_pos.2 (besselWeight_pos k)
private theorem jWeight_nonneg (k : ℤ) : 0 ≤ jWeight k := (jWeight_pos k).le
private theorem jWeight_sq (k : ℤ) : jWeight k ^ 2 = besselWeight k :=
  Real.sq_sqrt (besselWeight_nonneg k)
private theorem one_le_jWeight (k : ℤ) : 1 ≤ jWeight k := by
  rw [jWeight, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_besselWeight k)
private theorem jWeight_neg (k : ℤ) : jWeight (-k) = jWeight k :=
  congrArg Real.sqrt (besselWeight_neg k)

private theorem two_pi_abs_le_jWeight (k : ℤ) : 2 * Real.pi * |(k : ℝ)| ≤ jWeight k :=
  (pow_le_pow_iff_left₀ (by positivity) (jWeight_nonneg k) two_ne_zero).1 <| by
    rw [jWeight_sq, besselWeight_apply, mul_pow, mul_pow, sq_abs]; nlinarith

private theorem jWeight_le_mul_abs {k : ℤ} (hk : 1 ≤ |(k : ℝ)|) :
    jWeight k ≤ Real.sqrt (1 + 4 * Real.pi ^ 2) * |(k : ℝ)| :=
  (pow_le_pow_iff_left₀ (jWeight_nonneg k) (by positivity) two_ne_zero).1 <| by
    rw [jWeight_sq, mul_pow, Real.sq_sqrt (by positivity), besselWeight_apply, sq_abs]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg Real.pi]

private theorem jWeight_mono {k₁ k₂ : ℤ} (h : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)|) :
    jWeight k₁ ≤ jWeight k₂ := Real.sqrt_le_sqrt <| by
  rw [besselWeight_apply, besselWeight_apply]
  have : (k₁ : ℝ) ^ 2 ≤ (k₂ : ℝ) ^ 2 := by
    rw [← sq_abs (k₁ : ℝ), ← sq_abs (k₂ : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg Real.pi]

private theorem summable_besselWeight_inv : Summable (fun k : ℤ ↦ (besselWeight k)⁻¹) := by
  have hpow : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hnat : Summable (fun n : ℕ ↦ (besselWeight (n : ℤ))⁻¹) :=
    (summable_nat_add_iff 1).1 <| hpow.of_nonneg_of_le
      (fun _ ↦ inv_nonneg.2 (besselWeight_nonneg _)) fun n ↦ inv_anti₀ (by positivity) (by
        rw [besselWeight_apply, Int.cast_natCast]
        have : (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2 =
            4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
        nlinarith [sq_nonneg (Real.pi - 3), Real.pi_gt_three, sq_nonneg ((n + 1 : ℕ) : ℝ)])
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hnat, by simpa only [besselWeight_neg] using hnat⟩

private def jWeightInvSqSum : ℝ := ∑' k : ℤ, (besselWeight k)⁻¹
private theorem jWeightInvSqSum_pos : 0 < jWeightInvSqSum := zero_lt_one.trans_le <| by
  have h0 := summable_besselWeight_inv.le_tsum 0 fun k _ ↦ inv_nonneg.2 (besselWeight_nonneg k)
  rwa [besselWeight_zero, inv_one] at h0
private theorem summable_jWeight_inv_sq : Summable (fun k : ℤ ↦ (jWeight k)⁻¹ ^ 2) := by
  simpa only [inv_pow, jWeight_sq] using summable_besselWeight_inv
private theorem tsum_jWeight_inv_sq : ∑' k : ℤ, (jWeight k)⁻¹ ^ 2 = jWeightInvSqSum := by
  simp only [inv_pow, jWeight_sq, jWeightInvSqSum]

private def iWeight (N ℓ : ℝ) (k : ℤ) : ℝ := jWeight k * iMultiplier N ℓ k
private theorem iWeight_pos {N : ℝ} (hN : 0 < N) (ℓ : ℝ) (k : ℤ) : 0 < iWeight N ℓ k :=
  mul_pos (jWeight_pos k) (iMultiplier_pos hN ℓ k)
private theorem iWeight_nonneg {N : ℝ} (hN : 0 < N) (ℓ : ℝ) (k : ℤ) : 0 ≤ iWeight N ℓ k :=
  (iWeight_pos hN ℓ k).le
private theorem iWeight_sq (N ℓ : ℝ) (k : ℤ) :
    iWeight N ℓ k ^ 2 = besselWeight k * iMultiplier N ℓ k ^ 2 := by
  rw [iWeight, mul_pow, jWeight_sq]

private theorem one_le_iWeight {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (k : ℤ) :
    1 ≤ iWeight N ℓ k :=
  (pow_le_pow_iff_left₀ zero_le_one (iWeight_nonneg (zero_lt_one.trans_le hN) ℓ k) two_ne_zero).1 <|
    by
      rw [one_pow, iWeight_sq]
      have hbw : besselWeight k ^ (1 - ℓ) ≤ besselWeight k := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (one_le_besselWeight k) (by linarith : 1 - ℓ ≤ 1)
      exact (besselWeight_mul_iMultiplier_sq_bounds hN hℓ0 hℓ1 k).1.trans
        (mul_le_mul_of_nonneg_right hbw (sq_nonneg _))

private theorem two_rpow_sub_le {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) : (2 : ℝ) ^ (1 - ℓ) ≤ 2 := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - ℓ ≤ 1)

private theorem half_le_half_rpow_sub {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) :
    (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - ℓ) := by
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / 2)
    (by norm_num) (by linarith : 1 - ℓ ≤ 1)

private theorem abs_mul_div_rpow {N ℓ x : ℝ} (hN : 0 < N) (hx : 0 < x) :
    x * (N / x) ^ (1 - ℓ) = N ^ (1 - ℓ) * x ^ ℓ := by
  rw [Real.div_rpow hN.le hx.le, mul_div_left_comm]
  congr 1; rw [div_eq_iff (Real.rpow_pos_of_pos hx _).ne', ← Real.rpow_add hx,
    show ℓ + (1 - ℓ) = 1 by ring, Real.rpow_one]

private theorem two_pi_rpow_le_iWeight_of_gt {N ℓ : ℝ} (hN : 0 < N) {k : ℤ} (hk : N < |(k : ℝ)|) :
    2 * Real.pi * N ^ (1 - ℓ) * |(k : ℝ)| ^ ℓ ≤ iWeight N ℓ k := by
  rw [iWeight, iMultiplier_of_gt hk,
    show 2 * Real.pi * N ^ (1 - ℓ) * |(k : ℝ)| ^ ℓ =
      (2 * Real.pi * |(k : ℝ)|) * (N / |(k : ℝ)|) ^ (1 - ℓ) by
        rw [mul_assoc, ← abs_mul_div_rpow hN (hN.trans hk)]; ring]
  exact mul_le_mul_of_nonneg_right (two_pi_abs_le_jWeight k) (by positivity)

private theorem pi_rpow_le_iWeight {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {k : ℤ}
    (hk : N / 2 ≤ |(k : ℝ)|) : Real.pi * N ^ (1 - ℓ) * |(k : ℝ)| ^ ℓ ≤ iWeight N ℓ k := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN; have hk0 : 0 < |(k : ℝ)| := by linarith
  by_cases hle : |(k : ℝ)| ≤ N
  · rw [iWeight, iMultiplier_of_le hle, mul_one]
    have h2 : N ^ (1 - ℓ) * |(k : ℝ)| ^ ℓ ≤ 2 * |(k : ℝ)| :=
      (mul_le_mul_of_nonneg_right (rpow_le_rpow hN0.le (by linarith : N ≤ 2 * |(k : ℝ)|)
        (by linarith)) (by positivity)).trans <| (by rw [mul_rpow zero_le_two hk0.le, mul_assoc,
        ← rpow_add hk0, show 1 - ℓ + ℓ = 1 by ring, rpow_one] : _ = 2 ^ (1 - ℓ) * |(k : ℝ)|)
      |>.trans_le (mul_le_mul_of_nonneg_right (two_rpow_sub_le hℓ0) hk0.le)
    exact (by nlinarith [Real.pi_pos] : Real.pi * N ^ (1 - ℓ) * |(k : ℝ)| ^ ℓ ≤
      2 * Real.pi * |(k : ℝ)|).trans (two_pi_abs_le_jWeight k)
  · have := two_pi_rpow_le_iWeight_of_gt (ℓ := ℓ) hN0 (not_le.1 hle)
    have : 0 ≤ Real.pi * N ^ (1 - ℓ) * |(k : ℝ)| ^ ℓ := by positivity
    linarith

private theorem pi_mul_N_le_iWeight {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {k : ℤ}
    (hk : N / 2 ≤ |(k : ℝ)|) : Real.pi * N ≤ iWeight N ℓ k := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  by_cases hle : |(k : ℝ)| ≤ N
  · rw [iWeight, iMultiplier_of_le hle, mul_one]
    exact (by nlinarith [Real.pi_pos] : Real.pi * N ≤ 2 * Real.pi * |(k : ℝ)|).trans
      (two_pi_abs_le_jWeight k)
  · have h1 : N ≤ N ^ (1 - ℓ) * |(k : ℝ)| ^ ℓ :=
      (by rw [← Real.rpow_add hN0, show 1 - ℓ + ℓ = 1 by ring, Real.rpow_one] :
        N = N ^ (1 - ℓ) * N ^ ℓ).trans_le <|
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0.le (not_le.1 hle).le hℓ0) (by positivity)
    exact (by nlinarith [Real.pi_pos] : Real.pi * N ≤
      Real.pi * N ^ (1 - ℓ) * |(k : ℝ)| ^ ℓ).trans (pi_rpow_le_iWeight hN hℓ0 hℓ1 hk)

private theorem iWeight_quasi_mono {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ)
    {k₁ k₂ : ℤ} (h : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)|) : iWeight N ℓ k₁ ≤ 2 * iWeight N ℓ k₂ := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have h4pi : Real.sqrt (1 + 4 * Real.pi ^ 2) ≤ 4 * Real.pi :=
    (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1
      (by rw [Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_gt_three])
  by_cases h2 : |(k₂ : ℝ)| ≤ N
  · rw [iWeight, iWeight, iMultiplier_of_le (h.trans h2), iMultiplier_of_le h2, mul_one, mul_one]
    linarith [jWeight_mono h, jWeight_pos k₂]
  · push Not at h2; have h2_low := two_pi_rpow_le_iWeight_of_gt (ℓ := ℓ) hN0 h2
    by_cases h1 : |(k₁ : ℝ)| ≤ N
    · rw [iWeight, iMultiplier_of_le h1, mul_one]
      have hjw : jWeight k₁ ≤ Real.sqrt (1 + 4 * Real.pi ^ 2) * N :=
        (pow_le_pow_iff_left₀ (jWeight_nonneg k₁) (by positivity) two_ne_zero).1 <| by
          rw [jWeight_sq, mul_pow, Real.sq_sqrt (by positivity), besselWeight_apply]
          have : (k₁ : ℝ) ^ 2 ≤ N ^ 2 := sq_abs (k₁ : ℝ) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
          nlinarith [sq_nonneg Real.pi]
      have hNle : N ≤ N ^ (1 - ℓ) * |(k₂ : ℝ)| ^ ℓ :=
        (by rw [← Real.rpow_add hN0, show 1 - ℓ + ℓ = 1 by ring, Real.rpow_one] :
          N = N ^ (1 - ℓ) * N ^ ℓ).trans_le
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0.le h2.le hℓ0) (by positivity))
      nlinarith [Real.pi_pos]
    · push Not at h1; have hk1_pos : 0 < |(k₁ : ℝ)| := hN0.trans h1
      rw [iWeight, iMultiplier_of_gt h1]
      have h1_up : jWeight k₁ * (N / |(k₁ : ℝ)|) ^ (1 - ℓ) ≤
          4 * Real.pi * (N ^ (1 - ℓ) * |(k₂ : ℝ)| ^ ℓ) :=
        (mul_le_mul_of_nonneg_right (jWeight_le_mul_abs (hN.trans h1.le)) (by positivity)).trans <|
        (by rw [mul_assoc, abs_mul_div_rpow hN0 hk1_pos] : _ =
          Real.sqrt (1 + 4 * Real.pi ^ 2) * (N ^ (1 - ℓ) * |(k₁ : ℝ)| ^ ℓ)).trans_le <|
        mul_le_mul h4pi (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk1_pos.le h hℓ0)
          (by positivity)) (by positivity) (by positivity)
      linarith

private theorem iMultiplier_le_two_mul {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {k k₁ : ℤ} (h : |(k₁ : ℝ)| ≤ 2 * |(k : ℝ)|) :
    iMultiplier N ℓ k ≤ 2 * iMultiplier N ℓ k₁ := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  by_cases h1 : |(k₁ : ℝ)| ≤ N
  · rw [iMultiplier_of_le h1, mul_one]; linarith [iMultiplier_le_one hN0 hℓ1 k]
  · push Not at h1; have hk1_pos : 0 < |(k₁ : ℝ)| := hN0.trans h1
    rw [iMultiplier_of_gt h1]
    by_cases hk : |(k : ℝ)| ≤ N
    · rw [iMultiplier_of_le hk]
      have h12 : (1 / 2 : ℝ) ≤ N / |(k₁ : ℝ)| := by rw [div_le_div_iff₀ two_pos hk1_pos]; linarith
      linarith [(half_le_half_rpow_sub hℓ0).trans (rpow_le_rpow (by positivity) h12 (by linarith))]
    · push Not at hk; rw [iMultiplier_of_gt hk]
      have hrat : N / |(k : ℝ)| ≤ 2 * (N / |(k₁ : ℝ)|) := by
        rw [mul_div_assoc', div_le_div_iff₀ (hN0.trans hk) hk1_pos]; nlinarith [hN0]
      exact (Real.rpow_le_rpow (by positivity) hrat (by linarith)).trans <| by
        rw [Real.mul_rpow zero_le_two (by positivity)]
        exact mul_le_mul_of_nonneg_right (two_rpow_sub_le hℓ0) (by positivity)

private theorem bilinear_weight_pointwise {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (k₁ k₂ : ℤ) :
    iMultiplier N ℓ (k₁ + k₂) / (iWeight N ℓ k₁ * iWeight N ℓ k₂) ≤
      2 * (jWeight k₂)⁻¹ + 2 * (jWeight k₁)⁻¹ + 2 * (jWeight (k₁ + k₂))⁻¹ := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hhalf (a b : ℤ) (hab : |(b : ℝ)| ≤ |(a : ℝ)|) :
      iMultiplier N ℓ (a + b) / (iWeight N ℓ a * iWeight N ℓ b) ≤
        2 * (jWeight b)⁻¹ + 2 * (jWeight (a + b))⁻¹ := by
    have hia := iWeight_pos hN0 ℓ a; have hib := iWeight_pos hN0 ℓ b
    have hjb := jWeight_pos b; have hjab := jWeight_pos (a + b)
    by_cases hcase : |(a : ℝ)| ≤ 2 * |((a + b : ℤ) : ℝ)|
    · have hle : iMultiplier N ℓ (a + b) / (iWeight N ℓ a * iWeight N ℓ b) ≤ 2 * (jWeight b)⁻¹ := by
        rw [div_le_iff₀ (mul_pos hia hib), iWeight, iWeight,
          show 2 * (jWeight b)⁻¹ * (jWeight a * iMultiplier N ℓ a *
            (jWeight b * iMultiplier N ℓ b)) =
            (2 * iMultiplier N ℓ a) * (jWeight a * iMultiplier N ℓ b) by field_simp [hjb.ne']]
        have h1jb : 1 ≤ jWeight a * iMultiplier N ℓ b := (one_le_iWeight hN hℓ0 hℓ1 b).trans
          (mul_le_mul_of_nonneg_right (jWeight_mono hab) (iMultiplier_nonneg hN0 ℓ b))
        exact (iMultiplier_le_two_mul hN hℓ0 hℓ1 hcase).trans
          (le_mul_of_one_le_right (by have := iMultiplier_nonneg hN0 ℓ a; positivity) h1jb)
      linarith [inv_nonneg.2 hjab.le]
    · have hle : iMultiplier N ℓ (a + b) / (iWeight N ℓ a * iWeight N ℓ b) ≤
          2 * (jWeight (a + b))⁻¹ := by
        rw [div_le_iff₀ (mul_pos hia hib), show 2 * (jWeight (a + b))⁻¹ *
            (iWeight N ℓ a * iWeight N ℓ b) = (2 * iWeight N ℓ a * iWeight N ℓ b) / jWeight (a + b)
            by ring, le_div_iff₀ hjab, mul_comm (iMultiplier N ℓ (a + b))]
        have hlt : |((a + b : ℤ) : ℝ)| ≤ |(a : ℝ)| := by
          linarith [not_le.1 hcase, abs_nonneg ((a + b : ℤ) : ℝ)]
        exact (iWeight_quasi_mono hN hℓ0 hlt).trans
          (le_mul_of_one_le_right (by positivity) (one_le_iWeight hN hℓ0 hℓ1 b))
      linarith [inv_nonneg.2 hjb.le]
  rcases le_total |(k₂ : ℝ)| |(k₁ : ℝ)| with h | h
  · linarith [hhalf k₁ k₂ h, inv_nonneg.2 (jWeight_nonneg k₁)]
  · have h2 := hhalf k₂ k₁ h; rw [add_comm k₂ k₁, mul_comm (iWeight N ℓ k₂)] at h2
    linarith [inv_nonneg.2 (jWeight_nonneg k₂)]

private theorem summable_and_tsum_mul_le_sqrt {a b : ℤ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (hb0 : ∀ k, 0 ≤ b k) (ha : Summable (fun k ↦ a k ^ 2)) (hb : Summable (fun k ↦ b k ^ 2)) :
    Summable (fun k ↦ a k * b k) ∧
      ∑' k : ℤ, a k * b k ≤ Real.sqrt (∑' k : ℤ, a k ^ 2) * Real.sqrt (∑' k : ℤ, b k ^ 2) := by
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    ha0 hb0 (by simpa only [Real.rpow_two] using ha) (by simpa only [Real.rpow_two] using hb)
  exact ⟨h.1, by simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h.2⟩

private def convEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2); invFun p := (p.1 + p.2, p.1)
  left_inv p := Prod.ext (by ring) rfl; right_inv p := Prod.ext rfl (by ring)

private theorem ell2_conv_ell1_sq_le {a q : ℤ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hq0 : ∀ n, 0 ≤ q n)
    (ha : Summable (fun m ↦ a m ^ 2)) (hq : Summable q) :
    Summable (fun k : ℤ ↦ (∑' m : ℤ, a m * q (k - m)) ^ 2) ∧
      ∑' k : ℤ, (∑' m : ℤ, a m * q (k - m)) ^ 2 ≤ (∑' m : ℤ, a m ^ 2) * (∑' n : ℤ, q n) ^ 2 := by
  have hprod : Summable (fun p : ℤ × ℤ ↦ a p.1 ^ 2 * q p.2) :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hq0 _)).2
      ⟨fun m ↦ hq.mul_left (a m ^ 2), by simpa only [tsum_mul_left] using ha.mul_right _⟩
  have hprod' : Summable (fun p : ℤ × ℤ ↦ a p.2 ^ 2 * q (p.1 - p.2)) :=
    convEquiv.summable_iff.2 hprod
  have hsplit := (summable_prod_of_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (hq0 _)).1 hprod'
  have hpt (k : ℤ) : (∑' m : ℤ, a m * q (k - m)) ^ 2 ≤
      (∑' m : ℤ, a m ^ 2 * q (k - m)) * (∑' n : ℤ, q n) := by
    have hcs := summable_and_tsum_mul_le_sqrt
      (a := fun m ↦ a m * Real.sqrt (q (k - m))) (b := fun m ↦ Real.sqrt (q (k - m)))
      (fun m ↦ mul_nonneg (ha0 m) (Real.sqrt_nonneg _)) (fun _ ↦ Real.sqrt_nonneg _)
      (by simpa only [mul_pow, Real.sq_sqrt (hq0 _)] using hsplit.1 k)
      (by simpa only [Real.sq_sqrt (hq0 _)] using
        show Summable (fun m : ℤ ↦ q (k - m)) from (Equiv.subLeft k).summable_iff.2 hq)
    simp_rw [mul_assoc, Real.mul_self_sqrt (hq0 _), mul_pow, Real.sq_sqrt (hq0 _)] at hcs
    have hsq := pow_le_pow_left₀ (tsum_nonneg fun m ↦ mul_nonneg (ha0 m) (hq0 _)) hcs.2 2
    have hq_eq : ∑' i : ℤ, q (k - i) = ∑' n : ℤ, q n := (Equiv.subLeft k).tsum_eq q
    rwa [mul_pow, Real.sq_sqrt (tsum_nonneg fun m ↦ mul_nonneg (sq_nonneg _) (hq0 _)),
      Real.sq_sqrt (tsum_nonneg fun _ ↦ hq0 _), hq_eq] at hsq
  have htsum_dbl : ∑' k : ℤ, ∑' m : ℤ, a m ^ 2 * q (k - m) =
      (∑' m : ℤ, a m ^ 2) * (∑' n : ℤ, q n) := by
    have h1 : ∑' p : ℤ × ℤ, a p.2 ^ 2 * q (p.1 - p.2) = ∑' p : ℤ × ℤ, a p.1 ^ 2 * q p.2 :=
      convEquiv.tsum_eq fun p ↦ a p.1 ^ 2 * q p.2
    rw [← hprod'.tsum_prod, h1, hprod.tsum_prod]; simp_rw [tsum_mul_left, tsum_mul_right]
  have hsum_lhs := (hsplit.2.mul_right _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  exact ⟨hsum_lhs, (hsum_lhs.tsum_mono (hsplit.2.mul_right _) hpt).trans_eq
    (by rw [tsum_mul_right, htsum_dbl]; ring)⟩

private theorem ell2_conv_jWeight_sq_le {a b : ℤ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ m, 0 ≤ b m)
    (ha : Summable (fun m ↦ a m ^ 2)) (hb : Summable (fun m ↦ b m ^ 2)) :
    Summable (fun k : ℤ ↦ (∑' m : ℤ, a m * (b (k - m) * (jWeight (k - m))⁻¹)) ^ 2) ∧
      ∑' k : ℤ, (∑' m : ℤ, a m * (b (k - m) * (jWeight (k - m))⁻¹)) ^ 2 ≤
        jWeightInvSqSum * ((∑' m : ℤ, a m ^ 2) * (∑' m : ℤ, b m ^ 2)) := by
  have hqb := summable_and_tsum_mul_le_sqrt hb0 (fun m ↦ inv_nonneg.2 (jWeight_nonneg m))
    hb summable_jWeight_inv_sq
  have hY := ell2_conv_ell1_sq_le ha0 (fun m ↦ mul_nonneg (hb0 m) (inv_nonneg.2 (jWeight_nonneg m)))
    ha hqb.1
  have hsq := pow_le_pow_left₀ (tsum_nonneg fun m ↦ mul_nonneg (hb0 m) (inv_nonneg.2
    (jWeight_nonneg m))) hqb.2 2
  rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _), tsum_jWeight_inv_sq] at hsq
  exact ⟨hY.1, hY.2.trans <| (mul_le_mul_of_nonneg_left hsq (tsum_nonneg fun _ ↦
    sq_nonneg _)).trans_eq (by ring)⟩

private theorem summable_conv_of_nonneg {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (u v : HPer ℓ) (k : ℤ) :
    Summable (fun m : ℤ ↦ u.coeff m * v.coeff (k - m)) := by
  have hl2 (w : HPer ℓ) : Summable (fun m : ℤ ↦ ‖w.coeff m‖ ^ 2) := by
    simpa only [Real.rpow_zero, one_mul, PeriodicSobolev.coeff_inclusion] using
      (hPer_hasSum_norm_sq_bessel (PeriodicSobolev.inclusion hℓ0 w)).summable
  exact (summable_and_tsum_mul_le_sqrt (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (hl2 u) ((Equiv.subLeft k).summable_iff.2 (hl2 v))).1.of_norm_bounded fun _ ↦ (norm_mul _ _).le

private theorem hasSum_iWeight_mul_norm_sq {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u : HPer ℓ) :
    HasSum (fun m : ℤ ↦ (iWeight N ℓ m * ‖u.coeff m‖) ^ 2) (‖iOp N hN ℓ hℓ0 hℓ1 u‖ ^ 2) := by
  convert hPer_hasSum_norm_sq_bessel (iOp N hN ℓ hℓ0 hℓ1 u) using 2 with m
  rw [iOp_coeff, Real.rpow_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (iMultiplier_nonneg (zero_lt_one.trans_le hN) ℓ m),
    mul_pow, mul_pow, iWeight_sq]; ring

private theorem iOpBilin_energy_bound {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u v : HPer ℓ) :
    Summable (fun k : ℤ ↦
        besselWeight k ^ (1 : ℝ) *
          ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
            ((iMultiplier N ℓ k : ℝ) : ℂ) * (∑' m : ℤ, u.coeff m * v.coeff (k - m))‖ ^ 2) ∧
      ∑' k : ℤ, besselWeight k ^ (1 : ℝ) *
          ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
            ((iMultiplier N ℓ k : ℝ) : ℂ) * (∑' m : ℤ, u.coeff m * v.coeff (k - m))‖ ^ 2 ≤
        (6 * Real.sqrt jWeightInvSqSum *
          ‖iOp N hN ℓ hℓ0 hℓ1 u‖ * ‖iOp N hN ℓ hℓ0 hℓ1 v‖) ^ 2 := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  let a : ℤ → ℝ := fun m ↦ iWeight N ℓ m * ‖u.coeff m‖
  let b : ℤ → ℝ := fun m ↦ iWeight N ℓ m * ‖v.coeff m‖
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ mul_nonneg (iWeight_nonneg hN0 ℓ m) (norm_nonneg _)
  have hb0 : ∀ m, 0 ≤ b m := fun m ↦ mul_nonneg (iWeight_nonneg hN0 ℓ m) (norm_nonneg _)
  have ha_s := hasSum_iWeight_mul_norm_sq hN hℓ0 hℓ1 u
  have hb_s := hasSum_iWeight_mul_norm_sq hN hℓ0 hℓ1 v
  have hY1 := ell2_conv_jWeight_sq_le ha0 hb0 ha_s.summable hb_s.summable
  have hY2 := ell2_conv_jWeight_sq_le hb0 ha0 hb_s.summable ha_s.summable
  let T₁ : ℤ → ℝ := fun k ↦ ∑' m : ℤ, a m * (b (k - m) * (jWeight (k - m))⁻¹)
  let T₂ : ℤ → ℝ := fun k ↦ ∑' m : ℤ, a m * (jWeight m)⁻¹ * b (k - m)
  let T₃ : ℤ → ℝ := fun k ↦ (jWeight k)⁻¹ * (∑' m : ℤ, a m * b (k - m))
  have hcs (k : ℤ) := summable_and_tsum_mul_le_sqrt ha0 (fun m ↦ hb0 (k - m)) ha_s.summable
    ((Equiv.subLeft k).summable_iff.2 hb_s.summable)
  have hT₂_eq (k : ℤ) : T₂ k = ∑' m : ℤ, b m * (a (k - m) * (jWeight (k - m))⁻¹) :=
    ((Equiv.subLeft k).tsum_eq fun m ↦ a m * (jWeight m)⁻¹ * b (k - m)).symm.trans
      (tsum_congr fun _ ↦ by simp [mul_comm])
  have hT₃_pt (k : ℤ) : T₃ k ^ 2 ≤
      (jWeight k)⁻¹ ^ 2 * (‖iOp N hN ℓ hℓ0 hℓ1 u‖ ^ 2 * ‖iOp N hN ℓ hℓ0 hℓ1 v‖ ^ 2) := by
    have hsh : ∑' m : ℤ, b (k - m) ^ 2 = ‖iOp N hN ℓ hℓ0 hℓ1 v‖ ^ 2 :=
      ((Equiv.subLeft k).tsum_eq fun m ↦ b m ^ 2).trans hb_s.tsum_eq
    have hc := (hcs k).2
    rw [ha_s.tsum_eq, hsh, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hc
    rw [show T₃ k ^ 2 = (jWeight k)⁻¹ ^ 2 * (∑' m : ℤ, a m * b (k - m)) ^ 2 by dsimp [T₃]; ring]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (tsum_nonneg fun m ↦ mul_nonneg (ha0 m)
      (hb0 _)) hc 2).trans_eq (mul_pow _ _ 2)) (sq_nonneg _)
  have hT₃_sum := (summable_jWeight_inv_sq.mul_right _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hT₃_pt
  have hT₂_sum : Summable (fun k : ℤ ↦ T₂ k ^ 2) := by simpa only [hT₂_eq] using hY2.1
  have hT₃_bd := (hT₃_sum.tsum_mono (summable_jWeight_inv_sq.mul_right _) hT₃_pt).trans_eq
    (by rw [tsum_mul_right, tsum_jWeight_inv_sq])
  have hT₁_bd := hY1.2; rw [ha_s.tsum_eq, hb_s.tsum_eq] at hT₁_bd
  have hT₂_bd : ∑' k : ℤ, T₂ k ^ 2 ≤
      jWeightInvSqSum * (‖iOp N hN ℓ hℓ0 hℓ1 u‖ ^ 2 * ‖iOp N hN ℓ hℓ0 hℓ1 v‖ ^ 2) := by
    have h := hY2.2; rw [ha_s.tsum_eq, hb_s.tsum_eq, mul_comm (‖iOp N hN ℓ hℓ0 hℓ1 v‖ ^ 2)] at h
    simpa only [hT₂_eq] using h
  have hpt (k : ℤ) : besselWeight k ^ (1 : ℝ) *
      ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
        ((iMultiplier N ℓ k : ℝ) : ℂ) * (∑' m : ℤ, u.coeff m * v.coeff (k - m))‖ ^ 2 ≤
      12 * (T₁ k ^ 2 + T₂ k ^ 2 + T₃ k ^ 2) := by
    have hbw := besselWeight_pos k
    have hnorm : besselWeight k ^ (1 : ℝ) *
        ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
          ((iMultiplier N ℓ k : ℝ) : ℂ) * (∑' m : ℤ, u.coeff m * v.coeff (k - m))‖ ^ 2 ≤
        (iMultiplier N ℓ k * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖) ^ 2 := by
      simp only [Real.rpow_one, norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hbw.le,
        Real.norm_of_nonneg (iMultiplier_nonneg hN0 ℓ k), mul_pow, div_pow, sq_abs]
      rw [show besselWeight k * (2 ^ 2 * Real.pi ^ 2 * (k : ℝ) ^ 2 / besselWeight k ^ 2 *
          iMultiplier N ℓ k ^ 2 * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2) =
        ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) *
          (iMultiplier N ℓ k ^ 2 * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2) by
        field_simp [hbw.ne']]
      exact mul_le_of_le_one_left (by positivity)
        ((div_le_one hbw).2 (by rw [besselWeight_apply]; linarith))
    have hj1 (n : ℤ) : (jWeight n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_jWeight n)
    have hs1 : Summable (fun m : ℤ ↦ a m * (b (k - m) * (jWeight (k - m))⁻¹)) :=
      (hcs k).1.of_nonneg_of_le (fun m ↦ mul_nonneg (ha0 m) (mul_nonneg (hb0 _) (inv_nonneg.2
        (jWeight_nonneg _)))) fun m ↦ by
          rw [← mul_assoc]; exact mul_le_of_le_one_right (mul_nonneg (ha0 m) (hb0 _)) (hj1 _)
    have hs2 : Summable (fun m : ℤ ↦ a m * (jWeight m)⁻¹ * b (k - m)) :=
      (hcs k).1.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg (ha0 m) (inv_nonneg.2
        (jWeight_nonneg m))) (hb0 _)) fun m ↦ by
          rw [mul_right_comm]; exact mul_le_of_le_one_right (mul_nonneg (ha0 m) (hb0 _)) (hj1 _)
    have hs3 := (hcs k).1.mul_left (jWeight k)⁻¹
    have hconv_n := (summable_conv_of_nonneg hℓ0 u v k).norm
    have hlin : iMultiplier N ℓ k * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ≤
        2 * (T₁ k + T₂ k + T₃ k) := by
      calc _ ≤ ∑' m : ℤ, iMultiplier N ℓ k * ‖u.coeff m * v.coeff (k - m)‖ := by
            rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hconv_n)
              (iMultiplier_nonneg hN0 ℓ k)
        _ ≤ ∑' m : ℤ, 2 * (a m * (b (k - m) * (jWeight (k - m))⁻¹) +
              a m * (jWeight m)⁻¹ * b (k - m) + (jWeight k)⁻¹ * (a m * b (k - m))) :=
            (hconv_n.mul_left _).tsum_mono (((hs1.add hs2).add hs3).mul_left 2) fun m ↦ by
              dsimp only [a, b]; rw [norm_mul]
              have hpw := bilinear_weight_pointwise hN hℓ0 hℓ1 m (k - m); rw [add_sub_cancel] at hpw
              have hi1 := (iWeight_pos hN0 ℓ m).ne'; have hi2 := (iWeight_pos hN0 ℓ (k - m)).ne'
              rw [show iMultiplier N ℓ k * (‖u.coeff m‖ * ‖v.coeff (k - m)‖) =
                  (iMultiplier N ℓ k / (iWeight N ℓ m * iWeight N ℓ (k - m))) *
                    ((iWeight N ℓ m * ‖u.coeff m‖) * (iWeight N ℓ (k - m) * ‖v.coeff (k - m)‖)) by
                field_simp [hi1, hi2]]
              exact (mul_le_mul_of_nonneg_right hpw (mul_nonneg (ha0 m) (hb0 _))).trans_eq (by ring)
        _ = 2 * (T₁ k + T₂ k + T₃ k) := by
            rw [tsum_mul_left, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2]
            dsimp only [T₁, T₂, T₃]; rw [tsum_mul_left]
    refine hnorm.trans ((pow_le_pow_left₀
      (mul_nonneg (iMultiplier_nonneg hN0 ℓ k) (norm_nonneg _)) hlin 2).trans ?_)
    nlinarith [sq_nonneg (T₁ k - T₂ k), sq_nonneg (T₂ k - T₃ k), sq_nonneg (T₃ k - T₁ k)]
  have hsum_rhs := ((hY1.1.add hT₂_sum).add hT₃_sum).mul_left 12
  have hsum_lhs := hsum_rhs.of_nonneg_of_le
    (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k 1) (sq_nonneg _)) hpt
  refine ⟨hsum_lhs, (hsum_lhs.tsum_mono hsum_rhs hpt).trans ?_⟩
  rw [tsum_mul_left, (hY1.1.add hT₂_sum).tsum_add hT₃_sum, hY1.1.tsum_add hT₂_sum,
    mul_pow, mul_pow, mul_pow, Real.sq_sqrt jWeightInvSqSum_pos.le]
  linarith

private def iOpBilinFun (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u v : HPer ℓ) : HPerZero 1 :=
  HPerZero.mkOfCoeff
    (fun k ↦ (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
      ((iMultiplier N ℓ k : ℝ) : ℂ) * (∑' m : ℤ, u.coeff m * v.coeff (k - m)))
    (by simp) (iOpBilin_energy_bound hN hℓ0 hℓ1 u v).1

private theorem norm_iOpBilinFun_le (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u v : HPer ℓ) :
    ‖iOpBilinFun N hN ℓ hℓ0 hℓ1 u v‖ ≤
      6 * Real.sqrt jWeightInvSqSum * ‖iOp N hN ℓ hℓ0 hℓ1 u‖ * ‖iOp N hN ℓ hℓ0 hℓ1 v‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 <| by
    rw [HPerZero.norm_eq, ← (hPer_hasSum_norm_sq_bessel _).tsum_eq]
    simp_rw [iOpBilinFun, HPerZero.coeff_mkOfCoeff]
    exact (iOpBilin_energy_bound hN hℓ0 hℓ1 u v).2

/-- Continuous bilinear smoothing operator
$(u, v) \mapsto (I - \Delta)^{-1} I_N \partial_x (u v) \in H^1_{\mathrm{per},0}(\mathbb{T})$
defined for all $u, v \in H^\ell_{\mathrm{per}}(\mathbb{T})$ ($0 \le \ell \le 1$, $N \ge 1$). -/
def iOpBilin (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    HPer ℓ →L[ℂ] HPer ℓ →L[ℂ] HPerZero 1 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (iOpBilinFun N hN ℓ hℓ0 hℓ1)
      (fun u₁ u₂ v ↦ HPerZero.ext fun k ↦ by
        simp only [iOpBilinFun, HPerZero.coeff_mkOfCoeff, Submodule.coe_add,
          PeriodicSobolev.coeff_add, Pi.add_apply, add_mul,
          (summable_conv_of_nonneg hℓ0 u₁ v k).tsum_add (summable_conv_of_nonneg hℓ0 u₂ v k)]; ring)
      (fun c u v ↦ HPerZero.ext fun k ↦ by
        simp only [iOpBilinFun, HPerZero.coeff_mkOfCoeff, Submodule.coe_smul,
          PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]; ring)
      (fun u v₁ v₂ ↦ HPerZero.ext fun k ↦ by
        simp only [iOpBilinFun, HPerZero.coeff_mkOfCoeff, Submodule.coe_add,
          PeriodicSobolev.coeff_add, Pi.add_apply, mul_add,
          (summable_conv_of_nonneg hℓ0 u v₁ k).tsum_add (summable_conv_of_nonneg hℓ0 u v₂ k)])
      (fun c u v ↦ HPerZero.ext fun k ↦ by
        simp only [iOpBilinFun, HPerZero.coeff_mkOfCoeff, Submodule.coe_smul,
          PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, tsum_mul_left]))
    (6 * Real.sqrt jWeightInvSqSum * (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ)) ^ 2)
    fun u v ↦ by
      have hu := (lemma5_1_norm_equiv N hN ℓ hℓ0 hℓ1 u).2
      have hv := (lemma5_1_norm_equiv N hN ℓ hℓ0 hℓ1 v).2
      have hN0 : 0 < N := zero_lt_one.trans_le hN
      exact (norm_iOpBilinFun_le N hN ℓ hℓ0 hℓ1 u v).trans <|
        (show 6 * Real.sqrt jWeightInvSqSum * ‖iOp N hN ℓ hℓ0 hℓ1 u‖ * ‖iOp N hN ℓ hℓ0 hℓ1 v‖ ≤
          6 * Real.sqrt jWeightInvSqSum * (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ) * ‖u‖) *
            (Real.sqrt (1 + 4 * Real.pi ^ 2) * N ^ (1 - ℓ) * ‖v‖) by gcongr).trans_eq (by ring)

@[simp, grind =] theorem iOpBilin_coeff (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u v : HPer ℓ) (k : ℤ) :
    (iOpBilin N hN ℓ hℓ0 hℓ1 u v).1.coeff k =
      (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
        ((iMultiplier N ℓ k : ℝ) : ℂ) * (∑' m : ℤ, u.coeff m * v.coeff (k - m)) :=
  HPerZero.coeff_mkOfCoeff _ _ _ k

/-- Identification of the convolution in `iOpBilin` with the Fourier coefficients of the
pointwise $L^1(\mathbb{T})$ product `(hPerToL2 hℓ0 u) * (hPerToL2 hℓ0 v)`. -/
theorem iOpBilin_coeff_eq_fourierCoeff (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u v : HPer ℓ) (k : ℤ) :
    (iOpBilin N hN ℓ hℓ0 hℓ1 u v).1.coeff k =
      (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
        ((iMultiplier N ℓ k : ℝ) : ℂ) *
        fourierCoeff (fun x : UnitAddCircle ↦
          (hPerToL2 hℓ0 u : UnitAddCircle → ℂ) x * (hPerToL2 hℓ0 v : UnitAddCircle → ℂ) x) k := by
  rw [iOpBilin_coeff]; congr 1
  rw [(hPerToL2_inclusion le_rfl hℓ0 u).symm, (hPerToL2_inclusion le_rfl hℓ0 v).symm,
    fourierCoeff_mul_hPerToL2]
  simp [PeriodicSobolev.coeff_inclusion]

theorem iOpBilin_comm (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (u v : HPer ℓ) : iOpBilin N hN ℓ hℓ0 hℓ1 u v = iOpBilin N hN ℓ hℓ0 hℓ1 v u := by
  refine HPerZero.ext fun k ↦ ?_; rw [iOpBilin_coeff, iOpBilin_coeff]; congr 1
  exact ((Equiv.subLeft k).tsum_eq fun m ↦ u.coeff m * v.coeff (k - m)).symm.trans
    (tsum_congr fun _ ↦ by simp [mul_comm])

theorem iOpBilin_isReal (N : ℝ) (hN : 1 ≤ N) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {u v : HPer ℓ} (hu : u.IsRealValued) (hv : v.IsRealValued) :
    (iOpBilin N hN ℓ hℓ0 hℓ1 u v).IsReal := by
  rw [HPerZero.isReal_iff]; intro k
  rw [iOpBilin_coeff, iOpBilin_coeff, besselWeight_neg, iMultiplier_neg,
    ← freqConv_bbmScale_apply, ← freqConv_bbmScale_apply,
    PeriodicSobolev.freqConv_isRealValued bbmScale
      ((PeriodicSobolev.isRealValued_iff u).1 hu) ((PeriodicSobolev.isRealValued_iff v).1 hv) k]
  simp only [Int.cast_neg, mul_neg, Complex.ofReal_neg, map_mul, map_div₀, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal]; ring

/-- Repaired Lemma 5.1, $N$-uniform bilinear $I$-operator estimate:
there exists a constant $C > 0$ independent of $N \ge 1$ such that for all $N \ge 1$ and
$u, v \in H^\ell_{\mathrm{per}}(\mathbb{T})$,
$\|(I - \Delta)^{-1} I_N \partial_x (u v)\|_{H^1_{\mathrm{per}}} \le
C \|I_N u\|_{H^1_{\mathrm{per}}} \|I_N v\|_{H^1_{\mathrm{per}}}$. -/
theorem lemma5_1_bilinear {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ C > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (u v : HPer ℓ),
      ‖iOpBilin N hN ℓ hℓ0 hℓ1 u v‖ ≤
        C * ‖iOp N hN ℓ hℓ0 hℓ1 u‖ * ‖iOp N hN ℓ hℓ0 hℓ1 v‖ :=
  ⟨6 * Real.sqrt jWeightInvSqSum, by have := jWeightInvSqSum_pos; positivity,
    fun N hN u v ↦ norm_iOpBilinFun_le N hN ℓ hℓ0 hℓ1 u v⟩

end BilinearEstimate

/-! ### Section 4: Sharp $N^{-3/2}$ cubic $I$-operator commutator bound -/

section CubicCommutator

private def iCubicG (N ℓ x : ℝ) : ℝ :=
  if x ≤ N then x else N ^ (2 * (1 - ℓ)) * x ^ (2 * ℓ - 1)

private theorem iCubicG_abs_eq_mul_sq {N ℓ : ℝ} (hN : 0 < N) (k : ℤ) :
    iCubicG N ℓ |(k : ℝ)| = |(k : ℝ)| * iMultiplier N ℓ k ^ 2 := by
  rw [iCubicG]; split_ifs with hk
  · rw [iMultiplier_of_le hk, one_pow, mul_one]
  · have hk0 : 0 < |(k : ℝ)| := hN.trans (not_le.1 hk)
    rw [iMultiplier_sq_of_gt hN (not_le.1 hk), Real.div_rpow hN.le hk0.le, mul_div_left_comm]
    congr 1; rw [eq_div_iff (Real.rpow_pos_of_pos hk0 _).ne', ← Real.rpow_add hk0,
      show 2 * ℓ - 1 + 2 * (1 - ℓ) = 1 by ring, Real.rpow_one]

private theorem iCubicG_lipschitz_above {N ℓ a b : ℝ} (hN : 0 < N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (ha : N ≤ a) (hab : a ≤ b) :
    |N ^ (2 * (1 - ℓ)) * b ^ (2 * ℓ - 1) - N ^ (2 * (1 - ℓ)) * a ^ (2 * ℓ - 1)| ≤ b - a := by
  have ha0 : 0 < a := hN.trans_le ha; have hb0 : 0 < b := ha0.trans_le hab
  have hr : 1 ≤ b / a := (one_le_div ha0).2 hab
  have h1 : N ^ (2 * (1 - ℓ)) * a ^ (2 * ℓ - 1) ≤ a :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hN.le ha (by linarith)) (by positivity)).trans_eq
      (by rw [← Real.rpow_add ha0, show 2 * (1 - ℓ) + (2 * ℓ - 1) = 1 by ring, Real.rpow_one])
  have hba : a ^ (2 * ℓ - 1) * (b / a) ^ (2 * ℓ - 1) = b ^ (2 * ℓ - 1) := by
    rw [← Real.mul_rpow ha0.le (by positivity), mul_div_cancel₀ _ ha0.ne']
  have hpow : |(b / a) ^ (2 * ℓ - 1) - 1| ≤ b / a - 1 := by
    rcases le_total (1 / 2 : ℝ) ℓ with h | h
    · have hle : (b / a) ^ (2 * ℓ - 1) ≤ b / a :=
        (rpow_le_rpow_of_exponent_le hr (by linarith : 2 * ℓ - 1 ≤ 1)).trans_eq (rpow_one _)
      rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_rpow hr (by linarith)))]; linarith
    · have hge : (b / a)⁻¹ ≤ (b / a) ^ (2 * ℓ - 1) :=
        (rpow_neg_one (b / a)).symm.trans_le (rpow_le_rpow_of_exponent_le hr (by linarith))
      have hinv : 1 - (b / a)⁻¹ ≤ b / a - 1 := by
        rw [inv_div]; have : 0 ≤ (b - a) ^ 2 / (a * b) := by positivity
        have : a / b + b / a - 2 = (b - a) ^ 2 / (a * b) := by field_simp [ha0.ne', hb0.ne']; ring
        linarith
      rw [abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)))]
      linarith
  rw [show N ^ (2 * (1 - ℓ)) * b ^ (2 * ℓ - 1) - N ^ (2 * (1 - ℓ)) * a ^ (2 * ℓ - 1) =
        (N ^ (2 * (1 - ℓ)) * a ^ (2 * ℓ - 1)) * ((b / a) ^ (2 * ℓ - 1) - 1) by rw [← hba]; ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ N ^ (2 * (1 - ℓ)) * a ^ (2 * ℓ - 1))]
  exact (mul_le_mul h1 hpow (abs_nonneg _) ha0.le).trans_eq (by field_simp [ha0.ne'])

private theorem iCubicG_lipschitz {N ℓ a b : ℝ} (hN : 0 < N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    |iCubicG N ℓ a - iCubicG N ℓ b| ≤ |a - b| := by
  have hmono {x y : ℝ} (hxy : x ≤ y) : |iCubicG N ℓ y - iCubicG N ℓ x| ≤ y - x := by
    rw [iCubicG, iCubicG]; split_ifs with hy hx hx
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    · exact absurd (hxy.trans hy) hx
    · have h1 := iCubicG_lipschitz_above hN hℓ0 hℓ1 le_rfl (not_le.1 hy).le
      rw [← Real.rpow_add hN, show 2 * (1 - ℓ) + (2 * ℓ - 1) = 1 by ring, Real.rpow_one] at h1
      have htri := abs_add_le (N ^ (2 * (1 - ℓ)) * y ^ (2 * ℓ - 1) - N) (N - x)
      rw [show (N ^ (2 * (1 - ℓ)) * y ^ (2 * ℓ - 1) - N) + (N - x) =
          N ^ (2 * (1 - ℓ)) * y ^ (2 * ℓ - 1) - x by ring,
        abs_of_nonneg (sub_nonneg.2 hx)] at htri
      linarith
    · exact iCubicG_lipschitz_above hN hℓ0 hℓ1 (not_le.1 hx).le hxy
  rcases le_total a b with h | h
  · rw [abs_sub_comm (iCubicG N ℓ a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 h)]; exact hmono h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact hmono h

private def cubicSym (N ℓ : ℝ) (k₁ k₂ k₃ : ℤ) : ℝ :=
  (k₁ : ℝ) * iMultiplier N ℓ k₁ ^ 2 + (k₂ : ℝ) * iMultiplier N ℓ k₂ ^ 2 +
    (k₃ : ℝ) * iMultiplier N ℓ k₃ ^ 2

private theorem cubicSym_abs_le_two_abs {N ℓ : ℝ} (hN : 0 < N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {k₁ k₂ k₃ : ℤ} (hsum : k₁ + k₂ + k₃ = 0) (h2 : |(k₃ : ℝ)| ≤ |(k₂ : ℝ)|) :
    |cubicSym N ℓ k₁ k₂ k₃| ≤ 2 * |(k₃ : ℝ)| := by
  have hsumR : (k₁ : ℝ) + (k₂ : ℝ) + (k₃ : ℝ) = 0 := by exact_mod_cast hsum
  have hdiff : |(k₁ : ℝ) * iMultiplier N ℓ k₁ ^ 2 + (k₂ : ℝ) * iMultiplier N ℓ k₂ ^ 2| =
      |iCubicG N ℓ |(k₁ : ℝ)| - iCubicG N ℓ (|(k₂ : ℝ)|)| := by
    rw [iCubicG_abs_eq_mul_sq hN k₁, iCubicG_abs_eq_mul_sq hN k₂]
    rcases le_total 0 (k₁ : ℝ) with h1 | h1 <;> rcases le_total 0 (k₂ : ℝ) with h2' | h2'
    · have h0 : (k₁ : ℝ) = 0 := by
        rw [abs_of_nonneg h2', show (k₃ : ℝ) = -((k₁ : ℝ) + (k₂ : ℝ)) by linarith, abs_neg,
          abs_of_nonneg (by linarith)] at h2; linarith
      simp [h0]
    · rw [abs_of_nonneg h1, abs_of_nonpos h2']; ring_nf
    · rw [abs_of_nonpos h1, abs_of_nonneg h2', ← abs_neg]; congr 1; ring
    · have h0 : (k₁ : ℝ) = 0 := by
        rw [abs_of_nonpos h2', show (k₃ : ℝ) = -((k₁ : ℝ) + (k₂ : ℝ)) by linarith, abs_neg,
          abs_of_nonpos (by linarith)] at h2; linarith
      simp [h0]
  have h12 : |(k₁ : ℝ) * iMultiplier N ℓ k₁ ^ 2 + (k₂ : ℝ) * iMultiplier N ℓ k₂ ^ 2| ≤ |(k₃ : ℝ)| :=
    hdiff.trans_le <| (iCubicG_lipschitz hN hℓ0 hℓ1).trans <|
      (by have h := abs_abs_sub_abs_le_abs_sub (k₁ : ℝ) (-(k₂ : ℝ))
          rwa [abs_neg, sub_neg_eq_add] at h :
        |(|(k₁ : ℝ)|) - (|(k₂ : ℝ)|)| ≤ |(k₁ : ℝ) + (k₂ : ℝ)|).trans_eq <| by
        rw [show (k₁ : ℝ) + (k₂ : ℝ) = -(k₃ : ℝ) by linarith, abs_neg]
  have h3 : |(k₃ : ℝ) * iMultiplier N ℓ k₃ ^ 2| ≤ |(k₃ : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (iMultiplier N ℓ k₃))]
    exact mul_le_of_le_one_right (abs_nonneg _) <| by
      simpa only [one_pow] using
        pow_le_pow_left₀ (iMultiplier_nonneg hN ℓ k₃) (iMultiplier_le_one hN hℓ1 k₃) 2
  exact (abs_add_le _ _).trans (by linarith)

private def cubicW (N ℓ : ℝ) (n : ℤ) : ℝ :=
  if |(n : ℝ)| ≤ N / 2 then 1 / (Real.pi ^ 3 * N ^ 2)
  else (3 / Real.pi ^ 3) * (N ^ (ℓ - 1) * |(n : ℝ)| ^ (-(1 + ℓ)))

private theorem cubicW_nonneg {N : ℝ} (hN : 0 < N) (ℓ : ℝ) (n : ℤ) : 0 ≤ cubicW N ℓ n := by
  rw [cubicW]; split_ifs with h
  · positivity
  · exact mul_nonneg (by positivity)
      (mul_nonneg (rpow_nonneg hN.le _) (rpow_nonneg (abs_nonneg _) _))

private theorem iMultiplier_le_two_rpow {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {k : ℤ} (hk : N / 2 < |(k : ℝ)|) : iMultiplier N ℓ k ≤ 2 * (N / |(k : ℝ)|) ^ (1 - ℓ) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN; have hk0 : 0 < |(k : ℝ)| := by linarith
  by_cases hle : |(k : ℝ)| ≤ N
  · rw [iMultiplier_of_le hle]
    have h12 : (1 / 2 : ℝ) ≤ N / |(k : ℝ)| := by rw [div_le_div_iff₀ two_pos hk0]; linarith
    linarith [(half_le_half_rpow_sub hℓ0).trans (rpow_le_rpow (by positivity) h12 (by linarith))]
  · rw [iMultiplier_of_gt (not_le.1 hle)]
    linarith [Real.rpow_nonneg (div_nonneg hN0.le hk0.le) (1 - ℓ)]

private theorem cubicSym_ratio_le_single {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {k₁ k₂ k₃ : ℤ} (hsum : k₁ + k₂ + k₃ = 0)
    (h1 : |(k₃ : ℝ)| ≤ |(k₁ : ℝ)|) (h2 : |(k₃ : ℝ)| ≤ |(k₂ : ℝ)|) :
    |cubicSym N ℓ k₁ k₂ k₃| / (iWeight N ℓ k₁ * iWeight N ℓ k₂ * iWeight N ℓ k₃) ≤
      cubicW N ℓ k₃ := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hden : 0 < iWeight N ℓ k₁ * iWeight N ℓ k₂ * iWeight N ℓ k₃ :=
    mul_pos (mul_pos (iWeight_pos hN0 ℓ k₁) (iWeight_pos hN0 ℓ k₂)) (iWeight_pos hN0 ℓ k₃)
  have hsumR : (k₁ : ℝ) + (k₂ : ℝ) + (k₃ : ℝ) = 0 := by exact_mod_cast hsum
  by_cases hall : |(k₁ : ℝ)| ≤ N ∧ |(k₂ : ℝ)| ≤ N
  · rw [show cubicSym N ℓ k₁ k₂ k₃ = 0 by
      rw [cubicSym, iMultiplier_of_le hall.1, iMultiplier_of_le hall.2,
        iMultiplier_of_le (h1.trans hall.1)]; linarith, abs_zero, zero_div]
    exact cubicW_nonneg hN0 ℓ k₃
  · have hmax : N < max |(k₁ : ℝ)| |(k₂ : ℝ)| := by
      by_contra hle; push Not at hle
      exact hall ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
    rw [cubicW]; split_ifs with hk3
    · rcases eq_or_ne k₃ 0 with rfl | hk3_ne
      · rw [show k₁ = -k₂ by omega, show cubicSym N ℓ (-k₂) k₂ 0 = 0 by
          rw [cubicSym, iMultiplier_neg]; push_cast; ring, abs_zero, zero_div]; positivity
      · have hk3_pos : 0 < |(k₃ : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk3_ne)
        have htri1 : |(k₂ : ℝ)| ≤ |(k₁ : ℝ)| + |(k₃ : ℝ)| := by
          rw [show (k₂ : ℝ) = -((k₁ : ℝ) + (k₃ : ℝ)) by linarith, abs_neg]; exact abs_add_le _ _
        have htri2 : |(k₁ : ℝ)| ≤ |(k₂ : ℝ)| + |(k₃ : ℝ)| := by
          rw [show (k₁ : ℝ) = -((k₂ : ℝ) + (k₃ : ℝ)) by linarith, abs_neg]; exact abs_add_le _ _
        have hge1 : N / 2 ≤ |(k₁ : ℝ)| := by rcases lt_max_iff.1 hmax with h | h <;> linarith
        have hge2 : N / 2 ≤ |(k₂ : ℝ)| := by rcases lt_max_iff.1 hmax with h | h <;> linarith
        have hi3 : 2 * Real.pi * |(k₃ : ℝ)| ≤ iWeight N ℓ k₃ := by
          rw [iWeight, iMultiplier_of_le (by linarith), mul_one]; exact two_pi_abs_le_jWeight k₃
        have hden_low : (Real.pi * N) * (Real.pi * N) * (2 * Real.pi * |(k₃ : ℝ)|) ≤
            iWeight N ℓ k₁ * iWeight N ℓ k₂ * iWeight N ℓ k₃ :=
          mul_le_mul (mul_le_mul (pi_mul_N_le_iWeight hN hℓ0 hℓ1 hge1)
            (pi_mul_N_le_iWeight hN hℓ0 hℓ1 hge2) (by positivity) (iWeight_nonneg hN0 ℓ k₁)) hi3
            (by positivity) (mul_nonneg (iWeight_nonneg hN0 ℓ k₁) (iWeight_nonneg hN0 ℓ k₂))
        exact (div_le_div₀ (by positivity) (cubicSym_abs_le_two_abs hN0 hℓ0 hℓ1 hsum h2)
          (by positivity) hden_low).trans_eq (by field_simp [Real.pi_ne_zero, hN0.ne', hk3_pos.ne'])
    · push Not at hk3; have hk3_pos : 0 < |(k₃ : ℝ)| := by linarith
      have hterm (a b c : ℤ) (ha : |(k₃ : ℝ)| ≤ |(a : ℝ)|) (hb : |(k₃ : ℝ)| ≤ |(b : ℝ)|)
          (hc : |(k₃ : ℝ)| ≤ |(c : ℝ)|) :
          |(a : ℝ) * iMultiplier N ℓ a ^ 2| / (iWeight N ℓ a * iWeight N ℓ b * iWeight N ℓ c) ≤
            (1 / Real.pi ^ 3) * (N ^ (ℓ - 1) * |(k₃ : ℝ)| ^ (-(1 + ℓ))) := by
        have hia := iWeight_pos hN0 ℓ a; have hib := iWeight_pos hN0 ℓ b
        have hic := iWeight_pos hN0 ℓ c; have hma := iMultiplier_nonneg hN0 ℓ a
        have h1a : |(a : ℝ) * iMultiplier N ℓ a ^ 2| / iWeight N ℓ a ≤
            2 * (N / |(k₃ : ℝ)|) ^ (1 - ℓ) / (2 * Real.pi) :=
          (show |(a : ℝ) * iMultiplier N ℓ a ^ 2| / iWeight N ℓ a ≤
              iMultiplier N ℓ a / (2 * Real.pi) by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (iMultiplier N ℓ a)),
              div_le_div_iff₀ hia (by positivity), iWeight]
            nlinarith [two_pi_abs_le_jWeight a, mul_nonneg hma hma]).trans <|
            div_le_div_of_nonneg_right ((iMultiplier_anti hN0 hℓ1 ha).trans
              (iMultiplier_le_two_rpow hN hℓ0 hℓ1 hk3)) (by positivity)
        have hlow (x : ℤ) (hx : |(k₃ : ℝ)| ≤ |(x : ℝ)|) :
            Real.pi * N ^ (1 - ℓ) * |(k₃ : ℝ)| ^ ℓ ≤ iWeight N ℓ x :=
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk3_pos.le hx hℓ0)
            (by positivity)).trans (pi_rpow_le_iWeight hN hℓ0 hℓ1 (hk3.le.trans hx))
        have hbc : (π * N ^ (1 - ℓ) * |(k₃ : ℝ)| ^ ℓ) ^ 2 ≤ iWeight N ℓ b * iWeight N ℓ c := by
          rw [sq]; exact mul_le_mul (hlow b hb) (hlow c hc) (by positivity) hib.le
        rw [show |(a : ℝ) * iMultiplier N ℓ a ^ 2| / (iWeight N ℓ a * iWeight N ℓ b *
              iWeight N ℓ c) = (|(a : ℝ) * iMultiplier N ℓ a ^ 2| / iWeight N ℓ a) /
              (iWeight N ℓ b * iWeight N ℓ c) by field_simp [hia.ne', hib.ne', hic.ne']]
        refine (div_le_div₀ (by positivity) h1a (by positivity) hbc).trans_eq ?_
        rw [Real.div_rpow hN0.le hk3_pos.le,
          show N ^ (ℓ - 1) = (N ^ (1 - ℓ))⁻¹ by rw [← Real.rpow_neg hN0.le]; congr 1; ring,
          show |(k₃ : ℝ)| ^ (-(1 + ℓ)) = (|(k₃ : ℝ)| ^ (1 - ℓ) * (|(k₃ : ℝ)| ^ ℓ) ^ 2)⁻¹ by
            rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hk3_pos.le,
              ← Real.rpow_add hk3_pos, ← Real.rpow_neg hk3_pos.le]; congr 1; ring]
        have h1' := (Real.rpow_pos_of_pos hN0 (1 - ℓ)).ne'
        have h2' := (Real.rpow_pos_of_pos hk3_pos (1 - ℓ)).ne'
        have h3' := (Real.rpow_pos_of_pos hk3_pos ℓ).ne'
        field_simp [Real.pi_ne_zero, h1', h2', h3']
      have ht1 := hterm k₁ k₂ k₃ h1 h2 le_rfl
      have ht2 := hterm k₂ k₁ k₃ h2 h1 le_rfl; rw [mul_comm (iWeight N ℓ k₂)] at ht2
      have ht3 := hterm k₃ k₁ k₂ le_rfl h1 h2
      rw [show iWeight N ℓ k₃ * iWeight N ℓ k₁ * iWeight N ℓ k₂ =
          iWeight N ℓ k₁ * iWeight N ℓ k₂ * iWeight N ℓ k₃ by ring] at ht3
      have htri : |cubicSym N ℓ k₁ k₂ k₃| ≤ |(k₁ : ℝ) * iMultiplier N ℓ k₁ ^ 2| +
          |(k₂ : ℝ) * iMultiplier N ℓ k₂ ^ 2| + |(k₃ : ℝ) * iMultiplier N ℓ k₃ ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      exact (((div_le_div_of_nonneg_right htri hden.le).trans_eq (by rw [add_div, add_div])).trans
        (add_le_add (add_le_add ht1 ht2) ht3)).trans_eq (by ring)

private theorem cubicSym_ratio_le {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {k₁ k₂ k₃ : ℤ} (hsum : k₁ + k₂ + k₃ = 0) :
    |cubicSym N ℓ k₁ k₂ k₃| / (iWeight N ℓ k₁ * iWeight N ℓ k₂ * iWeight N ℓ k₃) ≤
      cubicW N ℓ k₁ + cubicW N ℓ k₂ + cubicW N ℓ k₃ := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hw1 := cubicW_nonneg hN0 ℓ k₁; have hw2 := cubicW_nonneg hN0 ℓ k₂
  have hw3 := cubicW_nonneg hN0 ℓ k₃
  have hperm {a b c : ℤ} (hs : a + b + c = 0) (ha : |(c : ℝ)| ≤ |(a : ℝ)|)
      (hb : |(c : ℝ)| ≤ |(b : ℝ)|) (hM : cubicSym N ℓ a b c = cubicSym N ℓ k₁ k₂ k₃)
      (hW : iWeight N ℓ a * iWeight N ℓ b * iWeight N ℓ c =
        iWeight N ℓ k₁ * iWeight N ℓ k₂ * iWeight N ℓ k₃) :
      |cubicSym N ℓ k₁ k₂ k₃| / (iWeight N ℓ k₁ * iWeight N ℓ k₂ * iWeight N ℓ k₃) ≤
        cubicW N ℓ c := by rw [← hM, ← hW]; exact cubicSym_ratio_le_single hN hℓ0 hℓ1 hs ha hb
  rcases le_total |(k₁ : ℝ)| |(k₂ : ℝ)| with h12 | h21 <;>
    rcases le_total |(k₁ : ℝ)| |(k₃ : ℝ)| with h13 | h31
  · linarith [hperm (a := k₂) (b := k₃) (c := k₁) (by omega) h12 h13
      (by unfold cubicSym; ring) (by ring)]
  · linarith [cubicSym_ratio_le_single hN hℓ0 hℓ1 hsum h31 (h31.trans h12)]
  · rcases le_total |(k₂ : ℝ)| |(k₃ : ℝ)| with h23 | h32
    · linarith [hperm (a := k₁) (b := k₃) (c := k₂) (by omega) h21 h23
        (by unfold cubicSym; ring) (by ring)]
    · linarith [cubicSym_ratio_le_single hN hℓ0 hℓ1 hsum (h32.trans h21) h32]
  · rcases le_total |(k₂ : ℝ)| |(k₃ : ℝ)| with h23 | h32
    · linarith [hperm (a := k₁) (b := k₃) (c := k₂) (by omega) h21 h23
        (by unfold cubicSym; ring) (by ring)]
    · linarith [cubicSym_ratio_le_single hN hℓ0 hℓ1 hsum h31 h32]

private theorem summable_and_tsum_nat_tail_rpow {p : ℝ} (hp : 2 ≤ p) {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun j : ℕ ↦ ((K + j : ℕ) : ℝ) ^ (-p)) ∧
      ∑' j : ℕ, ((K + j : ℕ) : ℝ) ^ (-p) ≤ 2 * (K : ℝ) ^ (1 - p) := by
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hnn : ∀ j : ℕ, 0 ≤ ((K + j : ℕ) : ℝ) ^ (-p) := fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpart (n : ℕ) : ∑ j ∈ Finset.range n, ((K + j : ℕ) : ℝ) ^ (-p) ≤ 2 * (K : ℝ) ^ (1 - p) := by
    cases n with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; positivity
    | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : ((K + 0 : ℕ) : ℝ) ^ (-p) ≤ (K : ℝ) ^ (1 - p) := by
        simpa only [add_zero] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK : (1 : ℝ) ≤ (K : ℝ)) (by linarith)
      have htel : ∑ j ∈ Finset.range m, (((K + j : ℕ) : ℝ)⁻¹ - ((K + (j + 1) : ℕ) : ℝ)⁻¹) =
          (K : ℝ)⁻¹ - ((K + m : ℕ) : ℝ)⁻¹ := by
        simpa only [add_zero] using Finset.sum_range_sub' (fun j ↦ ((K + j : ℕ) : ℝ)⁻¹) m
      have htail : ∑ j ∈ Finset.range m, ((K + (j + 1) : ℕ) : ℝ) ^ (-p) ≤
          (K : ℝ) ^ (2 - p) * ∑ j ∈ Finset.range m,
            (((K + j : ℕ) : ℝ)⁻¹ - ((K + (j + 1) : ℕ) : ℝ)⁻¹) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hKj : K ≤ K + j := Nat.le_add_right K j
        have hm0 : (0 : ℝ) < ((K + j : ℕ) : ℝ) := by exact_mod_cast hK.trans hKj
        have hm1 : (0 : ℝ) < ((K + j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (K + j)
        rw [← add_assoc, show ((K + j : ℕ) : ℝ)⁻¹ - ((K + j + 1 : ℕ) : ℝ)⁻¹ =
              (((K + j : ℕ) : ℝ) * ((K + j + 1 : ℕ) : ℝ))⁻¹ by
            push_cast; field_simp [hm0.ne', (by linarith : ((K + j : ℕ) : ℝ) + 1 ≠ 0)]; ring,
          show ((K + j + 1 : ℕ) : ℝ) ^ (-p) =
              ((K + j + 1 : ℕ) : ℝ) ^ (2 - p) * (((K + j + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ by
            rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_neg hm1.le,
              ← Real.rpow_add hm1]; congr 1; ring]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hK0
          (by exact_mod_cast hKj.trans (Nat.le_succ _)) (by linarith))
          (inv_anti₀ (mul_pos hm0 hm1) <| by
            rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hm1.le)
          (by positivity) (by positivity)
      rw [htel] at htail
      have hmul : (K : ℝ) ^ (2 - p) * ((K : ℝ)⁻¹ - ((K + m : ℕ) : ℝ)⁻¹) ≤ (K : ℝ) ^ (1 - p) :=
        (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.2 (Nat.cast_nonneg _)))
          (by positivity)).trans_eq <| by rw [← rpow_neg_one, ← rpow_add hK0]; congr 1; ring
      linarith
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

private theorem cubicW_sq_head_le {N ℓ : ℝ} (hN : 1 ≤ N) {M : ℕ} (hM_le : (M : ℝ) ≤ N / 2) :
    ∑ i ∈ Finset.range (M + 1), cubicW N ℓ (i : ℤ) ^ 2 ≤ (2 / Real.pi ^ 6) * N ^ (-(3 : ℝ)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hcongr : ∑ i ∈ Finset.range (M + 1), cubicW N ℓ (i : ℤ) ^ 2 =
      ∑ _i ∈ Finset.range (M + 1), (1 / (Real.pi ^ 3 * N ^ 2)) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hiM : (i : ℝ) ≤ N / 2 :=
        (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi) : (i : ℝ) ≤ M).trans hM_le
      rw [cubicW, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg i),
        ite_eq_left_iff.mpr fun h ↦ absurd hiM h]
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (by push_cast; linarith : ((M + 1 : ℕ) : ℝ) ≤ 2 * N)
    (sq_nonneg _)).trans_eq ?_
  rw [show N ^ (-(3 : ℝ)) = (N ^ 3)⁻¹ by
    rw [Real.rpow_neg hN0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  field_simp [Real.pi_ne_zero, hN0.ne']

private theorem cubicW_sq_tail_le {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    {M : ℕ} (hKN : N / 2 < ((M + 1 : ℕ) : ℝ)) :
    Summable (fun j : ℕ ↦ cubicW N ℓ ((j + (M + 1) : ℕ) : ℤ) ^ 2) ∧
      ∑' j : ℕ, cubicW N ℓ ((j + (M + 1) : ℕ) : ℤ) ^ 2 ≤
        (144 / Real.pi ^ 6) * N ^ (-(3 : ℝ)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have htail := summable_and_tsum_nat_tail_rpow (p := 2 + 2 * ℓ) (by linarith) (Nat.succ_pos M)
  have hshift (j : ℕ) : cubicW N ℓ ((j + (M + 1) : ℕ) : ℤ) ^ 2 =
      ((9 / Real.pi ^ 6) * N ^ (2 * (ℓ - 1))) * ((M + 1 + j : ℕ) : ℝ) ^ (-(2 + 2 * ℓ)) := by
    rw [add_comm j]
    have hn : N / 2 < ((M + 1 + j : ℕ) : ℝ) :=
      hKN.trans_le (by exact_mod_cast Nat.le_add_right (M + 1) j)
    have hn0 : (0 : ℝ) < ((M + 1 + j : ℕ) : ℝ) := by linarith
    rw [cubicW, Int.cast_natCast, abs_of_nonneg hn0.le,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hn), mul_pow, mul_pow, div_pow,
      ← Real.rpow_natCast (N ^ (ℓ - 1)) 2, ← Real.rpow_natCast (((M + 1 + j : ℕ) : ℝ) ^ _) 2,
      Nat.cast_ofNat, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hn0.le,
      show (ℓ - 1) * 2 = 2 * (ℓ - 1) by ring, show -(1 + ℓ) * 2 = -(2 + 2 * ℓ) by ring]; ring
  refine ⟨(htail.1.mul_left _).congr fun j ↦ (hshift j).symm, ?_⟩
  have hK_pow : ((M + 1 : ℕ) : ℝ) ^ (-(1 + 2 * ℓ)) ≤ 8 * N ^ (-(1 + 2 * ℓ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hKN.le (by linarith : -(1 + 2 * ℓ) ≤ 0)
    rw [Real.div_rpow hN0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      neg_neg, mul_comm (N ^ _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith : 1 + 2 * ℓ ≤ 3)).trans_eq (by norm_num)) (Real.rpow_nonneg hN0.le _))
  have hcH0 : 0 ≤ (9 / Real.pi ^ 6) * N ^ (2 * (ℓ - 1)) := by positivity
  calc ∑' j : ℕ, cubicW N ℓ ((j + (M + 1) : ℕ) : ℤ) ^ 2
      = ((9 / Real.pi ^ 6) * N ^ (2 * (ℓ - 1))) *
          ∑' j : ℕ, ((M + 1 + j : ℕ) : ℝ) ^ (-(2 + 2 * ℓ)) := by
        rw [← tsum_mul_left]; exact tsum_congr hshift
    _ ≤ ((9 / Real.pi ^ 6) * N ^ (2 * (ℓ - 1))) * (2 * (8 * N ^ (-(1 + 2 * ℓ)))) :=
        mul_le_mul_of_nonneg_left ((htail.2.trans_eq (by rw [Nat.succ_eq_add_one]; congr 2; ring))
          |>.trans (mul_le_mul_of_nonneg_left hK_pow zero_le_two)) hcH0
    _ = (144 / Real.pi ^ 6) * N ^ (-(3 : ℝ)) := by
        rw [show (9 / Real.pi ^ 6) * N ^ (2 * (ℓ - 1)) * (2 * (8 * N ^ (-(1 + 2 * ℓ)))) =
          (144 / Real.pi ^ 6) * (N ^ (2 * (ℓ - 1)) * N ^ (-(1 + 2 * ℓ))) by ring,
          ← Real.rpow_add hN0]; congr 2; ring

private theorem summable_and_tsum_int_le_two_nat {f : ℤ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (heven : ∀ n, f (-n) = f n) (hnat : Summable (fun n : ℕ ↦ f n)) :
    Summable f ∧ ∑' n : ℤ, f n ≤ 2 * ∑' n : ℕ, f n := by
  have hneg_eq (n : ℕ) : f (-((n : ℤ) + 1)) = f ((n + 1 : ℕ) : ℤ) := by
    rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, heven]
  have hneg : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    ((summable_nat_add_iff 1).2 hnat).congr fun n ↦ (hneg_eq n).symm
  refine ⟨summable_int_iff_summable_nat_and_neg.2 ⟨hnat, by simpa only [heven] using hnat⟩, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hnat hneg, two_mul]; refine add_le_add le_rfl ?_
  rw [tsum_congr hneg_eq, ← hnat.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  exact le_add_of_nonneg_left (hf0 0)

private theorem summable_and_tsum_cubicW_sq {N ℓ : ℝ} (hN : 1 ≤ N) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    Summable (fun n : ℤ ↦ cubicW N ℓ n ^ 2) ∧
      ∑' n : ℤ, cubicW N ℓ n ^ 2 ≤ (292 / Real.pi ^ 6) * N ^ (-(3 : ℝ)) := by
  have heven (n : ℤ) : cubicW N ℓ (-n) ^ 2 = cubicW N ℓ n ^ 2 := by
    rw [cubicW, cubicW]; simp only [Int.cast_neg, abs_neg]
  obtain ⟨M, hM_le, hKN⟩ : ∃ M : ℕ, (M : ℝ) ≤ N / 2 ∧ N / 2 < ((M + 1 : ℕ) : ℝ) :=
    ⟨Nat.floor (N / 2), Nat.floor_le (by linarith),
      by push_cast; exact Nat.lt_floor_add_one (N / 2)⟩
  obtain ⟨hsum_tail, htail_bd⟩ := cubicW_sq_tail_le hN hℓ0 hℓ1 hKN
  have hg_sum : Summable (fun n : ℕ ↦ cubicW N ℓ (n : ℤ) ^ 2) :=
    (summable_nat_add_iff (M + 1)).1 hsum_tail
  have hg_tsum : ∑' n : ℕ, cubicW N ℓ (n : ℤ) ^ 2 ≤ (146 / Real.pi ^ 6) * N ^ (-(3 : ℝ)) := by
    rw [← hg_sum.sum_add_tsum_nat_add (M + 1)]
    exact (add_le_add (cubicW_sq_head_le (ℓ := ℓ) hN hM_le) htail_bd).trans_eq (by ring)
  have hall := summable_and_tsum_int_le_two_nat (fun _ ↦ sq_nonneg _) heven hg_sum
  exact ⟨hall.1, hall.2.trans ((mul_le_mul_of_nonneg_left hg_tsum zero_le_two).trans_eq (by ring))⟩

private def cycEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, -p.1 - p.2); invFun p := (-p.1 - p.2, p.1)
  left_inv p := Prod.ext (by ring) rfl; right_inv p := Prod.ext rfl (by ring)
private def swapEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1); invFun p := (p.2, p.1)
  left_inv _ := rfl; right_inv _ := rfl

private theorem prod_triple_bound_all {w a : ℤ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (ha0 : ∀ n, 0 ≤ a n)
    (hw : Summable (fun n : ℤ ↦ w n ^ 2)) (ha : Summable (fun n : ℤ ↦ a n ^ 2)) :
    let B := Real.sqrt (∑' n : ℤ, w n ^ 2) * (Real.sqrt (∑' n : ℤ, a n ^ 2)) ^ 3
    (Summable (fun p : ℤ × ℤ ↦ w p.1 * a p.1 * a p.2 * a (-p.1 - p.2)) ∧
      ∑' p : ℤ × ℤ, w p.1 * a p.1 * a p.2 * a (-p.1 - p.2) ≤ B) ∧
    (Summable (fun p : ℤ × ℤ ↦ w p.2 * a p.2 * a p.1 * a (-p.1 - p.2)) ∧
      ∑' p : ℤ × ℤ, w p.2 * a p.2 * a p.1 * a (-p.1 - p.2) ≤ B) ∧
    (Summable (fun p : ℤ × ℤ ↦ w (-p.1 - p.2) * a (-p.1 - p.2) * a p.1 * a p.2) ∧
      ∑' p : ℤ × ℤ, w (-p.1 - p.2) * a (-p.1 - p.2) * a p.1 * a p.2 ≤ B) := by
  have h1 : Summable (fun p : ℤ × ℤ ↦ w p.1 * a p.1 * a p.2 * a (-p.1 - p.2)) ∧
      ∑' p : ℤ × ℤ, w p.1 * a p.1 * a p.2 * a (-p.1 - p.2) ≤
        Real.sqrt (∑' n : ℤ, w n ^ 2) * (Real.sqrt (∑' n : ℤ, a n ^ 2)) ^ 3 := by
    have hwa := summable_and_tsum_mul_le_sqrt hw0 ha0 hw ha
    have hinner (k₁ : ℤ) : Summable (fun k₂ : ℤ ↦ a k₂ * a (-k₁ - k₂)) ∧
        ∑' k₂ : ℤ, a k₂ * a (-k₁ - k₂) ≤ ∑' n : ℤ, a n ^ 2 := by
      have hcs := summable_and_tsum_mul_le_sqrt ha0 (fun k₂ ↦ ha0 (-k₁ - k₂)) ha
        ((Equiv.subLeft (-k₁)).summable_iff.2 ha)
      have hsh : ∑' k₂ : ℤ, a (-k₁ - k₂) ^ 2 = ∑' n : ℤ, a n ^ 2 :=
        (Equiv.subLeft (-k₁)).tsum_eq fun n ↦ a n ^ 2
      rwa [hsh, Real.mul_self_sqrt (tsum_nonneg fun n ↦ sq_nonneg (a n))] at hcs
    have hnn : 0 ≤ fun p : ℤ × ℤ ↦ w p.1 * a p.1 * a p.2 * a (-p.1 - p.2) := fun p ↦ by
      dsimp only; exact mul_nonneg (mul_nonneg (mul_nonneg (hw0 _) (ha0 _)) (ha0 _)) (ha0 _)
    have houter_le (k₁ : ℤ) : ∑' k₂ : ℤ, w k₁ * a k₁ * a k₂ * a (-k₁ - k₂) ≤
        (w k₁ * a k₁) * (∑' n : ℤ, a n ^ 2) := by
      simp_rw [mul_assoc, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinner k₁).2 (ha0 k₁)) (hw0 k₁)
    have houter_sum := (hwa.1.mul_right (∑' n : ℤ, a n ^ 2)).of_nonneg_of_le
      (fun k₁ ↦ tsum_nonneg fun k₂ ↦ hnn (k₁, k₂)) houter_le
    have hps : Summable (fun p : ℤ × ℤ ↦ w p.1 * a p.1 * a p.2 * a (-p.1 - p.2)) :=
      (summable_prod_of_nonneg hnn).2
        ⟨fun k₁ ↦ by simpa only [mul_assoc] using (hinner k₁).1.mul_left (w k₁ * a k₁), houter_sum⟩
    refine ⟨hps, ?_⟩
    rw [hps.tsum_prod]
    exact (((houter_sum.tsum_mono (hwa.1.mul_right _) houter_le).trans_eq tsum_mul_right).trans
      (mul_le_mul_of_nonneg_right hwa.2 (tsum_nonneg fun _ ↦ sq_nonneg _))).trans_eq <| by
        rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one,
          Real.sq_sqrt (tsum_nonneg fun n ↦ sq_nonneg (a n))]; ring
  let g : ℤ × ℤ → ℝ := fun q ↦ w q.1 * a q.1 * a q.2 * a (-q.1 - q.2)
  have hpt2 : ∀ p : ℤ × ℤ, w p.2 * a p.2 * a p.1 * a (-p.1 - p.2) = g (swapEquiv p) :=
    fun p ↦ by simp only [g, swapEquiv, Equiv.coe_fn_mk, show -p.2 - p.1 = -p.1 - p.2 by ring]
  have hpt3 : ∀ p : ℤ × ℤ, w (-p.1 - p.2) * a (-p.1 - p.2) * a p.1 * a p.2 =
      g (cycEquiv.symm p) := fun p ↦ by
    simp only [g, cycEquiv, Equiv.coe_fn_symm_mk, show -(-p.1 - p.2) - p.1 = p.2 by ring]
  exact ⟨h1, ⟨(swapEquiv.summable_iff.2 h1.1).congr fun p ↦ (hpt2 p).symm,
      (tsum_congr hpt2).le.trans ((swapEquiv.tsum_eq g).le.trans h1.2)⟩,
    ⟨(cycEquiv.symm.summable_iff.2 h1.1).congr fun p ↦ (hpt3 p).symm,
      (tsum_congr hpt3).le.trans ((cycEquiv.symm.tsum_eq g).le.trans h1.2)⟩⟩

/-- Sharp cubic $I$-operator commutator estimate (Section 5, used in the proof of Theorem 1.6):
for $0 \le \ell \le 1$, there exists $C > 0$ independent of $N \ge 1$ such that for every
real-valued $u \in H^\ell_{\mathrm{per},0}(\mathbb{T})$,
$\|\langle \tfrac{1}{2} (I - \Delta)^{-1} I_N \partial_x (u^2),\, I_N u \rangle_{H^1}\|
\le C N^{-3/2} \|I_N u\|_{H^1}^3$. -/
theorem iOp_cubic_commutator_bound {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ C > 0, ∀ (N : ℝ) (hN : 1 ≤ N) (u : HPerZero ℓ), u.IsReal →
      ‖inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 u.1 u.1)
        (iOpZero N hN ℓ hℓ0 hℓ1 u)‖ ≤
      C * N ^ (-(3 / 2 : ℝ)) * ‖iOpZero N hN ℓ hℓ0 hℓ1 u‖ ^ 3 := by
  refine ⟨Real.pi * Real.sqrt (292 / Real.pi ^ 6), by positivity, fun N hN u hu ↦ ?_⟩
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have huR : ∀ k : ℤ, u.1.coeff (-k) = star (u.1.coeff k) := (HPerZero.isReal_iff u).1 hu
  let a : ℤ → ℝ := fun k ↦ iWeight N ℓ k * ‖u.1.coeff k‖
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (iWeight_nonneg hN0 ℓ k) (norm_nonneg _)
  have ha_s : HasSum (fun k : ℤ ↦ a k ^ 2) (‖iOpZero N hN ℓ hℓ0 hℓ1 u‖ ^ 2) := by
    rw [HPerZero.norm_eq, iOpZero_coe]; exact hasSum_iWeight_mul_norm_sq hN hℓ0 hℓ1 u.1
  let F : ℤ × ℤ → ℂ := fun p ↦
    (((-p.1 - p.2 : ℤ) : ℝ) : ℂ) * ((iMultiplier N ℓ (-p.1 - p.2) ^ 2 : ℝ) : ℂ) *
      (u.1.coeff p.1 * u.1.coeff p.2 * u.1.coeff (-p.1 - p.2))
  have hJ := prod_triple_bound_all (fun n ↦ inv_nonneg.2 (jWeight_nonneg n)) ha0
    summable_jWeight_inv_sq ha_s.summable
  have hF_sum : Summable F :=
    (((hJ.2.1.1.mul_left 2).add (hJ.1.1.mul_left 2)).add (hJ.2.2.1.mul_left 2)).of_norm_bounded
      fun p ↦ by
        dsimp only [F, a]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (sq_nonneg _)]
        have h3 : |((-p.1 - p.2 : ℤ) : ℝ)| * iMultiplier N ℓ (-p.1 - p.2) ^ 2 ≤
            iWeight N ℓ (-p.1 - p.2) * iMultiplier N ℓ (p.1 + p.2) := by
          have hj : |((-p.1 - p.2 : ℤ) : ℝ)| ≤ jWeight (-p.1 - p.2) :=
            (show _ ≤ 2 * Real.pi * |((-p.1 - p.2 : ℤ) : ℝ)| by
              nlinarith [Real.pi_gt_three, abs_nonneg ((-p.1 - p.2 : ℤ) : ℝ)]).trans
              (two_pi_abs_le_jWeight _)
          rw [iWeight, show iMultiplier N ℓ (p.1 + p.2) = iMultiplier N ℓ (-p.1 - p.2) by
            rw [show -p.1 - p.2 = -(p.1 + p.2) by ring, iMultiplier_neg], sq, ← mul_assoc]
          have hm := iMultiplier_nonneg hN0 ℓ (-p.1 - p.2)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hm) hm
        have hpw := bilinear_weight_pointwise hN hℓ0 hℓ1 p.1 p.2
        rw [show jWeight (p.1 + p.2) = jWeight (-p.1 - p.2) by
          rw [show -p.1 - p.2 = -(p.1 + p.2) by ring, jWeight_neg]] at hpw
        have hi1 := (iWeight_pos hN0 ℓ p.1).ne'; have hi2 := (iWeight_pos hN0 ℓ p.2).ne'
        exact ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq <| by
          dsimp only [a]; field_simp [hi1, hi2]).trans <| (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpw (mul_nonneg (ha0 p.1) (ha0 p.2)))
            (ha0 (-p.1 - p.2))).trans_eq (by ring)
  have hF1 : Summable (fun p : ℤ × ℤ ↦ F (cycEquiv p)) := cycEquiv.summable_iff.2 hF_sum
  have hF2 : Summable (fun p : ℤ × ℤ ↦ F (cycEquiv (cycEquiv p))) :=
    (cycEquiv.trans cycEquiv).summable_iff.2 hF_sum
  have hinner_eq :
      inner ℂ (((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 u.1 u.1) (iOpZero N hN ℓ hℓ0 hℓ1 u) =
        (-((Real.pi : ℂ) * Complex.I)) * ∑' p : ℤ × ℤ, F p := by
    rw [HPerZero.inner_eq, hPer_inner_eq_tsum]
    have hterm (k : ℤ) :
        (((1 + (2 * Real.pi * (k : ℝ)) ^ 2) ^ (1 : ℝ) : ℝ) : ℂ) *
          inner ℂ ((((2 : ℂ)⁻¹) • iOpBilin N hN ℓ hℓ0 hℓ1 u.1 u.1).1.coeff k)
            ((iOpZero N hN ℓ hℓ0 hℓ1 u).1.coeff k) =
        (-((Real.pi : ℂ) * Complex.I)) * ∑' m : ℤ, ((k : ℝ) : ℂ) *
          ((iMultiplier N ℓ k ^ 2 : ℝ) : ℂ) * (u.1.coeff m * u.1.coeff (-k - m) * u.1.coeff k) := by
      have hbw0 : (besselWeight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (besselWeight_pos k).ne'
      have hconj : (starRingEnd ℂ) (∑' m : ℤ, u.1.coeff m * u.1.coeff (k - m)) =
          ∑' m : ℤ, u.1.coeff m * u.1.coeff (-k - m) := by
        change Complex.conjCLE (∑' m : ℤ, u.1.coeff m * u.1.coeff (k - m)) = _
        rw [Complex.conjCLE.map_tsum]
        refine ((Equiv.neg ℤ).tsum_eq fun m ↦
          Complex.conjCLE (u.1.coeff m * u.1.coeff (k - m))).symm.trans (tsum_congr fun m ↦ ?_)
        change star (u.1.coeff (-m) * u.1.coeff (k - -m)) = _
        rw [star_mul', show k - -m = -(-k - m) by ring, huR m, huR (-k - m), star_star, star_star]
      rw [Real.rpow_one, ← besselWeight_apply, Submodule.coe_smul, PeriodicSobolev.coeff_smul,
        Pi.smul_apply, smul_eq_mul, iOpBilin_coeff, iOpZero_coeff, RCLike.inner_apply,
        starRingEnd_apply]
      simp only [Complex.star_def, map_mul, map_div₀, map_inv₀, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofNat, hconj]
      simp_rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by push_cast; field_simp [hbw0]
    simp_rw [hterm]; rw [tsum_mul_left, (cycEquiv.tsum_eq F).symm, hF1.tsum_prod]
    congr 1; exact tsum_congr fun k ↦ tsum_congr fun m ↦ by
      simp only [F, cycEquiv, Equiv.coe_fn_mk, show -m - (-k - m) = k by ring]
  have hsym_eq : (3 : ℂ) * ∑' p : ℤ × ℤ, F p =
      ∑' p : ℤ × ℤ, ((cubicSym N ℓ p.1 p.2 (-p.1 - p.2) : ℝ) : ℂ) *
        (u.1.coeff p.1 * u.1.coeff p.2 * u.1.coeff (-p.1 - p.2)) := by
    have h2 : ∑' p : ℤ × ℤ, F (cycEquiv (cycEquiv p)) = ∑' p : ℤ × ℤ, F p :=
      (cycEquiv.trans cycEquiv).tsum_eq F
    calc (3 : ℂ) * ∑' p : ℤ × ℤ, F p
        = (∑' p : ℤ × ℤ, F p) + (∑' p : ℤ × ℤ, F (cycEquiv p)) +
            ∑' p : ℤ × ℤ, F (cycEquiv (cycEquiv p)) := by rw [cycEquiv.tsum_eq F, h2]; ring
      _ = ∑' p : ℤ × ℤ, (F p + F (cycEquiv p) + F (cycEquiv (cycEquiv p))) := by
          rw [← hF_sum.tsum_add hF1, ← (hF_sum.add hF1).tsum_add hF2]
      _ = _ := tsum_congr fun p ↦ by
          simp only [F, cycEquiv, Equiv.coe_fn_mk, cubicSym, show -p.2 - (-p.1 - p.2) = p.1 by ring,
            show -(-p.1 - p.2) - p.1 = p.2 by ring]; push_cast; ring
  have hW := summable_and_tsum_cubicW_sq hN hℓ0 hℓ1
  have hB := prod_triple_bound_all (cubicW_nonneg hN0 ℓ) ha0 hW.1 ha_s.summable
  have hsym_pt (p : ℤ × ℤ) :
      ‖((cubicSym N ℓ p.1 p.2 (-p.1 - p.2) : ℝ) : ℂ) *
          (u.1.coeff p.1 * u.1.coeff p.2 * u.1.coeff (-p.1 - p.2))‖ ≤
        cubicW N ℓ p.1 * a p.1 * a p.2 * a (-p.1 - p.2) +
          cubicW N ℓ p.2 * a p.2 * a p.1 * a (-p.1 - p.2) +
          cubicW N ℓ (-p.1 - p.2) * a (-p.1 - p.2) * a p.1 * a p.2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hrat := cubicSym_ratio_le hN hℓ0 hℓ1 (k₁ := p.1) (k₂ := p.2) (k₃ := -p.1 - p.2) (by omega)
    have hi1 := (iWeight_pos hN0 ℓ p.1).ne'; have hi2 := (iWeight_pos hN0 ℓ p.2).ne'
    have hi3 := (iWeight_pos hN0 ℓ (-p.1 - p.2)).ne'
    rw [show |cubicSym N ℓ p.1 p.2 (-p.1 - p.2)| *
          (‖u.1.coeff p.1‖ * ‖u.1.coeff p.2‖ * ‖u.1.coeff (-p.1 - p.2)‖) =
        (|cubicSym N ℓ p.1 p.2 (-p.1 - p.2)| /
            (iWeight N ℓ p.1 * iWeight N ℓ p.2 * iWeight N ℓ (-p.1 - p.2))) *
          (a p.1 * a p.2 * a (-p.1 - p.2)) by dsimp only [a]; field_simp [hi1, hi2, hi3]]
    exact (mul_le_mul_of_nonneg_right hrat
      (mul_nonneg (mul_nonneg (ha0 _) (ha0 _)) (ha0 _))).trans_eq (by ring)
  have hsym_ns :=
    ((hB.1.1.add hB.2.1.1).add hB.2.2.1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hsym_pt
  have h3norm : 3 * ‖∑' p : ℤ × ℤ, F p‖ ≤
      3 * (Real.sqrt (∑' n : ℤ, cubicW N ℓ n ^ 2) * ‖iOpZero N hN ℓ hℓ0 hℓ1 u‖ ^ 3) := by
    rw [show 3 * ‖∑' p : ℤ × ℤ, F p‖ = ‖(3 : ℂ) * ∑' p : ℤ × ℤ, F p‖ by
      rw [norm_mul, Complex.norm_ofNat], hsym_eq]
    refine ((norm_tsum_le_tsum_norm hsym_ns).trans
      (hsym_ns.tsum_mono ((hB.1.1.add hB.2.1.1).add hB.2.2.1) hsym_pt)).trans ?_
    rw [(hB.1.1.add hB.2.1.1).tsum_add hB.2.2.1, hB.1.1.tsum_add hB.2.1.1]
    have hsqrt_a : Real.sqrt (∑' n : ℤ, a n ^ 2) = ‖iOpZero N hN ℓ hℓ0 hℓ1 u‖ := by
      rw [ha_s.tsum_eq, Real.sqrt_sq (norm_nonneg _)]
    linarith [hsqrt_a ▸ hB.1.2, hsqrt_a ▸ hB.2.1.2, hsqrt_a ▸ hB.2.2.2]
  have hsqrt_W : Real.sqrt (∑' n : ℤ, cubicW N ℓ n ^ 2) ≤
      Real.sqrt (292 / Real.pi ^ 6) * N ^ (-(3 / 2 : ℝ)) :=
    (Real.sqrt_le_sqrt hW.2).trans_eq <| by
      rw [Real.sqrt_mul (by positivity)]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; norm_num
  rw [hinner_eq, norm_mul, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left ((show ‖∑' p : ℤ × ℤ, F p‖ ≤
      Real.sqrt (∑' n : ℤ, cubicW N ℓ n ^ 2) * ‖iOpZero N hN ℓ hℓ0 hℓ1 u‖ ^ 3 by linarith).trans
    (mul_le_mul_of_nonneg_right hsqrt_W (pow_nonneg (norm_nonneg _) 3))) Real.pi_pos.le).trans_eq
      (by ring)

end CubicCommutator

end Papers.arxiv_2607_23431
