module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R Nelson, Jonathan J Crofts,
   "Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation Analysis Approach",
   arXiv:2610.36920 (v1), https://arxiv.org/abs/2610.36920v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36920.Defs

import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Delay-Induced Hopf Bifurcation and Stability Switching Analysis

Analytic characterization of delay-induced Hopf bifurcations, transversality, pre-Hopf stability,
and irreversible loss of stability for the decoupled characteristic quasi-polynomials of the
two-population Wilson--Cowan neural mass model (`Section 3.1`, part 2, and `Remark 3.1` of
Martin R. Nelson and Jonathan J. Crofts, *Exploring Neural Dynamics with Time Delays: A Numerical
and Bifurcation Analysis Approach*, `arXiv:2610.36920v1`). All results are proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36920.scalarCharPoly_zero_eq_zero_iff`,
  `Papers.arxiv_2610_36920.delayCharQuasipoly_wcJac0_eval_zero_iff`:
  delay-independent obstruction to real zero-root instability at `λ = 0`.
* `Papers.arxiv_2610_36920.hopfFreq_pos_iff`, `Papers.arxiv_2610_36920.one_add_hopfFreq_sq`,
  `Papers.arxiv_2610_36920.scalarCharPoly_I_mul_eq_zero_iff`,
  `Papers.arxiv_2610_36920.scalarCharPoly_neg_I_mul_eq_zero_iff`:
  exact modulus and argument characterization of purely imaginary roots `λ = ±i ω` (`ω > 0`)
  yielding the Hopf delay sequence `τ_j = (arg η - arctan ω + 2π j) / ω`.
* `Papers.arxiv_2610_36920.hopfDelay_add_one`, `Papers.arxiv_2610_36920.hopfDelay_strictMono`,
  `Papers.arxiv_2610_36920.hopfDelay_real_gt_one_arg`,
  `Papers.arxiv_2610_36920.hopfDelay_real_lt_neg_one_arg`:
  `2π / ω` spacing, strict monotonicity, and sign classification of nonnegative Hopf delays for
  real modes `η > 1` (`j ≥ 1`) and `η < -1` (`j ≥ 0`).
* `Papers.arxiv_2610_36920.deriv_eq_of_scalarCharPoly_eq_zero`,
  `Papers.arxiv_2610_36920.re_transversality_formula`,
  `Papers.arxiv_2610_36920.exists_scalarCharPoly_root_re_pos_near_hopfDelay`:
  implicit differentiation `dλ/dτ = -λ(λ + 1)/(1 + τ(λ + 1))`, strictly positive crossing speed
  `Re(dλ/dτ) = ω^2 / |1 + τ + i ω τ|^2 > 0`, and right-half-plane root emergence.
* `Papers.arxiv_2610_36920.isDelayAsympStable_of_no_hopf_before`,
  `Papers.arxiv_2610_36920.not_isDelayAsympStable_forall_ge_of_factored`:
  asymptotic stability prior to the first positive Hopf delay via `D`-partition homotopy, and
  irreversibility of stability loss once a characteristic root enters the right half-plane.

## Source correspondence

* `DDEsSIAMRev.tex`: Section `\label{sec:WCHopf}` (`Section 3.1`,
  part 2), Equations `\eqref{eqn:scalarchar2}`, `\eqref{eqn:HopfDelays}`, `\eqref{eqn:dlamdt}`,
  and Remark `\ref{rem:nonsym}` (`arXiv:2610.36920v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36920

/-! ### 1. Delay-independent obstruction at `λ = 0` -/

/-- The scalar characteristic quasi-polynomial vanishes at `λ = 0` if and only if `η = 1`,
independently of the delay `τ`. -/
theorem scalarCharPoly_zero_eq_zero_iff (η : ℂ) (τ : ℝ) :
    scalarCharPoly η τ 0 = 0 ↔ η = 1 := by
  rw [scalarCharPoly_def]
  simp only [neg_zero, zero_mul, Complex.exp_zero, mul_one, zero_add]
  exact sub_eq_zero.trans eq_comm

/-- At `λ = 0`, the characteristic quasi-polynomial of `(-I₂, B)` equals `det(I₂ - B)`
independently of the delay `τ`. -/
theorem delayCharQuasipoly_wcJac0_eval_zero (B : Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ) :
    ODE.delayCharQuasipoly wcJac0Real B τ 0 = (((1 - B).det : ℝ) : ℂ) := by
  have hm : ODE.delayCharMatrix wcJac0Real B τ 0 = -((1 - B).map (algebraMap ℝ ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ODE.delayCharMatrix_def, wcJac0Real_def] <;> ring
  rw [ODE.delayCharQuasipoly_def, hm, Matrix.det_neg, Fintype.card_fin]
  simp [Matrix.det_fin_two]

/-- The characteristic quasi-polynomial of `(-I₂, B)` vanishes at `λ = 0` if and only if
`det(I₂ - B) = 0`, independently of the delay `τ`. -/
theorem delayCharQuasipoly_wcJac0_eval_zero_iff (B : Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ) :
    ODE.delayCharQuasipoly wcJac0Real B τ 0 = 0 ↔ (1 - B).det = 0 := by
  rw [delayCharQuasipoly_wcJac0_eval_zero, Complex.ofReal_eq_zero]

/-! ### 2. Purely imaginary roots and the Hopf delay sequence -/

/-- The Hopf oscillation frequency `ω = √(|η|^2 - 1)` is always nonnegative. -/
lemma hopfFreq_nonneg (η : ℂ) : 0 ≤ hopfFreq η := by
  rw [hopfFreq_def]
  exact Real.sqrt_nonneg _

/-- The Hopf oscillation frequency `ω = √(|η|^2 - 1)` is strictly positive if and only if
`‖η‖ > 1`. -/
theorem hopfFreq_pos_iff (η : ℂ) : 0 < hopfFreq η ↔ 1 < ‖η‖ := by
  rw [hopfFreq_def, Real.sqrt_pos, sub_pos, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg η]
  · intro h
    nlinarith [norm_nonneg η]

/-- When `1 ≤ ‖η‖`, the Hopf frequency satisfies `1 + ω^2 = |η|^2`. -/
theorem one_add_hopfFreq_sq {η : ℂ} (hη : 1 ≤ ‖η‖) :
    1 + hopfFreq η ^ 2 = Complex.normSq η := by
  have hsq : 1 ≤ Complex.normSq η := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg η]
  rw [hopfFreq_def, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  ring

/-- Complex conjugation symmetry of `scalarCharPoly`. -/
theorem scalarCharPoly_conj (η : ℂ) (τ : ℝ) (lam : ℂ) :
    scalarCharPoly (starRingEnd ℂ η) τ (starRingEnd ℂ lam) =
      starRingEnd ℂ (scalarCharPoly η τ lam) := by
  simp only [scalarCharPoly_def, map_sub, map_add, map_one, map_mul, map_neg,
    Complex.conj_ofReal, ← Complex.exp_conj]

private lemma polar_one_add_I_mul (ω : ℝ) :
    (1 : ℂ) + Complex.I * (ω : ℂ) =
      (Real.sqrt (1 + ω ^ 2) : ℂ) * Complex.exp ((Real.arctan ω : ℂ) * Complex.I) := by
  have hsqrt_ne : (Real.sqrt (1 + ω ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  rw [Complex.exp_ofReal_mul_I, Real.cos_arctan, Real.sin_arctan]
  push_cast
  calc
    (1 : ℂ) + Complex.I * (ω : ℂ)
        = (Real.sqrt (1 + ω ^ 2) : ℂ) *
            ((1 : ℂ) / (Real.sqrt (1 + ω ^ 2) : ℂ) +
              (ω : ℂ) / (Real.sqrt (1 + ω ^ 2) : ℂ) * Complex.I) := by
          field_simp [hsqrt_ne]

/-- Purely imaginary roots `λ = i ω` (`ω > 0`) of `λ + 1 - η e^{-λ τ} = 0` occur if and only if
`‖η‖ > 1`, `ω = hopfFreq η`, and `τ = hopfDelay η j` for some `j : ℤ`. -/
theorem scalarCharPoly_I_mul_eq_zero_iff {η : ℂ} {τ ω : ℝ} (hω : 0 < ω) :
    scalarCharPoly η τ (Complex.I * (ω : ℂ)) = 0 ↔
      1 < ‖η‖ ∧ ω = hopfFreq η ∧ ∃ j : ℤ, τ = hopfDelay η j := by
  rw [scalarCharPoly_def]
  have hrew : Complex.I * (ω : ℂ) + 1 - η * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) = 0 ↔
      (1 : ℂ) + Complex.I * (ω : ℂ) =
        η * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) := by
    constructor <;> intro h <;> linear_combination h
  rw [hrew]
  constructor
  · intro heq
    have hnsq := congrArg Complex.normSq heq
    have hexp_nsq : Complex.normSq (Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      simp
    have hlhs_nsq : Complex.normSq ((1 : ℂ) + Complex.I * (ω : ℂ)) = 1 + ω ^ 2 := by
      rw [Complex.normSq_apply]
      simp [sq]
    rw [hlhs_nsq, map_mul, hexp_nsq, mul_one] at hnsq
    have hη_gt : 1 < ‖η‖ := by
      rw [Complex.normSq_eq_norm_sq] at hnsq
      have hωsq : 0 < ω ^ 2 := sq_pos_of_pos hω
      nlinarith [norm_nonneg η]
    have hω_eq : ω = hopfFreq η := by
      rw [hopfFreq_def, ← hnsq, add_sub_cancel_left, Real.sqrt_sq hω.le]
    have hη_ne : η ≠ 0 := by
      intro h0
      simp [h0] at hη_gt
      linarith
    have hnorm_real : Real.sqrt (1 + ω ^ 2) = ‖η‖ := by
      rw [hnsq, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg η)]
    have hnorm_eq : (Real.sqrt (1 + ω ^ 2) : ℂ) = (‖η‖ : ℂ) :=
      congrArg Complex.ofReal hnorm_real
    have hpolar_rhs : η * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        (‖η‖ : ℂ) * Complex.exp (((Complex.arg η - ω * τ : ℝ) : ℂ) * Complex.I) := by
      calc
        η * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))
            = ((‖η‖ : ℂ) * Complex.exp ((Complex.arg η : ℂ) * Complex.I)) *
                Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) :=
              congrArg (· * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)))
                (Complex.norm_mul_exp_arg_mul_I η).symm
        _ = (‖η‖ : ℂ) * Complex.exp (((Complex.arg η - ω * τ : ℝ) : ℂ) * Complex.I) := by
              rw [mul_assoc, ← Complex.exp_add]
              congr 2
              push_cast
              ring
    rw [polar_one_add_I_mul ω, hnorm_eq, hpolar_rhs] at heq
    have hnorm_ne : (‖η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη_ne)
    have hexp_eq := mul_left_cancel₀ hnorm_ne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul] at him
    have h2pi : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    rw [h2pi] at him
    have him_norm : Real.arctan ω = Complex.arg η - ω * τ + 2 * Real.pi * (k : ℝ) := by
      rw [mul_comm (2 * Real.pi) (k : ℝ)]
      exact him
    refine ⟨hη_gt, hω_eq, k, ?_⟩
    rw [hopfDelay_def, ← hω_eq]
    have hω_ne : ω ≠ 0 := hω.ne'
    have hlin : ω * τ = Complex.arg η - Real.arctan ω + 2 * Real.pi * (k : ℝ) := by
      linarith [him_norm]
    exact eq_div_of_mul_eq hω_ne (by linarith)
  · rintro ⟨hη_gt, rfl, j, rfl⟩
    have hω_pos : 0 < hopfFreq η := (hopfFreq_pos_iff η).mpr hη_gt
    have hω_ne : hopfFreq η ≠ 0 := hω_pos.ne'
    have hnsq : 1 + hopfFreq η ^ 2 = Complex.normSq η := one_add_hopfFreq_sq hη_gt.le
    have hnorm_real : Real.sqrt (1 + hopfFreq η ^ 2) = ‖η‖ := by
      rw [hnsq, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg η)]
    have hnorm_eq : (Real.sqrt (1 + hopfFreq η ^ 2) : ℂ) = (‖η‖ : ℂ) :=
      congrArg Complex.ofReal hnorm_real
    have hτ_mul : hopfFreq η * hopfDelay η j =
        Complex.arg η - Real.arctan (hopfFreq η) + 2 * Real.pi * (j : ℝ) := by
      rw [hopfDelay_def, mul_div_cancel₀ _ hω_ne]
    have hpolar_rhs : η * Complex.exp (-(Complex.I * (hopfFreq η : ℂ)) * (hopfDelay η j : ℂ)) =
        (‖η‖ : ℂ) * Complex.exp (((Complex.arg η - hopfFreq η * hopfDelay η j : ℝ) : ℂ) *
          Complex.I) := by
      calc
        η * Complex.exp (-(Complex.I * (hopfFreq η : ℂ)) * (hopfDelay η j : ℂ))
            = ((‖η‖ : ℂ) * Complex.exp ((Complex.arg η : ℂ) * Complex.I)) *
                Complex.exp (-(Complex.I * (hopfFreq η : ℂ)) * (hopfDelay η j : ℂ)) :=
              congrArg
                (· * Complex.exp (-(Complex.I * (hopfFreq η : ℂ)) * (hopfDelay η j : ℂ)))
                (Complex.norm_mul_exp_arg_mul_I η).symm
        _ = (‖η‖ : ℂ) * Complex.exp (((Complex.arg η - hopfFreq η * hopfDelay η j : ℝ) : ℂ) *
              Complex.I) := by
              rw [mul_assoc, ← Complex.exp_add]
              congr 2
              push_cast
              ring
    have hexp_eq : Complex.exp ((Real.arctan (hopfFreq η) : ℂ) * Complex.I) =
        Complex.exp (((Complex.arg η - hopfFreq η * hopfDelay η j : ℝ) : ℂ) * Complex.I) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨j, ?_⟩
      have harg : Real.arctan (hopfFreq η) =
          (Complex.arg η - hopfFreq η * hopfDelay η j) + (j : ℝ) * (2 * Real.pi) := by
        rw [mul_comm (j : ℝ) (2 * Real.pi)]
        linarith [hτ_mul]
      have hargC : (Real.arctan (hopfFreq η) : ℂ) =
          ((Complex.arg η - hopfFreq η * hopfDelay η j : ℝ) : ℂ) +
            (j : ℂ) * (2 * (Real.pi : ℂ)) := by
        exact_mod_cast harg
      calc
        (Real.arctan (hopfFreq η) : ℂ) * Complex.I
            = (((Complex.arg η - hopfFreq η * hopfDelay η j : ℝ) : ℂ) +
                (j : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I := by rw [hargC]
        _ = ((Complex.arg η - hopfFreq η * hopfDelay η j : ℝ) : ℂ) * Complex.I +
              (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [polar_one_add_I_mul (hopfFreq η), hnorm_eq, hpolar_rhs, hexp_eq]

/-- Conjugate purely imaginary roots `λ = -i ω` (`ω > 0`) of `λ + 1 - η e^{-λ τ} = 0` occur if
and only if `‖η‖ > 1`, `ω = hopfFreq η`, and `τ = hopfDelay (conj η) j` for some `j : ℤ`. -/
theorem scalarCharPoly_neg_I_mul_eq_zero_iff {η : ℂ} {τ ω : ℝ} (hω : 0 < ω) :
    scalarCharPoly η τ (-(Complex.I * (ω : ℂ))) = 0 ↔
      1 < ‖η‖ ∧ ω = hopfFreq η ∧ ∃ j : ℤ, τ = hopfDelay (starRingEnd ℂ η) j := by
  have hconj : starRingEnd ℂ (scalarCharPoly η τ (-(Complex.I * (ω : ℂ)))) =
      scalarCharPoly (starRingEnd ℂ η) τ (Complex.I * (ω : ℂ)) := by
    rw [← scalarCharPoly_conj]
    simp
  have hconj_eq : scalarCharPoly η τ (-(Complex.I * (ω : ℂ))) = 0 ↔
      scalarCharPoly (starRingEnd ℂ η) τ (Complex.I * (ω : ℂ)) = 0 := by
    rw [← hconj, map_eq_zero]
  have hnorm : ‖starRingEnd ℂ η‖ = ‖η‖ := Complex.norm_conj η
  have hfreq : hopfFreq (starRingEnd ℂ η) = hopfFreq η := by
    simp only [hopfFreq_def, Complex.normSq_conj]
  rw [hconj_eq, scalarCharPoly_I_mul_eq_zero_iff hω, hnorm, hfreq]

/-- Consecutive Hopf delays are spaced by the oscillation period `2π / ω`. -/
theorem hopfDelay_add_one (η : ℂ) (j : ℤ) :
    hopfDelay η (j + 1) - hopfDelay η j = 2 * Real.pi / hopfFreq η := by
  simp only [hopfDelay_def, Int.cast_add, Int.cast_one]
  ring

/-- When `1 < ‖η‖`, the Hopf delay sequence `j ↦ hopfDelay η j` is strictly increasing. -/
theorem hopfDelay_strictMono {η : ℂ} (hη : 1 < ‖η‖) :
    StrictMono (hopfDelay η) := by
  intro j₁ j₂ hj
  have hω : 0 < hopfFreq η := (hopfFreq_pos_iff η).mpr hη
  simp only [hopfDelay_def]
  refine div_lt_div_of_pos_right ?_ hω
  have hj_real : (j₁ : ℝ) < (j₂ : ℝ) := Int.cast_lt.mpr hj
  nlinarith [Real.pi_pos]

/-- For a real mode `η = r > 1`, `arg(r) = 0`, `τ₀ < 0`, and `τ_j > 0` if and only if `j ≥ 1`. -/
theorem hopfDelay_real_gt_one_arg {r : ℝ} (hr : 1 < r) :
    Complex.arg (r : ℂ) = 0 ∧
      hopfDelay (r : ℂ) 0 < 0 ∧
      ∀ j : ℤ, 0 < hopfDelay (r : ℂ) j ↔ 1 ≤ j := by
  have harg : Complex.arg (r : ℂ) = 0 := Complex.arg_ofReal_of_nonneg (by linarith)
  have hnorm : 1 < ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact hr
  have hω : 0 < hopfFreq (r : ℂ) := (hopfFreq_pos_iff (r : ℂ)).mpr hnorm
  have hatan_pos : 0 < Real.arctan (hopfFreq (r : ℂ)) := Real.arctan_pos.mpr hω
  have hatan_lt : Real.arctan (hopfFreq (r : ℂ)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two (hopfFreq (r : ℂ))
  have h0 : hopfDelay (r : ℂ) 0 < 0 := by
    rw [hopfDelay_def, harg]
    simp only [Int.cast_zero, mul_zero, add_zero, zero_sub]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hatan_pos) hω
  refine ⟨harg, h0, fun j ↦ ?_⟩
  rw [hopfDelay_def, harg, div_pos_iff_of_pos_right hω]
  constructor
  · intro hpos
    have hmul : 0 < 2 * Real.pi * (j : ℝ) := by linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := by nlinarith [Real.pi_pos]
    have hj_int : (0 : ℤ) < j := Int.cast_pos.mp hj_pos
    omega
  · intro hj
    have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith [Real.pi_pos]

/-- Concrete symmetric Wilson--Cowan counterexample (`a = d = 10`, `b = c = 2`, `P = Q = -6`,
`β = 1`) with equilibrium `u* = v* = 1 / 2` and in-phase eigenvalue `η_s = 3 > 1`, showing that
index `j = 0` in Equation `\eqref{eqn:HopfDelays}` yields `τ_0 < 0` while `j = 1` yields the
first positive Hopf delay `τ_1 > 0`. -/
theorem hopfDelay_eta_gt_one_wc_counterexample :
    let p : WCParams := { a := 10, b := 2, c := 2, d := 10, P := -6, Q := -6, β := 1 }
    p.IsSymmetric ∧ 0 < p.β ∧ IsWCEquilibrium p (1 / 2) (1 / 2) ∧
      inPhaseEig p (1 / 2) = 3 ∧
      hopfDelay (inPhaseEig p (1 / 2) : ℂ) 0 < 0 ∧
      0 < hopfDelay (inPhaseEig p (1 / 2) : ℂ) 1 := by
  dsimp only
  have hsymm : ({ a := 10, b := 2, c := 2, d := 10, P := -6, Q := -6, β := 1 } :
      WCParams).IsSymmetric := by
    rw [WCParams.isSymmetric_def]
    exact ⟨rfl, rfl, rfl⟩
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have heq : IsWCEquilibrium
      { a := 10, b := 2, c := 2, d := 10, P := -6, Q := -6, β := 1 } (1 / 2) (1 / 2) := by
    rw [isWCEquilibrium_def, wcSigmoid_def, wcSigmoid_def]
    norm_num [Real.sigmoid_zero]
  have heig : inPhaseEig
      { a := 10, b := 2, c := 2, d := 10, P := -6, Q := -6, β := 1 } (1 / 2) = 3 := by
    rw [inPhaseEig_def]
    norm_num
  obtain ⟨_, h0, hpos⟩ := hopfDelay_real_gt_one_arg (r := 3) (by norm_num)
  refine ⟨hsymm, hβ, heq, heig, ?_, ?_⟩
  · rw [heig]
    exact h0
  · rw [heig]
    exact (hpos 1).mpr le_rfl

/-- For a real mode `η = r < -1`, `arg(r) = π`, and `τ_j > 0` if and only if `j ≥ 0`. -/
theorem hopfDelay_real_lt_neg_one_arg {r : ℝ} (hr : r < -1) :
    Complex.arg (r : ℂ) = Real.pi ∧
      ∀ j : ℤ, 0 < hopfDelay (r : ℂ) j ↔ 0 ≤ j := by
  have harg : Complex.arg (r : ℂ) = Real.pi := Complex.arg_ofReal_of_neg (by linarith)
  have hnorm : 1 < ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hω : 0 < hopfFreq (r : ℂ) := (hopfFreq_pos_iff (r : ℂ)).mpr hnorm
  have hatan_pos : 0 < Real.arctan (hopfFreq (r : ℂ)) := Real.arctan_pos.mpr hω
  have hatan_lt : Real.arctan (hopfFreq (r : ℂ)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two (hopfFreq (r : ℂ))
  refine ⟨harg, fun j ↦ ?_⟩
  rw [hopfDelay_def, harg, div_pos_iff_of_pos_right hω]
  constructor
  · intro hpos
    have hmul : 0 < Real.pi * (1 + 2 * (j : ℝ)) := by linarith
    have hlin : 0 < 1 + 2 * (j : ℝ) := by nlinarith [Real.pi_pos]
    have hj_gt : ((-1 : ℤ) : ℝ) < (j : ℝ) := by push_cast; linarith
    have hj_int : (-1 : ℤ) < j := Int.cast_lt.mp hj_gt
    omega
  · intro hj
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith [Real.pi_pos]

/-- For a real mode `r` with `1 < |r|`, `+i ω` is a root of `scalarCharPoly (r : ℂ) τ_j`. -/
theorem scalarCharPoly_real_hopfDelay_pos {r : ℝ} (hr : 1 < |r|) (j : ℤ) :
    scalarCharPoly (r : ℂ) (hopfDelay (r : ℂ) j) (Complex.I * (hopfFreq (r : ℂ) : ℂ)) = 0 := by
  have hnorm : 1 < ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hr
  have hω : 0 < hopfFreq (r : ℂ) := (hopfFreq_pos_iff (r : ℂ)).mpr hnorm
  exact (scalarCharPoly_I_mul_eq_zero_iff hω).mpr ⟨hnorm, rfl, j, rfl⟩

/-- For a real mode `r` with `1 < |r|`, `-i ω` is also a root of `scalarCharPoly (r : ℂ) τ_j`
at the exact same Hopf delay `τ_j`. -/
theorem scalarCharPoly_real_hopfDelay_neg {r : ℝ} (hr : 1 < |r|) (j : ℤ) :
    scalarCharPoly (r : ℂ) (hopfDelay (r : ℂ) j) (-(Complex.I * (hopfFreq (r : ℂ) : ℂ))) = 0 := by
  have hnorm : 1 < ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hr
  have hω : 0 < hopfFreq (r : ℂ) := (hopfFreq_pos_iff (r : ℂ)).mpr hnorm
  refine (scalarCharPoly_neg_I_mul_eq_zero_iff hω).mpr ⟨hnorm, rfl, j, ?_⟩
  rw [Complex.conj_ofReal]

/-! ### 3. Implicit differentiation and transversality -/

/-- Differentiating `scalarCharPoly η τ (λ τ) = 0` with respect to `τ` at `τ₀` yields
`(1 + τ₀ (λ(τ₀) + 1)) λ'(τ₀) = -λ(τ₀) (λ(τ₀) + 1)`. -/
theorem mul_deriv_eq_of_scalarCharPoly_eq_zero {η : ℂ} {lam : ℝ → ℂ} {τ₀ : ℝ}
    (hdiff : DifferentiableAt ℝ lam τ₀)
    (hev : ∀ᶠ τ in nhds τ₀, scalarCharPoly η τ (lam τ) = 0) :
    (1 + (τ₀ : ℂ) * (lam τ₀ + 1)) * deriv lam τ₀ = -(lam τ₀ * (lam τ₀ + 1)) := by
  have h0 : scalarCharPoly η τ₀ (lam τ₀) = 0 := hev.self_of_nhds
  rw [scalarCharPoly_def] at h0
  have hexp0 : η * Complex.exp (-lam τ₀ * (τ₀ : ℂ)) = lam τ₀ + 1 := by
    linear_combination -h0
  have hL : HasDerivAt lam (deriv lam τ₀) τ₀ := hdiff.hasDerivAt
  have hτ : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 τ₀ := Complex.ofRealCLM.hasDerivAt
  have harg : HasDerivAt (fun τ : ℝ ↦ -lam τ * (τ : ℂ))
      (-deriv lam τ₀ * (τ₀ : ℂ) + -lam τ₀ * 1) τ₀ :=
    hL.neg.mul hτ
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-lam τ * (τ : ℂ)))
      (Complex.exp (-lam τ₀ * (τ₀ : ℂ)) * (-deriv lam τ₀ * (τ₀ : ℂ) + -lam τ₀ * 1)) τ₀ :=
    (Complex.hasDerivAt_exp (-lam τ₀ * (τ₀ : ℂ))).comp τ₀ harg
  have hpoly : HasDerivAt (fun τ : ℝ ↦ scalarCharPoly η τ (lam τ))
      (deriv lam τ₀ - η * (Complex.exp (-lam τ₀ * (τ₀ : ℂ)) *
        (-deriv lam τ₀ * (τ₀ : ℂ) + -lam τ₀ * 1))) τ₀ := by
    have hfn : (fun τ : ℝ ↦ scalarCharPoly η τ (lam τ)) =
        fun τ : ℝ ↦ lam τ + 1 - η * Complex.exp (-lam τ * (τ : ℂ)) := by
      ext τ
      exact scalarCharPoly_def η τ (lam τ)
    rw [hfn]
    exact (hL.add_const (1 : ℂ)).sub (hexp.const_mul η)
  have hzero : HasDerivAt (fun τ : ℝ ↦ scalarCharPoly η τ (lam τ)) 0 τ₀ :=
    (hasDerivAt_const τ₀ (0 : ℂ)).congr_of_eventuallyEq hev
  have hrel := hpoly.unique hzero
  have hsub : deriv lam τ₀ - (lam τ₀ + 1) * (-deriv lam τ₀ * (τ₀ : ℂ) + -lam τ₀ * 1) = 0 := by
    calc
      deriv lam τ₀ - (lam τ₀ + 1) * (-deriv lam τ₀ * (τ₀ : ℂ) + -lam τ₀ * 1)
          = deriv lam τ₀ - (η * Complex.exp (-lam τ₀ * (τ₀ : ℂ))) *
              (-deriv lam τ₀ * (τ₀ : ℂ) + -lam τ₀ * 1) := by rw [hexp0]
      _ = deriv lam τ₀ - η * (Complex.exp (-lam τ₀ * (τ₀ : ℂ)) *
            (-deriv lam τ₀ * (τ₀ : ℂ) + -lam τ₀ * 1)) := by ring
      _ = 0 := hrel
  linear_combination hsub

/-- Explicit formula `dλ/dτ = -λ(λ + 1) / (1 + τ(λ + 1))` when `1 + τ(λ + 1) ≠ 0`. -/
theorem deriv_eq_of_scalarCharPoly_eq_zero {η : ℂ} {lam : ℝ → ℂ} {τ₀ : ℝ}
    (hdiff : DifferentiableAt ℝ lam τ₀)
    (hev : ∀ᶠ τ in nhds τ₀, scalarCharPoly η τ (lam τ) = 0)
    (hne : 1 + (τ₀ : ℂ) * (lam τ₀ + 1) ≠ 0) :
    deriv lam τ₀ = -(lam τ₀ * (lam τ₀ + 1)) / (1 + (τ₀ : ℂ) * (lam τ₀ + 1)) := by
  have hmul := mul_deriv_eq_of_scalarCharPoly_eq_zero hdiff hev
  rw [mul_comm] at hmul
  exact eq_div_of_mul_eq hne hmul

private lemma denom_ne_zero_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    1 + (τ : ℂ) * (Complex.I * (ω : ℂ) + 1) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
    Complex.zero_im, zero_add] at him
  ring_nf at him
  rcases mul_eq_zero.mp him with hτ | hω0
  · subst hτ
    simp at h0
  · exact hω hω0

private lemma re_transversality_formula_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (τ : ℝ) :
    (-((Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ) + 1)) /
        (1 + (τ : ℂ) * (Complex.I * (ω : ℂ) + 1))).re =
      ω ^ 2 / Complex.normSq (((1 + τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ)) ∧
    0 < (-((Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ) + 1)) /
        (1 + (τ : ℂ) * (Complex.I * (ω : ℂ) + 1))).re := by
  let num : ℂ := -((Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ) + 1))
  let den : ℂ := 1 + (τ : ℂ) * (Complex.I * (ω : ℂ) + 1)
  have hden_eq : den = ((1 + τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ) := by
    dsimp only [den]
    push_cast
    ring
  have hnum_re : num.re = ω ^ 2 := by
    dsimp only [num]
    simp [sq]
  have hnum_im : num.im = -ω := by
    dsimp only [num]
    simp
  have hden_re : den.re = 1 + τ := by
    rw [hden_eq]
    simp
  have hden_im : den.im = ω * τ := by
    rw [hden_eq]
    simp
  have hre : (num / den).re =
      ω ^ 2 / Complex.normSq (((1 + τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ)) := by
    rw [Complex.div_re, ← hden_eq, hnum_re, hnum_im, hden_re, hden_im, Complex.normSq_apply]
    ring
  have hden_ne : den ≠ 0 := denom_ne_zero_of_ne_zero hω τ
  have hnsq_pos : 0 < Complex.normSq (((1 + τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ)) := by
    rw [← hden_eq, Complex.normSq_pos]
    exact hden_ne
  refine ⟨hre, ?_⟩
  rw [hre]
  exact div_pos (sq_pos_of_ne_zero hω) hnsq_pos

/-- At `λ = i ω` (`ω ≠ 0`, `τ ≥ 0`), the denominator `1 + τ(1 + i ω)` is nonzero and the real
part of `dλ/dτ` equals `ω^2 / |1 + τ + i ω τ|^2 > 0`. -/
theorem re_transversality_formula {ω τ : ℝ} (hω : ω ≠ 0) (hτ : 0 ≤ τ) :
    1 + (τ : ℂ) * (1 + Complex.I * (ω : ℂ)) ≠ 0 ∧
      (-((Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ) + 1)) /
          (1 + (τ : ℂ) * (Complex.I * (ω : ℂ) + 1))).re =
        ω ^ 2 / Complex.normSq (((1 + τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ)) ∧
      0 < (-((Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ) + 1)) /
          (1 + (τ : ℂ) * (Complex.I * (ω : ℂ) + 1))).re := by
  have hne : 1 + (τ : ℂ) * (1 + Complex.I * (ω : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  exact ⟨hne, re_transversality_formula_of_ne_zero hω τ⟩

/-- Conjugate-mode transversality at `λ = -i ω` (`ω ≠ 0`, `τ ≥ 0`): the denominator
`1 + τ(1 - i ω)` is nonzero and `Re(dλ/dτ) = ω^2 / |1 + τ + i ω τ|^2 > 0`. -/
theorem re_transversality_formula_neg {ω τ : ℝ} (hω : ω ≠ 0) (hτ : 0 ≤ τ) :
    1 + (τ : ℂ) * (1 - Complex.I * (ω : ℂ)) ≠ 0 ∧
      (-((-(Complex.I * (ω : ℂ))) * (-(Complex.I * (ω : ℂ)) + 1)) /
          (1 + (τ : ℂ) * (-(Complex.I * (ω : ℂ)) + 1))).re =
        ω ^ 2 / Complex.normSq (((1 + τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ)) ∧
      0 < (-((-(Complex.I * (ω : ℂ))) * (-(Complex.I * (ω : ℂ)) + 1)) /
          (1 + (τ : ℂ) * (-(Complex.I * (ω : ℂ)) + 1))).re := by
  have hne : 1 + (τ : ℂ) * (1 - Complex.I * (ω : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hneg_ne : -ω ≠ 0 := neg_ne_zero.mpr hω
  obtain ⟨hform, hpos⟩ := re_transversality_formula_of_ne_zero hneg_ne τ
  have hcast : Complex.I * ((-ω : ℝ) : ℂ) = -(Complex.I * (ω : ℂ)) := by
    push_cast
    ring
  have hnsq : Complex.normSq (((1 + τ : ℝ) : ℂ) + Complex.I * (((-ω) * τ : ℝ) : ℂ)) =
      Complex.normSq (((1 + τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ)) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    ring
  rw [hcast, hnsq, neg_sq] at hform
  rw [hcast] at hpos
  exact ⟨hne, hform, hpos⟩

private lemma contDiff_uncurry_scalarCharPoly (η : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (scalarCharPoly η)) := by
  have hfn : Function.uncurry (scalarCharPoly η) =
      fun p : ℝ × ℂ ↦ p.2 + 1 - η * Complex.exp (-p.2 * (p.1 : ℂ)) := by
    ext p
    exact scalarCharPoly_def η p.1 p.2
  rw [hfn]
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (p.1 : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_snd.neg.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  exact (contDiff_snd.add contDiff_const).sub (contDiff_const.mul hexp)

private lemma exists_scalarCharPoly_root_re_pos_of_imag_root {η : ℂ} {τ₀ ω₀ : ℝ}
    (hω₀ : ω₀ ≠ 0) (hq0 : scalarCharPoly η τ₀ (Complex.I * (ω₀ : ℂ)) = 0) :
    ∀ δ > 0, ∃ τ ∈ Set.Ioo τ₀ (τ₀ + δ), ∃ z : ℂ, 0 < z.re ∧ scalarCharPoly η τ z = 0 := by
  let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  have hexp0 : η * Complex.exp (-z₀ * (τ₀ : ℂ)) = z₀ + 1 := by
    have h0 := hq0
    rw [scalarCharPoly_def] at h0
    change z₀ + 1 - η * Complex.exp (-z₀ * (τ₀ : ℂ)) = 0 at h0
    linear_combination -h0
  let dz : ℂ := 1 + (τ₀ : ℂ) * (z₀ + 1)
  let dτ : ℂ := z₀ * (z₀ + 1)
  have hq_z : HasDerivAt (scalarCharPoly η τ₀) dz z₀ := by
    have hfn : scalarCharPoly η τ₀ =
        fun z : ℂ ↦ z + 1 - η * Complex.exp (-z * (τ₀ : ℂ)) := by
      ext z
      exact scalarCharPoly_def η τ₀ z
    rw [hfn]
    have h1 : HasDerivAt (fun z : ℂ ↦ -z * (τ₀ : ℂ)) (-(τ₀ : ℂ)) z₀ := by
      simpa using ((hasDerivAt_id z₀).neg.mul_const (τ₀ : ℂ))
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (τ₀ : ℂ)))
        (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-(τ₀ : ℂ))) z₀ :=
      (Complex.hasDerivAt_exp (-z₀ * (τ₀ : ℂ))).comp z₀ h1
    have h3 : HasDerivAt (fun z : ℂ ↦ z + 1 - η * Complex.exp (-z * (τ₀ : ℂ)))
        (1 - η * (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-(τ₀ : ℂ)))) z₀ :=
      ((hasDerivAt_id z₀).add_const (1 : ℂ)).sub (h2.const_mul η)
    convert h3 using 1
    dsimp only [dz]
    calc
      1 + (τ₀ : ℂ) * (z₀ + 1)
          = 1 + (τ₀ : ℂ) * (η * Complex.exp (-z₀ * (τ₀ : ℂ))) := by rw [hexp0]
      _ = 1 - η * (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-(τ₀ : ℂ))) := by ring
  have hq_τ : HasDerivAt (fun τ : ℝ ↦ scalarCharPoly η τ z₀) dτ τ₀ := by
    have hfn : (fun τ : ℝ ↦ scalarCharPoly η τ z₀) =
        fun τ : ℝ ↦ z₀ + 1 - η * Complex.exp (-z₀ * (τ : ℂ)) := by
      ext τ
      exact scalarCharPoly_def η τ z₀
    rw [hfn]
    have h1 : HasDerivAt (fun τ : ℝ ↦ -z₀ * (τ : ℂ)) (-z₀) τ₀ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ₀)).const_mul (-z₀)
    have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-z₀ * (τ : ℂ)))
        (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-z₀)) τ₀ :=
      (Complex.hasDerivAt_exp (-z₀ * (τ₀ : ℂ))).comp τ₀ h1
    have h3 : HasDerivAt (fun τ : ℝ ↦ z₀ + 1 - η * Complex.exp (-z₀ * (τ : ℂ)))
        (0 - η * (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-z₀))) τ₀ :=
      (hasDerivAt_const τ₀ (z₀ + 1)).sub (h2.const_mul η)
    convert h3 using 1
    dsimp only [dτ]
    calc
      z₀ * (z₀ + 1) = z₀ * (η * Complex.exp (-z₀ * (τ₀ : ℂ))) := by rw [hexp0]
      _ = 0 - η * (Complex.exp (-z₀ * (τ₀ : ℂ)) * (-z₀)) := by ring
  have hdz_ne : dz ≠ 0 := denom_ne_zero_of_ne_zero hω₀ τ₀
  have hcross : 0 < (-(dτ / dz)).re := by
    have hrew : -(dτ / dz) =
        -((Complex.I * (ω₀ : ℂ)) * (Complex.I * (ω₀ : ℂ) + 1)) /
          (1 + (τ₀ : ℂ) * (Complex.I * (ω₀ : ℂ) + 1)) := by
      dsimp only [dτ, dz, z₀]
      ring
    rw [hrew]
    exact (re_transversality_formula_of_ne_zero hω₀ τ₀).2
  exact ODE.exists_root_re_pos_of_transverse_crossing
    ((contDiff_uncurry_scalarCharPoly η).contDiffAt.of_le (by simp))
    hq_z hq_τ hq0 hdz_ne hcross

/-- At any Hopf delay `τ₀ = hopfDelay η j` (`1 < ‖η‖`), increasing `τ` slightly above `τ₀`
produces a root of `scalarCharPoly η τ` in the open right half-plane `Re(z) > 0`. -/
theorem exists_scalarCharPoly_root_re_pos_near_hopfDelay {η : ℂ} (hη : 1 < ‖η‖) (j : ℤ) :
    ∀ δ > 0, ∃ τ ∈ Set.Ioo (hopfDelay η j) (hopfDelay η j + δ),
      ∃ z : ℂ, 0 < z.re ∧ scalarCharPoly η τ z = 0 := by
  have hω : 0 < hopfFreq η := (hopfFreq_pos_iff η).mpr hη
  have hq0 : scalarCharPoly η (hopfDelay η j) (Complex.I * (hopfFreq η : ℂ)) = 0 :=
    (scalarCharPoly_I_mul_eq_zero_iff hω).mpr ⟨hη, rfl, j, rfl⟩
  exact exists_scalarCharPoly_root_re_pos_of_imag_root hω.ne' hq0

/-- At any conjugate-mode Hopf delay `τ₀ = hopfDelay (conj η) j` (`1 < ‖η‖`), increasing `τ`
slightly above `τ₀` produces a root of `scalarCharPoly η τ` in `Re(z) > 0`. -/
theorem exists_scalarCharPoly_root_re_pos_near_conj_hopfDelay {η : ℂ} (hη : 1 < ‖η‖) (j : ℤ) :
    ∀ δ > 0, ∃ τ ∈ Set.Ioo (hopfDelay (starRingEnd ℂ η) j) (hopfDelay (starRingEnd ℂ η) j + δ),
      ∃ z : ℂ, 0 < z.re ∧ scalarCharPoly η τ z = 0 := by
  have hω : 0 < hopfFreq η := (hopfFreq_pos_iff η).mpr hη
  have hq0_neg : scalarCharPoly η (hopfDelay (starRingEnd ℂ η) j)
      (-(Complex.I * (hopfFreq η : ℂ))) = 0 :=
    (scalarCharPoly_neg_I_mul_eq_zero_iff hω).mpr ⟨hη, rfl, j, rfl⟩
  have hq0 : scalarCharPoly η (hopfDelay (starRingEnd ℂ η) j)
      (Complex.I * ((-hopfFreq η : ℝ) : ℂ)) = 0 := by
    have hcast : Complex.I * ((-hopfFreq η : ℝ) : ℂ) = -(Complex.I * (hopfFreq η : ℂ)) := by
      push_cast
      ring
    rwa [hcast]
  exact exists_scalarCharPoly_root_re_pos_of_imag_root (neg_ne_zero.mpr hω.ne') hq0

/-! ### 4. Pre-Hopf stability and irreversible loss of stability -/

private theorem isDelayAsympStable_of_no_imag_roots_before {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {τ_crit : ℝ}
    (h0 : ODE.IsDelayAsympStable A B 0)
    (himag : ∀ τ ∈ Set.Ico 0 τ_crit, ∀ ω : ℝ,
      ODE.delayCharQuasipoly A B τ (Complex.I * (ω : ℂ)) ≠ 0) :
    ∀ τ ∈ Set.Ico 0 τ_crit, ODE.IsDelayAsympStable A B τ := by
  intro τ₁ hτ₁
  let R : ℝ := ∑ i : ι, ∑ j : ι, (|A i j| + |B i j|)
  have hR_nonneg : 0 ≤ R :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let q : ℝ → ℂ → ℂ := fun τ z ↦ ODE.delayCharQuasipoly A B (min τ τ₁) z
  have hq_cont : Continuous (Function.uncurry q) := by
    have hmap : Continuous (fun p : ℝ × ℂ ↦ (min p.1 τ₁, p.2)) :=
      (continuous_fst.min continuous_const).prodMk continuous_snd
    exact (ODE.contDiff_uncurry_delayCharQuasipoly A B).continuous.comp hmap
  have hq_diff : ∀ τ : ℝ, 0 ≤ τ → DifferentiableOn ℂ (q τ) {z : ℂ | 0 < z.re} :=
    fun τ _ ↦ (ODE.differentiable_delayCharQuasipoly A B (min τ τ₁)).differentiableOn
  have hq_nc : ∀ τ : ℝ, 0 ≤ τ → ¬ ∀ z ∈ {z : ℂ | 0 < z.re}, q τ z = 0 := by
    intro τ hτ hall
    have hmin_nonneg : 0 ≤ min τ τ₁ := le_min hτ hτ₁.1
    have hzero := hall ((R + 1 : ℝ) : ℂ)
      (by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith)
    have hle := ODE.norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg hmin_nonneg
      (by simp only [Complex.ofReal_re]; linarith) hzero
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
    linarith
  have hq_bdd : ∀ τ : ℝ, 0 ≤ τ → ∀ z : ℂ, 0 ≤ z.re → q τ z = 0 → ‖z‖ ≤ R :=
    fun τ hτ z hzre hz ↦
      ODE.norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg (le_min hτ hτ₁.1) hzre hz
  have hq0 : ∀ z : ℂ, q 0 z = 0 → z.re < 0 := by
    intro z hz
    have hmin0 : min (0 : ℝ) τ₁ = 0 := min_eq_left hτ₁.1
    dsimp only [q] at hz
    rw [hmin0] at hz
    exact h0 z hz
  have himag' : ∀ τ : ℝ, 0 ≤ τ → ∀ ω : ℝ, q τ (Complex.I * (ω : ℂ)) ≠ 0 := by
    intro τ hτ ω
    have hs_mem : min τ τ₁ ∈ Set.Ico 0 τ_crit :=
      ⟨le_min hτ hτ₁.1, lt_of_le_of_lt (min_le_right τ τ₁) hτ₁.2⟩
    exact himag (min τ τ₁) hs_mem ω
  rw [ODE.isDelayAsympStable_iff]
  intro z hz
  have hz' : q τ₁ z = 0 := by
    dsimp only [q]
    rwa [min_self]
  exact ODE.forall_re_neg_of_homotopy_no_imag_roots hq_cont hq_diff hq_nc hq_bdd hq0 himag'
    τ₁ hτ₁.1 z hz'

/-- If the system is asymptotically stable at `τ = 0`, its characteristic quasi-polynomial
factors into `scalarCharPoly η₁ * scalarCharPoly η₂`, and no delay `τ ∈ [0, τ_crit)` coincides
with any Hopf delay of `η₁`, `conj η₁`, `η₂`, or `conj η₂`, then the equilibrium remains
asymptotically stable for all `0 ≤ τ < τ_crit`. -/
theorem isDelayAsympStable_of_no_hopf_before {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} {τ_crit : ℝ}
    (h0 : ODE.IsDelayAsympStable wcJac0Real B 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hno1 : ∀ τ ∈ Set.Ico 0 τ_crit, ∀ j : ℤ, τ ≠ hopfDelay η₁ j)
    (hno1c : ∀ τ ∈ Set.Ico 0 τ_crit, ∀ j : ℤ, τ ≠ hopfDelay (starRingEnd ℂ η₁) j)
    (hno2 : ∀ τ ∈ Set.Ico 0 τ_crit, ∀ j : ℤ, τ ≠ hopfDelay η₂ j)
    (hno2c : ∀ τ ∈ Set.Ico 0 τ_crit, ∀ j : ℤ, τ ≠ hopfDelay (starRingEnd ℂ η₂) j) :
    ∀ τ ∈ Set.Ico 0 τ_crit, ODE.IsDelayAsympStable wcJac0Real B τ := by
  refine isDelayAsympStable_of_no_imag_roots_before wcJac0Real B h0 fun τ hτ ω hzero ↦ ?_
  rcases lt_trichotomy ω 0 with hω_neg | rfl | hω_pos
  · have hω'_pos : 0 < -ω := neg_pos.mpr hω_neg
    have hcast : Complex.I * (ω : ℂ) = -(Complex.I * ((-ω : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hcast, hfac] at hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · obtain ⟨_, _, j, hj⟩ := (scalarCharPoly_neg_I_mul_eq_zero_iff hω'_pos).mp h1
      exact hno1c τ hτ j hj
    · obtain ⟨_, _, j, hj⟩ := (scalarCharPoly_neg_I_mul_eq_zero_iff hω'_pos).mp h2
      exact hno2c τ hτ j hj
  · simp only [Complex.ofReal_zero, mul_zero] at hzero
    exact ODE.isDelayAsympStable_zero_eval_zero_ne_zero h0 τ hzero
  · rw [hfac] at hzero
    rcases mul_eq_zero.mp hzero with h1 | h2
    · obtain ⟨_, _, j, hj⟩ := (scalarCharPoly_I_mul_eq_zero_iff hω_pos).mp h1
      exact hno1 τ hτ j hj
    · obtain ⟨_, _, j, hj⟩ := (scalarCharPoly_I_mul_eq_zero_iff hω_pos).mp h2
      exact hno2 τ hτ j hj

/-- Specialization of `isDelayAsympStable_of_no_hopf_before` to real modes `r₁, r₂ : ℝ`, where
conjugate modes coincide with the modes themselves. -/
theorem isDelayAsympStable_of_no_real_hopf_before {B : Matrix (Fin 2) (Fin 2) ℝ}
    {r₁ r₂ τ_crit : ℝ}
    (h0 : ODE.IsDelayAsympStable wcJac0Real B 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly (r₁ : ℂ) τ z * scalarCharPoly (r₂ : ℂ) τ z)
    (hno1 : ∀ τ ∈ Set.Ico 0 τ_crit, ∀ j : ℤ, τ ≠ hopfDelay (r₁ : ℂ) j)
    (hno2 : ∀ τ ∈ Set.Ico 0 τ_crit, ∀ j : ℤ, τ ≠ hopfDelay (r₂ : ℂ) j) :
    ∀ τ ∈ Set.Ico 0 τ_crit, ODE.IsDelayAsympStable wcJac0Real B τ := by
  refine isDelayAsympStable_of_no_hopf_before h0 hfac hno1 ?_ hno2 ?_
  · intro τ hτ j
    rw [Complex.conj_ofReal]
    exact hno1 τ hτ j
  · intro τ hτ j
    rw [Complex.conj_ofReal]
    exact hno2 τ hτ j

private lemma tendstoLocallyUniformlyOn_of_continuous_uncurry {q : ℝ → ℂ → ℂ}
    (hq_cont : Continuous (Function.uncurry q)) {τs : ℕ → ℝ} {τ₀ : ℝ}
    (hτs : Filter.Tendsto τs Filter.atTop (nhds τ₀)) (Ω : Set ℂ) :
    TendstoLocallyUniformlyOn (fun n z ↦ q (τs n) z) (q τ₀) Filter.atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro z _
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  have hc : ContinuousAt (Function.uncurry q) (τ₀, z) := hq_cont.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  have h1 : ∀ᶠ n in Filter.atTop, dist (τs n) τ₀ < δ :=
    hτs (Metric.ball_mem_nhds τ₀ hδ)
  have h2 : ∀ᶠ w in nhdsWithin z Ω, dist w z < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ)
  refine Filter.eventually_prod_iff.mpr ⟨_, h1, _, h2, @fun a hn b hw ↦ ?_⟩
  have hdist1 : dist (τs a, b) (τ₀, z) < δ := by
    rw [Prod.dist_eq]
    exact max_lt hn hw
  have hdist2 : dist (τ₀, b) (τ₀, z) < δ := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ hw
  have hb1 : dist (q (τs a) b) (q τ₀ z) < ε / 2 := hball hdist1
  have hb2 : dist (q τ₀ b) (q τ₀ z) < ε / 2 := hball hdist2
  calc
    dist (q τ₀ b) (q (τs a) b)
        ≤ dist (q τ₀ b) (q τ₀ z) + dist (q τ₀ z) (q (τs a) b) := dist_triangle _ _ _
    _ = dist (q τ₀ b) (q τ₀ z) + dist (q (τs a) b) (q τ₀ z) := by rw [dist_comm (q τ₀ z)]
    _ < ε / 2 + ε / 2 := add_lt_add hb2 hb1
    _ = ε := add_halves ε

private theorem not_isDelayAsympStable_forall_ge_abstract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {η₁ η₂ : ℂ} {τ₁ : ℝ}
    (hzero_ne : ∀ τ : ℝ, ODE.delayCharQuasipoly A B τ 0 ≠ 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly A B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hτ₁ : 0 ≤ τ₁)
    (hunst₁ : ¬ ODE.IsDelayAsympStable A B τ₁) :
    ∀ τ : ℝ, τ₁ ≤ τ → ¬ ODE.IsDelayAsympStable A B τ := by
  intro τ₂ hτ₂ hstab₂
  rw [ODE.isDelayAsympStable_iff] at hunst₁ hstab₂
  push Not at hunst₁
  obtain ⟨z₁, hz₁_eq, hz₁_re⟩ := hunst₁
  let S : Set ℝ :=
    {τ ∈ Set.Icc τ₁ τ₂ | ∃ z : ℂ, 0 ≤ z.re ∧ ODE.delayCharQuasipoly A B τ z = 0}
  have hS_ne : S.Nonempty := ⟨τ₁, ⟨le_rfl, hτ₂⟩, z₁, hz₁_re, hz₁_eq⟩
  have hS_bdd : BddAbove S := ⟨τ₂, fun _ hτ ↦ hτ.1.2⟩
  let τs : ℝ := sSup S
  have hτ₁_le_τs : τ₁ ≤ τs := le_csSup hS_bdd ⟨⟨le_rfl, hτ₂⟩, z₁, hz₁_re, hz₁_eq⟩
  have hτs_le_τ₂ : τs ≤ τ₂ := csSup_le hS_ne fun _ hτ ↦ hτ.1.2
  have hτs_nonneg : 0 ≤ τs := hτ₁.trans hτ₁_le_τs
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
  let R : ℝ := ∑ i : ι, ∑ j : ι, (|A i j| + |B i j|)
  have hR_nonneg : 0 ≤ R :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hK : IsCompact {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) R) ?_ ?_
    · exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  choose zs hzs_re hzs_eq using fun n ↦ (hu_mem n).2
  have hzs_K : ∀ n, zs n ∈ {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := fun n ↦
    ⟨hzs_re n, ODE.norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg
      (hτ₁.trans (hu_mem n).1.1) (hzs_re n) (hzs_eq n)⟩
  obtain ⟨z₀, hz₀_K, φ, hφ_mono, hφ_tend⟩ := hK.isSeqCompact hzs_K
  have hz₀_eq : ODE.delayCharQuasipoly A B τs z₀ = 0 := by
    have hpair : Filter.Tendsto (fun k ↦ (u (φ k), zs (φ k))) Filter.atTop (nhds (τs, z₀)) := by
      rw [nhds_prod_eq]
      exact (hu_tend.comp hφ_mono.tendsto_atTop).prodMk hφ_tend
    have hcomp : Filter.Tendsto (fun k ↦ ODE.delayCharQuasipoly A B (u (φ k)) (zs (φ k)))
        Filter.atTop (nhds (ODE.delayCharQuasipoly A B τs z₀)) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (ODE.contDiff_uncurry_delayCharQuasipoly A B).continuous.continuousAt.tendsto.comp
          hpair
    exact tendsto_nhds_unique hcomp (tendsto_const_nhds.congr fun k ↦ (hzs_eq (φ k)).symm)
  have hτs_lt_τ₂ : τs < τ₂ := by
    refine lt_of_le_of_ne hτs_le_τ₂ fun h2eq ↦ ?_
    have hz₀_lt := hstab₂ z₀ (h2eq ▸ hz₀_eq)
    linarith [hz₀_K.1]
  rcases eq_or_lt_of_le hz₀_K.1 with hz₀_re0 | hz₀_re_pos
  · have hzim : z₀ = Complex.I * (z₀.im : ℂ) := by
      apply Complex.ext <;> simp [hz₀_re0.symm]
    have hω₀_ne : z₀.im ≠ 0 := by
      intro him0
      have hz₀0 : z₀ = 0 := by
        rw [hzim, him0]
        simp
      exact hzero_ne τs (hz₀0 ▸ hz₀_eq)
    have hq_imag : ODE.delayCharQuasipoly A B τs (Complex.I * (z₀.im : ℂ)) = 0 :=
      hzim ▸ hz₀_eq
    rw [hfac] at hq_imag
    have hδ_pos : 0 < τ₂ - τs := sub_pos.mpr hτs_lt_τ₂
    rcases mul_eq_zero.mp hq_imag with h1 | h2
    · obtain ⟨τ', hτ'_Ioo, z', hz'_re, hz'_eq⟩ :=
        exists_scalarCharPoly_root_re_pos_of_imag_root hω₀_ne h1 (τ₂ - τs) hδ_pos
      have hτ'_mem : τ' ∈ S := by
        refine ⟨⟨hτ₁_le_τs.trans hτ'_Ioo.1.le, by linarith [hτ'_Ioo.2]⟩, z', hz'_re.le, ?_⟩
        rw [hfac, hz'_eq, zero_mul]
      exact absurd (le_csSup hS_bdd hτ'_mem) (not_le.mpr hτ'_Ioo.1)
    · obtain ⟨τ', hτ'_Ioo, z', hz'_re, hz'_eq⟩ :=
        exists_scalarCharPoly_root_re_pos_of_imag_root hω₀_ne h2 (τ₂ - τs) hδ_pos
      have hτ'_mem : τ' ∈ S := by
        refine ⟨⟨hτ₁_le_τs.trans hτ'_Ioo.1.le, by linarith [hτ'_Ioo.2]⟩, z', hz'_re.le, ?_⟩
        rw [hfac, hz'_eq, mul_zero]
      exact absurd (le_csSup hS_bdd hτ'_mem) (not_le.mpr hτ'_Ioo.1)
  · let Ω : Set ℂ := {z : ℂ | 0 < z.re}
    have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
    have hΩ_conv : Convex ℝ Ω := by
      intro x hx y hy a b ha hb hab
      have hx_re : 0 < x.re := hx
      have hy_re : 0 < y.re := hy
      change 0 < (a • x + b • y).re
      rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]
        exact hy_re
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx_re) (mul_nonneg hb hy_re.le)
    have hΩ_conn : IsPreconnected Ω := hΩ_conv.isPreconnected
    have hδ_pos : 0 < τ₂ - τs := sub_pos.mpr hτs_lt_τ₂
    let τseq : ℕ → ℝ := fun k ↦ τs + (τ₂ - τs) / ((k : ℝ) + 2)
    have hτseq_tend : Filter.Tendsto τseq Filter.atTop (nhds τs) := by
      have hdiv : Filter.Tendsto (fun k : ℕ ↦ (τ₂ - τs) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    have hτseq_mem : ∀ k : ℕ, τseq k ∈ Set.Ioo τs τ₂ := fun k ↦ by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
      refine ⟨?_, ?_⟩
      · dsimp only [τseq]
        linarith [div_pos hδ_pos (by linarith : (0 : ℝ) < (k : ℝ) + 2)]
      · dsimp only [τseq]
        have hle : (τ₂ - τs) / ((k : ℝ) + 2) ≤ (τ₂ - τs) / 2 :=
          div_le_div_of_nonneg_left hδ_pos.le (by norm_num) hk2
        linarith
    have hF : ∀ᶠ k in Filter.atTop,
        DifferentiableOn ℂ (ODE.delayCharQuasipoly A B (τseq k)) Ω :=
      Filter.Eventually.of_forall fun k ↦
        (ODE.differentiable_delayCharQuasipoly A B (τseq k)).differentiableOn
    have hconv : TendstoLocallyUniformlyOn
        (fun k z ↦ ODE.delayCharQuasipoly A B (τseq k) z)
        (ODE.delayCharQuasipoly A B τs) Filter.atTop Ω :=
      tendstoLocallyUniformlyOn_of_continuous_uncurry (q := ODE.delayCharQuasipoly A B)
        (ODE.contDiff_uncurry_delayCharQuasipoly A B).continuous hτseq_tend Ω
    have hnc : ¬ ∀ z ∈ Ω, ODE.delayCharQuasipoly A B τs z = 0 := by
      intro hall
      have hzero := hall ((R + 1 : ℝ) : ℂ)
        (by simp only [Ω, Set.mem_ofPred_eq, Complex.ofReal_re]; linarith)
      have hle := ODE.norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg hτs_nonneg
        (by simp only [Complex.ofReal_re]; linarith) hzero
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
      linarith
    have hev := TauCeti.hurwitz_eventually_exists_eq_zero hΩ_open hΩ_conn hF hconv
      hz₀_re_pos hz₀_eq hnc zero_lt_one
    obtain ⟨k, ⟨z, ⟨hz_re, _⟩, hz_eq⟩⟩ := hev.exists
    have hk_S : τseq k ∈ S :=
      ⟨⟨hτ₁_le_τs.trans (hτseq_mem k).1.le, (hτseq_mem k).2.le⟩, z, hz_re.le, hz_eq⟩
    exact absurd (le_csSup hS_bdd hk_S) (not_le.mpr (hτseq_mem k).1)

/-- **Irreversibility of delay-induced instability**: when `det(I₂ - B) ≠ 0` and
`delayCharQuasipoly wcJac0Real B` factors as `scalarCharPoly η₁ * scalarCharPoly η₂`, once
asymptotic stability is lost at some delay `τ₁ ≥ 0`, the equilibrium remains unstable for ALL
larger delays `τ ≥ τ₁`. Every imaginary-axis crossing moves strictly left-to-right, so no root
in the closed right half-plane can ever return to the left half-plane. -/
theorem not_isDelayAsympStable_forall_ge_of_factored {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} {τ₁ : ℝ}
    (hdet : (1 - B).det ≠ 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hτ₁ : 0 ≤ τ₁)
    (hunst₁ : ¬ ODE.IsDelayAsympStable wcJac0Real B τ₁) :
    ∀ τ : ℝ, τ₁ ≤ τ → ¬ ODE.IsDelayAsympStable wcJac0Real B τ :=
  not_isDelayAsympStable_forall_ge_abstract wcJac0Real B
    (fun τ ↦ (delayCharQuasipoly_wcJac0_eval_zero_iff B τ).not.mpr hdet)
    hfac hτ₁ hunst₁

/-- If `τ₀ = hopfDelay η₁ j ≥ 0` (`1 < ‖η₁‖`) is any nonnegative Hopf delay of the first mode,
then the equilibrium is unstable for ALL `τ > τ₀`. -/
theorem not_isDelayAsympStable_forall_gt_hopfDelay_left {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} {j : ℤ}
    (hdet : (1 - B).det ≠ 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hη₁ : 1 < ‖η₁‖) (hτ₀ : 0 ≤ hopfDelay η₁ j) :
    ∀ τ : ℝ, hopfDelay η₁ j < τ → ¬ ODE.IsDelayAsympStable wcJac0Real B τ := by
  intro τ hτ
  obtain ⟨τ₁, hτ₁_Ioo, z₁, hz₁_re, hz₁_eq⟩ :=
    exists_scalarCharPoly_root_re_pos_near_hopfDelay hη₁ j (τ - hopfDelay η₁ j) (sub_pos.mpr hτ)
  have hunst₁ : ¬ ODE.IsDelayAsympStable wcJac0Real B τ₁ := by
    intro hstab₁
    have hq₁ : ODE.delayCharQuasipoly wcJac0Real B τ₁ z₁ = 0 := by
      rw [hfac, hz₁_eq, zero_mul]
    linarith [hstab₁ z₁ hq₁]
  exact not_isDelayAsympStable_forall_ge_of_factored hdet hfac
    (hτ₀.trans hτ₁_Ioo.1.le) hunst₁ τ (by linarith [hτ₁_Ioo.2])

/-- If `τ₀ = hopfDelay η₂ j ≥ 0` (`1 < ‖η₂‖`) is any nonnegative Hopf delay of the second mode,
then the equilibrium is unstable for ALL `τ > τ₀`. -/
theorem not_isDelayAsympStable_forall_gt_hopfDelay_right {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} {j : ℤ}
    (hdet : (1 - B).det ≠ 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hη₂ : 1 < ‖η₂‖) (hτ₀ : 0 ≤ hopfDelay η₂ j) :
    ∀ τ : ℝ, hopfDelay η₂ j < τ → ¬ ODE.IsDelayAsympStable wcJac0Real B τ := by
  refine @not_isDelayAsympStable_forall_gt_hopfDelay_left B η₂ η₁ j hdet (fun τ z ↦ ?_) hη₂ hτ₀
  rw [hfac, mul_comm]

/-- If `τ₀ = hopfDelay (conj η₁) j ≥ 0` (`1 < ‖η₁‖`) is any nonnegative conjugate-mode Hopf delay
of the first mode, then the equilibrium is unstable for ALL `τ > τ₀`. -/
theorem not_isDelayAsympStable_forall_gt_conj_hopfDelay_left {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} {j : ℤ}
    (hdet : (1 - B).det ≠ 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hη₁ : 1 < ‖η₁‖) (hτ₀ : 0 ≤ hopfDelay (starRingEnd ℂ η₁) j) :
    ∀ τ : ℝ, hopfDelay (starRingEnd ℂ η₁) j < τ → ¬ ODE.IsDelayAsympStable wcJac0Real B τ := by
  intro τ hτ
  obtain ⟨τ₁, hτ₁_Ioo, z₁, hz₁_re, hz₁_eq⟩ :=
    exists_scalarCharPoly_root_re_pos_near_conj_hopfDelay hη₁ j
      (τ - hopfDelay (starRingEnd ℂ η₁) j) (sub_pos.mpr hτ)
  have hunst₁ : ¬ ODE.IsDelayAsympStable wcJac0Real B τ₁ := by
    intro hstab₁
    have hq₁ : ODE.delayCharQuasipoly wcJac0Real B τ₁ z₁ = 0 := by
      rw [hfac, hz₁_eq, zero_mul]
    linarith [hstab₁ z₁ hq₁]
  exact not_isDelayAsympStable_forall_ge_of_factored hdet hfac
    (hτ₀.trans hτ₁_Ioo.1.le) hunst₁ τ (by linarith [hτ₁_Ioo.2])

/-- If `τ₀ = hopfDelay (conj η₂) j ≥ 0` (`1 < ‖η₂‖`) is any nonnegative conjugate-mode Hopf delay
of the second mode, then the equilibrium is unstable for ALL `τ > τ₀`. -/
theorem not_isDelayAsympStable_forall_gt_conj_hopfDelay_right {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} {j : ℤ}
    (hdet : (1 - B).det ≠ 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hη₂ : 1 < ‖η₂‖) (hτ₀ : 0 ≤ hopfDelay (starRingEnd ℂ η₂) j) :
    ∀ τ : ℝ, hopfDelay (starRingEnd ℂ η₂) j < τ → ¬ ODE.IsDelayAsympStable wcJac0Real B τ := by
  refine @not_isDelayAsympStable_forall_gt_conj_hopfDelay_left B η₂ η₁ j hdet
    (fun τ z ↦ ?_) hη₂ hτ₀
  rw [hfac, mul_comm]

/-- Combined delay-dependent stability criterion: if `(wcJac0Real, B)` is asymptotically stable at
`τ = 0`, its characteristic quasi-polynomial factors over `(η₁, η₂)`, and `η₁` admits a
nonnegative Hopf delay `τ₀ = hopfDelay η₁ j ≥ 0` (`1 < ‖η₁‖`), then `(wcJac0Real, B)` is
delay-dependent stable (`ODE.IsDelayDepStable wcJac0Real B`). -/
theorem isDelayDepStable_of_factored_hopfDelay_left {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} {j : ℤ}
    (h0 : ODE.IsDelayAsympStable wcJac0Real B 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hη₁ : 1 < ‖η₁‖) (hτ₀ : 0 ≤ hopfDelay η₁ j) :
    ODE.IsDelayDepStable wcJac0Real B := by
  have hdet : (1 - B).det ≠ 0 :=
    (delayCharQuasipoly_wcJac0_eval_zero_iff B 0).not.mp
      (ODE.isDelayAsympStable_zero_eval_zero_ne_zero h0 0)
  refine ⟨h0, hopfDelay η₁ j + 1, by linarith, ?_⟩
  exact not_isDelayAsympStable_forall_gt_hopfDelay_left hdet hfac hη₁ hτ₀
    (hopfDelay η₁ j + 1) (by linarith)

/-- Symmetric right-mode counterpart of `isDelayDepStable_of_factored_hopfDelay_left`. -/
theorem isDelayDepStable_of_factored_hopfDelay_right {B : Matrix (Fin 2) (Fin 2) ℝ}
    {η₁ η₂ : ℂ} {j : ℤ}
    (h0 : ODE.IsDelayAsympStable wcJac0Real B 0)
    (hfac : ∀ τ : ℝ, ∀ z : ℂ,
      ODE.delayCharQuasipoly wcJac0Real B τ z =
        scalarCharPoly η₁ τ z * scalarCharPoly η₂ τ z)
    (hη₂ : 1 < ‖η₂‖) (hτ₀ : 0 ≤ hopfDelay η₂ j) :
    ODE.IsDelayDepStable wcJac0Real B := by
  refine @isDelayDepStable_of_factored_hopfDelay_left B η₂ η₁ j h0 (fun τ z ↦ ?_) hη₂ hτ₀
  rw [hfac, mul_comm]

end Papers.arxiv_2610_36920
