module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.GaussianWFRWitness
public import Papers.arxiv_2609_18118.Convergence

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concrete 1D Gaussian WFR Splitting Convergence and Divergence Decay Instantiation

This module verifies that the sequential Lie--Trotter W--FR splitting potentials driven by
`gaussianSW` converge pointwise to the non-stationary 1D Gaussian PDE witness
`gaussianWFRPotential`, proves the uniform dominated-convergence bounds for `gaussianWFRPotential`,
and instantiates Eq. `(6)` (`hasDerivAt_toReal_klDiv_wfrFlow`), `wfr_jeffreys_deriv_le`,
Proposition 1 (`jeffreysDiv_decay_wfrFlow`), Eq. `(18)` (`klDiv_decay_wfrFlow`), and Remark 2
(`jeffreysDiv_decay_wfrFlow_sharp`) on `gaussianWFRPotential` with strictly positive initial
Jeffreys' divergence.

## Main declarations

- `Papers.arxiv_2609_18118.gaussianWFRShiftIter`: exact constant-shift recursion for the
  sequential Lie--Trotter W--FR splitting applied to the 1D Gaussian pair.
- `Papers.arxiv_2609_18118.riccatiSplitIter_gauss_bounds`: uniform invariant interval
  $\frac{1}{4} < c_k \le \frac{3}{4}$ for the discrete splitting precision iterates.
- `Papers.arxiv_2609_18118.tendsto_wfrSplitIterPotential_gaussian`: pointwise convergence of
  `wfrSplitIterPotential` to `gaussianWFRPotential t`.
- `Papers.arxiv_2609_18118.gaussianWFR_hSW_fk`, `Papers.arxiv_2609_18118.gaussianWFR_dom`:
  verification of Theorem 1's inner Feynman--Kac limit hypothesis and uniform integrable domination.
- `Papers.arxiv_2609_18118.hasDerivAt_toReal_klDiv_wfrFlow_gaussian`,
  `Papers.arxiv_2609_18118.wfr_jeffreys_deriv_le_gaussian`,
  `Papers.arxiv_2609_18118.jeffreysDiv_decay_wfrFlow_gaussian`,
  `Papers.arxiv_2609_18118.klDiv_decay_wfrFlow_gaussian`,
  `Papers.arxiv_2609_18118.jeffreysDiv_decay_wfrFlow_sharp_gaussian`: non-vacuous concrete
  instantiations of all main convergence results.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 2, Section 3 (`\label{theo:logconc}`, Remark 1), and
    Section 4 (`\label{prop:decayJexactWFR}`, Remark 2):
    explicit 1D Gaussian splitting limit and exponential convergence instantiation.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ODE Real Set Topology
open scoped Gradient

namespace Papers.arxiv_2609_18118

section GaussianWFRSplittingLimit

/-- Constant-shift recursion for the $N$-step sequential Lie--Trotter W--FR splitting applied to
the 1D Gaussian pair $V_\pi(x) = x^2 / 4$, $V_0(x) = x^2 / 2$. -/
@[expose] def gaussianWFRShiftIter (τ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      Real.exp (-τ) * (gaussianWFRShiftIter τ k + (1 / 2) *
        Real.log ((1 / 2 + 2 * riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k) +
          (1 / 2 - 2 * riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k) * Real.exp (-τ)))

/-- Definitional base case for `gaussianWFRShiftIter`. -/
@[simp]
theorem gaussianWFRShiftIter_zero (τ : ℝ) : gaussianWFRShiftIter τ 0 = 0 :=
  rfl

/-- Recursive step of `gaussianWFRShiftIter`. -/
@[simp]
theorem gaussianWFRShiftIter_succ (τ : ℝ) (k : ℕ) :
    gaussianWFRShiftIter τ (k + 1) =
      Real.exp (-τ) * (gaussianWFRShiftIter τ k + (1 / 2) *
        Real.log ((1 / 2 + 2 * riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k) +
          (1 / 2 - 2 * riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k) * Real.exp (-τ))) :=
  rfl

private lemma riccatiSplitWSubstep_eighth (τ u : ℝ) :
    riccatiSplitWSubstep τ (1 / 8) u = riccatiWHypSol (1 / 4) u τ := by
  rw [riccatiSplitWSubstep_def]
  split_ifs with h1 h2
  · linarith
  · congr 1
    rw [show (1 / 8 : ℝ) / 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · linarith

/-- Uniform invariant bounds $\frac{1}{4} < \mathrm{riccatiSplitIter}(\tau, 1/2, 1/8, 3/4, k)
\le \frac{3}{4}$ for all $\tau \ge 0$ and $k \in \mathbb{N}$. -/
theorem riccatiSplitIter_gauss_bounds {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) :
    1 / 4 < riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k ∧
      riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k ≤ 3 / 4 := by
  induction k with
  | zero => rw [riccatiSplitIter_zero]; norm_num
  | succ k ih =>
    rw [riccatiSplitIter_succ, riccatiSplitStep_def, riccatiSplitWSubstep_eighth,
      riccatiWHypSol_def, show (-4 : ℝ) * (1 / 4) * τ = -τ by ring]
    set u : ℝ := riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k
    set E : ℝ := Real.exp (-τ)
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    set D : ℝ := (1 / 4 + u) + E * (1 / 4 - u)
    have hD_id : D = (1 - E) * u + (1 + E) / 4 := by dsimp [D]; ring
    have hD_ge : 1 / 2 ≤ D := by
      have h1 : (1 - E) * (1 / 4) ≤ (1 - E) * u :=
        mul_le_mul_of_nonneg_left ih.1.le (by linarith)
      linarith [hD_id]
    have hD_pos : 0 < D := by linarith
    set w : ℝ := (1 / 4) * (((1 / 4 + u) - E * (1 / 4 - u)) / D)
    have hw_gt : 1 / 4 < w := by
      dsimp [w]
      rw [mul_div_assoc', lt_div_iff₀ hD_pos]
      nlinarith [ih.1, hE_pos]
    have hw_le : w ≤ u := by
      dsimp [w]
      rw [mul_div_assoc', div_le_iff₀ hD_pos]
      have hid : u * D - (1 / 4) * ((1 / 4 + u) - E * (1 / 4 - u)) =
          (u - 1 / 4) * (u + 1 / 4) * (1 - E) := by dsimp [D]; ring
      have hpos : 0 ≤ (u - 1 / 4) * (u + 1 / 4) * (1 - E) :=
        mul_nonneg (mul_nonneg (by linarith [ih.1]) (by linarith [ih.1])) (by linarith)
      linarith
    have hw_le34 : w ≤ 3 / 4 := hw_le.trans ih.2
    refine ⟨?_, ?_⟩
    · have h1 : E * (1 / 4) < E * w := mul_lt_mul_of_pos_left hw_gt hE_pos
      linarith
    · have h1 : E * w ≤ E * (3 / 4) := mul_le_mul_of_nonneg_left hw_le34 hE_pos.le
      have h2 : (1 - E) * ((1 / 2) / 2) ≤ (1 - E) * (3 / 4) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by linarith)
      linarith

/-- Closed-form quadratic evaluation of `wfrSplitIterPotential` for the 1D Gaussian pair driven by
`gaussianSW`. -/
theorem wfrSplitIterPotential_gaussian_eq {τ : ℝ} (_hτ : 0 ≤ τ) (k : ℕ) (x : ℝ) :
    wfrSplitIterPotential (quadraticInitialPotential 2) gaussianSW
        (quadraticInitialPotential 1) τ k x =
      gaussianWFRShiftIter τ k +
        ((riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k + 1 / 4) / 2) * x ^ 2 := by
  induction k generalizing x with
  | zero =>
    rw [wfrSplitIterPotential_zero, gaussianWFRShiftIter_zero, riccatiSplitIter_zero,
      quadraticInitialPotential_apply]
    ring
  | succ k ih =>
    rw [wfrSplitIterPotential_succ, wfrSplitStepPotential_apply, quadraticInitialPotential_apply,
      gaussianWFRShiftIter_succ, riccatiSplitIter_succ, riccatiSplitStep_def,
      riccatiSplitWSubstep_eighth]
    rw [gaussianSW_def]
    rw [ih 0, ih 1]
    have h0 : gaussianWFRShiftIter τ k +
        ((riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k + 1 / 4) / 2) * (0 : ℝ) ^ 2 =
        gaussianWFRShiftIter τ k := by ring
    have h1 : 2 * ((gaussianWFRShiftIter τ k +
        ((riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k + 1 / 4) / 2) * (1 : ℝ) ^ 2) -
        gaussianWFRShiftIter τ k) - 1 / 4 =
        riccatiSplitIter τ (1 / 2) (1 / 8) (3 / 4) k := by ring
    rw [h0, h1]
    ring

private lemma riccatiSplitStep_gauss_nonexpansive {h u v : ℝ} (hh : 0 ≤ h)
    (hu : 1 / 4 ≤ u) (hv : 1 / 4 ≤ v) :
    |riccatiSplitStep h (1 / 2) (1 / 8) u - riccatiSplitStep h (1 / 2) (1 / 8) v| ≤ |u - v| := by
  rw [riccatiSplitStep_def, riccatiSplitStep_def, riccatiSplitWSubstep_eighth,
    riccatiSplitWSubstep_eighth, riccatiWHypSol_def, riccatiWHypSol_def,
    show (-4 : ℝ) * (1 / 4) * h = -h by ring]
  set E : ℝ := Real.exp (-h)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set Du : ℝ := (1 / 4 + u) + E * (1 / 4 - u)
  set Dv : ℝ := (1 / 4 + v) + E * (1 / 4 - v)
  have hDu_ge : 1 / 2 ≤ Du := by
    have h1 : (1 - E) * (1 / 4) ≤ (1 - E) * u := mul_le_mul_of_nonneg_left hu (by linarith)
    have hid : Du = (1 - E) * u + (1 + E) / 4 := by dsimp [Du]; ring
    linarith
  have hDv_ge : 1 / 2 ≤ Dv := by
    have h1 : (1 - E) * (1 / 4) ≤ (1 - E) * v := mul_le_mul_of_nonneg_left hv (by linarith)
    have hid : Dv = (1 - E) * v + (1 + E) / 4 := by dsimp [Dv]; ring
    linarith
  have hDu_pos : 0 < Du := by linarith
  have hDv_pos : 0 < Dv := by linarith
  have hid : ((1 - E) * ((1 / 2) / 2) + E * ((1 / 4) * (((1 / 4 + u) - E * (1 / 4 - u)) / Du))) -
      ((1 - E) * ((1 / 2) / 2) + E * ((1 / 4) * (((1 / 4 + v) - E * (1 / 4 - v)) / Dv))) =
      (E ^ 2 / (4 * Du * Dv)) * (u - v) := by
    field_simp [hDu_pos.ne', hDv_pos.ne']
    dsimp [Du, Dv]
    ring
  rw [hid, abs_mul]
  have hcoef_nn : 0 ≤ E ^ 2 / (4 * Du * Dv) := by positivity
  have hcoef_le : E ^ 2 / (4 * Du * Dv) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hE2 : E ^ 2 ≤ 1 := by nlinarith
    have hprod : 1 / 4 ≤ Du * Dv := by nlinarith
    linarith
  rw [abs_of_nonneg hcoef_nn]
  exact mul_le_of_le_one_left (abs_nonneg _) hcoef_le

private lemma riccatiSplitStep_gauss_loc {h u : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hu_lo : 1 / 4 ≤ u) (hu_hi : u ≤ 3 / 4) :
    |riccatiSplitStep h (1 / 2) (1 / 8) u - (u + h * (-2 * u ^ 2 - u + 3 / 8))| ≤ 7 * h ^ 2 := by
  rw [riccatiSplitStep_def, riccatiSplitWSubstep_eighth, riccatiWHypSol_def,
    show (-4 : ℝ) * (1 / 4) * h = -h by ring]
  set E : ℝ := Real.exp (-h)
  set δ : ℝ := 1 - E
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1_sub_le : 1 - h ≤ E := by linarith [Real.add_one_le_exp (-h)]
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ h := by dsimp [δ]; linarith
  have hδh : |δ - h| ≤ h ^ 2 := by
    rw [show δ - h = -(E - (1 - h)) by dsimp [δ]; ring, abs_neg]
    exact abs_exp_neg_sub_one_sub_le hh0 hh1
  set D : ℝ := (1 / 4 + u) + E * (1 / 4 - u)
  have hD_ge : 1 / 2 ≤ D := by
    have h1 : (1 - E) * (1 / 4) ≤ (1 - E) * u := mul_le_mul_of_nonneg_left hu_lo (by linarith)
    have hid : D = (1 - E) * u + (1 + E) / 4 := by dsimp [D]; ring
    linarith
  have hD_pos : 0 < D := by linarith
  have hid : ((1 - E) * ((1 / 2) / 2) + E * ((1 / 4) * (((1 / 4 + u) - E * (1 / 4 - u)) / D))) -
      (u + h * (-2 * u ^ 2 - u + 3 / 8)) =
      (δ - h) * (3 / 8 - u - 2 * u ^ 2) -
        (δ ^ 2 * ((1 / 16 - u ^ 2) * (2 * u + 1 / 2))) / D := by
    field_simp [hD_pos.ne']
    dsimp [D, δ]
    ring
  rw [hid]
  have hb1 : |3 / 8 - u - 2 * u ^ 2| ≤ 3 := by
    rw [abs_le]; constructor <;> nlinarith
  have hb2 : |(1 / 16 - u ^ 2) * (2 * u + 1 / 2)| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have ht1 : |(δ - h) * (3 / 8 - u - 2 * u ^ 2)| ≤ 3 * h ^ 2 := by
    rw [abs_mul]
    calc |δ - h| * |3 / 8 - u - 2 * u ^ 2| ≤ h ^ 2 * 3 :=
          mul_le_mul hδh hb1 (abs_nonneg _) (sq_nonneg h)
      _ = 3 * h ^ 2 := by ring
  have ht2 : |(δ ^ 2 * ((1 / 16 - u ^ 2) * (2 * u + 1 / 2))) / D| ≤ 4 * h ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos hD_pos, abs_of_nonneg (sq_nonneg δ)]
    have hnum : δ ^ 2 * |(1 / 16 - u ^ 2) * (2 * u + 1 / 2)| ≤ 2 * h ^ 2 := by
      have hδ2 : δ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hδ_nn hδ_le 2
      nlinarith
    have hdiv : δ ^ 2 * |(1 / 16 - u ^ 2) * (2 * u + 1 / 2)| / D ≤
        (2 * h ^ 2) / (1 / 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hD_ge
    linarith
  calc |(δ - h) * (3 / 8 - u - 2 * u ^ 2) -
          (δ ^ 2 * ((1 / 16 - u ^ 2) * (2 * u + 1 / 2))) / D|
      ≤ |(δ - h) * (3 / 8 - u - 2 * u ^ 2)| +
          |(δ ^ 2 * ((1 / 16 - u ^ 2) * (2 * u + 1 / 2))) / D| := abs_sub _ _
    _ ≤ 3 * h ^ 2 + 4 * h ^ 2 := add_le_add ht1 ht2
    _ = 7 * h ^ 2 := by ring

private lemma gaussianWFRShift_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ gaussianWFRShift s ∧
      gaussianWFRShift s ≤
        Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) / (2 * Real.sqrt 3) := by
  have h1_lt_sq3 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hE_pos : 0 < Real.exp (-s) := Real.exp_pos _
  have hE_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub_pos : 0 < Real.sqrt 3 - Real.exp (-s) := by linarith
  have hsub1_pos : 0 < Real.sqrt 3 - 1 := by linarith
  have hq_ge1 : 1 ≤ (Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s)) := by
    rw [one_le_div hsub_pos]; linarith
  have hq_le : (Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s)) ≤
      (Real.sqrt 3 + 1) / (Real.sqrt 3 - 1) :=
    div_le_div₀ (by positivity) (by linarith) hsub1_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log ((Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s))) :=
    Real.log_nonneg hq_ge1
  have hlog_le : Real.log ((Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s))) ≤
      Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) :=
    Real.log_le_log (div_pos (by positivity) hsub_pos) hq_le
  have hdiff_nn : 0 ≤ Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) -
      Real.log ((Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s))) := by linarith
  have hdiff_le : Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) -
      Real.log ((Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s))) ≤
      Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) := by linarith
  rw [gaussianWFRShift_def]
  refine ⟨by positivity, ?_⟩
  have h1 : Real.exp (-s) / (2 * Real.sqrt 3) *
      (Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) -
        Real.log ((Real.sqrt 3 + Real.exp (-s)) / (Real.sqrt 3 - Real.exp (-s)))) ≤
      Real.exp (-s) / (2 * Real.sqrt 3) * Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) :=
    mul_le_mul_of_nonneg_left hdiff_le (by positivity)
  have h2 : Real.exp (-s) / (2 * Real.sqrt 3) * Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) ≤
      1 / (2 * Real.sqrt 3) * Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) := by
    gcongr
    linarith
  linarith [show 1 / (2 * Real.sqrt 3) * Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) =
    Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) / (2 * Real.sqrt 3) by ring]

private lemma gaussianWFRShiftIter_abs_le {h : ℝ} (hh0 : 0 ≤ h) (k : ℕ) :
    |gaussianWFRShiftIter h k| ≤ (k : ℝ) * h / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gaussianWFRShiftIter_succ, abs_mul, abs_of_pos (Real.exp_pos _)]
    set c_k := riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) k
    have hc_b := riccatiSplitIter_gauss_bounds hh0 k
    set E := Real.exp (-h)
    have hE_pos : 0 < E := Real.exp_pos _
    have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h_sub_le : 1 - h ≤ E := by linarith [Real.add_one_le_exp (-h)]
    have harg_eq : (1 / 2 + 2 * c_k) + (1 / 2 - 2 * c_k) * E =
        1 + (2 * c_k - 1 / 2) * (1 - E) := by ring
    have hx_nn : 0 ≤ (2 * c_k - 1 / 2) * (1 - E) :=
      mul_nonneg (by linarith [hc_b.1]) (by linarith)
    have hx_le : (2 * c_k - 1 / 2) * (1 - E) ≤ h := by
      have h1 : (2 * c_k - 1 / 2) * (1 - E) ≤ 1 * (1 - E) :=
        mul_le_mul_of_nonneg_right (by linarith [hc_b.2]) (by linarith)
      linarith
    have hlog_nn : 0 ≤ Real.log ((1 / 2 + 2 * c_k) + (1 / 2 - 2 * c_k) * E) := by
      rw [harg_eq]; exact Real.log_nonneg (by linarith)
    have hlog_le : Real.log ((1 / 2 + 2 * c_k) + (1 / 2 - 2 * c_k) * E) ≤ h := by
      rw [harg_eq]
      exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_sum_abs : |gaussianWFRShiftIter h k +
        (1 / 2) * Real.log ((1 / 2 + 2 * c_k) + (1 / 2 - 2 * c_k) * E)| ≤
        |gaussianWFRShiftIter h k| + h / 2 := by
      calc |gaussianWFRShiftIter h k +
              (1 / 2) * Real.log ((1 / 2 + 2 * c_k) + (1 / 2 - 2 * c_k) * E)|
          ≤ |gaussianWFRShiftIter h k| +
              |(1 / 2) * Real.log ((1 / 2 + 2 * c_k) + (1 / 2 - 2 * c_k) * E)| := abs_add_le _ _
        _ = |gaussianWFRShiftIter h k| +
              (1 / 2) * Real.log ((1 / 2 + 2 * c_k) + (1 / 2 - 2 * c_k) * E) := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hlog_nn]
        _ ≤ |gaussianWFRShiftIter h k| + h / 2 := by linarith
    have h_mul : E * |gaussianWFRShiftIter h k +
        (1 / 2) * Real.log ((1 / 2 + 2 * c_k) + (1 / 2 - 2 * c_k) * E)| ≤
        1 * (|gaussianWFRShiftIter h k| + h / 2) :=
      mul_le_mul hE_le h_sum_abs (abs_nonneg _) zero_le_one
    push_cast
    linarith

/-- Pointwise convergence of the sequential Lie--Trotter W--FR splitting potentials driven by
`gaussianSW` to `gaussianWFRPotential t` as $N \to \infty$ for all $t > 0$ and $x \in \mathbb{R}$.
-/
theorem tendsto_wfrSplitIterPotential_gaussian {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        wfrSplitIterPotential (quadraticInitialPotential 2) gaussianSW
          (quadraticInitialPotential 1) (t / (N : ℝ)) N x)
      atTop (𝓝 (gaussianWFRPotential t x)) := by
  set yc : ℝ → ℝ := fun s ↦ gaussianWFRPrecision s - 1 / 4
  set yc' : ℝ → ℝ := fun s ↦ -2 * yc s ^ 2 - yc s + 3 / 8
  set yc'' : ℝ → ℝ := fun s ↦ (-4 * yc s - 1) * yc' s
  have h3_pos : ∀ s : ℝ, 0 ≤ s → 0 < 3 - Real.exp (-2 * s) := fun s hs ↦ by
    have : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hyc_bounds : ∀ s : ℝ, 0 ≤ s → 1 / 2 < gaussianWFRPrecision s ∧
      gaussianWFRPrecision s ≤ 1 := fun s hs ↦ gaussianWFRPrecision_bounds hs
  have hyc_d : ∀ s ∈ Set.Icc 0 t, HasDerivAt yc (yc' s) s := fun s hs ↦ by
    have hd := (hasDerivAt_gaussianWFRPrecision (h3_pos s hs.1)).sub_const (1 / 4 : ℝ)
    refine hd.congr_deriv ?_
    dsimp [yc', yc]
    ring
  have hyc'_d : ∀ s ∈ Set.Icc 0 t, HasDerivAt yc' (yc'' s) s := fun s hs ↦ by
    have h1 := (((hyc_d s hs).pow 2).const_mul (-2 : ℝ)).sub (hyc_d s hs)
    have h2 := h1.add_const (3 / 8 : ℝ)
    refine h2.congr_deriv ?_
    dsimp [yc'', yc']
    simp only [pow_one]
    ring
  have hyc''_b : ∀ s ∈ Set.Icc 0 t, |yc'' s| ≤ 10 := fun s hs ↦ by
    have ha := hyc_bounds s hs.1
    have huc_lo : 1 / 4 ≤ yc s := by dsimp [yc]; linarith [ha.1]
    have huc_hi : yc s ≤ 3 / 4 := by dsimp [yc]; linarith [ha.2]
    dsimp [yc'', yc']
    rw [abs_mul]
    have h1 : |-4 * yc s - 1| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    have h2 : |-2 * yc s ^ 2 - yc s + 3 / 8| ≤ 5 / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |-4 * yc s - 1| * |-2 * yc s ^ 2 - yc s + 3 / 8| ≤ 4 * (5 / 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 10 := by norm_num
  set Bd : ℝ := Real.log ((Real.sqrt 3 + 1) / (Real.sqrt 3 - 1)) / (2 * Real.sqrt 3)
  have hBd_nn : 0 ≤ Bd :=
    (gaussianWFRShift_bounds le_rfl).1.trans (gaussianWFRShift_bounds le_rfl).2
  set yd : ℝ → ℝ := gaussianWFRShift
  set yd' : ℝ → ℝ := fun s ↦ -yd s + (yc s - 1 / 4)
  set yd'' : ℝ → ℝ := fun s ↦ -yd' s + yc' s
  have hyd_d : ∀ s ∈ Set.Icc 0 t, HasDerivAt yd (yd' s) s := fun s hs ↦ by
    refine (hasDerivAt_gaussianWFRShift hs.1).congr_deriv ?_
    dsimp [yd', yd, yc]; ring
  have hyd'_d : ∀ s ∈ Set.Icc 0 t, HasDerivAt yd' (yd'' s) s := fun s hs ↦ by
    have h1 :=
      ((hasDerivAt_neg (yd s)).comp s (hyd_d s hs)).add ((hyc_d s hs).sub_const (1 / 4 : ℝ))
    refine h1.congr_deriv ?_
    dsimp [yd'', yd', yc]; ring
  set Md : ℝ := Bd + 3
  have hyd''_b : ∀ s ∈ Set.Icc 0 t, |yd'' s| ≤ Md := fun s hs ↦ by
    have hdb := gaussianWFRShift_bounds hs.1
    have ha := hyc_bounds s hs.1
    have huc_lo : 1 / 4 ≤ yc s := by dsimp [yc]; linarith [ha.1]
    have huc_hi : yc s ≤ 3 / 4 := by dsimp [yc]; linarith [ha.2]
    have hyd'_abs : |yd' s| ≤ Bd + 1 / 2 := by
      dsimp [yd', yd]
      rw [abs_le]; constructor <;> linarith [hdb.1, hdb.2]
    have hyc'_abs : |yc' s| ≤ 5 / 2 := by
      dsimp [yc']
      rw [abs_le]; constructor <;> nlinarith
    dsimp [yd'']
    calc |-yd' s + yc' s| ≤ |-yd' s| + |yc' s| := abs_add_le (-yd' s) (yc' s)
      _ = |yd' s| + |yc' s| := by rw [abs_neg]
      _ ≤ (Bd + 1 / 2) + 5 / 2 := add_le_add hyd'_abs hyc'_abs
      _ = Md := by dsimp [Md]; ring
  set Cc : ℝ := 7 + 10
  set Cd : ℝ := t / 2 + 5 / 2 + t * Cc + Md
  have hCc_nn : 0 ≤ Cc := by positivity
  have hCd_nn : 0 ≤ Cd := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max t 1)
  have hd_err : ∀ N : ℕ, N₀ ≤ N →
      |gaussianWFRShiftIter (t / (N : ℝ)) N - gaussianWFRShift t| ≤
        (N : ℝ) * Cd * (t / (N : ℝ)) ^ 2 := by
    intro N hN
    have hN_gt : max t 1 < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN_gt
    set h : ℝ := t / (N : ℝ)
    have hh0 : 0 < h := div_pos ht hN_pos
    have hh1 : h ≤ 1 := (div_le_one hN_pos).mpr (le_trans (le_max_left _ _) hN_gt.le)
    have hmem : ∀ k ≤ N, (k : ℝ) * h ∈ Set.Icc 0 t := fun k hk ↦ by
      refine ⟨by positivity, ?_⟩
      calc (k : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh0.le
        _ = t := by dsimp [h]; field_simp [hN_pos.ne']
    have hc_err : ∀ k ≤ N,
        |riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) k - yc ((k : ℝ) * h)| ≤
          (k : ℝ) * Cc * h ^ 2 := by
      have h0_c : riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) 0 = yc ((0 : ℕ) * h) := by
        simp [yc]; norm_num
      refine recur_error_bound hCc_nn h0_c fun k hk ↦ ?_
      have hk_m := hmem k hk.le
      have hk1_m : (k : ℝ) * h + h ∈ Set.Icc 0 t := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hmem (k + 1) hk
      have hcb_k := riccatiSplitIter_gauss_bounds hh0.le k
      have hyc_k := hyc_bounds _ hk_m.1
      have hyc_lo : 1 / 4 ≤ yc ((k : ℝ) * h) := by dsimp [yc]; linarith [hyc_k.1]
      have hyc_hi : yc ((k : ℝ) * h) ≤ 3 / 4 := by dsimp [yc]; linarith [hyc_k.2]
      have h1 := riccatiSplitStep_gauss_nonexpansive hh0.le hcb_k.1.le hyc_lo
      have h2 := riccatiSplitStep_gauss_loc hh0.le hh1 hyc_lo hyc_hi
      have h3 := ODE.second_deriv_mvt_bound hyc_d hyc'_d (by norm_num) hyc''_b hk_m hh0.le hk1_m
      have h_eq1 : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      have h_neg : |(yc ((k : ℝ) * h) + h * yc' ((k : ℝ) * h)) - yc ((k : ℝ) * h + h)| =
          |yc ((k : ℝ) * h + h) - yc ((k : ℝ) * h) - h * yc' ((k : ℝ) * h)| := by
        rw [← abs_neg]; congr 1; ring
      rw [h_eq1, riccatiSplitIter_succ]
      calc |riccatiSplitStep h (1 / 2) (1 / 8) (riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) k) -
              yc ((k : ℝ) * h + h)|
          ≤ |riccatiSplitStep h (1 / 2) (1 / 8) (riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) k) -
                riccatiSplitStep h (1 / 2) (1 / 8) (yc ((k : ℝ) * h))| +
              (|riccatiSplitStep h (1 / 2) (1 / 8) (yc ((k : ℝ) * h)) -
                  (yc ((k : ℝ) * h) + h * yc' ((k : ℝ) * h))| +
                |yc ((k : ℝ) * h + h) - yc ((k : ℝ) * h) - h * yc' ((k : ℝ) * h)|) := by
            linarith [abs_sub_le
              (riccatiSplitStep h (1 / 2) (1 / 8) (riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) k))
              (riccatiSplitStep h (1 / 2) (1 / 8) (yc ((k : ℝ) * h))) (yc ((k : ℝ) * h + h)),
              abs_sub_le (riccatiSplitStep h (1 / 2) (1 / 8) (yc ((k : ℝ) * h)))
                (yc ((k : ℝ) * h) + h * yc' ((k : ℝ) * h)) (yc ((k : ℝ) * h + h)), h_neg]
        _ ≤ |riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) k - yc ((k : ℝ) * h)| +
              (7 * h ^ 2 + 10 * h ^ 2) :=
            add_le_add h1 (add_le_add h2 h3)
        _ = |riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) k - yc ((k : ℝ) * h)| + Cc * h ^ 2 := by
            dsimp [Cc]; ring
    have hd_all : ∀ k ≤ N,
        |gaussianWFRShiftIter h k - yd ((k : ℝ) * h)| ≤ (k : ℝ) * Cd * h ^ 2 := by
      have h0_d : gaussianWFRShiftIter h 0 = yd ((0 : ℕ) * h) := by simp [yd]
      refine recur_error_bound hCd_nn h0_d fun k hk ↦ ?_
      have hk_m := hmem k hk.le
      have hk1_m : (k : ℝ) * h + h ∈ Set.Icc 0 t := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hmem (k + 1) hk
      set dk := gaussianWFRShiftIter h k
      set ck := riccatiSplitIter h (1 / 2) (1 / 8) (3 / 4) k
      have hcb_k := riccatiSplitIter_gauss_bounds hh0.le k
      have hdk_b : |dk| ≤ t / 2 := by
        calc |dk| ≤ (k : ℝ) * h / 2 := gaussianWFRShiftIter_abs_le hh0.le k
          _ ≤ t / 2 := by linarith [hk_m.2]
      set E := Real.exp (-h)
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h_sub_le : 1 - h ≤ E := by linarith [Real.add_one_le_exp (-h)]
      have hE_err : |E - (1 - h)| ≤ h ^ 2 := abs_exp_neg_sub_one_sub_le hh0.le hh1
      have hx_arg : (1 / 2 + 2 * ck) + (1 / 2 - 2 * ck) * E = 1 + (2 * ck - 1 / 2) * (1 - E) := by
        ring
      set xk := (2 * ck - 1 / 2) * (1 - E)
      have hxk_nn : 0 ≤ xk := mul_nonneg (by linarith [hcb_k.1]) (by linarith)
      have hxk_le : xk ≤ h := by
        have h1 : xk ≤ 1 * (1 - E) :=
          mul_le_mul_of_nonneg_right (by linarith [hcb_k.2]) (by linarith)
        linarith
      have hlog_err : |Real.log (1 + xk) - xk| ≤ h ^ 2 := by
        have h1x_pos : 0 < 1 + xk := by linarith
        have h_up : Real.log (1 + xk) - xk ≤ xk ^ 2 := by
          have hlog1 := Real.log_le_sub_one_of_pos h1x_pos
          nlinarith [sq_nonneg xk]
        have h_lo : -(xk ^ 2) ≤ Real.log (1 + xk) - xk := by
          have hlog_inv : -Real.log (1 + xk) ≤ (1 + xk)⁻¹ - 1 := by
            rw [← Real.log_inv]
            exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
          have h_inv_le : (1 + xk)⁻¹ ≤ 1 - xk + xk ^ 2 := by
            rw [inv_eq_one_div, div_le_iff₀ h1x_pos]
            nlinarith [pow_nonneg hxk_nn 3]
          linarith
        have h1 : |Real.log (1 + xk) - xk| ≤ xk ^ 2 := abs_le.mpr ⟨h_lo, h_up⟩
        have h2 : xk ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hxk_nn hxk_le 2
        exact h1.trans h2
      have h_step_err :
          |gaussianWFRShiftIter h (k + 1) - (dk + h * (-dk + (ck - 1 / 4)))| ≤
            (t / 2 + 5 / 2) * h ^ 2 := by
        have hid : gaussianWFRShiftIter h (k + 1) - (dk + h * (-dk + (ck - 1 / 4))) =
            (E - (1 - h)) * dk + E * (1 / 2) * (Real.log (1 + xk) - xk) +
              (E * (1 - E) - h) * (ck - 1 / 4) := by
          rw [gaussianWFRShiftIter_succ]
          change E * (dk + (1 / 2) * Real.log ((1 / 2 + 2 * ck) + (1 / 2 - 2 * ck) * E)) -
              (dk + h * (-dk + (ck - 1 / 4))) = _
          rw [hx_arg]
          dsimp [xk]
          ring
        rw [hid]
        have ht1 : |(E - (1 - h)) * dk| ≤ (t / 2) * h ^ 2 := by
          rw [abs_mul]
          calc |E - (1 - h)| * |dk| ≤ h ^ 2 * (t / 2) :=
                mul_le_mul hE_err hdk_b (abs_nonneg _) (sq_nonneg h)
            _ = (t / 2) * h ^ 2 := by ring
        have ht2 : |E * (1 / 2) * (Real.log (1 + xk) - xk)| ≤ (1 / 2) * h ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hE_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have h1 : E * (1 / 2) * |Real.log (1 + xk) - xk| ≤ 1 * (1 / 2) * h ^ 2 :=
            mul_le_mul (by linarith) hlog_err (abs_nonneg _) (by positivity)
          linarith
        have ht3 : |(E * (1 - E) - h) * (ck - 1 / 4)| ≤ 2 * h ^ 2 := by
          have hidE : E * (1 - E) - h = (1 - E - h) - (1 - E) ^ 2 := by ring
          have hE_abs : |E * (1 - E) - h| ≤ 2 * h ^ 2 := by
            rw [hidE, show 1 - E - h = -(E - (1 - h)) by ring]
            have h1 : |-(E - (1 - h))| ≤ h ^ 2 := by rw [abs_neg]; exact hE_err
            have h2 : |(1 - E) ^ 2| ≤ h ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (by linarith) (by linarith) 2
            linarith [abs_sub (-(E - (1 - h))) ((1 - E) ^ 2)]
          have hc_abs : |ck - 1 / 4| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hcb_k.1, hcb_k.2]
          rw [abs_mul]
          exact (mul_le_mul hE_abs hc_abs (abs_nonneg _) (by positivity)).trans (by linarith)
        calc |(E - (1 - h)) * dk + E * (1 / 2) * (Real.log (1 + xk) - xk) +
                (E * (1 - E) - h) * (ck - 1 / 4)|
            ≤ |(E - (1 - h)) * dk + E * (1 / 2) * (Real.log (1 + xk) - xk)| +
                |(E * (1 - E) - h) * (ck - 1 / 4)| := abs_add_le _ _
          _ ≤ (|(E - (1 - h)) * dk| + |E * (1 / 2) * (Real.log (1 + xk) - xk)|) +
                |(E * (1 - E) - h) * (ck - 1 / 4)| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((t / 2) * h ^ 2 + (1 / 2) * h ^ 2) + 2 * h ^ 2 :=
              add_le_add (add_le_add ht1 ht2) ht3
          _ = (t / 2 + 5 / 2) * h ^ 2 := by ring
      have hyd_mvt := ODE.second_deriv_mvt_bound hyd_d hyd'_d (by positivity) hyd''_b
        hk_m hh0.le hk1_m
      have hc_term : |h * (ck - yc ((k : ℝ) * h))| ≤ t * Cc * h ^ 2 := by
        rw [abs_mul, abs_of_pos hh0]
        calc h * |ck - yc ((k : ℝ) * h)| ≤ h * ((k : ℝ) * Cc * h ^ 2) :=
              mul_le_mul_of_nonneg_left (hc_err k hk.le) hh0.le
          _ = ((k : ℝ) * h) * (Cc * h ^ 2) := by ring
          _ ≤ t * (Cc * h ^ 2) := by gcongr; linarith [hk_m.2]
          _ = t * Cc * h ^ 2 := by ring
      have h_eq1 : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      rw [h_eq1]
      have hsplit : gaussianWFRShiftIter h (k + 1) - yd ((k : ℝ) * h + h) =
          (1 - h) * (dk - yd ((k : ℝ) * h)) +
            (gaussianWFRShiftIter h (k + 1) - (dk + h * (-dk + (ck - 1 / 4)))) +
            h * (ck - yc ((k : ℝ) * h)) -
            (yd ((k : ℝ) * h + h) - yd ((k : ℝ) * h) - h * yd' ((k : ℝ) * h)) := by
        dsimp [yd']; ring
      rw [hsplit]
      have h1h : |(1 - h) * (dk - yd ((k : ℝ) * h))| ≤ |dk - yd ((k : ℝ) * h)| := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      calc |(1 - h) * (dk - yd ((k : ℝ) * h)) +
              (gaussianWFRShiftIter h (k + 1) - (dk + h * (-dk + (ck - 1 / 4)))) +
              h * (ck - yc ((k : ℝ) * h)) -
              (yd ((k : ℝ) * h + h) - yd ((k : ℝ) * h) - h * yd' ((k : ℝ) * h))|
          ≤ |(1 - h) * (dk - yd ((k : ℝ) * h))| +
              |gaussianWFRShiftIter h (k + 1) - (dk + h * (-dk + (ck - 1 / 4)))| +
              |h * (ck - yc ((k : ℝ) * h))| +
              |yd ((k : ℝ) * h + h) - yd ((k : ℝ) * h) - h * yd' ((k : ℝ) * h)| := by
            linarith [abs_sub
              ((1 - h) * (dk - yd ((k : ℝ) * h)) +
                (gaussianWFRShiftIter h (k + 1) - (dk + h * (-dk + (ck - 1 / 4)))) +
                h * (ck - yc ((k : ℝ) * h)))
              (yd ((k : ℝ) * h + h) - yd ((k : ℝ) * h) - h * yd' ((k : ℝ) * h)),
              abs_add_le
                ((1 - h) * (dk - yd ((k : ℝ) * h)) +
                  (gaussianWFRShiftIter h (k + 1) - (dk + h * (-dk + (ck - 1 / 4)))))
                (h * (ck - yc ((k : ℝ) * h))),
              abs_add_le ((1 - h) * (dk - yd ((k : ℝ) * h)))
                (gaussianWFRShiftIter h (k + 1) - (dk + h * (-dk + (ck - 1 / 4))))]
        _ ≤ |dk - yd ((k : ℝ) * h)| + ((t / 2 + 5 / 2) * h ^ 2 + t * Cc * h ^ 2 + Md * h ^ 2) :=
            by linarith
        _ = |gaussianWFRShiftIter h k - yd ((k : ℝ) * h)| + Cd * h ^ 2 := by
            dsimp [Cd, dk]; ring
    have hN_err := hd_all N le_rfl
    have hNt : (N : ℝ) * h = t := by dsimp [h]; field_simp [hN_pos.ne']
    simpa [yd, hNt] using hN_err
  have hd_tend : Tendsto (fun N : ℕ ↦ gaussianWFRShiftIter (t / (N : ℝ)) N) atTop
      (𝓝 (gaussianWFRShift t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun N : ℕ ↦ (t ^ 2 * Cd) / (N : ℝ))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
      have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
      have hN1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hN)
      calc ‖gaussianWFRShiftIter (t / (N : ℝ)) N - gaussianWFRShift t‖
          ≤ (N : ℝ) * Cd * (t / (N : ℝ)) ^ 2 := hd_err N hN0
        _ = (t ^ 2 * Cd) / (N : ℝ) := by field_simp [hN1.ne']
    · simpa using (tendsto_const_nhds (x := t ^ 2 * Cd)).div_atTop tendsto_natCast_atTop_atTop
  have hc_tend : Tendsto (fun N : ℕ ↦ riccatiSplitIter (t / (N : ℝ)) (1 / 2) (1 / 8) (3 / 4) N)
      atTop (𝓝 (gaussianWFRPrecision t - 1 / 4)) := by
    have h_split := tendsto_riccatiSplitIter (α := 1 / 2) (μ := 1 / 8) (c₀ := 3 / 4) (t := t)
      (by norm_num) (by norm_num) ht.le (fun hneg ↦ by norm_num at hneg)
    have h_eq_lim : riccatiSplitSol ((1 / 2 : ℝ) / 2 + 1 / 8) (3 / 4) t =
        gaussianWFRPrecision t - 1 / 4 := by
      rw [gaussianWFRPrecision_def, wfrAlpha_def, wfrRateParam_def, wfrCZero_def]
      ring_nf
    rwa [h_eq_lim] at h_split
  have ha_tend : Tendsto
      (fun N : ℕ ↦ ((riccatiSplitIter (t / (N : ℝ)) (1 / 2) (1 / 8) (3 / 4) N + 1 / 4) / 2) *
        x ^ 2)
      atTop (𝓝 ((gaussianWFRPrecision t / 2) * x ^ 2)) := by
    have h1 := ((hc_tend.add_const (1 / 4 : ℝ)).div_const 2).mul_const (x ^ 2)
    simpa [sub_add_cancel] using h1
  have h_ev_eq :
      (fun N : ℕ ↦ wfrSplitIterPotential (quadraticInitialPotential 2) gaussianSW
        (quadraticInitialPotential 1) (t / (N : ℝ)) N x) =ᶠ[atTop]
      (fun N : ℕ ↦ gaussianWFRShiftIter (t / (N : ℝ)) N +
        ((riccatiSplitIter (t / (N : ℝ)) (1 / 2) (1 / 8) (3 / 4) N + 1 / 4) / 2) * x ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact wfrSplitIterPotential_gaussian_eq (div_pos ht hN_pos).le N x
  rw [gaussianWFRPotential_def]
  exact (hd_tend.add ha_tend).congr' h_ev_eq.symm

end GaussianWFRSplittingLimit

section GaussianWFRConvergenceInstantiation

/-- Verification of Theorem 1's inner Feynman--Kac limit hypothesis `hSW_fk` for the 1D Gaussian
Lie--Trotter splitting with `gaussianSW`. -/
theorem gaussianWFR_hSW_fk :
    ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in atTop, ∀ k < N, ∀ x : ℝ,
      Tendsto
        (fun M : ℕ ↦
          fkWTerminalPotential (quadraticInitialPotential 2)
            (wfrSplitIterPotential (quadraticInitialPotential 2) gaussianSW
              (quadraticInitialPotential 1) (t / (N : ℝ)) k)
            (2 * (t / (N : ℝ)) / (M : ℝ)) M x)
        atTop
        (𝓝 (gaussianSW (t / (N : ℝ))
          (wfrSplitIterPotential (quadraticInitialPotential 2) gaussianSW
            (quadraticInitialPotential 1) (t / (N : ℝ)) k) x)) := by
  intro t ht
  filter_upwards [eventually_ge_atTop 1] with N hN k _ x
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hτ_pos : 0 < t / (N : ℝ) := div_pos ht hN_pos
  have h_pot : wfrSplitIterPotential (quadraticInitialPotential 2) gaussianSW
      (quadraticInitialPotential 1) (t / (N : ℝ)) k =
      fun z : ℝ ↦ gaussianWFRShiftIter (t / (N : ℝ)) k +
        ((riccatiSplitIter (t / (N : ℝ)) (1 / 2) (1 / 8) (3 / 4) k + 1 / 4) / 2) * z ^ 2 :=
    funext (wfrSplitIterPotential_gaussian_eq hτ_pos.le k)
  rw [h_pot]
  have hc_pos : 0 < riccatiSplitIter (t / (N : ℝ)) (1 / 2) (1 / 8) (3 / 4) k :=
    lt_trans (by norm_num) (riccatiSplitIter_gauss_bounds hτ_pos.le k).1
  exact tendsto_fkWTerminalPotential_gaussianSW (gaussianWFRShiftIter (t / (N : ℝ)) k)
    hc_pos hτ_pos x

private lemma gaussianWFR_dtρ_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wassersteinFlowOp (quadraticInitialPotential 2)
        (logConcaveDensity (gaussianWFRPotential t)) x +
      fisherRaoFlowOp (quadraticInitialPotential 2)
        (logConcaveDensity (gaussianWFRPotential t)) x =
      logConcaveDensity (gaussianWFRPotential t) x *
        ((gaussianWFRPrecision t - 1 / 2) * (2 * gaussianWFRPrecision t + 1) /
          (2 * gaussianWFRPrecision t)) *
        (gaussianWFRPrecision t * x ^ 2 - 1) := by
  have hpde := solvesWFRGradientFlowPDE_gaussian t ht x
  have h3_nhds : ∀ᶠ s in 𝓝 t, 0 < 3 - Real.exp (-2 * s) ∧ 0 < gaussianWFRPrecision s := by
    have h3_t : 0 < 3 - Real.exp (-2 * t) := by
      have : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have ha_t : 0 < gaussianWFRPrecision t :=
      lt_trans (by norm_num) (gaussianWFRPrecision_bounds ht).1
    have hcont3 : ContinuousAt (fun s : ℝ ↦ 3 - Real.exp (-2 * s)) t :=
      continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        |>.continuousAt
    have hconta : ContinuousAt gaussianWFRPrecision t :=
      (hasDerivAt_gaussianWFRPrecision h3_t).continuousAt
    exact (hcont3.eventually (Ioi_mem_nhds h3_t)).and (hconta.eventually (Ioi_mem_nhds ha_t))
  have hρ_ev : (fun s : ℝ ↦ logConcaveDensity (gaussianWFRPotential s) x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.sqrt (gaussianWFRPrecision s / (2 * Real.pi)) *
        Real.exp (-(gaussianWFRPrecision s / 2) * x ^ 2) := by
    filter_upwards [h3_nhds] with s hs
    exact logConcaveDensity_quad hs.2 (gaussianWFRShift s) x
  have h3_t : 0 < 3 - Real.exp (-2 * t) := by
    have : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have ha_pos : 0 < gaussianWFRPrecision t :=
    lt_trans (by norm_num) (gaussianWFRPrecision_bounds ht).1
  have ha_d := hasDerivAt_gaussianWFRPrecision h3_t
  have hsqrt_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (gaussianWFRPrecision s / (2 * Real.pi)))
      (((-2 * gaussianWFRPrecision t ^ 2 + 1 / 2) / (2 * Real.pi)) /
        (2 * Real.sqrt (gaussianWFRPrecision t / (2 * Real.pi)))) t :=
    (ha_d.div_const (2 * Real.pi)).sqrt (div_pos ha_pos (by positivity)).ne'
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-(gaussianWFRPrecision s / 2) * x ^ 2))
      (Real.exp (-(gaussianWFRPrecision t / 2) * x ^ 2) *
        (-((-2 * gaussianWFRPrecision t ^ 2 + 1 / 2) / 2) * x ^ 2)) t :=
    ((ha_d.div_const 2).neg.mul_const (x ^ 2)).exp
  have hprod_d := (hsqrt_d.mul hexp_d).congr_of_eventuallyEq hρ_ev
  have h_uniq := hpde.unique hprod_d
  have hpot : gaussianWFRPotential t =
      fun y : ℝ ↦ gaussianWFRShift t + (gaussianWFRPrecision t / 2) * y ^ 2 :=
    funext (gaussianWFRPotential_def t)
  rw [h_uniq, hpot, logConcaveDensity_quad ha_pos (gaussianWFRShift t) x]
  have hsq_pos : 0 < Real.sqrt (gaussianWFRPrecision t / (2 * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos ha_pos (by positivity))
  have hsq_sq : 2 * Real.pi * Real.sqrt (gaussianWFRPrecision t / (2 * Real.pi)) ^ 2 =
      gaussianWFRPrecision t := by
    rw [Real.sq_sqrt (div_pos ha_pos (by positivity)).le]
    field_simp [Real.pi_pos.ne']
  field_simp [ha_pos.ne', hsq_pos.ne', Real.pi_pos.ne']
  nlinarith [hsq_sq]

/-- Uniform integrable dominating bound for time derivatives of KL and Jeffreys' divergence along
the non-stationary 1D Gaussian WFR gradient flow `gaussianWFRPotential`. -/
theorem gaussianWFR_dom :
    ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∃ bound : ℝ → ℝ, Integrable bound volume ∧
        ∀ᶠ t in 𝓝[Set.Ici 0] t₀, ∀ x : ℝ,
          ‖wassersteinFlowOp (quadraticInitialPotential 2)
              (logConcaveDensity (gaussianWFRPotential t)) x +
            fisherRaoFlowOp (quadraticInitialPotential 2)
              (logConcaveDensity (gaussianWFRPotential t)) x‖ ≤ bound x ∧
          ‖(1 + Real.log (logConcaveDensity (gaussianWFRPotential t) x /
              logConcaveDensity (quadraticInitialPotential 2) x)) *
            (wassersteinFlowOp (quadraticInitialPotential 2)
                (logConcaveDensity (gaussianWFRPotential t)) x +
              fisherRaoFlowOp (quadraticInitialPotential 2)
                (logConcaveDensity (gaussianWFRPotential t)) x)‖ ≤ bound x ∧
          ‖-(logConcaveDensity (quadraticInitialPotential 2) x /
              logConcaveDensity (gaussianWFRPotential t) x) *
            (wassersteinFlowOp (quadraticInitialPotential 2)
                (logConcaveDensity (gaussianWFRPotential t)) x +
              fisherRaoFlowOp (quadraticInitialPotential 2)
                (logConcaveDensity (gaussianWFRPotential t)) x)‖ ≤ bound x := by
  intro t₀ _
  let bound : ℝ → ℝ := fun x ↦ 8 * (1 + x ^ 4) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
  have h_bound_int : Integrable bound volume := by
    have hVπ : StrongConvexOn Set.univ (1 / 2 : ℝ) (quadraticInitialPotential 2) :=
      (quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 2)).2.2.2.1
    have h0 := integrable_norm_pow_mul_logConcaveDensity (by norm_num : (0 : ℝ) < 1 / 2) hVπ 0
    have h4 := integrable_norm_pow_mul_logConcaveDensity (by norm_num : (0 : ℝ) < 1 / 2) hVπ 4
    have hρπ_eq : ∀ x : ℝ, logConcaveDensity (quadraticInitialPotential 2) x =
        Real.sqrt (1 / (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := fun x ↦ by
      have hq : quadraticInitialPotential 2 = fun y : ℝ ↦ 0 + ((1 / 2 : ℝ) / 2) * y ^ 2 := by
        ext y; simp [quadraticInitialPotential_apply]; ring
      rw [hq, logConcaveDensity_quad (by norm_num : (0 : ℝ) < 1 / 2) 0 x]
      ring_nf
    have hsq_pos : 0 < Real.sqrt (1 / (4 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    have hsum : Integrable
        (fun x : ℝ ↦ (8 / Real.sqrt (1 / (4 * Real.pi))) *
          (‖x‖ ^ 0 * logConcaveDensity (quadraticInitialPotential 2) x +
            ‖x‖ ^ 4 * logConcaveDensity (quadraticInitialPotential 2) x)) volume :=
      (h0.add h4).const_mul _
    refine hsum.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [bound]
    have hx4 : |x| ^ 4 = x ^ 4 := by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    rw [hρπ_eq x, pow_zero, one_mul, Real.norm_eq_abs, hx4]
    field_simp [hsq_pos.ne']
  refine ⟨bound, h_bound_int, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht x
  have ht0 : 0 ≤ t := ht
  have ha := gaussianWFRPrecision_bounds ht0
  have ha_pos : 0 < gaussianWFRPrecision t := lt_trans (by norm_num) ha.1
  have hdt := gaussianWFR_dtρ_eq ht0 x
  have hρt_eq : logConcaveDensity (gaussianWFRPotential t) x =
      Real.sqrt (gaussianWFRPrecision t / (2 * Real.pi)) *
        Real.exp (-(gaussianWFRPrecision t / 2) * x ^ 2) :=
    logConcaveDensity_quad ha_pos (gaussianWFRShift t) x
  have hρπ_eq : logConcaveDensity (quadraticInitialPotential 2) x =
      Real.sqrt ((1 / 2) / (2 * Real.pi)) * Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2) := by
    have hq : quadraticInitialPotential 2 = fun y : ℝ ↦ 0 + ((1 / 2 : ℝ) / 2) * y ^ 2 := by
      ext y; simp [quadraticInitialPotential_apply]; ring
    rw [hq]
    exact logConcaveDensity_quad (by norm_num : (0 : ℝ) < 1 / 2) 0 x
  have hρt_pos : 0 < logConcaveDensity (gaussianWFRPotential t) x := by
    rw [hρt_eq]; positivity
  have hsqrt_le1 : Real.sqrt (gaussianWFRPrecision t / (2 * Real.pi)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    exact (div_le_one (by positivity)).mpr (by linarith [ha.2])
  have hsqrtπ_le1 : Real.sqrt ((1 / 2 : ℝ) / (2 * Real.pi)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hexp_le : Real.exp (-(gaussianWFRPrecision t / 2) * x ^ 2) ≤
      Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [ha.1, sq_nonneg x]
  have hρt_le : logConcaveDensity (gaussianWFRPotential t) x ≤
      Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [hρt_eq]
    exact (mul_le_mul hsqrt_le1 hexp_le (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
  have hρπ_le : logConcaveDensity (quadraticInitialPotential 2) x ≤
      Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [hρπ_eq]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hsqrtπ_le1).trans_eq ?_
    ring_nf
  have hfactor_nn : 0 ≤ (gaussianWFRPrecision t - 1 / 2) * (2 * gaussianWFRPrecision t + 1) /
      (2 * gaussianWFRPrecision t) := by
    have h1 : 0 ≤ gaussianWFRPrecision t - 1 / 2 := by linarith [ha.1]
    have h2 : 0 ≤ 2 * gaussianWFRPrecision t + 1 := by linarith [ha.1]
    positivity
  have hfactor_le : (gaussianWFRPrecision t - 1 / 2) * (2 * gaussianWFRPrecision t + 1) /
      (2 * gaussianWFRPrecision t) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [ha.1, ha.2]
  have hquad_abs : |gaussianWFRPrecision t * x ^ 2 - 1| ≤ 1 + x ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [ha.1, ha.2, sq_nonneg x]
  have hdt_abs : ‖wassersteinFlowOp (quadraticInitialPotential 2)
        (logConcaveDensity (gaussianWFRPotential t)) x +
      fisherRaoFlowOp (quadraticInitialPotential 2)
        (logConcaveDensity (gaussianWFRPotential t)) x‖ ≤
      (3 / 2) * (1 + x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [Real.norm_eq_abs, hdt, abs_mul, abs_mul, abs_of_pos hρt_pos, abs_of_nonneg hfactor_nn]
    calc logConcaveDensity (gaussianWFRPotential t) x *
            ((gaussianWFRPrecision t - 1 / 2) * (2 * gaussianWFRPrecision t + 1) /
              (2 * gaussianWFRPrecision t)) *
            |gaussianWFRPrecision t * x ^ 2 - 1|
        ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) * (3 / 2) * (1 + x ^ 2) :=
          mul_le_mul (mul_le_mul hρt_le hfactor_le hfactor_nn (Real.exp_pos _).le) hquad_abs
            (abs_nonneg _) (by positivity)
      _ = (3 / 2) * (1 + x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hx2_le_x4 : 1 + x ^ 2 ≤ 2 * (1 + x ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hx2sq_le_x4 : (1 + x ^ 2) ^ 2 ≤ 2 * (1 + x ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  refine ⟨?_, ?_, ?_⟩
  · calc ‖wassersteinFlowOp (quadraticInitialPotential 2)
            (logConcaveDensity (gaussianWFRPotential t)) x +
          fisherRaoFlowOp (quadraticInitialPotential 2)
            (logConcaveDensity (gaussianWFRPotential t)) x‖
        ≤ (3 / 2) * (1 + x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := hdt_abs
      _ ≤ 8 * (1 + x ^ 4) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [hx2_le_x4, hx4]) (Real.exp_pos _).le
  · have hratio : logConcaveDensity (gaussianWFRPotential t) x /
        logConcaveDensity (quadraticInitialPotential 2) x =
        Real.sqrt (2 * gaussianWFRPrecision t) *
          Real.exp (-((gaussianWFRPrecision t - 1 / 2) / 2) * x ^ 2) := by
      rw [hρt_eq, hρπ_eq]
      have hsq : Real.sqrt (gaussianWFRPrecision t / (2 * Real.pi)) /
          Real.sqrt ((1 / 2) / (2 * Real.pi)) = Real.sqrt (2 * gaussianWFRPrecision t) := by
        rw [← Real.sqrt_div (div_pos ha_pos (by positivity)).le]
        congr 1
        field_simp [Real.pi_pos.ne']
      rw [← div_mul_div_comm, hsq, ← Real.exp_sub]
      congr 2
      ring
    have hlog_eq : Real.log (logConcaveDensity (gaussianWFRPotential t) x /
        logConcaveDensity (quadraticInitialPotential 2) x) =
        (1 / 2) * Real.log (2 * gaussianWFRPrecision t) -
          ((gaussianWFRPrecision t - 1 / 2) / 2) * x ^ 2 := by
      rw [hratio, Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne',
        Real.log_sqrt (by positivity), Real.log_exp]
      ring
    have hlog_a_nn : 0 ≤ Real.log (2 * gaussianWFRPrecision t) :=
      Real.log_nonneg (by linarith [ha.1])
    have hlog_a_le : Real.log (2 * gaussianWFRPrecision t) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith [ha.2])
    have hpre_abs : |1 + Real.log (logConcaveDensity (gaussianWFRPotential t) x /
        logConcaveDensity (quadraticInitialPotential 2) x)| ≤ 2 * (1 + x ^ 2) := by
      rw [hlog_eq, abs_le]
      constructor <;> nlinarith [ha.1, ha.2, sq_nonneg x]
    rw [Real.norm_eq_abs, abs_mul]
    calc |1 + Real.log (logConcaveDensity (gaussianWFRPotential t) x /
            logConcaveDensity (quadraticInitialPotential 2) x)| *
          |wassersteinFlowOp (quadraticInitialPotential 2)
              (logConcaveDensity (gaussianWFRPotential t)) x +
            fisherRaoFlowOp (quadraticInitialPotential 2)
              (logConcaveDensity (gaussianWFRPotential t)) x|
        ≤ (2 * (1 + x ^ 2)) * ((3 / 2) * (1 + x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
          mul_le_mul hpre_abs (by simpa [Real.norm_eq_abs] using hdt_abs) (abs_nonneg _)
            (by positivity)
      _ = 3 * (1 + x ^ 2) ^ 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
      _ ≤ 3 * (2 * (1 + x ^ 4)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by gcongr
      _ = 6 * (1 + x ^ 4) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
      _ ≤ 8 * (1 + x ^ 4) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by gcongr; norm_num
  · have hρπ_pos : 0 < logConcaveDensity (quadraticInitialPotential 2) x := by
      rw [hρπ_eq]; positivity
    have hcancel : logConcaveDensity (quadraticInitialPotential 2) x /
        logConcaveDensity (gaussianWFRPotential t) x *
        (logConcaveDensity (gaussianWFRPotential t) x *
          ((gaussianWFRPrecision t - 1 / 2) * (2 * gaussianWFRPrecision t + 1) /
            (2 * gaussianWFRPrecision t)) *
          (gaussianWFRPrecision t * x ^ 2 - 1)) =
        logConcaveDensity (quadraticInitialPotential 2) x *
          ((gaussianWFRPrecision t - 1 / 2) * (2 * gaussianWFRPrecision t + 1) /
            (2 * gaussianWFRPrecision t)) *
          (gaussianWFRPrecision t * x ^ 2 - 1) := by
      field_simp [hρt_pos.ne']
    rw [Real.norm_eq_abs, hdt, neg_mul, abs_neg, hcancel, abs_mul, abs_mul,
      abs_of_pos hρπ_pos, abs_of_nonneg hfactor_nn]
    calc logConcaveDensity (quadraticInitialPotential 2) x *
            ((gaussianWFRPrecision t - 1 / 2) * (2 * gaussianWFRPrecision t + 1) /
              (2 * gaussianWFRPrecision t)) *
            |gaussianWFRPrecision t * x ^ 2 - 1|
        ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) * (3 / 2) * (1 + x ^ 2) :=
          mul_le_mul (mul_le_mul hρπ_le hfactor_le hfactor_nn (Real.exp_pos _).le) hquad_abs
            (abs_nonneg _) (by positivity)
      _ = (3 / 2) * (1 + x ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
      _ ≤ 8 * (1 + x ^ 4) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [hx2_le_x4, hx4]) (Real.exp_pos _).le

private lemma gaussianWFR_α_loc (t₀ : ℝ) :
    ∀ᶠ t in 𝓝[Set.Ici 0] t₀,
      ∃ L_t : ℝ, StrongLogConcaveSmoothPotential (gaussianWFRPotential t)
        (gaussianWFRPrecision t) L_t := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ha := gaussianWFRPrecision_bounds ht
  have ha_pos : 0 < gaussianWFRPrecision t := lt_trans (by norm_num) ha.1
  obtain ⟨hC2, L_t, h_hess⟩ := gaussianWFRPotential_smooth t
  refine ⟨max (gaussianWFRPrecision t) L_t, ha_pos, le_max_left _ _, hC2, ?_, fun x v ↦ ?_⟩
  · refine MeasureTheory.Measure.strongConvexOn_univ_of_fderiv2_ge hC2 fun x v ↦ ?_
    change gaussianWFRPrecision t * ‖v‖ ^ 2 ≤ hessianPotential (gaussianWFRPotential t) x v v
    have h1 : deriv (gaussianWFRPotential t) = fun y : ℝ ↦ gaussianWFRPrecision t * y := by
      ext y
      refine ((((hasDerivAt_pow 2 y).const_mul (gaussianWFRPrecision t / 2)).const_add
        (gaussianWFRShift t)).congr_deriv ?_).deriv
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have h2 : deriv (deriv (gaussianWFRPotential t)) x = gaussianWFRPrecision t := by
      rw [h1]
      exact (((hasDerivAt_id x).const_mul (gaussianWFRPrecision t)).congr_deriv (by simp)).deriv
    rw [hessianPotential_real_apply, h2]
  · exact (h_hess x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖v‖))

/-- Concrete instantiation of Eq. `(6)` (`hasDerivAt_toReal_klDiv_wfrFlow`) on the non-stationary
1D Gaussian WFR gradient flow `gaussianWFRPotential`. -/
theorem hasDerivAt_toReal_klDiv_wfrFlow_gaussian {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt
      (fun t : ℝ ↦
        (InformationTheory.klDiv
          (logConcaveMeasure (gaussianWFRPotential t))
          (logConcaveMeasure (quadraticInitialPotential 2))).toReal)
      (-relativeFisherInfo (logConcaveMeasure (gaussianWFRPotential t₀))
          (logConcaveDensity (gaussianWFRPotential t₀))
          (logConcaveDensity (quadraticInitialPotential 2)) -
        ProbabilityTheory.variance
          (fun x : ℝ ↦ Real.log (logConcaveDensity (gaussianWFRPotential t₀) x /
            logConcaveDensity (quadraticInitialPotential 2) x))
          (logConcaveMeasure (gaussianWFRPotential t₀)))
      (Set.Ici 0) t₀ := by
  obtain ⟨bound, h_b_int, h_dom⟩ := gaussianWFR_dom t₀ ht₀
  exact hasDerivAt_toReal_klDiv_wfrFlow ht₀
    (quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 2))
    (gaussianWFR_α_loc t₀) solvesWFRGradientFlowPDE_gaussian h_b_int
    (h_dom.mono fun t ht x ↦ ⟨(ht x).1, (ht x).2.1⟩)

/-- Concrete instantiation of the instantaneous Jeffreys' dissipation bound `wfr_jeffreys_deriv_le`
on `gaussianWFRPotential` with exponential rate $3 / 2 = \alpha_\pi + 1$. -/
theorem wfr_jeffreys_deriv_le_gaussian {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∃ D_J : ℝ,
      HasDerivWithinAt
        (fun t : ℝ ↦
          (InformationTheory.jeffreysDiv
            (logConcaveMeasure (gaussianWFRPotential t))
            (logConcaveMeasure (quadraticInitialPotential 2))).toReal)
        D_J (Set.Ici 0) t₀ ∧
      D_J ≤ -(3 / 2 : ℝ) *
        (InformationTheory.jeffreysDiv
          (logConcaveMeasure (gaussianWFRPotential t₀))
          (logConcaveMeasure (quadraticInitialPotential 2))).toReal := by
  obtain ⟨bound, h_b_int, h_dom⟩ := gaussianWFR_dom t₀ ht₀
  obtain ⟨D_J, hDJ_d, _, hDJ_le⟩ := wfr_jeffreys_deriv_le ht₀
    (quadraticInitialPotential_strongLogConcaveSmooth (by norm_num : (0 : ℝ) < 2))
    (gaussianWFR_α_loc t₀) solvesWFRGradientFlowPDE_gaussian h_b_int h_dom
  refine ⟨D_J, hDJ_d, ?_⟩
  have hhalf : (1 / 2 : ℝ) / 2 < gaussianWFRPrecision t₀ := by
    linarith [(gaussianWFRPrecision_bounds ht₀).1]
  have hrate : -((1 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) := by norm_num
  have hbound := hDJ_le hhalf
  rwa [hrate] at hbound

private lemma gaussianWFR_assumptions0 :
    WassersteinLogConcaveAssumptions (quadraticInitialPotential 2)
      (gaussianWFRPotential 0) (1 / 2) (1 / 2) 1 1 (1 / 2)
      (1 - (3 / 4) * (1 / 2)) (1 / 8 + 1 / 2) := by
  simpa only [gaussianWFRPotential_zero] using example_gauss_joint_assumptions.1

private lemma gaussianWFR_int :
    ∀ s : ℝ, 0 ≤ s → Integrable (fun x : ℝ ↦ Real.exp (-gaussianWFRPotential s x)) volume := by
  intro s hs
  have ha_pos : 0 < gaussianWFRPrecision s :=
    lt_trans (by norm_num) (gaussianWFRPrecision_bounds hs).1
  have hpot : gaussianWFRPotential s =
      fun x : ℝ ↦ gaussianWFRShift s + (gaussianWFRPrecision s / 2) * x ^ 2 :=
    funext (gaussianWFRPotential_def s)
  have hsc : StrongConvexOn Set.univ (gaussianWFRPrecision s) (gaussianWFRPotential s) := by
    rw [hpot]
    exact quad_add_const_strongConvexOn (by linarith)
  exact hsc.integrable_exp_neg ha_pos

private lemma gaussianWFR_grad :
    ∀ t : ℝ, 0 ≤ t → ∃ K : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ x : ℝ,
      ‖∇ (gaussianWFRPotential s) x‖ ≤ K * (1 + ‖x‖) := by
  intro t _
  refine ⟨1, fun s hs x ↦ ?_⟩
  have hgrad : ∇ (gaussianWFRPotential s) x = gaussianWFRPrecision s * x := by
    rw [gradient_real_eq_deriv]
    have hpot : gaussianWFRPotential s =
        fun y : ℝ ↦ gaussianWFRShift s + (gaussianWFRPrecision s / 2) * y ^ 2 :=
      funext (gaussianWFRPotential_def s)
    rw [hpot]
    exact ((((hasDerivAt_pow 2 x).const_mul (gaussianWFRPrecision s / 2)).const_add
      (gaussianWFRShift s)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)).deriv
  have ha := gaussianWFRPrecision_bounds hs.1
  rw [hgrad, Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs]
  have habs_a : |gaussianWFRPrecision s| ≤ 1 := abs_le.mpr ⟨by linarith, ha.2⟩
  calc |gaussianWFRPrecision s| * |x| ≤ 1 * |x| :=
        mul_le_mul_of_nonneg_right habs_a (abs_nonneg x)
    _ ≤ 1 + |x| := by linarith

/-- Concrete non-vacuous instantiation of **Proposition 1** (`jeffreysDiv_decay_wfrFlow`) on the
non-stationary 1D Gaussian WFR gradient flow, with initial Jeffreys' divergence $J(\mu_0, \pi) > 0$
and convergence rate $e^{-(3/2) t}$. -/
theorem jeffreysDiv_decay_wfrFlow_gaussian {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.jeffreysDiv
        (logConcaveMeasure (gaussianWFRPotential t))
        (logConcaveMeasure (quadraticInitialPotential 2))).toReal ≤
      (InformationTheory.jeffreysDiv
          (logConcaveMeasure (gaussianWFRPotential 0))
          (logConcaveMeasure (quadraticInitialPotential 2))).toReal *
        Real.exp (-t * (3 / 2)) ∧
      0 < (InformationTheory.jeffreysDiv
        (logConcaveMeasure (gaussianWFRPotential 0))
        (logConcaveMeasure (quadraticInitialPotential 2))).toReal := by
  have hdec := jeffreysDiv_decay_wfrFlow gaussianWFR_assumptions0 (fun hneg ↦ by norm_num at hneg)
    (fun s _ ↦ gaussianWFRPotential_smooth s) gaussianWFR_int gaussianWFR_grad
    solvesWFRGradientFlowPDE_gaussian gaussianWFR_dom ht
  rw [show -t * ((1 / 2 : ℝ) + 1) = -t * (3 / 2) by ring] at hdec
  exact ⟨hdec, jeffreysDiv_gaussian_initial_pos⟩

/-- Concrete instantiation of **Eq. (18)** (`klDiv_decay_wfrFlow`) on the non-stationary 1D
Gaussian WFR gradient flow. -/
theorem klDiv_decay_wfrFlow_gaussian {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv
        (logConcaveMeasure (gaussianWFRPotential t))
        (logConcaveMeasure (quadraticInitialPotential 2))).toReal ≤
      (InformationTheory.jeffreysDiv
          (logConcaveMeasure (gaussianWFRPotential 0))
          (logConcaveMeasure (quadraticInitialPotential 2))).toReal *
        Real.exp (-t * (3 / 2)) := by
  have hdec := klDiv_decay_wfrFlow gaussianWFR_assumptions0 (fun hneg ↦ by norm_num at hneg)
    (fun s _ ↦ gaussianWFRPotential_smooth s) gaussianWFR_int gaussianWFR_grad
    solvesWFRGradientFlowPDE_gaussian gaussianWFR_dom ht
  rwa [show -t * ((1 / 2 : ℝ) + 1) = -t * (3 / 2) by ring] at hdec

/-- Concrete instantiation of **Remark 2** (`jeffreysDiv_decay_wfrFlow_sharp`) on the
non-stationary 1D Gaussian WFR gradient flow. -/
theorem jeffreysDiv_decay_wfrFlow_sharp_gaussian {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.jeffreysDiv
        (logConcaveMeasure (gaussianWFRPotential t))
        (logConcaveMeasure (quadraticInitialPotential 2))).toReal ≤
      (InformationTheory.jeffreysDiv
          (logConcaveMeasure (gaussianWFRPotential 0))
          (logConcaveMeasure (quadraticInitialPotential 2))).toReal *
        Real.exp (-(2 * (∫ u in (0 : ℝ)..t, min (1 / 2) (gaussianWFRPrecision u)) + t)) := by
  have hdec := jeffreysDiv_decay_wfrFlow_sharp gaussianWFR_assumptions0
    (fun hneg ↦ by norm_num at hneg)
    (fun s _ ↦ gaussianWFRPotential_smooth s) gaussianWFR_int gaussianWFR_grad
    solvesWFRGradientFlowPDE_gaussian gaussianWFR_dom ht
  simp_rw [show (1 - (3 / 4 : ℝ) * (1 / 2)) = 5 / 8 by norm_num,
    show (1 / 8 : ℝ) + 1 / 2 = 5 / 8 by norm_num, ← gaussianWFRPrecision_def] at hdec
  exact hdec

end GaussianWFRConvergenceInstantiation

end Papers.arxiv_2609_18118

end

end
