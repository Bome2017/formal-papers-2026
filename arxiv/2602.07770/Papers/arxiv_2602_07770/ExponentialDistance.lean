module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.ActiveConvergence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2602_07770.Approximation
import Papers.arxiv_2602_07770.SemiconcaveRep

/-!
# Exponential Distance Function & HJB Approximation (`Section 5.1–5.2`)

Formalization in Lean with standard Lean axioms of the Exponential Distance Function example and
Hamilton–Jacobi–Bellman approximation results from Sections 5.1–5.2 (`sec:Example`,
lines 1379–1513) of *Structure Preserving Approximation of Semiconcave Functions*
(`arXiv:2602.07770v2`; Section 5.3 numerical grid metrics are in
`ExponentialDistanceMetrics.lean`):

1. **Exponential distance function & HJB equation (`Section 5.1`, `Lemma 5.1`)**:
   - Domain `expDistDomain d = (-1, 1)^d` (`isPaperDomain_expDistDomain`), smooth Gaussian basis
     functions `expDistPhi d i x = exp(-1 / 2 * ‖x ± e_i‖^2)` (`expDistPhi_contDiff`), and
     semiconcave minimum envelope `expDistEnv d` (`expDistEnv_isSemiConcaveOn`).
   - Continuous Hamiltonian `expDistH` (`expDistH_continuous`), classical PDE satisfaction
     `expDistH (∇ (expDistPhi d i) x) (expDistPhi d i x) = 0` (`expDistH_expDistPhi_eq_zero`), and
     viscosity solution property on `ℝ^d` (`expDistEnv_isViscositySol`, Lemma 5.1).
   - Non-differentiability along the diagonal `x_1 = x_2 ∈ (0, 1)` for `d = 2`
     (`expDistEnv_two_diag_active_and_not_differentiableAt`).
2. **MoreauRegMin vs. Log-Sum-Exp HJB convergence (`Section 5.2`)**:
   - Joint `C(closure Ω)` and `W^{1,1}(Ω)` convergence of `moreauRegMinApprox`
     (`tendsto_moreauRegMinApprox_c_l1`), fixed-`ε` `L^∞(Ω_δ)` gradient convergence
     (`tendsto_moreauRegMinApprox_w1inf_margin`), and fixed-`ε` `L^∞(Ω_δ)` value non-convergence
     (`not_linf_conv_moreauRegMinApprox_fixed_eps`).
   - Uniform Hamiltonian convergence on `marginActiveSet (expDistDomain d) (expDistPhi d) δ`
     (`tendsto_expDistH_moreauRegMinApprox`, and `tendsto_expDistH_gradient_moreauRegMinApprox` for
     globally differentiable approximations), `⋃_{δ > 0} Ω_δ = closure Ω`
     (`iUnion_marginActiveSet_eq_closure`), and pointwise Hamiltonian convergence on
     `closure (expDistDomain d)` (`tendsto_expDistH_moreauRegMinApprox_pointwise`,
     `tendsto_expDistH_gradient_moreauRegMinApprox_pointwise`).
   - Log-Sum-Exp non-convergence at `x = (-1 / 2, -1 / 2)` (`tendsto_logSumExpApprox_diag_neg_half`,
     `tendsto_expDistH_logSumExpApprox_diag_neg_half`), proving the exact limit
     `-1 / 2 * Real.exp (-5 / 2) < 0` and documenting the line 1511 `-1 / 2 * exp(-5)` typo.

## Main declarations

* `Papers.«arxiv-2602.07770».expDistDomain`
* `Papers.«arxiv-2602.07770».isPaperDomain_expDistDomain`
* `Papers.«arxiv-2602.07770».expDistPhi`
* `Papers.«arxiv-2602.07770».expDistEnv`
* `Papers.«arxiv-2602.07770».expDistH`
* `Papers.«arxiv-2602.07770».expDistH_continuous`
* `Papers.«arxiv-2602.07770».expDistH_expDistPhi_eq_zero`
* `Papers.«arxiv-2602.07770».expDistEnv_isViscositySol`
* `Papers.«arxiv-2602.07770».expDistEnv_two_diag_active_and_not_differentiableAt`
* `Papers.«arxiv-2602.07770».moreauRegMinApprox`
* `Papers.«arxiv-2602.07770».tendsto_moreauRegMinApprox_c_l1`
* `Papers.«arxiv-2602.07770».tendsto_moreauRegMinApprox_w1inf_margin`
* `Papers.«arxiv-2602.07770».not_linf_conv_moreauRegMinApprox_fixed_eps`
* `Papers.«arxiv-2602.07770».tendsto_expDistH_moreauRegMinApprox`
* `Papers.«arxiv-2602.07770».tendsto_expDistH_gradient_moreauRegMinApprox`
* `Papers.«arxiv-2602.07770».iUnion_marginActiveSet_eq_closure`
* `Papers.«arxiv-2602.07770».tendsto_expDistH_moreauRegMinApprox_pointwise`
* `Papers.«arxiv-2602.07770».tendsto_expDistH_gradient_moreauRegMinApprox_pointwise`
* `Papers.«arxiv-2602.07770».logSumExpApprox`
* `Papers.«arxiv-2602.07770».tendsto_expDistH_logSumExpApprox_diag_neg_half`

## Source correspondence

Corresponds to Sections 5.1–5.2 (`sec:Example`, lines 1379–1513) of
`main.tex` (`arXiv:2602.07770v2`).

## Formalization notes

* Line 1453 writes `∇ v_3(x_1, x_2) ≠ ∇ v_4(x_1, x_2)` after `φ_3(x_1, x_2) = φ_4(x_1, x_2)` for
  `x_1 = x_2 ∈ [0, 1]`; `v_d` denotes the `d`-dimensional envelope rather than the `i`-th
  component, so the intended inequality is `∇ φ_3(x_1, x_2) ≠ ∇ φ_4(x_1, x_2)` (0-based indices
  `2` and `3` around `-e_1, -e_2`, proved in `expDistEnv_two_diag_active_and_not_differentiableAt`).
* Lines 1477–1478 claim `W^{1,∞}(Ω_δ)` convergence for fixed `ε ∈ (0, δ / (2 (2d - 1)))`; gradient
  `L^∞(Ω_δ)` convergence holds (`tendsto_moreauRegMinApprox_w1inf_margin`), whereas `L^∞(Ω_δ)`
  value convergence fails by a positive `O(ε)` Moreau smoothing offset
  (`not_linf_conv_moreauRegMinApprox_fixed_eps` gives lower bound `ε > 0` for `d = 2`).
* Lines 1480 and 1483 state `H(∇ v_{d,m,ε}, v_{d,m,ε}) → 0` under `ε → 0⁺, m → ∞` via
  Remark 4.3 (line 1341), which requires the coupled decay
  `‖g''_{ε_m}‖_{L^∞(ℝ)} E₀(m) = E₀(m) / ε_m → 0` (`tendsto_expDistH_moreauRegMinApprox`,
  `tendsto_expDistH_moreauRegMinApprox_pointwise`).
* Line 1511 writes `lim_{m → ∞} H(∇ ṽ_{d,m,ε_m}(x), ṽ_{d,m,ε_m}(x)) = -1 / 2 * exp(-5)` at
  `x = (-1 / 2, -1 / 2)`: since `v_d(x) = exp(-5 / 4)` and `∇ ṽ → (exp(-5 / 4), exp(-5 / 4))`,
  `H((exp(-5 / 4), exp(-5 / 4)), exp(-5 / 4)) = -1 / 2 * exp(-5 / 2)`
  (`tendsto_expDistH_logSumExpApprox_diag_neg_half`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Section 5.1: Exponential distance function and Hamilton–Jacobi–Bellman equation -/

section ExponentialDistanceDef

/-- Open hypercube domain `Ω = (-1, 1)^d` from Section 5.1 (line 1391). -/
def expDistDomain (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Ioo (-1 : ℝ) 1}

/-- For every `d : ℕ`, `expDistDomain d = (-1, 1)^d` is an admissible domain
(`IsPaperDomain`). -/
theorem isPaperDomain_expDistDomain {d : ℕ} : IsPaperDomain (expDistDomain d) := by
  refine ⟨?_, ?_, ?_, ⟨0, fun i ↦ by simp⟩⟩
  · have heq : expDistDomain d =
        ⋂ i : Fin d, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ⁻¹'
          Ioo (-1 : ℝ) 1 := by
      ext x; simp [expDistDomain]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt d, fun x hx ↦ ?_⟩
    have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_abs]
              have hxi := hx i
              nlinarith [hxi.1, hxi.2]
        _ = (d : ℝ) := by simp
    exact Real.le_sqrt_of_sq_le hsq
  · intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hxi := hx i
    have hyi := hy i
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hyi
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp only [zero_mul, add_zero] at hab ⊢; rw [hab, one_mul]; exact hxi
      · constructor <;> nlinarith [hxi.1, hxi.2, hyi.1, hyi.2]

/-- Signed canonical basis centers `±e_i` for `i ∈ Fin (2 * d)`: `+e_i` for `i < d` and
`-e_{i - d}` for `d ≤ i`. -/
def expDistBasisVec (d : ℕ) (i : Fin (2 * d)) : EuclideanSpace ℝ (Fin d) :=
  if h : i.1 < d then
    EuclideanSpace.single ⟨i.1, h⟩ (1 : ℝ)
  else
    -EuclideanSpace.single ⟨i.1 - d, by omega⟩ (1 : ℝ)

/-- Definitional unfolding of `expDistBasisVec`. -/
theorem expDistBasisVec_def (d : ℕ) (i : Fin (2 * d)) :
    expDistBasisVec d i =
      if h : i.1 < d then EuclideanSpace.single ⟨i.1, h⟩ (1 : ℝ)
      else -EuclideanSpace.single ⟨i.1 - d, by omega⟩ (1 : ℝ) := rfl

/-- Smooth component functions `φ_i(x) = exp(-1 / 2 * ‖x - c_i‖^2)` (`i = 1, …, 2d`) from
Section 5.1 (`(5.2)`, lines 1392–1396). -/
def expDistPhi (d : ℕ) (i : Fin (2 * d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-1 / 2 * ‖x - expDistBasisVec d i‖ ^ 2)

/-- Definitional unfolding of `expDistPhi`. -/
theorem expDistPhi_def (d : ℕ) (i : Fin (2 * d)) (x : EuclideanSpace ℝ (Fin d)) :
    expDistPhi d i x = Real.exp (-1 / 2 * ‖x - expDistBasisVec d i‖ ^ 2) := rfl

/-- Each component `expDistPhi d i` is smooth (`C^∞`) on `ℝ^d`. -/
theorem expDistPhi_contDiff (d : ℕ) (i : Fin (2 * d)) : ContDiff ℝ ⊤ (expDistPhi d i) := by
  have hnorm_sq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖x - expDistBasisVec d i‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - expDistBasisVec d i‖ ^ 2) =
        fun x ↦ ∑ j : Fin d,
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x -
            (expDistBasisVec d i).ofLp j) ^ 2 := by
      ext x
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    refine ContDiff.sum fun j _ ↦ ?_
    exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.sub
      contDiff_const).pow 2
  exact Real.contDiff_exp.comp (contDiff_const.mul hnorm_sq)

/-- Exact gradient of `expDistPhi d i`: `∇ φ_i(x) = -φ_i(x) • (x - c_i)`. -/
theorem gradient_expDistPhi (d : ℕ) (i : Fin (2 * d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (expDistPhi d i) x = -expDistPhi d i x • (x - expDistBasisVec d i) := by
  set c := expDistBasisVec d i
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - c)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2) =
        fun y ↦ ∑ j : Fin d,
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y - c.ofLp j) ^ 2 := by
      ext y
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    have hterm : ∀ j : Fin d, HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y - c.ofLp j) ^ 2)
        ((2 * (x.ofLp j - c.ofLp j)) •
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
      intro j
      have hp : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y - c.ofLp j)
          (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.sub_const _
      simpa [mul_assoc] using (hp.pow 2)
    refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
    ext w
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sub_eq_add_neg]; ring
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -1 / 2 * ‖y - c‖ ^ 2)
      (-innerSL ℝ (x - c)) x := by
    refine (hsq.const_mul (-1 / 2 : ℝ)).congr_fderiv ?_
    ext w; simp [innerSL_apply_apply]; ring
  have hexp : HasFDerivAt (expDistPhi d i)
      (expDistPhi d i x • (-innerSL ℝ (x - c))) x :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt x harg
  rw [gradient, hexp.fderiv, smul_neg, map_neg, map_smul, neg_smul]
  have hdual : innerSL ℝ (x - c) = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x - c) :=
    ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual, LinearIsometryEquiv.symm_apply_apply]

/-- Exponential distance envelope `v_d(x) = min_{i ∈ Fin (2 * d)} φ_i(x)` (`(5.1)`, line 1389). -/
def expDistEnv (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  minEnvelope (expDistPhi d)

/-- Definitional unfolding of `expDistEnv`. -/
theorem expDistEnv_def (d : ℕ) : expDistEnv d = minEnvelope (expDistPhi d) := rfl

/-- `expDistEnv d` is semiconcave on `expDistDomain d` for every `d ≥ 1`. -/
theorem expDistEnv_isSemiConcaveOn {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, TauCeti.IsSemiConcaveOn C (expDistDomain d) (expDistEnv d) := by
  obtain ⟨_, C, _, _, hsc⟩ := exists_lip_isSemiConcaveOn_minEnvelope
    (isPaperDomain_expDistDomain (d := d)) (by omega : 1 ≤ 2 * d)
    (fun i ↦ ((expDistPhi_contDiff d i).of_le le_top).contDiffOn)
  exact ⟨C, hsc⟩

/-- Hamiltonian `H(p, a) = ‖p‖^2 + 2 log(|a|) a^2` for `a ≠ 0` and `‖p‖^2` for `a = 0`
(lines 1403–1407). -/
def expDistH {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (a : ℝ) : ℝ :=
  if a = 0 then ‖p‖ ^ 2 else ‖p‖ ^ 2 + 2 * Real.log |a| * a ^ 2

/-- Definitional unfolding of `expDistH`. -/
theorem expDistH_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    expDistH p a = if a = 0 then ‖p‖ ^ 2 else ‖p‖ ^ 2 + 2 * Real.log |a| * a ^ 2 := rfl

/-- `expDistH` is jointly continuous on `ℝ^d × ℝ`. -/
theorem expDistH_continuous {d : ℕ} :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ expDistH q.1 q.2) := by
  have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖q.1‖ ^ 2) :=
    (continuous_norm.comp continuous_fst).pow 2
  have h2 : Continuous (fun a : ℝ ↦ if a = 0 then (0 : ℝ) else 2 * Real.log |a| * a ^ 2) := by
    refine continuous_iff_continuousAt.2 fun a₀ ↦ ?_
    rcases eq_or_ne a₀ 0 with rfl | ha₀
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / 4), lt_min zero_lt_one (by positivity), fun a ha ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at ha
      rw [Real.dist_eq, ite_eq_left rfl, sub_zero]
      rcases eq_or_ne a 0 with rfl | ha_ne
      · simp [hε]
      · rw [ite_eq_right (fun h ↦ absurd h ha_ne)]
        have ha_pos : 0 < |a| := abs_pos.2 ha_ne
        have ha_le1 : |a| ≤ 1 := (ha.trans_le (min_le_left _ _)).le
        have ha_lt : |a| < ε / 4 := ha.trans_le (min_le_right _ _)
        have hlog_bd : |Real.log (|a|)| ≤ |a|⁻¹ + |a| := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have h := Real.log_le_sub_one_of_pos (inv_pos.2 ha_pos)
            rw [Real.log_inv] at h; linarith
          · have h := Real.log_le_sub_one_of_pos ha_pos
            have hinv : 0 ≤ |a|⁻¹ := inv_nonneg.2 ha_pos.le
            linarith
        have hsq_le : |a| ^ 3 ≤ |a| := by nlinarith [sq_nonneg |a|]
        calc |2 * Real.log (|a|) * a ^ 2|
            = 2 * (|Real.log (|a|)| * |a| ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, sq_abs, abs_sq, mul_assoc]
          _ ≤ 2 * ((|a|⁻¹ + |a|) * |a| ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hlog_bd (sq_nonneg _)) zero_le_two
          _ = 2 * (|a| + |a| ^ 3) := by field_simp [ha_pos.ne']
          _ ≤ 2 * (|a| + |a|) := by linarith
          _ = 4 * |a| := by ring
          _ < 4 * (ε / 4) := mul_lt_mul_of_pos_left ha_lt (by norm_num)
          _ = ε := by ring
    · have hcont_away : ContinuousAt (fun a : ℝ ↦ 2 * Real.log (|a|) * a ^ 2) a₀ :=
        (continuousAt_const.mul
          ((Real.continuousAt_log (abs_ne_zero.2 ha₀)).comp continuous_abs.continuousAt)).mul
          (continuous_pow 2).continuousAt
      have hev : (fun a : ℝ ↦ if a = 0 then (0 : ℝ) else 2 * Real.log (|a|) * a ^ 2) =ᶠ[𝓝 a₀]
          fun a ↦ 2 * Real.log (|a|) * a ^ 2 :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds ha₀) fun a ha ↦
          ite_eq_right (fun h ↦ absurd h ha)
      exact hcont_away.congr_of_eventuallyEq hev
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ expDistH q.1 q.2) =
      fun q ↦ ‖q.1‖ ^ 2 + if q.2 = 0 then (0 : ℝ) else 2 * Real.log |q.2| * q.2 ^ 2 := by
    ext ⟨p, a⟩; dsimp [expDistH]; split_ifs <;> ring
  rw [heq]
  exact h1.add (h2.comp continuous_snd)

/-- **Lemma 5.1 (`lemma:ExpDist:HJB`, part 1)**: each component `φ_i` solves
`H(∇ φ_i(x), φ_i(x)) = 0` classically at every `x ∈ ℝ^d`. -/
theorem expDistH_expDistPhi_eq_zero (d : ℕ) (i : Fin (2 * d)) (x : EuclideanSpace ℝ (Fin d)) :
    expDistH (∇ (expDistPhi d i) x) (expDistPhi d i x) = 0 := by
  have hpos : expDistPhi d i x ≠ 0 := Real.exp_ne_zero _
  rw [expDistH, gradient_expDistPhi, norm_smul, norm_neg]
  split_ifs
  · contradiction
  · dsimp only [expDistPhi]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos (Real.exp_pos _), mul_pow, Real.log_exp]
    ring

private lemma isPaperDomain_ball_at {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsPaperDomain (ball x r) :=
  ⟨isOpen_ball, isBounded_ball, convex_ball x r, ⟨x, mem_ball_self hr⟩⟩

/-- **Lemma 5.1 (`lemma:ExpDist:HJB`, part 2)**: for every `d ≥ 1`, `v_d = expDistEnv d` is a
viscosity solution of `H(∇ v_d(x), v_d(x)) = 0` on all of `ℝ^d`. -/
theorem expDistEnv_isViscositySol {d : ℕ} (hd : 1 ≤ d) :
    IsViscosityFirstOrderHJSolOn Set.univ (expDistH (d := d)) (expDistEnv d) := by
  have hn : 1 ≤ 2 * d := by omega
  have hnpos : 0 < 2 * d := by omega
  rw [isViscosityFirstOrderHJSolOn_iff, isViscosityFirstOrderSolOn_iff]
  refine ⟨fun x _ ψ hψ htouch ↦ ?_, fun x _ ψ hψ htouch ↦ ?_⟩
  · let B : Set (EuclideanSpace ℝ (Fin d)) := ball x 1
    have hB : IsPaperDomain B := isPaperDomain_ball_at x zero_lt_one
    obtain ⟨L, C, _, hv_lip, hv_sc⟩ := exists_lip_isSemiConcaveOn_minEnvelope hB
      hn (fun i ↦ ((expDistPhi_contDiff d i).of_le le_top).contDiffOn)
    have hup : ∇ ψ x ∈ upperDiff (expDistEnv d) x := by
      rw [mem_upperDiff_iff]
      intro η hη
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1
        ((hasGradientAt_iff_isLittleO.1 (hψ.differentiableAt one_ne_zero).hasGradientAt).bound hη)
      obtain ⟨_, heq_above, htouch_above⟩ := TauCeti.PDE.touchesFromAboveOn_iff.1 htouch
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.1 htouch_above
      refine Metric.mem_nhdsWithin_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y ⟨hy, _⟩ ↦ ?_⟩
      have hy₁ : y ∈ ball x r₁ := ball_subset_ball (min_le_left _ _) hy
      have hy₂ : y ∈ ball x r₂ := ball_subset_ball (min_le_right _ _) hy
      have h1 : |ψ y - ψ x - ⟪∇ ψ x, y - x⟫_ℝ| ≤ η * ‖y - x‖ := by
        simpa [Real.norm_eq_abs] using hball₁ hy₁
      have h2 : expDistEnv d y ≤ ψ y := by simpa using hball₂ ⟨hy₂, Set.mem_univ y⟩
      calc expDistEnv d y - expDistEnv d x - ⟪∇ ψ x, y - x⟫_ℝ
          ≤ ψ y - ψ x - ⟪∇ ψ x, y - x⟫_ℝ := by
            rw [heq_above]
            exact sub_le_sub_right (sub_le_sub_right h2 _) _
        _ ≤ η * ‖y - x‖ := (abs_le.1 h1).2
    change ∇ ψ x ∈ upperDiff (minEnvelope (expDistPhi d)) x at hup
    rw [upperDiff_eq_convexHull_reachableGradient hB (hv_lip.mono subset_closure) hv_sc
      (mem_ball_self zero_lt_one)] at hup
    have hv_cont_x : ContinuousAt (expDistEnv d) x :=
      hv_lip.continuousOn.continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) subset_closure)
    have hconv : ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin d) ↦
        expDistH p (expDistEnv d x)) := by
      set c := if expDistEnv d x = 0 then (0 : ℝ) else
        2 * Real.log |expDistEnv d x| * (expDistEnv d x) ^ 2
      have heq : (fun p : EuclideanSpace ℝ (Fin d) ↦ expDistH p (expDistEnv d x)) =
          fun p ↦ ‖p‖ ^ 2 + c := by
        ext p; dsimp [expDistH, c]; split_ifs <;> ring
      rw [heq]
      exact (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).add_const c
    refine convexHull_min (fun q hq ↦ ?_) (by simpa using hconv.convex_le 0) hup
    obtain ⟨xs, hxs, hxlim, hglim⟩ := mem_reachableGradient_iff.1 hq
    have hzero_seq : ∀ k : ℕ, expDistH (∇ (expDistEnv d) (xs k)) (expDistEnv d (xs k)) = 0 := by
      intro k
      let ik : Fin (2 * d) :=
        maxActiveIndex hnpos (WithLp.toLp 2 fun j ↦ expDistPhi d j (xs k))
      have hmin_eq : expDistEnv d (xs k) = expDistPhi d ik (xs k) := by
        simpa [expDistEnv, minEnvelope_def] using
          (mem_activeIndices_iff _ ik).1 (maxActiveIndex_mem hnpos _)
      have hloc : IsLocalMin (fun y ↦ expDistPhi d ik y - expDistEnv d y) (xs k) := by
        refine Filter.Eventually.of_forall fun y ↦ ?_
        dsimp only
        rw [hmin_eq, sub_self, sub_nonneg]
        exact minEnvelope_le (expDistPhi d) y ik
      have hfd_eq : fderiv ℝ (expDistPhi d ik) (xs k) = fderiv ℝ (expDistEnv d) (xs k) :=
        sub_eq_zero.1 <| by
          change fderiv ℝ (expDistPhi d ik) (xs k) -
            fderiv ℝ (minEnvelope (expDistPhi d)) (xs k) = 0
          rw [← fderiv_sub ((expDistPhi_contDiff d ik).differentiable (by simp) (xs k)) (hxs k).2]
          exact hloc.fderiv_eq_zero
      have hgrad_eq : ∇ (expDistEnv d) (xs k) = ∇ (expDistPhi d ik) (xs k) := by
        rw [gradient, gradient, hfd_eq]
      rw [hgrad_eq, hmin_eq, expDistH_expDistPhi_eq_zero]
    have hpair : Tendsto (fun k ↦ (∇ (expDistEnv d) (xs k), expDistEnv d (xs k))) atTop
        (𝓝 (q, expDistEnv d x)) := by
      rw [nhds_prod_eq]
      exact hglim.prodMk (hv_cont_x.tendsto.comp hxlim)
    have hlim := (expDistH_continuous.tendsto (q, expDistEnv d x)).comp hpair
    exact le_of_eq (tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hzero_seq k).symm))
  · let i₀ : Fin (2 * d) := maxActiveIndex hnpos (WithLp.toLp 2 fun j ↦ expDistPhi d j x)
    have hmin_eq : expDistEnv d x = expDistPhi d i₀ x := by
      simpa [expDistEnv, minEnvelope_def] using
        (mem_activeIndices_iff _ i₀).1 (maxActiveIndex_mem hnpos _)
    obtain ⟨_, heq_x, htouch_ev⟩ := TauCeti.PDE.touchesFromBelowOn_iff.1 htouch
    rw [nhdsWithin_univ] at htouch_ev
    have hloc : IsLocalMin (fun y ↦ expDistPhi d i₀ y - ψ y) x := by
      filter_upwards [htouch_ev] with y hy
      rw [← hmin_eq, heq_x, sub_self, sub_nonneg]
      exact hy.trans (minEnvelope_le (expDistPhi d) y i₀)
    have hfd_eq : fderiv ℝ (expDistPhi d i₀) x = fderiv ℝ ψ x :=
      sub_eq_zero.1 <| by
        rw [← fderiv_sub ((expDistPhi_contDiff d i₀).differentiable (by simp) x)
          (hψ.differentiableAt one_ne_zero)]
        exact hloc.fderiv_eq_zero
    have hgrad_eq : ∇ ψ x = ∇ (expDistPhi d i₀) x := by
      rw [gradient, gradient, hfd_eq]
    rw [hgrad_eq, hmin_eq, expDistH_expDistPhi_eq_zero]

/-- **Section 5.1 diagonal non-differentiability (line 1453, with `∇ φ` for `∇ v`)**: for `d = 2`
and any `t ∈ (0, 1)`, along the diagonal point `x = (t, t) ∈ expDistDomain 2`, the active indices
are `{2, 3}` (1-based `φ_3, φ_4` centered at `-e_1, -e_2`), `∇ (expDistPhi 2 2) x ≠
∇ (expDistPhi 2 3) x`, and `expDistEnv 2` is not differentiable at `x`. -/
theorem expDistEnv_two_diag_active_and_not_differentiableAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t]
    x ∈ expDistDomain 2 ∧
      (2 : Fin 4) ∈ activeIndices (WithLp.toLp 2 fun k ↦ expDistPhi 2 k x) ∧
      (3 : Fin 4) ∈ activeIndices (WithLp.toLp 2 fun k ↦ expDistPhi 2 k x) ∧
      ∇ (expDistPhi 2 2) x ≠ ∇ (expDistPhi 2 3) x ∧
      ¬ DifferentiableAt ℝ (expDistEnv 2) x := by
  intro x
  have hxΩ : x ∈ expDistDomain 2 := by
    intro i
    rcases i with ⟨_ | _ | i, hi⟩
    · simp [x]; constructor <;> linarith [ht.1, ht.2]
    · simp [x]; constructor <;> linarith [ht.1, ht.2]
    · omega
  have hnorm0 : ‖x - expDistBasisVec 2 0‖ ^ 2 = (t - 1) ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x, expDistBasisVec, Real.norm_eq_abs, sq_abs]
  have hnorm1 : ‖x - expDistBasisVec 2 1‖ ^ 2 = t ^ 2 + (t - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x, expDistBasisVec, Real.norm_eq_abs, sq_abs]
  have hnorm2 : ‖x - expDistBasisVec 2 2‖ ^ 2 = (t + 1) ^ 2 + t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x, expDistBasisVec, Real.norm_eq_abs, sq_abs, sub_eq_add_neg]
  have hnorm3 : ‖x - expDistBasisVec 2 3‖ ^ 2 = t ^ 2 + (t + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x, expDistBasisVec, Real.norm_eq_abs, sq_abs, sub_eq_add_neg]
  have hφ23 : expDistPhi 2 2 x = expDistPhi 2 3 x := by
    simp only [expDistPhi, hnorm2, hnorm3]; ring_nf
  have hφ20 : expDistPhi 2 2 x ≤ expDistPhi 2 0 x := by
    simp only [expDistPhi, hnorm2, hnorm0]
    refine Real.exp_le_exp.2 ?_
    have hdiff : -1 / 2 * ((t - 1) ^ 2 + t ^ 2) - (-1 / 2 * ((t + 1) ^ 2 + t ^ 2)) = 2 * t := by
      ring
    linarith [ht.1]
  have hφ21 : expDistPhi 2 2 x ≤ expDistPhi 2 1 x := by
    simp only [expDistPhi, hnorm2, hnorm1]
    refine Real.exp_le_exp.2 ?_
    have hdiff : -1 / 2 * (t ^ 2 + (t - 1) ^ 2) - (-1 / 2 * ((t + 1) ^ 2 + t ^ 2)) = 2 * t := by
      ring
    linarith [ht.1]
  have hv_eq2 : expDistEnv 2 x = expDistPhi 2 2 x := by
    refine le_antisymm (minEnvelope_le (expDistPhi 2) x 2)
      (le_minEnvelope (by norm_num) fun i ↦ ?_)
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩
    · exact hφ20
    · exact hφ21
    · exact le_rfl
    · exact hφ23.le
    · omega
  have ha2 : (2 : Fin 4) ∈ activeIndices (WithLp.toLp 2 fun k ↦ expDistPhi 2 k x) :=
    (mem_activeIndices_iff _ 2).2 hv_eq2
  have ha3 : (3 : Fin 4) ∈ activeIndices (WithLp.toLp 2 fun k ↦ expDistPhi 2 k x) :=
    (mem_activeIndices_iff _ 3).2 (hv_eq2.trans hφ23)
  have hgrad_ne : ∇ (expDistPhi 2 2) x ≠ ∇ (expDistPhi 2 3) x := by
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    rw [gradient_expDistPhi, gradient_expDistPhi] at hc
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, x, expDistBasisVec,
      Matrix.cons_val_zero] at hc
    norm_num [PiLp.single_apply] at hc
    have hpos : 0 < expDistPhi 2 2 x := Real.exp_pos _
    rw [← hφ23] at hc
    nlinarith
  refine ⟨hxΩ, ha2, ha3, hgrad_ne, fun hdiff ↦ hgrad_ne ?_⟩
  have hmin_le : ∀ i : Fin 4, expDistEnv 2 x = expDistPhi 2 i x →
      ∇ (expDistPhi 2 i) x = ∇ (expDistEnv 2) x := fun i hi ↦ by
    have hloc : IsLocalMin (fun y ↦ expDistPhi 2 i y - expDistEnv 2 y) x :=
      Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [← hi, sub_self, sub_nonneg]; exact minEnvelope_le (expDistPhi 2) y i
    have hfd := sub_eq_zero.1 <| by
      rw [← fderiv_sub ((expDistPhi_contDiff 2 i).differentiable (by simp) x) hdiff]
      exact hloc.fderiv_eq_zero
    rw [gradient, gradient, hfd]
  rw [hmin_le 2 hv_eq2, hmin_le 3 (hv_eq2.trans hφ23)]

end ExponentialDistanceDef

/-! ### Section 5.2: MoreauRegMin vs. Log-Sum-Exp HJB convergence -/

section MoreauVsLogSumExp

/-- Moreau-regularized minimum approximation `v_{d,m,ε}(θ)` from Section 5.2 (line 1472). -/
def moreauRegMinApprox {d : ℕ} (S : ℕ → ParamSetting d (expDistDomain d))
    (m : ℕ) (ε : ℝ) (θ : Fin (2 * d) → (S m).Θ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  paramApprox (S m) (moreauPosPart ε) (2 * d) θ

/-- Definitional unfolding of `moreauRegMinApprox`. -/
theorem moreauRegMinApprox_def {d : ℕ} (S : ℕ → ParamSetting d (expDistDomain d))
    (m : ℕ) (ε : ℝ) (θ : Fin (2 * d) → (S m).Θ) :
    moreauRegMinApprox S m ε θ = paramApprox (S m) (moreauPosPart ε) (2 * d) θ := rfl

/-- **Section 5.2 (line 1476)**: along any parameter sequence `θ_m` with `(S m).ξ (θ_m i) → φ_i` in
`C²(closure Ω)` and `ε_m → 0⁺`, `moreauRegMinApprox` converges to `expDistEnv d` in
`C(closure Ω) + W^{1,1}(Ω)`. -/
theorem tendsto_moreauRegMinApprox_c_l1 {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ParamSetting d (expDistDomain d))
    (θ : ∀ m : ℕ, Fin (2 * d) → (S m).Θ)
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ (S m).ξ (θ m i) x)
      (expDistPhi d i) atTop (closure (expDistDomain d)))
    {L C : ℝ}
    (hL_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin (2 * d), ⨆ x : ↥(closure (expDistDomain d)),
        ‖fderivWithin ℝ ((S m).ξ (θ m i)) (closure (expDistDomain d)) x.1‖))
    (hL_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin (2 * d), ⨆ x : ↥(closure (expDistDomain d)),
        ‖fderivWithin ℝ ((S m).ξ (θ m i)) (closure (expDistDomain d)) x.1‖)
      atTop ≤ L)
    (hC_bdd : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ ⨆ i : Fin (2 * d), ⨆ x : ↥(closure (expDistDomain d)),
        ‖iteratedFDerivWithin ℝ 2 ((S m).ξ (θ m i)) (closure (expDistDomain d)) x.1‖))
    (hC_lim : Filter.limsup
      (fun m ↦ ⨆ i : Fin (2 * d), ⨆ x : ↥(closure (expDistDomain d)),
        ‖iteratedFDerivWithin ℝ 2 ((S m).ξ (θ m i)) (closure (expDistDomain d)) x.1‖)
      atTop ≤ C)
    {ε_seq : ℕ → ℝ} (hε_tendsto : Tendsto ε_seq atTop (𝓝[>] 0)) :
    Tendsto (fun m ↦
      sSup ((fun x ↦ |moreauRegMinApprox S m (ε_seq m) (θ m) x - expDistEnv d x|) ''
        closure (expDistDomain d)) +
      (eLpNorm (fun x ↦ ∇ (moreauRegMinApprox S m (ε_seq m) (θ m)) x - ∇ (expDistEnv d) x)
        1 (volume.restrict (expDistDomain d))).toReal)
      atTop (𝓝 0) := by
  have hΩ := isPaperDomain_expDistDomain (d := d)
  have hn : 1 ≤ 2 * d := by omega
  have hpair : Tendsto (fun m ↦ (m, ε_seq m)) atTop (atTop ×ˢ 𝓝[>] 0) :=
    tendsto_id.prodMk hε_tendsto
  have hunif_env : TendstoUniformlyOn
      (fun m x ↦ moreauRegMinApprox S m (ε_seq m) (θ m) x)
      (expDistEnv d) atTop (closure (expDistDomain d)) := by
    have hunif_raw := tendsto_smoothMinEnvelope_joint hn hunif
      (fun ε hε ↦ isPositivePartReg_moreauPosPart hε)
    rw [Metric.tendstoUniformlyOn_iff] at hunif_raw ⊢
    exact fun η hη ↦ hpair.eventually (hunif_raw η hη)
  have hsup : Tendsto (fun m ↦
      sSup ((fun x ↦ |moreauRegMinApprox S m (ε_seq m) (θ m) x - expDistEnv d x|) ''
        closure (expDistDomain d))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hunif_env) (η / 2) (half_pos hη)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · have hle : sSup ((fun x ↦ |moreauRegMinApprox S m (ε_seq m) (θ m) x - expDistEnv d x|) ''
          closure (expDistDomain d)) ≤ η / 2 := by
        refine csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hmx := hm x hx
        rw [Real.dist_eq, abs_sub_comm] at hmx
        exact hmx.le
      linarith
    · exact Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  have hp1_ne_top : (1 : ℝ≥0∞) ≠ ⊤ := by simp
  have hjoint := tendsto_eLpNorm_gradient_smoothMinEnvelope_joint (p := 1) hΩ hn le_rfl hp1_ne_top
    (fun m i ↦ (S m).contDiffOn_two (θ m i)) hunif hL_bdd hL_lim hC_bdd hC_lim
    (fun ε hε ↦ isPositivePartReg_moreauPosPart hε)
  have hl1_enn : Tendsto (fun m ↦
      eLpNorm (fun x ↦ ∇ (moreauRegMinApprox S m (ε_seq m) (θ m)) x - ∇ (expDistEnv d) x)
        1 (volume.restrict (expDistDomain d))) atTop (𝓝 0) :=
    (hjoint.comp hpair).congr fun m ↦ rfl
  have hl1 : Tendsto (fun m ↦
      (eLpNorm (fun x ↦ ∇ (moreauRegMinApprox S m (ε_seq m) (θ m)) x - ∇ (expDistEnv d) x)
        1 (volume.restrict (expDistDomain d))).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hl1_enn
  simpa only [add_zero] using hsup.add hl1

/-- **Section 5.2 (lines 1477–1478, gradient `L^∞(Ω_δ)` convergence)**: for fixed `δ > 0` and
`ε ∈ (0, δ / (2 * (2d - 1)))`, `∇ (moreauRegMinApprox S m ε (θ m)) → ∇ (expDistEnv d)` in
`L^∞(Ω_δ)` (`ℝ≥0∞`) as `m → ∞` (while value convergence fails for fixed `ε > 0`; see
`not_linf_conv_moreauRegMinApprox_fixed_eps`). -/
theorem tendsto_moreauRegMinApprox_w1inf_margin {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ParamSetting d (expDistDomain d))
    (θ : ∀ m : ℕ, Fin (2 * d) → (S m).Θ)
    {E₀ E₁ : ℕ → ℝ}
    (hE₀ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      |expDistPhi d i x - (S m).ξ (θ m i) x| ≤ E₀ m)
    (hE₁ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      ‖fderivWithin ℝ (expDistPhi d i) (closure (expDistDomain d)) x -
        fderivWithin ℝ ((S m).ξ (θ m i)) (closure (expDistDomain d)) x‖ ≤ E₁ m)
    (hE₀_lim : Tendsto E₀ atTop (𝓝 0)) (hE₁_lim : Tendsto E₁ atTop (𝓝 0))
    {δ ε : ℝ} (hε : 0 < ε) (hε_le : ((2 * d : ℕ) - 1) * ε ≤ δ / 2) :
    Tendsto (fun m ↦
      eLpNorm (fun x ↦ ∇ (moreauRegMinApprox S m ε (θ m)) x - ∇ (expDistEnv d) x) ⊤
        (volume.restrict (marginActiveSet (expDistDomain d) (expDistPhi d) δ)))
      atTop (𝓝 0) := by
  have hcomm : (fun m ↦
      eLpNorm (fun x ↦ ∇ (moreauRegMinApprox S m ε (θ m)) x - ∇ (expDistEnv d) x) ⊤
        (volume.restrict (marginActiveSet (expDistDomain d) (expDistPhi d) δ))) =
      fun m ↦ eLpNorm (fun x ↦ ∇ (minEnvelope (expDistPhi d)) x -
        ∇ (smoothMinEnvelope (moreauPosPart ε) (fun i ↦ (S m).ξ (θ m i))) x) ⊤
        (volume.restrict (marginActiveSet (expDistDomain d) (expDistPhi d) δ)) := by
    ext m
    dsimp only [moreauRegMinApprox, expDistEnv]
    have hpa : paramApprox (S m) (moreauPosPart ε) (2 * d) (θ m) =
        smoothMinEnvelope (moreauPosPart ε) (fun i ↦ (S m).ξ (θ m i)) :=
      funext (paramApprox_def (S m) (moreauPosPart ε) (2 * d) (θ m))
    rw [hpa]
    exact eLpNorm_sub_comm _ _ _ _
  rw [hcomm]
  exact @tendsto_eLpNorm_top_gradient_moreau_of_eps_le d (2 * d)
    (expDistDomain d) (isPaperDomain_expDistDomain (d := d)) (by omega)
    (expDistPhi d) (fun m i ↦ (S m).ξ (θ m i))
    (fun i ↦ ((expDistPhi_contDiff d i).contDiffOn).of_le (by norm_num))
    (fun m i ↦ ((S m).contDiffOn_two (θ m i)).of_le (by norm_num))
    E₀ E₁ hE₀ hE₁ hE₀_lim hE₁_lim ε δ hε hε_le

private lemma expDistPhi_neg_half_ball_gap {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ball (WithLp.toLp 2 ![-1 / 2, (0 : ℝ)]) (1 / 16)) :
    x ∈ expDistDomain 2 ∧
      ∀ j : Fin 4, j ≠ 0 → expDistPhi 2 0 x + 1 / 16 < expDistPhi 2 j x := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, (0 : ℝ)]
  have hdist : ‖x - x₀‖ < 1 / 16 := by simpa [mem_ball, dist_eq_norm] using hx
  have h0_abs : |x.ofLp 0 - (-1 / 2)| < 1 / 16 := by
    have h := (PiLp.norm_apply_le (x - x₀) (0 : Fin 2)).trans_lt hdist
    simpa [x₀, Real.norm_eq_abs] using h
  have h1_abs : |x.ofLp 1| < 1 / 16 := by
    have h := (PiLp.norm_apply_le (x - x₀) (1 : Fin 2)).trans_lt hdist
    simpa [x₀, Real.norm_eq_abs] using h
  have hx0_lo : -9 / 16 < x.ofLp 0 := by linarith [(abs_lt.1 h0_abs).1]
  have hx0_hi : x.ofLp 0 < -7 / 16 := by linarith [(abs_lt.1 h0_abs).2]
  have hx1_lo : -1 / 16 < x.ofLp 1 := by linarith [(abs_lt.1 h1_abs).1]
  have hx1_hi : x.ofLp 1 < 1 / 16 := by linarith [(abs_lt.1 h1_abs).2]
  have hxΩ : x ∈ expDistDomain 2 := fun i ↦ by
    fin_cases i
    · change x.ofLp 0 ∈ Ioo (-1 : ℝ) 1; constructor <;> linarith
    · change x.ofLp 1 ∈ Ioo (-1 : ℝ) 1; constructor <;> linarith
  have hφ0_lt : expDistPhi 2 0 x < Real.exp (-1) := by
    dsimp only [expDistPhi]
    refine Real.exp_lt_exp.2 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [expDistBasisVec, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 1)]
  have hexp_gap : 1 / 16 < Real.exp (-3 / 4) - Real.exp (-1) := by
    have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
    have h2 : (1 / 4 : ℝ) < Real.exp (-1) := by
      rw [show (-1 : ℝ) = -(1 / 2) + -(1 / 2) by norm_num, Real.exp_add]
      nlinarith
    have h3 : (1 / 4 : ℝ) < Real.exp (1 / 4) - 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
    have hprod : Real.exp (-3 / 4) - Real.exp (-1) = Real.exp (-1) * (Real.exp (1 / 4) - 1) := by
      rw [mul_sub, ← Real.exp_add, mul_one]; norm_num
    rw [hprod]; nlinarith
  refine ⟨hxΩ, fun j hj ↦ ?_⟩
  have hgt : Real.exp (-3 / 4) ≤ expDistPhi 2 j x := by
    dsimp only [expDistPhi]
    refine Real.exp_le_exp.2 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases j
    · contradiction
    · simp [expDistBasisVec, Real.norm_eq_abs, sq_abs]; nlinarith
    · simp [expDistBasisVec, Real.norm_eq_abs, sq_abs, sub_eq_add_neg]; nlinarith
    · simp [expDistBasisVec, Real.norm_eq_abs, sq_abs, sub_eq_add_neg]; nlinarith
  linarith

/-- **Counterexample for fixed-`ε` `L^∞(Ω_δ)` value convergence (`main.tex:1477–1478`)**:
for `d = 2`, any `0 < δ ≤ 1 / 16`, any fixed `ε > 0` with `((2 * 2 : ℕ) - 1) * ε ≤ δ / 2`,
and any sequence `(S m, θ m)` converging uniformly to `expDistPhi 2` on `closure (expDistDomain 2)`,
`‖moreauRegMinApprox S m ε (θ m) - expDistEnv 2‖_{L^∞(Ω_δ)}` stays bounded below by `ε`
eventually as `m → ∞`. -/
theorem not_linf_conv_moreauRegMinApprox_fixed_eps
    (S : ℕ → ParamSetting 2 (expDistDomain 2))
    (θ : ∀ m : ℕ, Fin 4 → (S m).Θ)
    (hunif : ∀ i, TendstoUniformlyOn (fun m x ↦ (S m).ξ (θ m i) x)
      (expDistPhi 2 i) atTop (closure (expDistDomain 2)))
    {δ ε : ℝ} (hδ_le : δ ≤ 1 / 16)
    (hε : 0 < ε) (hε_le : ((2 * 2 : ℕ) - 1) * ε ≤ δ / 2) :
    (∀ᶠ m in atTop,
      ENNReal.ofReal ε ≤ eLpNorm (fun x ↦
        moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x) ⊤
        (volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ))) ∧
    ¬ Tendsto (fun m ↦ eLpNorm (fun x ↦
      moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x) ⊤
      (volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ))) atTop (𝓝 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, (0 : ℝ)]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball x₀ (1 / 16)
  have hB_sub : B ⊆ marginActiveSet (expDistDomain 2) (expDistPhi 2) δ := fun x hx ↦ by
    obtain ⟨hxΩ, hgap⟩ := expDistPhi_neg_half_ball_gap hx
    have hv_eq : expDistEnv 2 x = expDistPhi 2 0 x := by
      refine le_antisymm (minEnvelope_le (expDistPhi 2) x 0)
        (le_minEnvelope (by norm_num) fun j ↦ ?_)
      by_cases hj : j = 0
      · subst hj; exact le_rfl
      · linarith [hgap j hj]
    rw [mem_marginActiveSet_iff]
    refine ⟨subset_closure hxΩ, fun j hne ↦ ?_⟩
    dsimp only [expDistEnv] at hv_eq
    rw [hv_eq] at hne ⊢
    by_cases hj : j = 0
    · subst hj; exact absurd rfl hne
    · linarith [hgap j hj, hδ_le]
  have hmeas_pos : volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ) B ≠ 0 := by
    rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.2 hB_sub]
    exact isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 (by norm_num))
  have hev_close : ∀ᶠ m in atTop, ∀ i : Fin 4, ∀ x ∈ closure (expDistDomain 2),
      |(S m).ξ (θ m i) x - expDistPhi 2 i x| < ε / 2 := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (hunif i)) (ε / 2) (half_pos hε)] with m hm
      x hx
    have hmx := hm x hx
    rw [Real.dist_eq, abs_sub_comm] at hmx
    exact hmx
  have hev_lb : ∀ᶠ m in atTop,
      ENNReal.ofReal ε ≤ eLpNorm (fun x ↦
        moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x) ⊤
        (volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ)) := by
    filter_upwards [hev_close] with m hm
    have hpt : ∀ x ∈ B, ε ≤ |moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x| := by
      intro x hx
      obtain ⟨hxΩ, hgap⟩ := expDistPhi_neg_half_ball_gap hx
      have hv_eq : expDistEnv 2 x = expDistPhi 2 0 x := by
        refine le_antisymm (minEnvelope_le (expDistPhi 2) x 0)
          (le_minEnvelope (by norm_num) fun j ↦ ?_)
        by_cases hj : j = 0
        · subst hj; exact le_rfl
        · linarith [hgap j hj]
      let a : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun k ↦ (S m).ξ (θ m k) x
      have h6ε : 6 * ε ≤ 1 / 16 := by
        have hnat : ((2 * 2 : ℕ) : ℝ) - 1 = 3 := by norm_num
        rw [hnat] at hε_le
        linarith
      have ha_gap : ∀ j : Fin 4, j ≠ 0 → 2 * ε ≤ a.ofLp j - a.ofLp 0 := fun j hj ↦ by
        have h0 := (abs_lt.1 (hm 0 x (subset_closure hxΩ))).2
        have hj_err := (abs_lt.1 (hm j x (subset_closure hxΩ))).1
        change 2 * ε ≤ (S m).ξ (θ m j) x - (S m).ξ (θ m 0) x
        linarith [hgap j hj, h6ε]
      have hs1 : smoothMin (moreauPosPart ε) 1 (prefixVec 1 (by norm_num : 1 ≤ 4) a) =
        a.ofLp 0 := by
        rw [smoothMin_prefixVec_one]; rfl
      have hs2 : smoothMin (moreauPosPart ε) 2 (prefixVec 2 (by norm_num : 2 ≤ 4) a) =
          a.ofLp 0 + ε / 2 := by
        rw [smoothMin_prefixVec_succ _ le_rfl (by norm_num : 2 ≤ 4), hs1]
        have h10 : 2 * ε ≤ a.ofLp 1 - a.ofLp 0 := ha_gap 1 (by decide)
        change a.ofLp 1 - moreauPosPart ε (a.ofLp 1 - a.ofLp 0) = a.ofLp 0 + ε / 2
        rw [moreauPosPart_of_le hε.le (by linarith)]
        ring
      have hs3 : smoothMin (moreauPosPart ε) 3 (prefixVec 3 (by norm_num : 3 ≤ 4) a) =
          a.ofLp 0 + ε := by
        rw [smoothMin_prefixVec_succ _ (by norm_num : 1 ≤ 2) (by norm_num : 3 ≤ 4), hs2]
        have h20 : 2 * ε ≤ a.ofLp 2 - a.ofLp 0 := ha_gap 2 (by decide)
        change a.ofLp 2 - moreauPosPart ε (a.ofLp 2 - (a.ofLp 0 + ε / 2)) = a.ofLp 0 + ε
        rw [moreauPosPart_of_le hε.le (by linarith)]
        ring
      have hs4 : smoothMin (moreauPosPart ε) 4 a = a.ofLp 0 + 3 * ε / 2 := by
        have hpref4 : prefixVec 4 (by norm_num : 4 ≤ 4) a = a := by exact prefixVec_self a
        rw [← hpref4, smoothMin_prefixVec_succ _ (by norm_num : 1 ≤ 3) (by norm_num : 4 ≤ 4), hs3]
        have h30 : 2 * ε ≤ a.ofLp 3 - a.ofLp 0 := ha_gap 3 (by decide)
        change a.ofLp 3 - moreauPosPart ε (a.ofLp 3 - (a.ofLp 0 + ε)) = a.ofLp 0 + 3 * ε / 2
        rw [moreauPosPart_of_le hε.le (by linarith)]
        ring
      have hsm_eq : moreauRegMinApprox S m ε (θ m) x = (S m).ξ (θ m 0) x + 3 * ε / 2 := by
        change smoothMin (moreauPosPart ε) 4 a = (S m).ξ (θ m 0) x + 3 * ε / 2
        exact hs4
      rw [hsm_eq, hv_eq]
      have h0 := (abs_lt.1 (hm 0 x (subset_closure hxΩ))).1
      have hpos : ε ≤ (S m).ξ (θ m 0) x + 3 * ε / 2 - expDistPhi 2 0 x := by linarith
      exact hpos.trans (le_abs_self _)
    have hm_cont : ContinuousOn
        (fun x ↦ moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x)
        (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ) := by
      have h1 : ContinuousOn (moreauRegMinApprox S m ε (θ m)) (closure (expDistDomain 2)) := by
        have hpa : moreauRegMinApprox S m ε (θ m) =
            smoothMinEnvelope (moreauPosPart ε) (fun i ↦ (S m).ξ (θ m i)) :=
          funext (paramApprox_def (S m) (moreauPosPart ε) (2 * 2) (θ m))
        rw [hpa]
        exact (contDiffOn_one_smoothMinEnvelope (fun i ↦ (S m).contDiffOn_two (θ m i))
          (isPositivePartReg_moreauPosPart hε)).continuousOn
      have h2 : Continuous (expDistEnv 2) := by
        have hmin_eq : expDistEnv 2 = fun x ↦
            min (expDistPhi 2 0 x)
              (min (expDistPhi 2 1 x) (min (expDistPhi 2 2 x) (expDistPhi 2 3 x))) := by
          ext x
          rw [expDistEnv, minEnvelope_eq_inf' (by norm_num : 1 ≤ 4)]
          refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
          · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0))
              (le_min (Finset.inf'_le _ (Finset.mem_univ 1))
                (le_min (Finset.inf'_le _ (Finset.mem_univ 2))
                  (Finset.inf'_le _ (Finset.mem_univ 3))))
          · fin_cases i
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (min_le_left _ _)
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [hmin_eq]
        exact (expDistPhi_contDiff 2 0).continuous.min
          ((expDistPhi_contDiff 2 1).continuous.min
            ((expDistPhi_contDiff 2 2).continuous.min (expDistPhi_contDiff 2 3).continuous))
      have hsub_cl : marginActiveSet (expDistDomain 2) (expDistPhi 2) δ ⊆
          closure (expDistDomain 2) := fun _ hx ↦ (mem_marginActiveSet_iff.1 hx).1
      exact (h1.mono hsub_cl).sub h2.continuousOn
    have hS_closed : IsClosed (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ) :=
      isClosed_marginActiveSet (fun j ↦ (expDistPhi_contDiff 2 j).continuous.continuousOn) δ
    have haesm : AEStronglyMeasurable
        (fun x ↦ moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x)
        (volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ)) :=
      hm_cont.aestronglyMeasurable hS_closed.measurableSet
    rw [eLpNorm_exponent_top haesm]
    by_contra hlt; push Not at hlt
    have hae_le :
        ∀ᵐ x ∂(volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ)),
          ‖moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x‖ₑ ≤
            eLpNormEssSup (fun x ↦ moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x)
              (volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ)) :=
      ae_le_eLpNormEssSup
    have hae_not : ∀ᵐ x ∂(volume.restrict (marginActiveSet (expDistDomain 2) (expDistPhi 2) δ)),
        x ∉ B := by
      filter_upwards [hae_le] with x hx hxB
      have h1 : ENNReal.ofReal ε ≤
          ‖moreauRegMinApprox S m ε (θ m) x - expDistEnv 2 x‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hpt x hxB)
      exact not_le_of_gt hlt (h1.trans hx)
    exact hmeas_pos (by convert ae_iff.1 hae_not using 2; ext x; simp)
  refine ⟨hev_lb, fun htend ↦ ?_⟩
  have hlt := (tendsto_order.1 htend).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  obtain ⟨m, hm1, hm2⟩ := (hev_lb.and hlt).exists
  exact not_lt_of_ge hm1 hm2

/-- **Section 5.2 (line 1480)**: for `δ > 0`, `ε_m → 0⁺`, `E₀(m) / ε_m → 0`, and `E₁(m) → 0`,
`H(gradWithin (expDistDomain d) v_{d,m,ε_m}(x), v_{d,m,ε_m}(x)) → 0` uniformly on all of
`marginActiveSet (expDistDomain d) (expDistPhi d) δ`. -/
theorem tendsto_expDistH_moreauRegMinApprox {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ParamSetting d (expDistDomain d))
    (θ : ∀ m : ℕ, Fin (2 * d) → (S m).Θ)
    {ε_seq E₀ E₁ : ℕ → ℝ}
    (hε_pos : ∀ m, 0 < ε_seq m)
    (hε_tendsto : Tendsto ε_seq atTop (𝓝[>] 0))
    (hE₀ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      |expDistPhi d i x - (S m).ξ (θ m i) x| ≤ E₀ m)
    (hE₁ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      ‖fderivWithin ℝ (expDistPhi d i) (closure (expDistDomain d)) x -
        fderivWithin ℝ ((S m).ξ (θ m i)) (closure (expDistDomain d)) x‖ ≤ E₁ m)
    (hE₀_lim : Tendsto E₀ atTop (𝓝 0))
    (hE₁_lim : Tendsto E₁ atTop (𝓝 0))
    (hhess_E₀_lim : Tendsto (fun m ↦ hessianBound (moreauPosPart (ε_seq m)) * E₀ m) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn
      (fun m x ↦ expDistH
        (gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x)
        (moreauRegMinApprox S m (ε_seq m) (θ m) x))
      (fun _ ↦ (0 : ℝ)) atTop
      (marginActiveSet (expDistDomain d) (expDistPhi d) δ) := by
  have hΩ := isPaperDomain_expDistDomain (d := d)
  have hn : 1 ≤ 2 * d := by omega
  have hnpos : 0 < 2 * d := by omega
  have hφ_c2 : ∀ i : Fin (2 * d), ContDiffOn ℝ 2 (expDistPhi d i) (closure (expDistDomain d)) :=
    fun i ↦ ((expDistPhi_contDiff d i).of_le le_top).contDiffOn
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, hnpos⟩⟩
  choose M hM using fun i : Fin (2 * d) ↦ show ∃ M : ℝ, ∀ x ∈ closure (expDistDomain d),
      ‖fderivWithin ℝ (expDistPhi d i) (closure (expDistDomain d)) x‖ ≤ M from by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      ((hφ_c2 i).continuousOn_fderivWithin hΩ.uniqueDiffOn_closure (by norm_num)).norm
    exact ⟨M, fun x hx ↦ (le_abs_self _).trans (hM x hx)⟩
  set L : ℝ := Finset.univ.sup' Finset.univ_nonempty M
  have hL : ∀ i, ∀ x ∈ closure (expDistDomain d),
      ‖fderivWithin ℝ (expDistPhi d i) (closure (expDistDomain d)) x‖ ≤ L := fun i x hx ↦
    (hM i x hx).trans (Finset.le_sup' M (Finset.mem_univ i))
  have hL_nn : 0 ≤ L :=
    (norm_nonneg _).trans (hL ⟨0, hnpos⟩ _ hΩ.closure_nonempty.some_mem)
  have hval_unif : TendstoUniformlyOn
      (fun m x ↦ moreauRegMinApprox S m (ε_seq m) (θ m) x)
      (expDistEnv d) atTop (closure (expDistDomain d)) := by
    have hunif_comp : ∀ i, TendstoUniformlyOn (fun m x ↦ (S m).ξ (θ m i) x)
        (expDistPhi d i) atTop (closure (expDistDomain d)) := by
      intro i
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      filter_upwards [(Metric.tendsto_nhds.1 hE₀_lim) η hη] with m hm x hx
      rw [Real.dist_eq, sub_zero] at hm
      rw [Real.dist_eq]
      exact (hE₀ m i x hx).trans_lt (lt_of_le_of_lt (le_abs_self _) hm)
    have hunif_raw := tendsto_smoothMinEnvelope_joint hn hunif_comp
      (fun ε hε ↦ isPositivePartReg_moreauPosPart hε)
    rw [Metric.tendstoUniformlyOn_iff] at hunif_raw ⊢
    exact fun η hη ↦ (tendsto_id.prodMk hε_tendsto).eventually (hunif_raw η hη)
  have hgrad_unif : TendstoUniformlyOn
      (fun m x ↦ gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x -
        ∇ (expDistPhi d (maxActiveIndex hnpos (WithLp.toLp 2 fun k ↦ expDistPhi d k x))) x)
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) atTop
      (marginActiveSet (expDistDomain d) (expDistPhi d) δ) := by
    set B : ℕ → ℝ := fun m ↦
      2 * L * (1 - (deriv (moreauPosPart (ε_seq m)) (δ / 2)) ^ (2 * d - 1)) +
        2 * ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) - 1) * L *
          (hessianBound (moreauPosPart (ε_seq m)) * E₀ m) + E₁ m
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      have hev_one : ∀ᶠ m in atTop, deriv (moreauPosPart (ε_seq m)) (δ / 2) = 1 := by
        have hε_nhds : Tendsto ε_seq atTop (𝓝 0) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).comp hε_tendsto
        filter_upwards [(tendsto_order.1 hε_nhds).2 (δ / 2) (half_pos hδ)] with m hm
        rw [deriv_moreauPosPart (hε_pos m)]
        have hge1 : 1 ≤ (δ / 2) / ε_seq m := (le_div_iff₀ (hε_pos m)).2 (by linarith)
        rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
      have h1_pow : Tendsto
          (fun m ↦ 1 - (deriv (moreauPosPart (ε_seq m)) (δ / 2)) ^ (2 * d - 1)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_one] with m hm; simp [hm]
      have hterm1 := h1_pow.const_mul (2 * L)
      have hterm2 := hhess_E₀_lim.const_mul
        (2 * ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) - 1) * L)
      simpa [B] using (hterm1.add hterm2).add hE₁_lim
    have hev_cond : ∀ᶠ m in atTop, (((2 * d : ℕ) : ℝ) - 1) * ε_seq m ≤ δ / 2 := by
      have hε_nhds : Tendsto ε_seq atTop (𝓝 0) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).comp hε_tendsto
      have hmul : Tendsto (fun m ↦ (((2 * d : ℕ) : ℝ) - 1) * ε_seq m) atTop (𝓝 0) := by
        simpa using hε_nhds.const_mul (((2 * d : ℕ) : ℝ) - 1)
      exact (tendsto_order.1 hmul).2 (δ / 2) (half_pos hδ) |>.mono fun _ hm ↦ hm.le
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [(Metric.tendsto_nhds.1 hB_lim) η hη, hev_cond] with m hm hcond x hxS
    rw [dist_zero_left, norm_sub_rev]
    set a : EuclideanSpace ℝ (Fin (2 * d)) := WithLp.toLp 2 fun k ↦ expDistPhi d k x
    set iHat : Fin (2 * d) := maxActiveIndex hnpos a
    have hsup := sup_norm_activeMaxGradWithin_sub_gradient_le hΩ hn
      (fun i ↦ (hφ_c2 i).of_le (by norm_num))
      (fun i ↦ ((S m).contDiffOn_two (θ m i)).of_le (by norm_num))
      hL (hE₀ m) (hE₁ m)
      (isPositivePartReg_moreauPosPart (hε_pos m))
      (isPositivePartUpperBound_moreauPosPart (hε_pos m))
      (hε_pos m) hcond hxS
    have hact_eq : activeMaxGradWithin hnpos (expDistDomain d) (expDistPhi d) x =
        ∇ (expDistPhi d iHat) x := by
      rw [activeMaxGradWithin_def]
      exact gradWithin_eq_gradient_of_differentiableAt hΩ hxS.1
        ((expDistPhi_contDiff d iHat).differentiable (by simp) x)
    have hsm_eq : smoothMinEnvelope (moreauPosPart (ε_seq m)) (fun i ↦ (S m).ξ (θ m i)) =
        moreauRegMinApprox S m (ε_seq m) (θ m) := by
      ext y; exact (paramApprox_def (S m) (moreauPosPart (ε_seq m)) (2 * d) (θ m) y).symm
    rw [hact_eq, hsm_eq, deriv_moreauPosPart_zero (hε_pos m), zero_add] at hsup
    have htri : ‖∇ (expDistPhi d iHat) x -
        gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x‖ ≤ B m := by
      refine hsup.trans_eq ?_
      dsimp only [B]; ring
    rw [Real.dist_eq, sub_zero] at hm
    exact htri.trans_lt ((le_abs_self (B m)).trans_lt hm)
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) := closedBall 0 (L + 1) ×ˢ Icc (-1 : ℝ) 2
  have hK_compact : IsCompact K := (isCompact_closedBall 0 (L + 1)).prod isCompact_Icc
  have huc : UniformContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ expDistH q.1 q.2) K :=
    hK_compact.uniformContinuousOn_of_continuous expDistH_continuous.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨γ, hγ_pos, hγ⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  have hγ' : 0 < min γ (1 / 2) := lt_min hγ_pos (by norm_num)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hgrad_unif) (min γ (1 / 2)) hγ',
    (Metric.tendstoUniformlyOn_iff.1 hval_unif) (min γ (1 / 2)) hγ'] with m hm_g hm_v x hx
  set a : EuclideanSpace ℝ (Fin (2 * d)) := WithLp.toLp 2 fun k ↦ expDistPhi d k x
  set iHat : Fin (2 * d) := maxActiveIndex hnpos a
  have hmin_eq : expDistEnv d x = expDistPhi d iHat x := by
    simpa [expDistEnv, minEnvelope_def] using
      (mem_activeIndices_iff a iHat).1 (maxActiveIndex_mem hnpos a)
  have h0_eq : (0 : ℝ) = expDistH (∇ (expDistPhi d iHat) x) (expDistPhi d iHat x) :=
    (expDistH_expDistPhi_eq_zero d iHat x).symm
  rw [h0_eq]
  have hp_norm_le : ‖∇ (expDistPhi d iHat) x‖ ≤ L := by
    rw [← gradWithin_eq_gradient_of_differentiableAt hΩ hx.1
      ((expDistPhi_contDiff d iHat).differentiable (by simp) x), norm_gradWithin]
    exact hL iHat x hx.1
  have hp_mem : ∇ (expDistPhi d iHat) x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (L + 1) := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hv_pos : 0 < expDistPhi d iHat x := Real.exp_pos _
  have hv_le1 : expDistPhi d iHat x ≤ 1 := by
    dsimp [expDistPhi]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x - expDistBasisVec d iHat‖])
  have hv_bd : expDistPhi d iHat x ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hg_dist : dist (∇ (expDistPhi d iHat) x)
      (gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x) <
      min γ (1 / 2) := by
    simpa [dist_eq_norm] using hm_g x hx
  have hv_dist : dist (expDistPhi d iHat x)
      (moreauRegMinApprox S m (ε_seq m) (θ m) x) < min γ (1 / 2) := by
    rw [← hmin_eq]; exact hm_v x hx.1
  have hq1_mem : (∇ (expDistPhi d iHat) x, expDistPhi d iHat x) ∈ K := ⟨hp_mem, hv_bd⟩
  have hq2_mem : (gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x,
      moreauRegMinApprox S m (ε_seq m) (θ m) x) ∈ K := by
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [mem_closedBall, dist_zero_right]
      have h1 : dist (gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x)
          (∇ (expDistPhi d iHat) x) ≤ 1 / 2 := by
        rw [dist_comm]
        exact hg_dist.le.trans (min_le_right _ _)
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le
        (gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x)
        (∇ (expDistPhi d iHat) x), hp_norm_le]
    · have h2 : |expDistPhi d iHat x - moreauRegMinApprox S m (ε_seq m) (θ m) x| ≤ 1 / 2 :=
        (Real.dist_eq _ _ ▸ hv_dist.le).trans (min_le_right _ _)
      rw [abs_le] at h2
      refine ⟨by linarith, by linarith⟩
  have hprod_dist : dist (∇ (expDistPhi d iHat) x, expDistPhi d iHat x)
      (gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x,
        moreauRegMinApprox S m (ε_seq m) (θ m) x) < γ :=
    (Prod.dist_eq).trans_lt (max_lt (hg_dist.trans_le (min_le_left _ _))
      (hv_dist.trans_le (min_le_left _ _)))
  exact hγ _ hq1_mem _ hq2_mem hprod_dist

private lemma differentiableAt_moreauRegMinApprox {d : ℕ}
    (S : ℕ → ParamSetting d (expDistDomain d)) (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (θ : Fin (2 * d) → (S m).Θ) {x : EuclideanSpace ℝ (Fin d)}
    (hξ_diff : ∀ i, DifferentiableAt ℝ ((S m).ξ (θ i)) x) :
    DifferentiableAt ℝ (moreauRegMinApprox S m ε θ) x := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (2 * d)) :=
    fun z ↦ WithLp.toLp 2 fun k ↦ (S m).ξ (θ k) z
  have hΦ_eq : Φ =
      ∑ k : Fin (2 * d), fun z ↦ (S m).ξ (θ k) z •
        (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin (2 * d))) := by
    ext z i; simp [Φ, Finset.sum_apply, Pi.single_apply]
  have hΦ_diff : DifferentiableAt ℝ Φ x := by
    rw [hΦ_eq]
    exact DifferentiableAt.sum fun k _ ↦
      (hξ_diff k).smul_const (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin (2 * d)))
  have hsm_diff : DifferentiableAt ℝ (smoothMin (moreauPosPart ε) (2 * d)) (Φ x) :=
    (contDiff_smoothMin (isPositivePartReg_moreauPosPart hε).contDiff (2 * d)).differentiable
      one_ne_zero (Φ x)
  have hcomp_eq : moreauRegMinApprox S m ε θ = fun z ↦ smoothMin (moreauPosPart ε) (2 * d) (Φ z) :=
    rfl
  rw [hcomp_eq]
  exact hsm_diff.comp x hΦ_diff

/-- **Section 5.2 (line 1480, global `∇` corollary)**: when each component `(S m).ξ (θ m i)` is
differentiable on `closure (expDistDomain d)`, `H(∇ v_{d,m,ε_m}(x), v_{d,m,ε_m}(x)) → 0` uniformly
on all of `marginActiveSet (expDistDomain d) (expDistPhi d) δ`. -/
theorem tendsto_expDistH_gradient_moreauRegMinApprox {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ParamSetting d (expDistDomain d))
    (θ : ∀ m : ℕ, Fin (2 * d) → (S m).Θ)
    (hξ_diff : ∀ m i, ∀ x ∈ closure (expDistDomain d), DifferentiableAt ℝ ((S m).ξ (θ m i)) x)
    {ε_seq E₀ E₁ : ℕ → ℝ}
    (hε_pos : ∀ m, 0 < ε_seq m)
    (hε_tendsto : Tendsto ε_seq atTop (𝓝[>] 0))
    (hE₀ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      |expDistPhi d i x - (S m).ξ (θ m i) x| ≤ E₀ m)
    (hE₁ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      ‖fderivWithin ℝ (expDistPhi d i) (closure (expDistDomain d)) x -
        fderivWithin ℝ ((S m).ξ (θ m i)) (closure (expDistDomain d)) x‖ ≤ E₁ m)
    (hE₀_lim : Tendsto E₀ atTop (𝓝 0))
    (hE₁_lim : Tendsto E₁ atTop (𝓝 0))
    (hhess_E₀_lim : Tendsto (fun m ↦ hessianBound (moreauPosPart (ε_seq m)) * E₀ m) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn
      (fun m x ↦ expDistH (∇ (moreauRegMinApprox S m (ε_seq m) (θ m)) x)
        (moreauRegMinApprox S m (ε_seq m) (θ m) x))
      (fun _ ↦ (0 : ℝ)) atTop
      (marginActiveSet (expDistDomain d) (expDistPhi d) δ) := by
  have hΩ := isPaperDomain_expDistDomain (d := d)
  refine (tendsto_expDistH_moreauRegMinApprox hd S θ hε_pos hε_tendsto
    hE₀ hE₁ hE₀_lim hE₁_lim hhess_E₀_lim hδ).congr ?_
  filter_upwards with m x hx
  dsimp only
  have hdiff := differentiableAt_moreauRegMinApprox S m (hε_pos m) (θ m)
    (fun i ↦ hξ_diff m i x hx.1)
  rw [gradWithin_eq_gradient_of_differentiableAt hΩ hx.1 hdiff]

/-- **Section 5.2 (line 1485)**: for any finite family `φ` on `Ω`,
`⋃_{δ > 0} Ω_δ = closure Ω`. -/
theorem iUnion_marginActiveSet_eq_closure {d n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    (⋃ (δ : ℝ) (_ : 0 < δ), marginActiveSet Ω φ δ) = closure Ω := by
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨δ, _, hx⟩ ↦ hx.1, fun hx ↦ ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ minEnvelope φ x ≠ φ j x
  by_cases hS : S.Nonempty
  · let δ : ℝ := S.inf' hS fun j ↦ φ j x - minEnvelope φ x
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hne : minEnvelope φ x ≠ φ j x := (Finset.mem_filter.1 hj).2
      have hle : minEnvelope φ x ≤ φ j x := minEnvelope_le φ x j
      linarith [lt_of_le_of_ne hle hne]
    refine ⟨δ, hδ_pos, hx, fun j hne ↦ ?_⟩
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩
    have hle : δ ≤ φ j x - minEnvelope φ x := Finset.inf'_le _ hjS
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, hx, fun j hne ↦ ?_⟩
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩
    rw [hS] at hjS
    simp at hjS

/-- **Section 5.2 (line 1483)**: pointwise Hamiltonian convergence
`H(gradWithin (expDistDomain d) v_{d,m,ε_m}(x), v_{d,m,ε_m}(x)) → 0` for every
`x ∈ closure (expDistDomain d)`. -/
theorem tendsto_expDistH_moreauRegMinApprox_pointwise {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ParamSetting d (expDistDomain d))
    (θ : ∀ m : ℕ, Fin (2 * d) → (S m).Θ)
    {ε_seq E₀ E₁ : ℕ → ℝ}
    (hε_pos : ∀ m, 0 < ε_seq m)
    (hε_tendsto : Tendsto ε_seq atTop (𝓝[>] 0))
    (hE₀ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      |expDistPhi d i x - (S m).ξ (θ m i) x| ≤ E₀ m)
    (hE₁ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      ‖fderivWithin ℝ (expDistPhi d i) (closure (expDistDomain d)) x -
        fderivWithin ℝ ((S m).ξ (θ m i)) (closure (expDistDomain d)) x‖ ≤ E₁ m)
    (hE₀_lim : Tendsto E₀ atTop (𝓝 0))
    (hE₁_lim : Tendsto E₁ atTop (𝓝 0))
    (hhess_E₀_lim : Tendsto (fun m ↦ hessianBound (moreauPosPart (ε_seq m)) * E₀ m) atTop (𝓝 0))
    {x : EuclideanSpace ℝ (Fin d)} (hxΩ : x ∈ closure (expDistDomain d)) :
    Tendsto (fun m ↦ expDistH
      (gradWithin (expDistDomain d) (moreauRegMinApprox S m (ε_seq m) (θ m)) x)
      (moreauRegMinApprox S m (ε_seq m) (θ m) x)) atTop (𝓝 0) := by
  have hx_union : x ∈ ⋃ (δ : ℝ) (_ : 0 < δ),
      marginActiveSet (expDistDomain d) (expDistPhi d) δ := by
    rw [iUnion_marginActiveSet_eq_closure]
    exact hxΩ
  simp only [Set.mem_iUnion, exists_prop] at hx_union
  obtain ⟨δ, hδ, hxS⟩ := hx_union
  exact (tendsto_expDistH_moreauRegMinApprox hd S θ hε_pos hε_tendsto
    hE₀ hE₁ hE₀_lim hE₁_lim hhess_E₀_lim hδ).tendsto_at hxS

/-- **Section 5.2 (line 1483, global `∇` corollary)**: pointwise Hamiltonian convergence
`H(∇ v_{d,m,ε_m}(x), v_{d,m,ε_m}(x)) → 0` for every `x ∈ closure (expDistDomain d)` when each
`(S m).ξ (θ m i)` is differentiable on `closure (expDistDomain d)`. -/
theorem tendsto_expDistH_gradient_moreauRegMinApprox_pointwise {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ParamSetting d (expDistDomain d))
    (θ : ∀ m : ℕ, Fin (2 * d) → (S m).Θ)
    (hξ_diff : ∀ m i, ∀ x ∈ closure (expDistDomain d), DifferentiableAt ℝ ((S m).ξ (θ m i)) x)
    {ε_seq E₀ E₁ : ℕ → ℝ}
    (hε_pos : ∀ m, 0 < ε_seq m)
    (hε_tendsto : Tendsto ε_seq atTop (𝓝[>] 0))
    (hE₀ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      |expDistPhi d i x - (S m).ξ (θ m i) x| ≤ E₀ m)
    (hE₁ : ∀ m i, ∀ x ∈ closure (expDistDomain d),
      ‖fderivWithin ℝ (expDistPhi d i) (closure (expDistDomain d)) x -
        fderivWithin ℝ ((S m).ξ (θ m i)) (closure (expDistDomain d)) x‖ ≤ E₁ m)
    (hE₀_lim : Tendsto E₀ atTop (𝓝 0))
    (hE₁_lim : Tendsto E₁ atTop (𝓝 0))
    (hhess_E₀_lim : Tendsto (fun m ↦ hessianBound (moreauPosPart (ε_seq m)) * E₀ m) atTop (𝓝 0))
    {x : EuclideanSpace ℝ (Fin d)} (hxΩ : x ∈ closure (expDistDomain d)) :
    Tendsto (fun m ↦ expDistH (∇ (moreauRegMinApprox S m (ε_seq m) (θ m)) x)
      (moreauRegMinApprox S m (ε_seq m) (θ m) x)) atTop (𝓝 0) := by
  have hx_union : x ∈ ⋃ (δ : ℝ) (_ : 0 < δ),
      marginActiveSet (expDistDomain d) (expDistPhi d) δ := by
    rw [iUnion_marginActiveSet_eq_closure]
    exact hxΩ
  simp only [Set.mem_iUnion, exists_prop] at hx_union
  obtain ⟨δ, hδ, hxS⟩ := hx_union
  exact (tendsto_expDistH_gradient_moreauRegMinApprox hd S θ hξ_diff hε_pos hε_tendsto
    hE₀ hE₁ hE₀_lim hE₁_lim hhess_E₀_lim hδ).tendsto_at hxS

/-- Log-Sum-Exp approximation `ṽ_{d,m,ε}(θ)` from Section 5.2 (`(5.5)`, lines 1487–1489). -/
def logSumExpApprox {d : ℕ} (S : ℕ → ParamSetting d (expDistDomain d))
    (m : ℕ) (ε : ℝ) (θ : Fin (2 * d) → (S m).Θ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x ↦ logSumExpMin ε (2 * d) (WithLp.toLp 2 fun i ↦ (S m).ξ (θ i) x)

/-- Domain membership and squared distances to basis centers at `x₀ = (-1 / 2, -1 / 2)` for
`d = 2`. -/
theorem expDistPhi_neg_half_norms :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]
    x₀ ∈ expDistDomain 2 ∧
    ‖x₀ - expDistBasisVec 2 0‖ ^ 2 = 5 / 2 ∧ ‖x₀ - expDistBasisVec 2 1‖ ^ 2 = 5 / 2 ∧
    ‖x₀ - expDistBasisVec 2 2‖ ^ 2 = 1 / 2 ∧ ‖x₀ - expDistBasisVec 2 3‖ ^ 2 = 1 / 2 := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rcases i with ⟨_ | _ | i, hi⟩ <;> simp <;> norm_num
  all_goals
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [expDistBasisVec, Real.norm_eq_abs, sq_abs]; norm_num

/-- **Section 5.2 (line 1504)**: for `d = 2` at `x₀ = (-1 / 2, -1 / 2)`, along any sequence
`ε_m → 0⁺` with `|φ_{0,m}(x₀) - φ_{1,m}(x₀)| / ε_m → 0` (such as
`ε_m = max (1 / (m + 1)) |φ_{0,m}(x₀) - φ_{1,m}(x₀)|^{1/2}`), the Log-Sum-Exp gradient converges
to `exp(-5 / 4) (1, 1) ≠ ∇ φ_0(x₀), ∇ φ_1(x₀)`. -/
theorem tendsto_logSumExpApprox_diag_neg_half
    (S : ℕ → ParamSetting 2 (expDistDomain 2))
    (θ : ∀ m : ℕ, Fin 4 → (S m).Θ)
    (hconv : ∀ i : Fin 4, Tendsto (fun m ↦ (S m).ξ (θ m i) (WithLp.toLp 2 ![-1 / 2, -1 / 2]))
      atTop (𝓝 (expDistPhi 2 i (WithLp.toLp 2 ![-1 / 2, -1 / 2]))))
    (hgrad_conv : ∀ i : Fin 4,
      Tendsto (fun m ↦ ∇ ((S m).ξ (θ m i)) (WithLp.toLp 2 ![-1 / 2, -1 / 2]))
        atTop (𝓝 (∇ (expDistPhi 2 i) (WithLp.toLp 2 ![-1 / 2, -1 / 2]))))
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε_seq m)
    (hε_lim : Tendsto ε_seq atTop (𝓝 0))
    (hgap_lim : Tendsto (fun m ↦
      |(S m).ξ (θ m 0) (WithLp.toLp 2 ![-1 / 2, -1 / 2]) -
        (S m).ξ (θ m 1) (WithLp.toLp 2 ![-1 / 2, -1 / 2])| / ε_seq m) atTop (𝓝 0)) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]
    Tendsto (fun m ↦ ∇ (logSumExpApprox S m (ε_seq m) (θ m)) x₀) atTop
      (𝓝 (Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1])) := by
  intro x₀
  obtain ⟨hx₀Ω, hnorm0, hnorm1, hnorm2, hnorm3⟩ :
      x₀ ∈ expDistDomain 2 ∧ ‖x₀ - expDistBasisVec 2 0‖ ^ 2 = 5 / 2 ∧
      ‖x₀ - expDistBasisVec 2 1‖ ^ 2 = 5 / 2 ∧ ‖x₀ - expDistBasisVec 2 2‖ ^ 2 = 1 / 2 ∧
      ‖x₀ - expDistBasisVec 2 3‖ ^ 2 = 1 / 2 := expDistPhi_neg_half_norms
  have hφ0 : expDistPhi 2 0 x₀ = Real.exp (-5 / 4) := by simp only [expDistPhi, hnorm0]; ring_nf
  have hφ2 : expDistPhi 2 2 x₀ = Real.exp (-1 / 4) := by simp only [expDistPhi, hnorm2]; ring_nf
  have hφ3 : expDistPhi 2 3 x₀ = Real.exp (-1 / 4) := by simp only [expDistPhi, hnorm3]; ring_nf
  have hgap01_zero : Tendsto (fun m ↦
      ((S m).ξ (θ m 0) x₀ - (S m).ξ (θ m 1) x₀) / ε_seq m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgap_lim
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε_pos m)]
  have hexp1 : Tendsto (fun m ↦
      Real.exp (((S m).ξ (θ m 0) x₀ - (S m).ξ (θ m 1) x₀) / ε_seq m)) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp hgap01_zero
  have hexp_decay : ∀ j : Fin 4, expDistPhi 2 0 x₀ < expDistPhi 2 j x₀ →
      Tendsto (fun m ↦ Real.exp (((S m).ξ (θ m 0) x₀ - (S m).ξ (θ m j) x₀) / ε_seq m))
        atTop (𝓝 0) := by
    intro j hj
    set Δ : ℝ := expDistPhi 2 j x₀ - expDistPhi 2 0 x₀
    have hΔ : 0 < Δ := sub_pos.2 hj
    have hdiff_lim : Tendsto (fun m ↦ (S m).ξ (θ m 0) x₀ - (S m).ξ (θ m j) x₀)
        atTop (𝓝 (-Δ)) := by
      simpa [Δ] using (hconv 0).sub (hconv j)
    have hev_le : ∀ᶠ m in atTop, (S m).ξ (θ m 0) x₀ - (S m).ξ (θ m j) x₀ ≤ -(Δ / 2) := by
      filter_upwards [(tendsto_order.1 hdiff_lim).2 (-(Δ / 2)) (by linarith)] with m hm
      exact hm.le
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun m ↦ Real.exp (-(Δ / 2) / ε_seq m))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [hev_le] with m hm
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right hm (hε_pos m).le)
    · have hratio : Tendsto (fun m ↦ (Δ / 2) / ε_seq m) atTop atTop :=
        Tendsto.const_mul_atTop (half_pos hΔ)
          (tendsto_inv_nhdsGT_zero.comp
            (tendsto_nhdsWithin_iff.2 ⟨hε_lim, Eventually.of_forall hε_pos⟩))
      have hneg_ratio : Tendsto (fun m ↦ -(Δ / 2) / ε_seq m) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hratio).congr fun m ↦ (neg_div (ε_seq m) (Δ / 2)).symm
      exact Real.tendsto_exp_atBot.comp hneg_ratio
  have hexp2 : Tendsto (fun m ↦
      Real.exp (((S m).ξ (θ m 0) x₀ - (S m).ξ (θ m 2) x₀) / ε_seq m)) atTop (𝓝 0) :=
    hexp_decay 2 (by rw [hφ0, hφ2]; exact Real.exp_lt_exp.2 (by norm_num))
  have hexp3 : Tendsto (fun m ↦
      Real.exp (((S m).ξ (θ m 0) x₀ - (S m).ξ (θ m 3) x₀) / ε_seq m)) atTop (𝓝 0) :=
    hexp_decay 3 (by rw [hφ0, hφ3]; exact Real.exp_lt_exp.2 (by norm_num))
  let r : Fin 4 → ℕ → ℝ := fun j m ↦
    Real.exp (((S m).ξ (θ m 0) x₀ - (S m).ξ (θ m j) x₀) / ε_seq m)
  have hr_lim : ∀ j : Fin 4, Tendsto (r j) atTop (𝓝 (if j.1 < 2 then 1 else 0)) := by
    intro j
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩
    · simp [r]
    · simpa [r] using hexp1
    · simpa [r] using hexp2
    · simpa [r] using hexp3
    · omega
  have hsum_r : Tendsto (fun m ↦ ∑ j : Fin 4, r j m) atTop (𝓝 2) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun j _ ↦ hr_lim j
    have hsum_val : (∑ j : Fin 4, if j.1 < 2 then (1 : ℝ) else 0) = 2 := by
      rw [Fin.sum_univ_four]; norm_num
    rwa [hsum_val] at h1
  have hw_lim : ∀ j : Fin 4,
      Tendsto (fun m ↦
        Real.exp (-(S m).ξ (θ m j) x₀ / ε_seq m) /
          ∑ k : Fin 4, Real.exp (-(S m).ξ (θ m k) x₀ / ε_seq m))
        atTop (𝓝 (if j.1 < 2 then (1 / 2 : ℝ) else 0)) := by
    intro j
    have hratio_eq : ∀ m : ℕ,
        Real.exp (-(S m).ξ (θ m j) x₀ / ε_seq m) /
          ∑ k : Fin 4, Real.exp (-(S m).ξ (θ m k) x₀ / ε_seq m) =
        r j m / ∑ k : Fin 4, r k m := by
      intro m
      set c := Real.exp ((S m).ξ (θ m 0) x₀ / ε_seq m)
      have hc : c ≠ 0 := Real.exp_ne_zero _
      have hrj : r j m = Real.exp (-(S m).ξ (θ m j) x₀ / ε_seq m) * c := by
        dsimp [r, c]; rw [← Real.exp_add]; congr 1; ring
      have hrsum : ∑ k : Fin 4, r k m =
          (∑ k : Fin 4, Real.exp (-(S m).ξ (θ m k) x₀ / ε_seq m)) * c := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [r, c]; rw [← Real.exp_add]; congr 1; ring
      rw [hrj, hrsum, mul_div_mul_right _ _ hc]
    have hdiv := (hr_lim j).div hsum_r two_ne_zero
    have hval : (if j.1 < 2 then (1 : ℝ) else 0) / 2 = if j.1 < 2 then 1 / 2 else 0 := by
      split_ifs <;> norm_num
    rw [hval] at hdiv
    exact hdiv.congr fun m ↦ (hratio_eq m).symm
  have hgrad_sum : Tendsto (fun m ↦
      ∑ j : Fin 4,
        (Real.exp (-(S m).ξ (θ m j) x₀ / ε_seq m) /
          ∑ k : Fin 4, Real.exp (-(S m).ξ (θ m k) x₀ / ε_seq m)) •
          ∇ ((S m).ξ (θ m j)) x₀)
      atTop
      (𝓝 ((1 / 2 : ℝ) • ∇ (expDistPhi 2 0) x₀ + (1 / 2 : ℝ) • ∇ (expDistPhi 2 1) x₀)) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun j _ ↦
      (hw_lim j).smul (hgrad_conv j)
    have hval : (∑ j : Fin 4,
        (if j.1 < 2 then (1 / 2 : ℝ) else 0) • ∇ (expDistPhi 2 j) x₀) =
        (1 / 2 : ℝ) • ∇ (expDistPhi 2 0) x₀ + (1 / 2 : ℝ) • ∇ (expDistPhi 2 1) x₀ := by
      rw [Fin.sum_univ_four]; simp
    rwa [hval] at h1
  have htarget_grad :
      (1 / 2 : ℝ) • ∇ (expDistPhi 2 0) x₀ + (1 / 2 : ℝ) • ∇ (expDistPhi 2 1) x₀ =
        Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1] := by
    rw [gradient_expDistPhi, gradient_expDistPhi]
    ext i
    rcases i with ⟨_ | _ | i, hi⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        expDistPhi, hnorm0, hnorm1]
      simp [x₀, expDistBasisVec]; ring_nf
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        expDistPhi, hnorm0, hnorm1]
      simp [x₀, expDistBasisVec]; ring_nf
    · omega
  rw [htarget_grad] at hgrad_sum
  refine hgrad_sum.congr fun m ↦ ?_
  symm
  exact gradient_logSumExpMinEnvelope (isPaperDomain_expDistDomain (d := 2))
    (by norm_num : 1 ≤ 4) (fun i ↦ (S m).contDiffOn_two (θ m i)) (hε_pos m).ne' hx₀Ω

/-- **Section 5.2 (line 1511, repaired)**: at `x₀ = (-1 / 2, -1 / 2)` for `d = 2`, the Log-Sum-Exp
Hamiltonian `H(∇ ṽ_{2,m,ε_m}(x₀), ṽ_{2,m,ε_m}(x₀))` converges to `-1 / 2 * Real.exp (-5 / 2) < 0`
(refuting the line 1511 `-1 / 2 * exp(-5)` typo). -/
theorem tendsto_expDistH_logSumExpApprox_diag_neg_half
    (S : ℕ → ParamSetting 2 (expDistDomain 2))
    (θ : ∀ m : ℕ, Fin 4 → (S m).Θ)
    (hconv : ∀ i : Fin 4, Tendsto (fun m ↦ (S m).ξ (θ m i) (WithLp.toLp 2 ![-1 / 2, -1 / 2]))
      atTop (𝓝 (expDistPhi 2 i (WithLp.toLp 2 ![-1 / 2, -1 / 2]))))
    (hgrad_conv : ∀ i : Fin 4,
      Tendsto (fun m ↦ ∇ ((S m).ξ (θ m i)) (WithLp.toLp 2 ![-1 / 2, -1 / 2]))
        atTop (𝓝 (∇ (expDistPhi 2 i) (WithLp.toLp 2 ![-1 / 2, -1 / 2]))))
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε_seq m)
    (hε_lim : Tendsto ε_seq atTop (𝓝 0))
    (hgap_lim : Tendsto (fun m ↦
      |(S m).ξ (θ m 0) (WithLp.toLp 2 ![-1 / 2, -1 / 2]) -
        (S m).ξ (θ m 1) (WithLp.toLp 2 ![-1 / 2, -1 / 2])| / ε_seq m) atTop (𝓝 0)) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, -1 / 2]
    Tendsto (fun m ↦ expDistH (∇ (logSumExpApprox S m (ε_seq m) (θ m)) x₀)
      (logSumExpApprox S m (ε_seq m) (θ m) x₀)) atTop
      (𝓝 (-1 / 2 * Real.exp (-5 / 2))) ∧
      -1 / 2 * Real.exp (-5 / 2) < 0 := by
  intro x₀
  obtain ⟨hx₀Ω, hnorm0, hnorm1, hnorm2, hnorm3⟩ :
      x₀ ∈ expDistDomain 2 ∧ ‖x₀ - expDistBasisVec 2 0‖ ^ 2 = 5 / 2 ∧
      ‖x₀ - expDistBasisVec 2 1‖ ^ 2 = 5 / 2 ∧ ‖x₀ - expDistBasisVec 2 2‖ ^ 2 = 1 / 2 ∧
      ‖x₀ - expDistBasisVec 2 3‖ ^ 2 = 1 / 2 := expDistPhi_neg_half_norms
  have hv_x₀ : expDistEnv 2 x₀ = Real.exp (-5 / 4) := by
    have h0 : expDistPhi 2 0 x₀ = Real.exp (-5 / 4) := by
      simp only [expDistPhi, hnorm0]; ring_nf
    refine (le_antisymm (minEnvelope_le (expDistPhi 2) x₀ 0)
      (le_minEnvelope (by norm_num) fun i ↦ ?_)).trans h0
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩
    · exact le_rfl
    · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 1 x₀
      simp only [expDistPhi, hnorm0, hnorm1]; ring_nf; exact le_rfl
    · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 2 x₀
      simp only [expDistPhi, hnorm0, hnorm2]; exact Real.exp_le_exp.2 (by norm_num)
    · change expDistPhi 2 0 x₀ ≤ expDistPhi 2 3 x₀
      simp only [expDistPhi, hnorm0, hnorm3]; exact Real.exp_le_exp.2 (by norm_num)
    · omega
  have hval_lim : Tendsto (fun m ↦ logSumExpApprox S m (ε_seq m) (θ m) x₀) atTop
      (𝓝 (Real.exp (-5 / 4))) := by
    have hdiff_zero : Tendsto (fun m ↦
        logSumExpApprox S m (ε_seq m) (θ m) x₀ - expDistEnv 2 x₀) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ m : ℕ,
          ‖logSumExpApprox S m (ε_seq m) (θ m) x₀ - expDistEnv 2 x₀‖ ≤
            ε_seq m * Real.log 4 +
              ∑ i : Fin 4, |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀| := by
        intro m
        rw [Real.norm_eq_abs]
        have h1 : |logSumExpApprox S m (ε_seq m) (θ m) x₀ -
            minEnvelope (fun i ↦ (S m).ξ (θ m i)) x₀| ≤ ε_seq m * Real.log 4 := by
          have h := abs_logSumExpMinEnvelope_sub_minEnvelope_le (by norm_num : 1 ≤ 4)
            (fun i ↦ (S m).ξ (θ m i)) (hε_pos m) x₀ (subset_closure hx₀Ω)
          simpa [logSumExpApprox] using h
        have h2 : |minEnvelope (fun i ↦ (S m).ξ (θ m i)) x₀ - expDistEnv 2 x₀| ≤
            ∑ i : Fin 4, |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀| := by
          have hsup_le : |minEnvelope (fun i ↦ (S m).ξ (θ m i)) x₀ - expDistEnv 2 x₀| ≤
              Finset.univ.sup' Finset.univ_nonempty
                (fun i : Fin 4 ↦ |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀|) := by
            rw [abs_le]
            obtain ⟨i₀, hi₀⟩ := activeIndices_nonempty (by norm_num : 0 < 4)
              (WithLp.toLp 2 fun k ↦ (S m).ξ (θ m k) x₀)
            obtain ⟨j₀, hj₀⟩ := activeIndices_nonempty (by norm_num : 0 < 4)
              (WithLp.toLp 2 fun k ↦ expDistPhi 2 k x₀)
            have hi₀_eq : minEnvelope (fun i ↦ (S m).ξ (θ m i)) x₀ = (S m).ξ (θ m i₀) x₀ := by
              simpa [minEnvelope_def] using
                ((mem_activeIndices_iff _ i₀).1 hi₀)
            have hj₀_eq : expDistEnv 2 x₀ = expDistPhi 2 j₀ x₀ := by
              simpa [expDistEnv, minEnvelope_def] using
                (mem_activeIndices_iff _ j₀).1 hj₀
            refine ⟨?_, ?_⟩
            · have hle1 : (S m).ξ (θ m i₀) x₀ - expDistPhi 2 i₀ x₀ ≤
                  (S m).ξ (θ m i₀) x₀ - expDistEnv 2 x₀ :=
                sub_le_sub_left (minEnvelope_le (expDistPhi 2) x₀ i₀) _
              have hle2 : -|(S m).ξ (θ m i₀) x₀ - expDistPhi 2 i₀ x₀| ≤
                  (S m).ξ (θ m i₀) x₀ - expDistPhi 2 i₀ x₀ := neg_abs_le _
              have hle3 : |(S m).ξ (θ m i₀) x₀ - expDistPhi 2 i₀ x₀| ≤
                  Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin 4 ↦ |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀|) :=
                Finset.le_sup' (f := fun i : Fin 4 ↦ |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀|)
                  (Finset.mem_univ i₀)
              linarith
            · have hle1 : minEnvelope (fun i ↦ (S m).ξ (θ m i)) x₀ - expDistPhi 2 j₀ x₀ ≤
                  (S m).ξ (θ m j₀) x₀ - expDistPhi 2 j₀ x₀ :=
                sub_le_sub_right (minEnvelope_le (fun i ↦ (S m).ξ (θ m i)) x₀ j₀) _
              have hle2 : (S m).ξ (θ m j₀) x₀ - expDistPhi 2 j₀ x₀ ≤
                  |(S m).ξ (θ m j₀) x₀ - expDistPhi 2 j₀ x₀| := le_abs_self _
              have hle3 : |(S m).ξ (θ m j₀) x₀ - expDistPhi 2 j₀ x₀| ≤
                  Finset.univ.sup' Finset.univ_nonempty
                    (fun i : Fin 4 ↦ |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀|) :=
                Finset.le_sup' (f := fun i : Fin 4 ↦ |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀|)
                  (Finset.mem_univ j₀)
              linarith
          exact hsup_le.trans (Finset.sup'_le _ _ fun i _ ↦
            Finset.single_le_sum (f := fun k : Fin 4 ↦ |(S m).ξ (θ m k) x₀ - expDistPhi 2 k x₀|)
              (fun k _ ↦ abs_nonneg _) (Finset.mem_univ i))
        calc |logSumExpApprox S m (ε_seq m) (θ m) x₀ - expDistEnv 2 x₀|
            ≤ |logSumExpApprox S m (ε_seq m) (θ m) x₀ -
                minEnvelope (fun i ↦ (S m).ξ (θ m i)) x₀| +
              |minEnvelope (fun i ↦ (S m).ξ (θ m i)) x₀ - expDistEnv 2 x₀| := abs_sub_le _ _ _
          _ ≤ ε_seq m * Real.log 4 +
                ∑ i : Fin 4, |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀| := add_le_add h1 h2
      have hrhs_lim : Tendsto (fun m ↦
          ε_seq m * Real.log 4 +
            ∑ i : Fin 4, |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ ε_seq m * Real.log 4) atTop (𝓝 0) := by
          simpa using hε_lim.mul_const (Real.log 4)
        have h2 : Tendsto (fun m ↦ ∑ i : Fin 4, |(S m).ξ (θ m i) x₀ - expDistPhi 2 i x₀|)
            atTop (𝓝 0) := by
          have hs := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun i _ ↦
            tendsto_zero_iff_norm_tendsto_zero.1 (sub_self (expDistPhi 2 i x₀) ▸
              (hconv i).sub_const (expDistPhi 2 i x₀))
          simpa [Real.norm_eq_abs] using hs
        simpa using h1.add h2
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_lim
    simpa [hv_x₀] using hdiff_zero.add_const (expDistEnv 2 x₀)
  have hgrad_lim := tendsto_logSumExpApprox_diag_neg_half S θ hconv hgrad_conv
    hε_pos hε_lim hgap_lim
  have hpair : Tendsto (fun m ↦
      (∇ (logSumExpApprox S m (ε_seq m) (θ m)) x₀, logSumExpApprox S m (ε_seq m) (θ m) x₀))
      atTop (𝓝 (Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1], Real.exp (-5 / 4))) := by
    simpa [nhds_prod_eq] using hgrad_lim.prodMk hval_lim
  have hH_lim := (expDistH_continuous.tendsto _).comp hpair
  have hH_val :
      expDistH (Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1]) (Real.exp (-5 / 4)) =
        -1 / 2 * Real.exp (-5 / 2) := by
    have hpos : Real.exp (-5 / 4) ≠ 0 := Real.exp_ne_zero _
    have hnorm : ‖Real.exp (-5 / 4) • WithLp.toLp 2 ![(1 : ℝ), 1]‖ ^ 2 =
        2 * Real.exp (-5 / 2) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, ← Real.exp_nat_mul]
      simp; ring_nf
    rw [expDistH, hnorm]
    split_ifs
    · contradiction
    · rw [abs_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul]
      ring_nf
  rw [hH_val] at hH_lim
  refine ⟨hH_lim, ?_⟩
  have hexp_pos : 0 < Real.exp (-5 / 2) := Real.exp_pos _
  linarith

end MoreauVsLogSumExp

end Papers.arxiv_2602_07770
