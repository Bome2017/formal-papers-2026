module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ioffredi, Stefano Marmi, Matteo
   Tanzi, "Chaos and Synchronization in Financial Leverages Dynamics: Modeling Systemic Risk
   with Coupled Unimodal Maps", arXiv:2601.01505 (v2), https://arxiv.org/abs/2601.01505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01505.SkewProductFiber

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Fixed Point and Standard-Parameter Counterexample in the Skew-Product Regime

This module formalizes Theorem 6 (`\label{thm:fixed}`, `main.tex`, lines 561–565) and the
backward-asymptote $\limsup$ characterization (`main.tex`, lines 550–559) of Ioffredi, Marmi,
and Tanzi (`arXiv:2601.01505v2`), together with intended-domain non-vacuity on the standard
parameter set (`main.tex`, lines 219–225, 456) and a compiling counterexample to the unscaled
formula in `\label{thm:fixed}`:

1. **Theorem 6 (Random Fixed Point, `main.tex`, lines 550–568)**:
   `forcingCoeff` defines
   $A(\lambda) = \gamma^2 \alpha^2 \Sigma_\varepsilon / (1 + \gamma - \lambda)^2$,
   `fiberAsymptote` defines $a_z = (1 + \gamma - z) / (\gamma \alpha \sqrt{(1 - \omega_1)
   \Sigma_\varepsilon})$ (`main.tex`, lines 550–553), and `randomFixedPoint` defines the exact
   invariant random fixed point
   $$x(\pmb{\lambda}) =
     \left((1 - \omega_1) \sum_{i=0}^\infty A(\lambda_{2,-1-i}) \omega_1^i\right)^{-1/2}.$$
   `randomFixedPoint_invariance` proves $f_{\lambda_{2,0}}(x(\pmb{\lambda})) =
   x(\hat{T}(\pmb{\lambda}))$, `randomFixedPoint_unique` proves uniqueness among bounded-away-from-0
   sections, `continuous_randomFixedPoint` establishes continuity on $\hat{I}$ (`main.tex`,
   line 568), `continuousOn_randomFixedPoint_param` establishes joint continuity on
   $[0, 1) \times \hat{I}$, `tendsto_fiberIter_back_asymptote` proves convergence of
   $f^n_{\hat{T}^{-n}(\pmb{\lambda})}(a_{\lambda_{2,-n}})$ to `randomFixedPoint`, and
   `randomFixedPointLimsup_eq` / `randomFixedPointLimsup_invariance` show that the `v2`
   $\limsup$ definition (`main.tex`, lines 555–559) coincides with `randomFixedPoint`.
2. **Standard-parameter invariance, non-vacuity, and normalization counterexample**:
   `one_le_randomFixedPoint_of_forcingCoeff_le_one` shows $x(\pmb{\lambda}) \ge 1$ whenever
   $A(M_2) \le 1$, `stdParams_invariant_Icc` and `stdParams_invariant_Icc_of_mem` prove forward
   invariance of $[1, 100] \subset [1, 1 + \gamma)$ under $T$ at `stdParams` for $\omega = 1/2$
   and across $\omega \in [3/10, 9/10]$ (`main.tex`, line 224), `stdParams_exists_fixedPt`
   establishes an equilibrium $y_* \in [1, 100]$, `stdParams_viableSet_nonempty`,
   `stdParams_heterogeneous_viableSet_nonempty`, and `stdParams_heterogeneous_viableSet_open_rect`
   confirm nonemptiness and open-rectangle containment in $\mathcal{V}$ (`main.tex`, line 456),
   and `unscaledRandomFixedPoint_not_invariance`,
   `stdParams_unscaledRandomFixedPoint_counterexample`, and
   `stdParams_randomFixedPointLimsup_ne_unscaled` show that omitting $(1 - \omega_1)$ violates
   invariance and differs from `randomFixedPointLimsup`.

## Main declarations

- `forcingCoeff`, `randomFixedPoint`, `one_le_randomFixedPoint_of_forcingCoeff_le_one`,
  `randomFixedPoint_invariance`, `fiberIter_randomFixedPoint`, `randomFixedPoint_unique`,
  `continuous_randomFixedPoint`, `continuousOn_randomFixedPoint_param`: Theorem 6 (Random Fixed
  Point), lower bound, and continuity (in the orbit and jointly in $(\omega_1, \pmb{\lambda})$).
- `fiberAsymptote`, `fiberAsymptote_eq_rpow`, `fiberIter_back_asymptote_eq`,
  `tendsto_fiberIter_back_asymptote`, `randomFixedPointLimsup`, `randomFixedPointLimsup_eq`,
  `randomFixedPointLimsup_invariance`: explicit backward-asymptote $\limsup$ characterization.
- `unscaledRandomFixedPoint`, `unscaledRandomFixedPoint_not_invariance`,
  `stdParams_invariant_Icc`, `stdParams_invariant_Icc_of_mem`, `stdParams_exists_fixedPt`,
  `stdParams_viableSet_nonempty`, `stdParams_heterogeneous_viableSet_nonempty`,
  `stdParams_heterogeneous_viableSet_open_rect`,
  `stdParams_unscaledRandomFixedPoint_counterexample`,
  `stdParams_randomFixedPointLimsup_ne_unscaled`: standard-parameter witnesses and normalization
  counterexamples.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.01505v2`), Section 2
(`stdParams`, lines 219–225; invariant interval, line 224), Section 3.1 (`ViableSet`, line 456),
and Section 3.3.1 (`\label{Sec:Skew}`, lines 486–570; $a_z$ and $\limsup$ definition, lines
550–559; `\label{thm:fixed}`, lines 561–565; continuity, line 568).

## Formalization notes

- In `arXiv:2601.01505v2`, `main.tex` (lines 550–559) defines $x(\pmb{\lambda})$ as
  $\limsup_{n \to \infty} f^n_{\hat{T}^{-n}(\pmb{\lambda})}(a_{\lambda_{2,-n}})$ with
  $a_z = (1 + \gamma - z) / (\gamma\alpha\sqrt{(1 - \omega_1)\Sigma_\varepsilon})$, which
  converges to the exact normalized section
  $x(\pmb{\lambda}) =
  \left((1 - \omega_1)\sum_{i=0}^\infty A(\lambda_{2,-1-i})\omega_1^i\right)^{-1/2}$
  (`randomFixedPointLimsup_eq`, `randomFixedPointLimsup_invariance`). In Theorem
  (`\label{thm:fixed}`, `main.tex`, lines 561–565), the closed-form series is still printed as
  $\left(\sum_{i=0}^\infty A(\lambda_{2,-1-i})\omega_1^i\right)^{-1/2}$, omitting $(1 - \omega_1)$
  from $f_y(x) = (\omega_1 / x^2 + (1 - \omega_1)A(y))^{-1/2}$; this discrepancy is witnessed on
  `stdParams` by `stdParams_unscaledRandomFixedPoint_counterexample` and
  `stdParams_randomFixedPointLimsup_ne_unscaled`.
-/

namespace Papers.arxiv_2601_01505

open Filter Topology

@[expose] public section

/-! ### Theorem 6: Random Fixed Point (`\label{thm:fixed}`, `main.tex`, lines 550–568) -/

/-- Forcing coefficient
$A(\lambda) = \frac{\gamma^2 \alpha^2 \Sigma_\varepsilon}{(1 + \gamma - \lambda)^2}$
from `\label{thm:fixed}` (`main.tex`, line 564). -/
noncomputable def forcingCoeff (p : ModelParams) (y : ℝ) : ℝ :=
  p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2

/-- Definitional unfolding for `forcingCoeff`. -/
lemma forcingCoeff_def (p : ModelParams) (y : ℝ) :
    forcingCoeff p y = p.γ ^ 2 * p.α ^ 2 * p.sigmaEps / (1 + p.γ - y) ^ 2 :=
  rfl

/-- Connection between `fiberMap` and `forcingCoeff`:
$f_y(x) = (\omega_1 / x^2 + (1 - \omega_1) A(y))^{-1/2}$. -/
lemma fiberMap_eq_forcingCoeff (p : ModelParams) (ω₁ y x : ℝ) :
    fiberMap p ω₁ y x = (ω₁ / x ^ 2 + (1 - ω₁) * forcingCoeff p y) ^ (-(1 / 2 : ℝ)) := by
  simp only [fiberMap_def, forcingCoeff_def]
  ring_nf

/-- Random fixed point $x(\pmb{\lambda})$ for the forced bank (`\label{thm:fixed}`, repaired with
the $(1 - \omega_1)$ normalization factor):
$$x(\pmb{\lambda}) =
  \left((1 - \omega_1) \sum_{i=0}^\infty A(\lambda_{2,-1-i}) \omega_1^i\right)^{-1/2}.$$ -/
noncomputable def randomFixedPoint (p : ModelParams) (ω₁ : ℝ) (η : ℤ → ℝ) : ℝ :=
  ((1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding for `randomFixedPoint`. -/
lemma randomFixedPoint_def (p : ModelParams) (ω₁ : ℝ) (η : ℤ → ℝ) :
    randomFixedPoint p ω₁ η =
      ((1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Summability of the backward series $\sum_{i=0}^\infty A(\eta(-1-i)) \omega_1^i$ when
$\omega_1 \in [0, 1)$ and $\eta(k) \in [1, M_2]$ ($M_2 < 1 + \gamma$). -/
lemma summable_forcingCoeff_mul_pow (p : ModelParams) {ω₁ M₂ : ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1)
    (hM₂ : M₂ < 1 + p.γ) {η : ℤ → ℝ} (hη : ∀ k : ℤ, η k ∈ Set.Icc (1 : ℝ) M₂) :
    Summable (fun i : ℕ ↦ forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i) := by
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  set Amax : ℝ := forcingCoeff p M₂
  have hAmax_pos : 0 < Amax := by
    dsimp [Amax, forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, hdenom_M₂]
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
    ((summable_geometric_of_lt_one hω0 hω1).mul_left Amax)
  · have hk := hη (-1 - (i : ℤ))
    have hdk : 0 < 1 + p.γ - η (-1 - (i : ℤ)) := by linarith [hk.2]
    dsimp [forcingCoeff]
    exact mul_nonneg (div_nonneg (by positivity [p.hγ, p.hα, p.hSigma]) (sq_nonneg _))
      (pow_nonneg hω0 i)
  · have hk := hη (-1 - (i : ℤ))
    have hd_lo : 1 + p.γ - M₂ ≤ 1 + p.γ - η (-1 - (i : ℤ)) := by linarith [hk.2]
    have hA_le : forcingCoeff p (η (-1 - (i : ℤ))) ≤ Amax := by
      dsimp [Amax, forcingCoeff]; gcongr; positivity [p.hγ, p.hα, p.hSigma]
    exact mul_le_mul_of_nonneg_right hA_le (pow_nonneg hω0 i)

private lemma randomFixedPoint_base_pos (p : ModelParams) {ω₁ M₂ : ℝ} (hω0 : 0 ≤ ω₁)
    (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ) {η : ℤ → ℝ}
    (hη : ∀ k : ℤ, η k ∈ Set.Icc (1 : ℝ) M₂) :
    0 < (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i := by
  have hsum := summable_forcingCoeff_mul_pow p hω0 hω1 hM₂ hη
  have h0_pos : 0 < forcingCoeff p (η (-1 - (0 : ℕ))) * ω₁ ^ 0 := by
    have hk := hη (-1 - (0 : ℕ))
    have hdk : 0 < 1 + p.γ - η (-1 - (0 : ℕ)) := by linarith [hk.2]
    dsimp [forcingCoeff]
    simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one] at hdk ⊢
    positivity [p.hγ, p.hα, p.hSigma, hdk]
  have htsum_pos : 0 < ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i :=
    hsum.tsum_pos (fun i ↦ by
      have hk := hη (-1 - (i : ℤ))
      have hdk : 0 < 1 + p.γ - η (-1 - (i : ℤ)) := by linarith [hk.2]
      dsimp [forcingCoeff]
      exact mul_nonneg (div_nonneg (by positivity [p.hγ, p.hα, p.hSigma]) (sq_nonneg _))
        (pow_nonneg hω0 i)) 0 h0_pos
  exact mul_pos (sub_pos.mpr hω1) htsum_pos

/-- Positivity and uniform upper/lower bounds on `randomFixedPoint p ω₁ η` for
$\omega_1 \in [0, 1)$ and $\eta(k) \in [1, M_2]$ ($M_2 < 1 + \gamma$). -/
lemma randomFixedPoint_pos_and_bounds (p : ModelParams) {ω₁ M₂ : ℝ} (hω0 : 0 ≤ ω₁)
    (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ) {η : ℤ → ℝ} (hη : ∀ k : ℤ, η k ∈ Set.Icc (1 : ℝ) M₂) :
    0 < randomFixedPoint p ω₁ η ∧
      (forcingCoeff p M₂) ^ (-(1 / 2 : ℝ)) ≤ randomFixedPoint p ω₁ η ∧
      randomFixedPoint p ω₁ η ≤ (forcingCoeff p 1) ^ (-(1 / 2 : ℝ)) := by
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  have hd1 : 0 < 1 + p.γ - 1 := by linarith [p.hγ]
  have hAmin_pos : 0 < forcingCoeff p 1 := by
    dsimp [forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, hd1]
  have hAmax_pos : 0 < forcingCoeff p M₂ := by
    dsimp [forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, hdenom_M₂]
  have hsum := summable_forcingCoeff_mul_pow p hω0 hω1 hM₂ hη
  have hgeom := summable_geometric_of_lt_one hω0 hω1
  have hlo_term : ∀ i : ℕ, forcingCoeff p 1 * ω₁ ^ i ≤
      forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i := by
    intro i
    have hk := hη (-1 - (i : ℤ))
    have hd_hi : 1 + p.γ - η (-1 - (i : ℤ)) ≤ 1 + p.γ - 1 := by linarith [hk.1]
    have hd_pos : 0 < 1 + p.γ - η (-1 - (i : ℤ)) := by linarith [hk.2]
    have hA_ge : forcingCoeff p 1 ≤ forcingCoeff p (η (-1 - (i : ℤ))) := by
      dsimp [forcingCoeff]; gcongr; positivity [p.hγ, p.hα, p.hSigma]
    exact mul_le_mul_of_nonneg_right hA_ge (pow_nonneg hω0 i)
  have hhi_term : ∀ i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i ≤
      forcingCoeff p M₂ * ω₁ ^ i := by
    intro i
    have hk := hη (-1 - (i : ℤ))
    have hd_lo : 1 + p.γ - M₂ ≤ 1 + p.γ - η (-1 - (i : ℤ)) := by linarith [hk.2]
    have hA_le : forcingCoeff p (η (-1 - (i : ℤ))) ≤ forcingCoeff p M₂ := by
      dsimp [forcingCoeff]; gcongr; positivity [p.hγ, p.hα, p.hSigma]
    exact mul_le_mul_of_nonneg_right hA_le (pow_nonneg hω0 i)
  have htsum_lo : forcingCoeff p 1 * (1 - ω₁)⁻¹ ≤
      ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i := by
    calc
      forcingCoeff p 1 * (1 - ω₁)⁻¹ = ∑' i : ℕ, forcingCoeff p 1 * ω₁ ^ i := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hω0 hω1]
      _ ≤ ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i :=
        Summable.tsum_le_tsum hlo_term (hgeom.mul_left _) hsum
  have htsum_hi : ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i ≤
      forcingCoeff p M₂ * (1 - ω₁)⁻¹ := by
    calc
      ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i
          ≤ ∑' i : ℕ, forcingCoeff p M₂ * ω₁ ^ i :=
            Summable.tsum_le_tsum hhi_term hsum (hgeom.mul_left _)
      _ = forcingCoeff p M₂ * (1 - ω₁)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hω0 hω1]
  have h1ω : 0 < 1 - ω₁ := sub_pos.mpr hω1
  have hprod_lo : forcingCoeff p 1 ≤
      (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i := by
    calc
      forcingCoeff p 1 = (1 - ω₁) * (forcingCoeff p 1 * (1 - ω₁)⁻¹) := by
        field_simp [h1ω.ne']
      _ ≤ (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i :=
        mul_le_mul_of_nonneg_left htsum_lo h1ω.le
  have hprod_hi : (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i ≤
      forcingCoeff p M₂ := by
    calc
      (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i
          ≤ (1 - ω₁) * (forcingCoeff p M₂ * (1 - ω₁)⁻¹) :=
            mul_le_mul_of_nonneg_left htsum_hi h1ω.le
      _ = forcingCoeff p M₂ := by field_simp [h1ω.ne']
  have hprod_pos : 0 < (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i :=
    lt_of_lt_of_le hAmin_pos hprod_lo
  refine ⟨Real.rpow_pos_of_pos hprod_pos _, ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_nonpos hprod_pos hprod_hi (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  · exact Real.rpow_le_rpow_of_nonpos hAmin_pos hprod_lo (by norm_num : -(1 / 2 : ℝ) ≤ 0)

/-- Whenever $A(M_2) \le 1$ (e.g. at `stdParams` for $M_2 \le 100$), every forcing orbit
$\pmb{\lambda} \in \hat{I}$ with $I \subseteq [1, M_2]$ satisfies $x(\pmb{\lambda}) \ge 1$. -/
theorem one_le_randomFixedPoint_of_forcingCoeff_le_one (p : ModelParams) {ω₁ M₂ : ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hA_le_one : forcingCoeff p M₂ ≤ 1)
    {η : ℤ → ℝ} (hη : ∀ k : ℤ, η k ∈ Set.Icc (1 : ℝ) M₂) :
    1 ≤ randomFixedPoint p ω₁ η := by
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  have hAmax_pos : 0 < forcingCoeff p M₂ := by
    dsimp [forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, hdenom_M₂]
  exact le_trans
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hAmax_pos hA_le_one (by norm_num))
    (randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂ hη).2.1

/-- **Theorem 6 (Random Fixed Point, `main.tex`, lines 561–565)**:
for $\omega_1 \in [0, 1)$ and any forcing orbit $\pmb{\lambda} \in \hat{I}$ with
$I \subseteq [1, M_2]$ ($M_2 < 1 + \gamma$),
$$f_{\lambda_{2,0}}(x(\pmb{\lambda})) = x(\hat{T}(\pmb{\lambda})).$$ -/
theorem randomFixedPoint_invariance (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I) :
    fiberMap p ω₁ (η.1 0) (randomFixedPoint p ω₁ η.1) =
      randomFixedPoint p ω₁ (naturalExtShift p ω₂ I η).1 := by
  have hη_mem : ∀ k : ℤ, η.1 k ∈ Set.Icc (1 : ℝ) M₂ := fun k ↦ hI (η.2 k).1
  have hη_shift_mem : ∀ k : ℤ, (naturalExtShift p ω₂ I η).1 k ∈ Set.Icc (1 : ℝ) M₂ := fun k ↦
    hη_mem (k + 1)
  have hx_sq_inv : 1 / (randomFixedPoint p ω₁ η.1) ^ 2 =
      (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i := by
    set S : ℝ := (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i
    have hS_pos : 0 < S := randomFixedPoint_base_pos p hω0 hω1 hM₂ hη_mem
    dsimp [randomFixedPoint]
    rw [one_div, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hS_pos.le,
      ← Real.rpow_neg hS_pos.le]
    norm_num
  have hsum_shift := summable_forcingCoeff_mul_pow p hω0 hω1 hM₂ hη_shift_mem
  have hsplit : ∑' i : ℕ, forcingCoeff p ((naturalExtShift p ω₂ I η).1 (-1 - (i : ℤ))) * ω₁ ^ i =
      forcingCoeff p (η.1 0) +
        ω₁ * ∑' i : ℕ, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i := by
    rw [hsum_shift.tsum_eq_zero_add]
    have h0 : forcingCoeff p ((naturalExtShift p ω₂ I η).1 (-1 - ((0 : ℕ) : ℤ))) * ω₁ ^ 0 =
        forcingCoeff p (η.1 0) := by
      simp
    rw [h0]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    simp only [naturalExtShift_apply_val, Nat.cast_add, Nat.cast_one]
    have hidx : (-1 - ((i : ℤ) + 1) + 1) = -1 - (i : ℤ) := by ring
    rw [hidx, pow_succ']
    ring
  rw [fiberMap_eq_forcingCoeff, div_eq_mul_one_div, hx_sq_inv, randomFixedPoint_def, hsplit]
  congr 1
  ring

/-- Iterate invariance: $f^n_{\pmb{\lambda}}(x(\pmb{\lambda})) = x(\hat{T}^n(\pmb{\lambda}))$
for all $n \in \mathbb{N}$. -/
lemma fiberIter_randomFixedPoint (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I) (n : ℕ) :
    fiberIter p ω₁ η.1 n (randomFixedPoint p ω₁ η.1) =
      randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[n] η).1 := by
  induction n generalizing η with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih (naturalExtShift p ω₂ I η),
      ← randomFixedPoint_invariance p hω0 hω1 hM₂ hI η, fiberIter_add (m := n) (n := 1)]
    rfl

/-- Uniqueness of the random fixed point among uniformly positive, bounded invariant sections
$g : \hat{I} \to [c_0, C_0]$ ($0 < c_0 \le C_0$). -/
theorem randomFixedPoint_unique (p : ModelParams) {ω₁ ω₂ M₂ c₀ C₀ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (hc₀ : 0 < c₀)
    {g : NaturalExt p ω₂ I → ℝ}
    (hg_bnd : ∀ η, g η ∈ Set.Icc c₀ C₀)
    (hg_inv : ∀ η, fiberMap p ω₁ (η.1 0) (g η) = g (naturalExtShift p ω₂ I η))
    (η : NaturalExt p ω₂ I) :
    g η = randomFixedPoint p ω₁ η.1 := by
  have hg_iter : ∀ (ζ : NaturalExt p ω₂ I) (n : ℕ),
      fiberIter p ω₁ ζ.1 n (g ζ) = g ((naturalExtShift p ω₂ I)^[n] ζ) := by
    intro ζ n
    induction n generalizing ζ with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, ← ih (naturalExtShift p ω₂ I ζ), ← hg_inv ζ,
        fiberIter_add (m := n) (n := 1)]
      rfl
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  have hd1 : 0 < 1 + p.γ - 1 := by linarith [p.hγ]
  have hAmin_pos : 0 < forcingCoeff p 1 := by
    dsimp [forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, hd1]
  have hAmax_pos : 0 < forcingCoeff p M₂ := by
    dsimp [forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, hdenom_M₂]
  set c : ℝ := min c₀ ((forcingCoeff p M₂) ^ (-(1 / 2 : ℝ)))
  set C : ℝ := max C₀ ((forcingCoeff p 1) ^ (-(1 / 2 : ℝ)))
  have hc_pos : 0 < c := lt_min hc₀ (Real.rpow_pos_of_pos hAmax_pos _)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (lt_of_lt_of_le hc₀ ((hg_bnd η).1.trans (hg_bnd η).2)) (le_max_left _ _)
  set Bmin : ℝ := (1 - ω₁) * forcingCoeff p 1
  have hBmin_pos : 0 < Bmin := mul_pos (sub_pos.mpr hω1) hAmin_pos
  set q : ℝ := ω₁ / (ω₁ + Bmin * c ^ 2)
  have hq0 : 0 ≤ q := div_nonneg hω0 (by positivity)
  have hq1 : q < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos hc_pos]
  have hbound : ∀ n : ℕ, |g η - randomFixedPoint p ω₁ η.1| ≤ (2 * C) * q ^ n := by
    intro n
    let Tsymm := (naturalExtShift p ω₂ I).symm
    let ζ : NaturalExt p ω₂ I := Tsymm^[n] η
    have hshift_eq : (naturalExtShift p ω₂ I)^[n] ζ = η := by
      dsimp [ζ, Tsymm]
      exact Function.RightInverse.iterate (naturalExtShift p ω₂ I).right_inv n η
    have hg_eq : g η = fiberIter p ω₁ ζ.1 n (g ζ) := by
      rw [hg_iter ζ n, hshift_eq]
    have hx_eq : randomFixedPoint p ω₁ η.1 =
        fiberIter p ω₁ ζ.1 n (randomFixedPoint p ω₁ ζ.1) := by
      rw [fiberIter_randomFixedPoint p hω0 hω1 hM₂ hI ζ n, hshift_eq]
    have hproj : ∀ k : ℕ,
        projectiveDist (fiberIter p ω₁ ζ.1 k (g ζ))
          (fiberIter p ω₁ ζ.1 k (randomFixedPoint p ω₁ ζ.1)) ≤
          q ^ k * projectiveDist (g ζ) (randomFixedPoint p ω₁ ζ.1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hgk : fiberIter p ω₁ ζ.1 k (g ζ) = g ((naturalExtShift p ω₂ I)^[k] ζ) :=
          hg_iter ζ k
        have hxk : fiberIter p ω₁ ζ.1 k (randomFixedPoint p ω₁ ζ.1) =
            randomFixedPoint p ω₁ ((naturalExtShift p ω₂ I)^[k] ζ).1 :=
          fiberIter_randomFixedPoint p hω0 hω1 hM₂ hI ζ k
        have h1_bnd := hg_bnd ((naturalExtShift p ω₂ I)^[k] ζ)
        have h2_bnd := randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂
          (fun m ↦ hI (((naturalExtShift p ω₂ I)^[k] ζ).2 m).1)
        have hu_c : c ≤ fiberIter p ω₁ ζ.1 k (g ζ) := by
          rw [hgk]; exact le_trans (min_le_left _ _) h1_bnd.1
        have hv_c : c ≤ fiberIter p ω₁ ζ.1 k (randomFixedPoint p ω₁ ζ.1) := by
          rw [hxk]; exact le_trans (min_le_right _ _) h2_bnd.2.1
        have hu_pos : 0 < fiberIter p ω₁ ζ.1 k (g ζ) := lt_of_lt_of_le hc_pos hu_c
        have hv_pos : 0 < fiberIter p ω₁ ζ.1 k (randomFixedPoint p ω₁ ζ.1) :=
          lt_of_lt_of_le hc_pos hv_c
        set B := (1 - ω₁) * forcingCoeff p (ζ.1 (k : ℤ))
        have hzk := hI (ζ.2 (k : ℤ)).1
        have hd_hi : 1 + p.γ - ζ.1 (k : ℤ) ≤ 1 + p.γ - 1 := by linarith [hzk.1]
        have hd_pos : 0 < 1 + p.γ - ζ.1 (k : ℤ) := by linarith [hzk.2]
        have hB_ge : Bmin ≤ B := by
          dsimp [Bmin, B, forcingCoeff]
          gcongr
          positivity [sub_pos.mpr hω1, p.hγ, p.hα, p.hSigma]
        have hB_pos : 0 < B := lt_of_lt_of_le hBmin_pos hB_ge
        simp only [fiberIter_succ, fiberMap_eq_forcingCoeff]
        have hstep := projectiveDist_step_le hω0 hB_pos hu_pos hv_pos
        have hm_c : c ≤ min (fiberIter p ω₁ ζ.1 k (g ζ))
            (fiberIter p ω₁ ζ.1 k (randomFixedPoint p ω₁ ζ.1)) := le_min hu_c hv_c
        have hq_step : ω₁ / (ω₁ + B * min (fiberIter p ω₁ ζ.1 k (g ζ))
            (fiberIter p ω₁ ζ.1 k (randomFixedPoint p ω₁ ζ.1)) ^ 2) ≤ q := by
          dsimp [q]; gcongr
        calc
          projectiveDist _ _ ≤ _ := hstep
          _ ≤ q * projectiveDist (fiberIter p ω₁ ζ.1 k (g ζ))
                (fiberIter p ω₁ ζ.1 k (randomFixedPoint p ω₁ ζ.1)) :=
              mul_le_mul_of_nonneg_right hq_step (projectiveDist_nonneg hu_pos hv_pos)
          _ ≤ q * (q ^ k * projectiveDist (g ζ) (randomFixedPoint p ω₁ ζ.1)) :=
              mul_le_mul_of_nonneg_left ih hq0
          _ = q ^ (k + 1) * projectiveDist (g ζ) (randomFixedPoint p ω₁ ζ.1) := by ring
    have hη_g := hg_bnd η
    have hη_x := randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂ (fun m ↦ hI (η.2 m).1)
    have hζ_g := hg_bnd ζ
    have hζ_x := randomFixedPoint_pos_and_bounds p hω0 hω1 hM₂ (fun m ↦ hI (ζ.2 m).1)
    have hpd0_le_one : projectiveDist (g ζ) (randomFixedPoint p ω₁ ζ.1) ≤ 1 := by
      rw [projectiveDist_def, div_le_one (by linarith [hζ_g.1, hζ_x.1])]
      rw [abs_le]
      refine ⟨by linarith [hζ_g.1, hζ_x.1], by linarith [hζ_g.1, hζ_x.1]⟩
    have hsum_le : g η + randomFixedPoint p ω₁ η.1 ≤ 2 * C := by
      have h1 : g η ≤ C := le_trans hη_g.2 (le_max_left _ _)
      have h2 : randomFixedPoint p ω₁ η.1 ≤ C := le_trans hη_x.2.2 (le_max_right _ _)
      linarith
    have hpos_sum : 0 < g η + randomFixedPoint p ω₁ η.1 := by linarith [hη_g.1, hη_x.1]
    rw [abs_sub_eq_add_mul_projectiveDist hpos_sum.ne']
    have hpd_n : projectiveDist (g η) (randomFixedPoint p ω₁ η.1) ≤ q ^ n := by
      rw [hg_eq, hx_eq]
      calc
        projectiveDist (fiberIter p ω₁ ζ.1 n (g ζ))
            (fiberIter p ω₁ ζ.1 n (randomFixedPoint p ω₁ ζ.1))
            ≤ q ^ n * projectiveDist (g ζ) (randomFixedPoint p ω₁ ζ.1) := hproj n
        _ ≤ q ^ n * 1 := mul_le_mul_of_nonneg_left hpd0_le_one (pow_nonneg hq0 n)
        _ = q ^ n := mul_one _
    calc
      (g η + randomFixedPoint p ω₁ η.1) * projectiveDist (g η) (randomFixedPoint p ω₁ η.1)
          ≤ (2 * C) * projectiveDist (g η) (randomFixedPoint p ω₁ η.1) :=
            mul_le_mul_of_nonneg_right hsum_le
              (projectiveDist_nonneg (lt_of_lt_of_le hc₀ hη_g.1) hη_x.1)
      _ ≤ (2 * C) * q ^ n := mul_le_mul_of_nonneg_left hpd_n (by positivity)
  have hlim_zero : Tendsto (fun n : ℕ ↦ (2 * C) * q ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2 * C)
  have hzero : |g η - randomFixedPoint p ω₁ η.1| = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_zero hbound) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- Continuity of the random fixed point $x(\pmb{\lambda})$ on $\hat{I}$ (`main.tex`, line 568). -/
theorem continuous_randomFixedPoint (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) :
    Continuous (fun η : NaturalExt p ω₂ I ↦ randomFixedPoint p ω₁ η.1) := by
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  set Amax : ℝ := forcingCoeff p M₂
  have hAmax_pos : 0 < Amax := by
    dsimp [Amax, forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, hdenom_M₂]
  have hcont_tsum : Continuous (fun η : NaturalExt p ω₂ I ↦
      ∑' i : ℕ, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i) := by
    refine continuous_tsum (fun i ↦ ?_) ((summable_geometric_of_lt_one hω0 hω1).mul_left Amax)
      (fun i η ↦ ?_)
    · have hcoord : Continuous (fun η : NaturalExt p ω₂ I ↦ η.1 (-1 - (i : ℤ))) :=
        (continuous_apply (-1 - (i : ℤ))).comp continuous_subtype_val
      have hA_cont : ContinuousOn (forcingCoeff p) I := by
        intro y hy
        have hdy : 1 + p.γ - y ≠ 0 := by linarith [(hI hy).2]
        unfold forcingCoeff
        fun_prop (disch := exact pow_ne_zero 2 hdy)
      have hcomp := hA_cont.comp_continuous hcoord (fun η ↦ (η.2 (-1 - (i : ℤ))).1)
      exact hcomp.mul continuous_const
    · have hk := hI (η.2 (-1 - (i : ℤ))).1
      have hdk : 0 < 1 + p.γ - η.1 (-1 - (i : ℤ)) := by linarith [hk.2]
      have hd_lo : 1 + p.γ - M₂ ≤ 1 + p.γ - η.1 (-1 - (i : ℤ)) := by linarith [hk.2]
      have hA_nonneg : 0 ≤ forcingCoeff p (η.1 (-1 - (i : ℤ))) := by
        dsimp [forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma]
      have hA_le : forcingCoeff p (η.1 (-1 - (i : ℤ))) ≤ Amax := by
        dsimp [Amax, forcingCoeff]; gcongr; positivity [p.hγ, p.hα, p.hSigma]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA_nonneg (pow_nonneg hω0 i))]
      exact mul_le_mul_of_nonneg_right hA_le (pow_nonneg hω0 i)
  have hprod_cont : Continuous (fun η : NaturalExt p ω₂ I ↦
      (1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i) :=
    continuous_const.mul hcont_tsum
  refine Continuous.rpow_const hprod_cont fun η ↦
    Or.inl (randomFixedPoint_base_pos p hω0 hω1 hM₂ fun k ↦ hI (η.2 k).1).ne'

/-- Joint continuity of the random fixed point $(\omega_1, \pmb{\lambda}) \mapsto
x_{\omega_1}(\pmb{\lambda})$ on $[0, 1) \times \hat{I}$ (`main.tex`, line 568). -/
theorem continuousOn_randomFixedPoint_param (p : ModelParams) {ω₂ M₂ : ℝ} {I : Set ℝ}
    (hM₂ : M₂ < 1 + p.γ) (hI : I ⊆ Set.Icc (1 : ℝ) M₂) :
    ContinuousOn (fun q : ℝ × NaturalExt p ω₂ I ↦ randomFixedPoint p q.1 q.2.1)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) := by
  rintro ⟨ω₁, η⟩ hq₀
  have hω0 : 0 ≤ ω₁ := hq₀.1.1
  have hω1 : ω₁ < 1 := hq₀.1.2
  set r : ℝ := (ω₁ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hωr : ω₁ < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  set Amax : ℝ := forcingCoeff p M₂
  have hAmax_pos : 0 < Amax := by
    dsimp [Amax, forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, hdenom_M₂]
  set S : Set (ℝ × NaturalExt p ω₂ I) := Set.Ico (0 : ℝ) r ×ˢ Set.univ
  have hcont_tsum_S : ContinuousOn (fun q : ℝ × NaturalExt p ω₂ I ↦
      ∑' i : ℕ, forcingCoeff p (q.2.1 (-1 - (i : ℤ))) * q.1 ^ i) S := by
    refine continuousOn_tsum (fun i ↦ ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left Amax)
      (fun i q hq ↦ ?_)
    · have hcoord : Continuous (fun q : ℝ × NaturalExt p ω₂ I ↦ q.2.1 (-1 - (i : ℤ))) :=
        (continuous_apply (-1 - (i : ℤ))).comp (continuous_subtype_val.comp continuous_snd)
      have hA_cont : ContinuousOn (forcingCoeff p) I := by
        intro y hy
        have hdy : 1 + p.γ - y ≠ 0 := by linarith [(hI hy).2]
        unfold forcingCoeff
        fun_prop (disch := exact pow_ne_zero 2 hdy)
      have hcomp := hA_cont.comp_continuous hcoord (fun q ↦ (q.2.2 (-1 - (i : ℤ))).1)
      exact (hcomp.mul (continuous_fst.pow i)).continuousOn
    · have hq0_le : 0 ≤ q.1 := hq.1.1
      have hqr_le : q.1 ≤ r := hq.1.2.le
      have hk := hI (q.2.2 (-1 - (i : ℤ))).1
      have hd_lo : 1 + p.γ - M₂ ≤ 1 + p.γ - q.2.1 (-1 - (i : ℤ)) := by linarith [hk.2]
      have hA_nonneg : 0 ≤ forcingCoeff p (q.2.1 (-1 - (i : ℤ))) := by
        dsimp [forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma]
      have hA_le : forcingCoeff p (q.2.1 (-1 - (i : ℤ))) ≤ Amax := by
        dsimp [Amax, forcingCoeff]; gcongr; positivity [p.hγ, p.hα, p.hSigma]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA_nonneg (pow_nonneg hq0_le i))]
      exact mul_le_mul hA_le (pow_le_pow_left₀ hq0_le hqr_le i) (pow_nonneg hq0_le i) hAmax_pos.le
  have hS_mem : S ∈ 𝓝[Set.Ico (0 : ℝ) 1 ×ˢ Set.univ] (ω₁, η) := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio r ×ˢ Set.univ, isOpen_Iio.prod isOpen_univ,
      ⟨hωr, trivial⟩, ?_⟩
    rintro ⟨ω, ζ⟩ ⟨hopen, hmem⟩
    exact ⟨⟨hmem.1.1, hopen.1⟩, trivial⟩
  have hcont_tsum_at : ContinuousWithinAt
      (fun q : ℝ × NaturalExt p ω₂ I ↦
        ∑' i : ℕ, forcingCoeff p (q.2.1 (-1 - (i : ℤ))) * q.1 ^ i)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) (ω₁, η) :=
    (hcont_tsum_S.continuousWithinAt ⟨⟨hω0, hωr⟩, trivial⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hS_mem))
  have hprod_at : ContinuousWithinAt
      (fun q : ℝ × NaturalExt p ω₂ I ↦
        (1 - q.1) * ∑' i : ℕ, forcingCoeff p (q.2.1 (-1 - (i : ℤ))) * q.1 ^ i)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) (ω₁, η) :=
    (continuous_const.sub continuous_fst).continuousWithinAt.mul hcont_tsum_at
  exact hprod_at.rpow_const
    (Or.inl (randomFixedPoint_base_pos p hω0 hω1 hM₂ fun k ↦ hI (η.2 k).1).ne')

/-- Horizontal asymptote $a_z$ of the fiber map $f_z(x)$ as $x \to \infty$
(`main.tex`, lines 550–553):
$$a_z = \frac{1 + \gamma - z}{\gamma \alpha \sqrt{(1 - \omega_1)\Sigma_\varepsilon}}.$$ -/
noncomputable def fiberAsymptote (p : ModelParams) (ω₁ z : ℝ) : ℝ :=
  (1 + p.γ - z) / (p.γ * p.α * Real.sqrt ((1 - ω₁) * p.sigmaEps))

/-- Definitional unfolding for `fiberAsymptote`. -/
lemma fiberAsymptote_def (p : ModelParams) (ω₁ z : ℝ) :
    fiberAsymptote p ω₁ z =
      (1 + p.γ - z) / (p.γ * p.α * Real.sqrt ((1 - ω₁) * p.sigmaEps)) :=
  rfl

/-- Power-law identity $a_z = ((1 - \omega_1) A(z))^{-1/2}$ for $\omega_1 < 1$ and
$z < 1 + \gamma$. -/
lemma fiberAsymptote_eq_rpow (p : ModelParams) {ω₁ z : ℝ} (hω1 : ω₁ < 1) (hz : z < 1 + p.γ) :
    fiberAsymptote p ω₁ z = ((1 - ω₁) * forcingCoeff p z) ^ (-(1 / 2 : ℝ)) := by
  have h1ω : 0 < 1 - ω₁ := sub_pos.mpr hω1
  have hdz : 0 < 1 + p.γ - z := sub_pos.mpr hz
  have ha_pos : 0 < fiberAsymptote p ω₁ z := by
    rw [fiberAsymptote_def]
    positivity [p.hγ, p.hα, p.hSigma, h1ω, hdz]
  have hB_pos : 0 < (1 - ω₁) * forcingCoeff p z := by
    rw [forcingCoeff_def]
    positivity [p.hγ, p.hα, p.hSigma, h1ω, hdz]
  have ha_sq : (fiberAsymptote p ω₁ z) ^ 2 = ((1 - ω₁) * forcingCoeff p z)⁻¹ := by
    rw [fiberAsymptote_def, forcingCoeff_def, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg h1ω.le p.hSigma.le)]
    field_simp [p.hγ.ne', p.hα.ne', p.hSigma.ne', h1ω.ne', hdz.ne']
  calc
    fiberAsymptote p ω₁ z = ((fiberAsymptote p ω₁ z) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le]
      norm_num
    _ = (((1 - ω₁) * forcingCoeff p z)⁻¹) ^ (1 / 2 : ℝ) := by rw [ha_sq]
    _ = ((1 - ω₁) * forcingCoeff p z) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.inv_rpow hB_pos.le, ← Real.rpow_neg hB_pos.le]

private lemma naturalExtShift_symm_iterate_apply_val (p : ModelParams) (ω₂ : ℝ) (I : Set ℝ)
    (n : ℕ) (η : NaturalExt p ω₂ I) (i : ℤ) :
    ((naturalExtShift p ω₂ I).symm^[n] η).1 i = η.1 (i - (n : ℤ)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', naturalExtShift_symm_apply_val, ih, Nat.cast_add,
      Nat.cast_one]
    exact congrArg η.1 (by ring)

private lemma fiberIter_eq_rpow_sum (p : ModelParams) {ω₁ : ℝ} (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1)
    {ζ : ℤ → ℝ} {k : ℕ} (hζ : ∀ m : ℕ, m < k → ζ (m : ℤ) < 1 + p.γ)
    {x : ℝ} (hx : 0 < x) :
    fiberIter p ω₁ ζ k x =
      (ω₁ ^ k / x ^ 2 +
        (1 - ω₁) *
          ∑ i ∈ Finset.range k, forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i) ^
        (-(1 / 2 : ℝ)) := by
  induction k with
  | zero =>
    simp only [fiberIter_zero, pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    rw [one_div, Real.inv_rpow (sq_nonneg x), ← Real.rpow_neg (sq_nonneg x),
      ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    norm_num
  | succ k ih =>
    have hζ_k : ∀ m : ℕ, m < k → ζ (m : ℤ) < 1 + p.γ := fun m hm ↦ hζ m (Nat.lt_succ_of_lt hm)
    have hζk : ζ (k : ℤ) < 1 + p.γ := hζ k (Nat.lt_succ_self k)
    set S : ℝ := ω₁ ^ k / x ^ 2 +
      (1 - ω₁) * ∑ i ∈ Finset.range k, forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i
    have hterm_nonneg : ∀ i ∈ Finset.range k,
        0 ≤ forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i := by
      intro i hi
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hidx_eq : ((k : ℤ) - 1 - (i : ℤ)) = ((k - 1 - i : ℕ) : ℤ) := by omega
      have hdm : 0 < 1 + p.γ - ζ ((k : ℤ) - 1 - (i : ℤ)) := by
        rw [hidx_eq]
        exact sub_pos.mpr (hζ_k (k - 1 - i) (by omega))
      rw [forcingCoeff_def]
      exact mul_nonneg (div_nonneg (by positivity [p.hγ, p.hα, p.hSigma]) (sq_nonneg _))
        (pow_nonneg hω0 i)
    have hS_pos : 0 < S := by
      have hterm1 : 0 ≤ ω₁ ^ k / x ^ 2 := div_nonneg (pow_nonneg hω0 k) (sq_nonneg x)
      cases k with
      | zero => simpa [S] using div_pos one_pos (sq_pos_of_pos hx)
      | succ m =>
        have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
        have h0_le : forcingCoeff p (ζ (m : ℤ)) ≤
            ∑ i ∈ Finset.range (m + 1),
              forcingCoeff p (ζ (((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i := by
          simpa using Finset.single_le_sum hterm_nonneg h0_mem
        have hdm : 0 < 1 + p.γ - ζ (m : ℤ) := sub_pos.mpr (hζ_k m (Nat.lt_succ_self m))
        have h0_pos : 0 < forcingCoeff p (ζ (m : ℤ)) := by
          rw [forcingCoeff_def]; positivity [p.hγ, p.hα, p.hSigma, hdm]
        have hsum_pos : 0 < (1 - ω₁) * ∑ i ∈ Finset.range (m + 1),
            forcingCoeff p (ζ (((m + 1 : ℕ) : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i :=
          mul_pos (sub_pos.mpr hω1) (lt_of_lt_of_le h0_pos h0_le)
        exact add_pos_of_nonneg_of_pos hterm1 hsum_pos
    have hinv_sq : 1 / (fiberIter p ω₁ ζ k x) ^ 2 = S := by
      rw [ih hζ_k, one_div, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hS_pos.le,
        ← Real.rpow_neg hS_pos.le]
      norm_num
    rw [fiberIter_succ, fiberMap_eq_forcingCoeff, div_eq_mul_one_div, hinv_sq]
    congr 1
    have hsum_split : ∑ i ∈ Finset.range (k + 1),
        forcingCoeff p (ζ (((k + 1 : ℕ) : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i =
        (∑ i ∈ Finset.range k,
          forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * (ω₁ * ω₁ ^ i)) +
          forcingCoeff p (ζ (k : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, pow_zero, mul_one]
      have h0_idx : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [h0_idx]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_idx : (k : ℤ) - ((i : ℤ) + 1) = (k : ℤ) - 1 - (i : ℤ) := by ring
      rw [hi_idx, pow_succ']
    have hpull : ∑ i ∈ Finset.range k,
        forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * (ω₁ * ω₁ ^ i) =
        ω₁ * ∑ i ∈ Finset.range k, forcingCoeff p (ζ ((k : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_split, hpull, pow_succ']
    dsimp [S]
    ring

/-- Exact closed-form evaluation of the $n$-step backward fiber iterate starting at the
asymptote $a_{\lambda_{2,-n}}$ (`main.tex`, lines 552–558). -/
lemma fiberIter_back_asymptote_eq (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I) (n : ℕ) :
    fiberIter p ω₁ ((naturalExtShift p ω₂ I).symm^[n] η).1 n
        (fiberAsymptote p ω₁ (η.1 (-(n : ℤ)))) =
      ((1 - ω₁) *
        ((∑ i ∈ Finset.range n, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i) +
          forcingCoeff p (η.1 (-(n : ℤ))) * ω₁ ^ n)) ^ (-(1 / 2 : ℝ)) := by
  let ζ := ((naturalExtShift p ω₂ I).symm^[n] η).1
  have hζ_val : ∀ i : ℤ, ζ i = η.1 (i - (n : ℤ)) :=
    naturalExtShift_symm_iterate_apply_val p ω₂ I n η
  have hζ_lt : ∀ m : ℕ, m < n → ζ (m : ℤ) < 1 + p.γ := by
    intro m _
    rw [hζ_val]
    exact lt_of_le_of_lt (hI (η.2 ((m : ℤ) - (n : ℤ))).1).2 hM₂
  have hηn_lt : η.1 (-(n : ℤ)) < 1 + p.γ :=
    lt_of_le_of_lt (hI (η.2 (-(n : ℤ))).1).2 hM₂
  have h1ω : 0 < 1 - ω₁ := sub_pos.mpr hω1
  have ha_pos : 0 < fiberAsymptote p ω₁ (η.1 (-(n : ℤ))) := by
    rw [fiberAsymptote_def]
    positivity [p.hγ, p.hα, p.hSigma, h1ω, sub_pos.mpr hηn_lt]
  have ha_inv_sq : 1 / (fiberAsymptote p ω₁ (η.1 (-(n : ℤ)))) ^ 2 =
      (1 - ω₁) * forcingCoeff p (η.1 (-(n : ℤ))) := by
    have hB_pos : 0 < (1 - ω₁) * forcingCoeff p (η.1 (-(n : ℤ))) := by
      rw [forcingCoeff_def]
      positivity [p.hγ, p.hα, p.hSigma, h1ω, sub_pos.mpr hηn_lt]
    rw [fiberAsymptote_eq_rpow p hω1 hηn_lt, one_div, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hB_pos.le, ← Real.rpow_neg hB_pos.le]
    norm_num
  rw [fiberIter_eq_rpow_sum p hω0 hω1 hζ_lt ha_pos]
  congr 1
  have hsum_eq : ∑ i ∈ Finset.range n,
      forcingCoeff p (ζ ((n : ℤ) - 1 - (i : ℤ))) * ω₁ ^ i =
      ∑ i ∈ Finset.range n, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hζ_val]
    have hidx : ((n : ℤ) - 1 - (i : ℤ) - (n : ℤ)) = -1 - (i : ℤ) := by ring
    rw [hidx]
  rw [hsum_eq, div_eq_mul_one_div, ha_inv_sq]
  ring

/-- Convergence of the finite backward fiber iterates starting at the asymptote $a_{\lambda_{2,-n}}$
to the random fixed point $x(\pmb{\lambda})$ (`main.tex`, lines 555–565). -/
theorem tendsto_fiberIter_back_asymptote (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I) :
    Tendsto (fun n : ℕ ↦
      fiberIter p ω₁ ((naturalExtShift p ω₂ I).symm^[n] η).1 n
        (fiberAsymptote p ω₁ (η.1 (-(n : ℤ))))) atTop (nhds (randomFixedPoint p ω₁ η.1)) := by
  have hη_mem : ∀ k : ℤ, η.1 k ∈ Set.Icc (1 : ℝ) M₂ := fun k ↦ hI (η.2 k).1
  have hsum := summable_forcingCoeff_mul_pow p hω0 hω1 hM₂ hη_mem
  have hlim_sum : Tendsto (fun n : ℕ ↦
      ∑ i ∈ Finset.range n, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i)
      atTop (nhds (∑' i : ℕ, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i)) :=
    hsum.hasSum.tendsto_sum_nat
  have hdenom_M₂ : 0 < 1 + p.γ - M₂ := sub_pos.mpr hM₂
  have hAmax_pos : 0 < forcingCoeff p M₂ := by
    rw [forcingCoeff_def]; positivity [p.hγ, p.hα, p.hSigma, hdenom_M₂]
  have htail_zero : Tendsto (fun n : ℕ ↦ forcingCoeff p (η.1 (-(n : ℤ))) * ω₁ ^ n)
      atTop (nhds 0) := by
    refine squeeze_zero (g := fun n ↦ forcingCoeff p M₂ * ω₁ ^ n) (fun n ↦ ?_) (fun n ↦ ?_) ?_
    · have hk := hη_mem (-(n : ℤ))
      have hdk : 0 < 1 + p.γ - η.1 (-(n : ℤ)) := by linarith [hk.2]
      rw [forcingCoeff_def]
      exact mul_nonneg (div_nonneg (by positivity [p.hγ, p.hα, p.hSigma]) (sq_nonneg _))
        (pow_nonneg hω0 n)
    · have hk := hη_mem (-(n : ℤ))
      have hd_lo : 1 + p.γ - M₂ ≤ 1 + p.γ - η.1 (-(n : ℤ)) := by linarith [hk.2]
      have hA_le : forcingCoeff p (η.1 (-(n : ℤ))) ≤ forcingCoeff p M₂ := by
        rw [forcingCoeff_def, forcingCoeff_def]; gcongr; positivity [p.hγ, p.hα, p.hSigma]
      exact mul_le_mul_of_nonneg_right hA_le (pow_nonneg hω0 n)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hω0 hω1).const_mul (forcingCoeff p M₂)
  have hbase_lim : Tendsto (fun n : ℕ ↦
      (1 - ω₁) *
        ((∑ i ∈ Finset.range n, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i) +
          forcingCoeff p (η.1 (-(n : ℤ))) * ω₁ ^ n))
      atTop (nhds ((1 - ω₁) * ∑' i : ℕ, forcingCoeff p (η.1 (-1 - (i : ℤ))) * ω₁ ^ i)) := by
    simpa using (hlim_sum.add htail_zero).const_mul (1 - ω₁)
  have hbase_pos := randomFixedPoint_base_pos p hω0 hω1 hM₂ hη_mem
  have hrpow_lim :=
    (Real.continuousAt_rpow_const _ (-(1 / 2 : ℝ)) (Or.inl hbase_pos.ne')).tendsto.comp hbase_lim
  rw [randomFixedPoint_def]
  exact hrpow_lim.congr fun n ↦ (fiberIter_back_asymptote_eq p hω0 hω1 hM₂ hI η n).symm

/-- Explicit backward-asymptote $\limsup$ characterization of $x(\pmb{\lambda})$
(`main.tex`, lines 555–559):
$$x(\pmb{\lambda}) \doteq \limsup_{n \to \infty}
  f^n_{\hat{T}^{-n}(\pmb{\lambda})}(a_{\lambda_{2,-n}}).$$ -/
noncomputable def randomFixedPointLimsup (p : ModelParams) (ω₁ ω₂ : ℝ) (I : Set ℝ)
    (η : NaturalExt p ω₂ I) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    fiberIter p ω₁ ((naturalExtShift p ω₂ I).symm^[n] η).1 n
      (fiberAsymptote p ω₁ (η.1 (-(n : ℤ))))) atTop

/-- Definitional unfolding for `randomFixedPointLimsup`. -/
lemma randomFixedPointLimsup_def (p : ModelParams) (ω₁ ω₂ : ℝ) (I : Set ℝ)
    (η : NaturalExt p ω₂ I) :
    randomFixedPointLimsup p ω₁ ω₂ I η =
      Filter.limsup (fun n : ℕ ↦
        fiberIter p ω₁ ((naturalExtShift p ω₂ I).symm^[n] η).1 n
          (fiberAsymptote p ω₁ (η.1 (-(n : ℤ))))) atTop :=
  rfl

/-- Equivalence between the backward-asymptote $\limsup$ definition (`main.tex`, line 557) and the
exact normalized series formula `randomFixedPoint` (`\label{thm:fixed}`, `main.tex`, lines
561–565). -/
theorem randomFixedPointLimsup_eq (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I) :
    randomFixedPointLimsup p ω₁ ω₂ I η = randomFixedPoint p ω₁ η.1 :=
  (tendsto_fiberIter_back_asymptote p hω0 hω1 hM₂ hI η).limsup_eq

/-- Fiber invariance for `randomFixedPointLimsup` (`\label{thm:fixed}`, `main.tex`, line 561):
$f_{\lambda_{2,0}}(x(\pmb{\lambda})) = x(\hat{T}(\pmb{\lambda}))$. -/
theorem randomFixedPointLimsup_invariance (p : ModelParams) {ω₁ ω₂ M₂ : ℝ} {I : Set ℝ}
    (hω0 : 0 ≤ ω₁) (hω1 : ω₁ < 1) (hM₂ : M₂ < 1 + p.γ)
    (hI : I ⊆ Set.Icc (1 : ℝ) M₂) (η : NaturalExt p ω₂ I) :
    fiberMap p ω₁ (η.1 0) (randomFixedPointLimsup p ω₁ ω₂ I η) =
      randomFixedPointLimsup p ω₁ ω₂ I (naturalExtShift p ω₂ I η) := by
  rw [randomFixedPointLimsup_eq p hω0 hω1 hM₂ hI η,
    randomFixedPointLimsup_eq p hω0 hω1 hM₂ hI (naturalExtShift p ω₂ I η),
    randomFixedPoint_invariance p hω0 hω1 hM₂ hI η]

/-! ### Standard-Parameter Invariance, Non-Vacuity, and Normalization Counterexample -/

/-- The unscaled formula written in Theorem (`\label{thm:fixed}`, `main.tex`, line 563),
which omits the $(1 - \omega_1)$ factor from $f_y(x)$:
$$x_{\mathrm{unscaled}}(\pmb{\lambda}) =
  \left(\sum_{i=0}^\infty A(\lambda_{2,-1-i}) \omega_1^i\right)^{-1/2}.$$ -/
noncomputable def unscaledRandomFixedPoint (p : ModelParams) (ω₁ : ℝ) (η : ℤ → ℝ) : ℝ :=
  (∑' i : ℕ, forcingCoeff p (η (-1 - (i : ℤ))) * ω₁ ^ i) ^ (-(1 / 2 : ℝ))

/-- **Normalization counterexample (general form)**: for any $\omega_1 \in (0, 1)$ and any fixed
point $y_* < 1 + \gamma$ of $T(y_*) = y_*$, the constant orbit $\pmb{\lambda} \equiv y_*$
belongs to $\hat{I}$ (`NaturalExt p ω₂ {y_*}`), yet `unscaledRandomFixedPoint` fails the
random fixed-point equation $f_{\lambda_{2,0}}(x(\pmb{\lambda})) = x(\hat{T}(\pmb{\lambda}))$. -/
theorem unscaledRandomFixedPoint_not_invariance (p : ModelParams) {ω₁ ω₂ yStar : ℝ}
    (hω0 : 0 < ω₁) (hω1 : ω₁ < 1) (hyγ : yStar < 1 + p.γ)
    (hfix : singleMap p ω₂ yStar = yStar) :
    let η : NaturalExt p ω₂ {yStar} := ⟨fun _ ↦ yStar, fun _ ↦ ⟨rfl, hfix⟩⟩
    fiberMap p ω₁ (η.1 0) (unscaledRandomFixedPoint p ω₁ η.1) ≠
      unscaledRandomFixedPoint p ω₁ (naturalExtShift p ω₂ {yStar} η).1 := by
  intro η
  have h1ω : 0 < 1 - ω₁ := sub_pos.mpr hω1
  have hA_pos : 0 < forcingCoeff p yStar := by
    dsimp [forcingCoeff]; positivity [p.hγ, p.hα, p.hSigma, sub_pos.mpr hyγ]
  have htsum : ∑' i : ℕ, forcingCoeff p yStar * ω₁ ^ i = forcingCoeff p yStar * (1 - ω₁)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hω0.le hω1]
  have hx_val : unscaledRandomFixedPoint p ω₁ η.1 =
      (forcingCoeff p yStar * (1 - ω₁)⁻¹) ^ (-(1 / 2 : ℝ)) := by
    dsimp [unscaledRandomFixedPoint, η]
    rw [htsum]
  have hx_shift : unscaledRandomFixedPoint p ω₁ (naturalExtShift p ω₂ {yStar} η).1 =
      (forcingCoeff p yStar * (1 - ω₁)⁻¹) ^ (-(1 / 2 : ℝ)) := by
    simp only [unscaledRandomFixedPoint, naturalExtShift_apply_val]
    dsimp [η]
    rw [htsum]
  have hbase : 0 < forcingCoeff p yStar * (1 - ω₁)⁻¹ := by positivity
  have hx_sq_inv : 1 / ((forcingCoeff p yStar * (1 - ω₁)⁻¹) ^ (-(1 / 2 : ℝ))) ^ 2 =
      forcingCoeff p yStar * (1 - ω₁)⁻¹ := by
    rw [one_div, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase.le, ← Real.rpow_neg hbase.le]
    norm_num
  rw [hx_val, hx_shift, fiberMap_eq_forcingCoeff]
  rw [div_eq_mul_one_div, hx_sq_inv]
  set B₁ : ℝ := ω₁ * (forcingCoeff p yStar * (1 - ω₁)⁻¹) + (1 - ω₁) * forcingCoeff p yStar
  have hB₁_pos : 0 < B₁ := by dsimp [B₁]; positivity
  intro heq
  have hpow := congrArg (fun z : ℝ ↦ z ^ (-(2 : ℝ))) heq
  rw [← Real.rpow_mul hB₁_pos.le, ← Real.rpow_mul hbase.le] at hpow
  norm_num at hpow
  have hmul := congrArg (fun z : ℝ ↦ z * (1 - ω₁)) hpow
  dsimp [B₁] at hmul
  have h1ω_ne : 1 - ω₁ ≠ 0 := h1ω.ne'
  have hA_ne : forcingCoeff p yStar ≠ 0 := hA_pos.ne'
  have hcancel : (ω₁ * (forcingCoeff p yStar * (1 - ω₁)⁻¹) +
      (1 - ω₁) * forcingCoeff p yStar) * (1 - ω₁) =
      forcingCoeff p yStar * (1 - ω₁)⁻¹ * (1 - ω₁) := hmul
  field_simp [h1ω_ne] at hcancel
  have hfactor : ω₁ * (ω₁ - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfactor with hω0' | hω1'
  · linarith
  · linarith

/-- Forward invariance of the interval $[1, 100] \subset [1, 1 + \gamma)$ under the single-bank
map at the paper's standard parameters (`stdParams`, $\omega = 1/2$, `main.tex`, lines 219–225;
invariant interval, line 224). -/
theorem stdParams_invariant_Icc :
    Set.MapsTo (singleMap stdParams (1 / 2)) (Set.Icc (1 : ℝ) 100) (Set.Icc (1 : ℝ) 100) := by
  intro y hy
  set D : ℝ := (1 / 2 : ℝ) / y ^ 2 +
    (1 - 1 / 2) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
      (1 + stdParams.γ - y) ^ 2
  have hy0 : 0 < y := by linarith [hy.1]
  have hyγ : 0 < 1 + stdParams.γ - y := by simp only [stdParams_γ]; linarith [hy.2]
  have hD_pos : 0 < D := by
    dsimp [D]
    positivity [stdParams.hα, stdParams.hγ, stdParams.hSigma, hy0, hyγ]
  have hD_le_one : D ≤ 1 := by
    have h1 : (1 / 2 : ℝ) / y ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hy0)]
      nlinarith [hy.1]
    have h2 : (1 - 1 / 2 : ℝ) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - y) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hyγ)]
      simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps] at hyγ ⊢
      nlinarith [hy.2]
    simp only [D]
    linarith
  have hD_ge_lo : (1 / 100 : ℝ) ^ 2 ≤ D := by
    rcases le_or_gt y 70 with hy70 | hy70
    · have h1 : (1 / 100 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) / y ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hy0)]
        nlinarith [hy.1]
      have h2 : 0 ≤ (1 - 1 / 2 : ℝ) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - y) ^ 2 := by
        positivity [stdParams.hα, stdParams.hγ, stdParams.hSigma, hyγ]
      simp only [D]
      linarith
    · rcases le_or_gt y 85 with hy85 | hy85
      · have h1 : (1 / 2 : ℝ) / 85 ^ 2 ≤ (1 / 2 : ℝ) / y ^ 2 := by
          gcongr
        have h2 : (1 - 1 / 2 : ℝ) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
            (1 + stdParams.γ - 70) ^ 2 ≤
            (1 - 1 / 2 : ℝ) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
              (1 + stdParams.γ - y) ^ 2 := by
          gcongr
          positivity [stdParams.hα, stdParams.hγ, stdParams.hSigma]
        have hnum : (1 / 100 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) / 85 ^ 2 +
            (1 - 1 / 2 : ℝ) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
              (1 + stdParams.γ - 70) ^ 2 := by
          simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]; norm_num
        simp only [D]
        linarith
      · have h2 : (1 / 100 : ℝ) ^ 2 ≤
            (1 - 1 / 2 : ℝ) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
              (1 + stdParams.γ - y) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hyγ)]
          simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps] at hyγ ⊢
          nlinarith [hy.2]
        have h1 : 0 ≤ (1 / 2 : ℝ) / y ^ 2 := by positivity
        simp only [D]
        linarith
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ℝ) = (1 : ℝ) ^ (-(1 / 2 : ℝ)) := by simp
    rw [singleMap_def]
    conv_lhs => rw [h1]
    exact Real.rpow_le_rpow_of_nonpos hD_pos hD_le_one (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  · have h2 : (100 : ℝ) = ((1 / 100 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 / 100 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [singleMap_def]
    conv_rhs => rw [h2]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hD_ge_lo (by norm_num : -(1 / 2 : ℝ) ≤ 0)

private lemma inv_sq_ge_tangent {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    3 / t ^ 2 - 2 * u / t ^ 3 ≤ 1 / u ^ 2 := by
  rw [sub_le_iff_le_add]
  have hnonneg : 0 ≤ (u - t) ^ 2 * (2 * u + t) / (t ^ 3 * u ^ 2) := by positivity
  have hid : 1 / u ^ 2 - (3 / t ^ 2 - 2 * u / t ^ 3) =
      (u - t) ^ 2 * (2 * u + t) / (t ^ 3 * u ^ 2) := by
    field_simp [hu.ne', ht.ne']
    ring
  linarith

private lemma stdParams_D_tangent_lb {x w t : ℝ} (hx0 : 0 < x) (hxγ : 0 < 101 - x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 < t) (htγ : t < 101) :
    let C : ℝ := 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2
    w * (3 / t ^ 2 - 2 * x / t ^ 3) +
        (1 - w) * C * (3 / (101 - t) ^ 2 - 2 * (101 - x) / (101 - t) ^ 3) ≤
      w / x ^ 2 + (1 - w) * C / (101 - x) ^ 2 := by
  intro C
  have hC : 0 ≤ C := by dsimp [C]; norm_num
  have hm1 := mul_le_mul_of_nonneg_left (inv_sq_ge_tangent hx0 ht0) hw0
  have hm2 := mul_le_mul_of_nonneg_left (inv_sq_ge_tangent hxγ (sub_pos.mpr htγ))
    (mul_nonneg (sub_nonneg.mpr hw1) hC)
  rw [div_eq_mul_one_div w, div_eq_mul_one_div ((1 - w) * C)]
  exact add_le_add hm1 hm2

/-- Forward invariance of $[1, 100]$ into $(1, 100) \subset [1, 1 + \gamma)$ across the parameter
window $\omega \in [3/10, 9/10]$ for the single-bank map at `stdParams` (`main.tex`, line 224). -/
theorem stdParams_invariant_Icc_of_mem {ω : ℝ} (hω_lo : 3 / 10 ≤ ω) (hω_hi : ω ≤ 9 / 10) :
    ∀ x ∈ Set.Icc (1 : ℝ) 100, singleMap stdParams ω x ∈ Set.Ioo (1 : ℝ) 100 := by
  intro x hx
  set C : ℝ := 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2
  let D : ℝ → ℝ := fun w ↦ w / x ^ 2 + (1 - w) * C / (101 - x) ^ 2
  have hx0 : 0 < x := by linarith [hx.1]
  have hxγ : 0 < 101 - x := by linarith [hx.2]
  have hC_pos : 0 < C := by dsimp [C]; norm_num
  have hD_lt_one : D ω < 1 := by
    have hx_sq : 1 ≤ x ^ 2 := by nlinarith [hx.1]
    have h1 : ω / x ^ 2 ≤ ω := by rw [div_le_iff₀ (sq_pos_of_pos hx0)]; nlinarith [hx_sq, hω_lo]
    have hden : 1 ≤ (101 - x) ^ 2 := by nlinarith [hx.2]
    have h2 : (1 - ω) * C / (101 - x) ^ 2 ≤ (1 - ω) * C := by
      rw [div_le_iff₀ (sq_pos_of_pos hxγ)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ω) hC_pos.le]
    have hC_lt_one : C < 1 := by dsimp [C]; norm_num
    have hmul_lt : (1 - ω) * C < 1 - ω := mul_lt_of_lt_one_right (by linarith) hC_lt_one
    dsimp [D]
    linarith
  have hD_lo_3_10 : (1 / 100 : ℝ) ^ 2 < D (3 / 10) := by
    set c₀ : ℝ := (3 / 10) * (3 / (332 / 5 : ℝ) ^ 2) +
      (1 - 3 / 10) * C * (3 / (101 - 332 / 5 : ℝ) ^ 2 - 2 * 101 / (101 - 332 / 5 : ℝ) ^ 3)
    set c₁ : ℝ := (1 - 3 / 10) * C * (2 / (101 - 332 / 5 : ℝ) ^ 3) -
      (3 / 10) * (2 / (332 / 5 : ℝ) ^ 3)
    have hc₁_le : c₁ ≤ 0 := by dsimp [c₁, C]; norm_num
    have hc_end : (1 / 100 : ℝ) ^ 2 < c₀ + c₁ * 100 := by dsimp [c₀, c₁, C]; norm_num
    have hlin_lt : (1 / 100 : ℝ) ^ 2 < c₀ + c₁ * x := by
      linarith [mul_le_mul_of_nonpos_left hx.2 hc₁_le]
    have hlin_eq : c₀ + c₁ * x =
        (3 / 10) * (3 / (332 / 5 : ℝ) ^ 2 - 2 * x / (332 / 5 : ℝ) ^ 3) +
          (1 - 3 / 10) * C *
            (3 / (101 - 332 / 5 : ℝ) ^ 2 - 2 * (101 - x) / (101 - 332 / 5 : ℝ) ^ 3) := by
      dsimp [c₀, c₁]; ring
    have hlb := stdParams_D_tangent_lb (w := 3 / 10) (t := 332 / 5) hx0 hxγ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp [D] at hlb ⊢
    linarith
  have hD_lo_9_10 : (1 / 100 : ℝ) ^ 2 < D (9 / 10) := by
    set c₀ : ℝ := (9 / 10) * (3 / (85 : ℝ) ^ 2) +
      (1 - 9 / 10) * C * (3 / (101 - 85 : ℝ) ^ 2 - 2 * 101 / (101 - 85 : ℝ) ^ 3)
    set c₁ : ℝ := (1 - 9 / 10) * C * (2 / (101 - 85 : ℝ) ^ 3) -
      (9 / 10) * (2 / (85 : ℝ) ^ 3)
    have hc₁_ge : 0 ≤ c₁ := by dsimp [c₁, C]; norm_num
    have hc_end : (1 / 100 : ℝ) ^ 2 < c₀ + c₁ * 1 := by dsimp [c₀, c₁, C]; norm_num
    have hlin_lt : (1 / 100 : ℝ) ^ 2 < c₀ + c₁ * x := by
      linarith [mul_le_mul_of_nonneg_left hx.1 hc₁_ge]
    have hlin_eq : c₀ + c₁ * x =
        (9 / 10) * (3 / (85 : ℝ) ^ 2 - 2 * x / (85 : ℝ) ^ 3) +
          (1 - 9 / 10) * C *
            (3 / (101 - 85 : ℝ) ^ 2 - 2 * (101 - x) / (101 - 85 : ℝ) ^ 3) := by
      dsimp [c₀, c₁]; ring
    have hlb := stdParams_D_tangent_lb (w := 9 / 10) (t := 85) hx0 hxγ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp [D] at hlb ⊢
    linarith
  have hD_gt : (1 / 100 : ℝ) ^ 2 < D ω := by
    have haff : (6 / 10 : ℝ) * D ω =
        (9 / 10 - ω) * D (3 / 10) + (ω - 3 / 10) * D (9 / 10) := by dsimp [D]; ring
    set m : ℝ := min (D (3 / 10)) (D (9 / 10))
    have hm_gt : (1 / 100 : ℝ) ^ 2 < m := lt_min hD_lo_3_10 hD_lo_9_10
    have h1 : (9 / 10 - ω) * m ≤ (9 / 10 - ω) * D (3 / 10) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have h2 : (ω - 3 / 10) * m ≤ (ω - 3 / 10) * D (9 / 10) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    linarith
  have hD_pos : 0 < D ω := lt_trans (by norm_num) hD_gt
  have hD_eq : singleMap stdParams ω x = (D ω) ^ (-(1 / 2 : ℝ)) := by
    rw [singleMap_def]; simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps]
    dsimp [D, C]; congr 1; ring
  rw [hD_eq]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [show (1 : ℝ) = (1 : ℝ) ^ (-(1 / 2 : ℝ)) by simp]
    exact Real.rpow_lt_rpow_of_neg hD_pos hD_lt_one (by norm_num)
  · have h2 : (100 : ℝ) = ((1 / 100 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 / 100 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    conv_rhs => rw [h2]
    exact Real.rpow_lt_rpow_of_neg (by norm_num) hD_gt (by norm_num)

/-- Existence of a genuine fixed point $y_* \in [1, 100]$ for the single-bank map at the paper's
standard parameters (`stdParams`, $\omega_2 = 1/2$). -/
theorem stdParams_exists_fixedPt :
    ∃ yStar ∈ Set.Icc (1 : ℝ) 100, singleMap stdParams (1 / 2) yStar = yStar := by
  have hcont : ContinuousOn (fun y : ℝ ↦ singleMap stdParams (1 / 2) y - y) (Set.Icc 1 100) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    intro y hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have hyγ : 1 + stdParams.γ - y ≠ 0 := by simp only [stdParams_γ]; linarith [hy.2]
    have hD_pos : 0 < (1 / 2 : ℝ) / y ^ 2 +
        (1 - 1 / 2) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - y) ^ 2 := by
      have h1 : 0 < (1 / 2 : ℝ) / y ^ 2 :=
        div_pos (by norm_num) (sq_pos_of_pos (by linarith [hy.1]))
      have h2 : 0 ≤ (1 - 1 / 2 : ℝ) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - y) ^ 2 := by
        positivity [stdParams.hα, stdParams.hγ, stdParams.hSigma]
      linarith
    rw [show singleMap stdParams (1 / 2) =
        fun y : ℝ ↦ ((1 / 2 : ℝ) / y ^ 2 +
          (1 - 1 / 2) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
            (1 + stdParams.γ - y) ^ 2) ^ (-(1 / 2 : ℝ)) from funext fun _ ↦ singleMap_def _ _ _]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.rpow_const
      (f := fun y : ℝ ↦ (1 / 2 : ℝ) / y ^ 2 +
        (1 - 1 / 2) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - y) ^ 2) ?_ (Or.inl hD_pos.ne')
    fun_prop (disch := first | exact pow_ne_zero 2 hy0 | exact pow_ne_zero 2 hyγ)
  have h_left : 0 ≤ singleMap stdParams (1 / 2) 1 - 1 :=
    sub_nonneg.mpr (stdParams_invariant_Icc ⟨le_rfl, by norm_num⟩).1
  have h_right : singleMap stdParams (1 / 2) 100 - 100 ≤ 0 :=
    sub_nonpos.mpr (stdParams_invariant_Icc ⟨by norm_num, le_rfl⟩).2
  rcases intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 100) hcont ⟨h_right, h_left⟩ with
    ⟨yStar, hyMem, hyEq⟩
  exact ⟨yStar, hyMem, sub_eq_zero.mp hyEq⟩

/-- Non-vacuity of the viability set `ViableSet` at the paper's standard parameters (`stdParams`,
$\omega_1 = \omega_2 = 1/2$, any weights $\pi_1, \pi_2 \ge 0$ summing to $1$). -/
theorem stdParams_viableSet_nonempty {π₁ π₂ : ℝ} (hπ_sum : π₁ + π₂ = 1) :
    (ViableSet stdParams (1 / 2) (1 / 2) π₁ π₂).Nonempty := by
  rcases stdParams_exists_fixedPt with ⟨yStar, hyMem, hfix⟩
  have hyγ : yStar < 1 + stdParams.γ := by simp only [stdParams_γ]; linarith [hyMem.2]
  exact ⟨(yStar, yStar), diag_fixedPt_mem_viableSet stdParams hπ_sum hyMem.1 hyγ hfix⟩

private lemma div_sqrt_one_add_mul_sq_le_tangent {B ybar u : ℝ}
    (hB : 0 ≤ B) (hybar : 0 ≤ ybar) (hu : 0 ≤ u) :
    u / Real.sqrt (1 + B * u ^ 2) ≤
      (u + B * ybar ^ 3) / (Real.sqrt (1 + B * ybar ^ 2)) ^ 3 := by
  have hs_u : 0 < Real.sqrt (1 + B * u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_y : 0 < Real.sqrt (1 + B * ybar ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hs_u (pow_pos hs_y 3)]
  have hL : 0 ≤ u * (Real.sqrt (1 + B * ybar ^ 2)) ^ 3 := by positivity
  have hR : 0 ≤ (u + B * ybar ^ 3) * Real.sqrt (1 + B * u ^ 2) := by positivity
  rw [← sq_le_sq₀ hL hR]
  have hsqL : (u * (Real.sqrt (1 + B * ybar ^ 2)) ^ 3) ^ 2 =
      u ^ 2 * (1 + B * ybar ^ 2) ^ 3 := by
    calc
      (u * (Real.sqrt (1 + B * ybar ^ 2)) ^ 3) ^ 2
          = u ^ 2 * ((Real.sqrt (1 + B * ybar ^ 2)) ^ 2) ^ 3 := by ring
      _ = u ^ 2 * (1 + B * ybar ^ 2) ^ 3 := by rw [Real.sq_sqrt (by positivity)]
  have hsqR : ((u + B * ybar ^ 3) * Real.sqrt (1 + B * u ^ 2)) ^ 2 =
      (u + B * ybar ^ 3) ^ 2 * (1 + B * u ^ 2) := by
    calc
      ((u + B * ybar ^ 3) * Real.sqrt (1 + B * u ^ 2)) ^ 2
          = (u + B * ybar ^ 3) ^ 2 * (Real.sqrt (1 + B * u ^ 2)) ^ 2 := by ring
      _ = (u + B * ybar ^ 3) ^ 2 * (1 + B * u ^ 2) := by rw [Real.sq_sqrt (by positivity)]
  rw [hsqL, hsqR]
  have hdiff : (u + B * ybar ^ 3) ^ 2 * (1 + B * u ^ 2) - u ^ 2 * (1 + B * ybar ^ 2) ^ 3 =
      B * (u - ybar) ^ 2 *
        (u ^ 2 + 2 * ybar * u + 2 * B * ybar ^ 3 * u + B * ybar ^ 4) := by ring
  have hnonneg : 0 ≤ B * (u - ybar) ^ 2 *
      (u ^ 2 + 2 * ybar * u + 2 * B * ybar ^ 3 * u + B * ybar ^ 4) := by positivity
  linarith

private lemma convex_comb_div_sqrt_one_add_mul_sq_le {B π₁ π₂ u₁ u₂ : ℝ}
    (hB : 0 ≤ B) (hπ₁ : 0 ≤ π₁) (hπ₂ : 0 ≤ π₂) (hπ_sum : π₁ + π₂ = 1)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    π₁ * (u₁ / Real.sqrt (1 + B * u₁ ^ 2)) + π₂ * (u₂ / Real.sqrt (1 + B * u₂ ^ 2)) ≤
      (π₁ * u₁ + π₂ * u₂) / Real.sqrt (1 + B * (π₁ * u₁ + π₂ * u₂) ^ 2) := by
  set ybar : ℝ := π₁ * u₁ + π₂ * u₂
  have hybar : 0 ≤ ybar := by positivity
  have hs_y : 0 < Real.sqrt (1 + B * ybar ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 := div_sqrt_one_add_mul_sq_le_tangent hB hybar hu₁
  have h2 := div_sqrt_one_add_mul_sq_le_tangent hB hybar hu₂
  calc
    π₁ * (u₁ / Real.sqrt (1 + B * u₁ ^ 2)) + π₂ * (u₂ / Real.sqrt (1 + B * u₂ ^ 2))
        ≤ π₁ * ((u₁ + B * ybar ^ 3) / (Real.sqrt (1 + B * ybar ^ 2)) ^ 3) +
            π₂ * ((u₂ + B * ybar ^ 3) / (Real.sqrt (1 + B * ybar ^ 2)) ^ 3) := by
          gcongr
    _ = ((π₁ * u₁ + π₂ * u₂) + (π₁ + π₂) * B * ybar ^ 3) /
          (Real.sqrt (1 + B * ybar ^ 2)) ^ 3 := by ring
    _ = ybar * (1 + B * ybar ^ 2) / (Real.sqrt (1 + B * ybar ^ 2)) ^ 3 := by
          rw [hπ_sum]; dsimp [ybar]; ring
    _ = ybar * (Real.sqrt (1 + B * ybar ^ 2)) ^ 2 / (Real.sqrt (1 + B * ybar ^ 2)) ^ 3 := by
          rw [Real.sq_sqrt (by positivity)]
    _ = ybar / Real.sqrt (1 + B * ybar ^ 2) := by
          field_simp [hs_y.ne']

private lemma rpow_neg_half_weighted_sum_eq {B u : ℝ} (hB : 0 < B) (hu : 0 < u) :
    ((2 / 5 : ℝ) * (1 / u ^ 2 + B)) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (2 / 5))⁻¹ * (u / Real.sqrt (1 + B * u ^ 2)) := by
  set q : ℝ := Real.sqrt (2 / 5) * Real.sqrt (1 + B * u ^ 2) / u
  have hq_pos : 0 < q := by positivity
  have hsq : (2 / 5 : ℝ) * (1 / u ^ 2 + B) = q ^ 2 := by
    calc
      (2 / 5 : ℝ) * (1 / u ^ 2 + B)
          = (2 / 5) * (1 + B * u ^ 2) / u ^ 2 := by field_simp [hu.ne']
      _ = (Real.sqrt (2 / 5)) ^ 2 * (Real.sqrt (1 + B * u ^ 2)) ^ 2 / u ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      _ = q ^ 2 := by dsimp [q]; ring
  have hs1 : 0 < Real.sqrt (2 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt (1 + B * u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hsq, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq_pos.le]
  rw [show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  dsimp [q]
  field_simp [hs1.ne', hs2.ne', hu.ne']

private lemma stdParams_hetero_mean_lower_bound {ybar : ℝ}
    (hybar_lo : 1 ≤ ybar) (hybar_hi : ybar ≤ 100) :
    (1 / 100 : ℝ) ^ 2 ≤
      (2 / 5) * (1 / ybar ^ 2 +
        stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - ybar) ^ 2) := by
  have hybar0 : 0 < ybar := by linarith
  have hybarγ : 0 < 1 + stdParams.γ - ybar := by simp only [stdParams_γ]; linarith
  simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps] at hybarγ ⊢
  rcases le_or_gt ybar 63 with hy63 | hy63
  · have h1 : 1 / 63 ^ 2 ≤ 1 / ybar ^ 2 := by gcongr
    have h2 : 0 ≤ 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - ybar) ^ 2 := by positivity
    linarith [show (1 / 100 : ℝ) ^ 2 ≤ (2 / 5) * (1 / 63 ^ 2 + 0) by norm_num]
  · rcases le_or_gt ybar 69 with hy69 | hy69
    · have h1 : 1 / 69 ^ 2 ≤ 1 / ybar ^ 2 := by gcongr
      have h2 : 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 63) ^ 2 ≤
          1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - ybar) ^ 2 := by gcongr
      linarith [show (1 / 100 : ℝ) ^ 2 ≤
        (2 / 5) * (1 / 69 ^ 2 + 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 63) ^ 2) by norm_num]
    · rcases le_or_gt ybar 72 with hy72 | hy72
      · have h1 : 1 / 72 ^ 2 ≤ 1 / ybar ^ 2 := by gcongr
        have h2 : 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 69) ^ 2 ≤
            1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - ybar) ^ 2 := by gcongr
        linarith [show (1 / 100 : ℝ) ^ 2 ≤
          (2 / 5) * (1 / 72 ^ 2 + 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 69) ^ 2) by
          norm_num]
      · rcases le_or_gt ybar 74 with hy74 | hy74
        · have h1 : 1 / 74 ^ 2 ≤ 1 / ybar ^ 2 := by gcongr
          have h2 : 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 72) ^ 2 ≤
              1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - ybar) ^ 2 := by gcongr
          linarith [show (1 / 100 : ℝ) ^ 2 ≤
            (2 / 5) * (1 / 74 ^ 2 + 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 72) ^ 2) by
            norm_num]
        · rcases le_or_gt ybar 77 with hy77 | hy77
          · have h1 : 1 / 77 ^ 2 ≤ 1 / ybar ^ 2 := by gcongr
            have h2 : 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 74) ^ 2 ≤
                1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - ybar) ^ 2 := by gcongr
            linarith [show (1 / 100 : ℝ) ^ 2 ≤
              (2 / 5) * (1 / 77 ^ 2 + 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 74) ^ 2) by
              norm_num]
          · rcases le_or_gt ybar 82 with hy82 | hy82
            · have h1 : 1 / 82 ^ 2 ≤ 1 / ybar ^ 2 := by gcongr
              have h2 : 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 77) ^ 2 ≤
                  1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - ybar) ^ 2 := by gcongr
              linarith [show (1 / 100 : ℝ) ^ 2 ≤
                (2 / 5) * (1 / 82 ^ 2 + 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 77) ^ 2) by
                norm_num]
            · have h1 : 1 / 100 ^ 2 ≤ 1 / ybar ^ 2 := by gcongr
              have h2 : 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 82) ^ 2 ≤
                  1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - ybar) ^ 2 := by gcongr
              linarith [show (1 / 100 : ℝ) ^ 2 ≤
                (2 / 5) * (1 / 100 ^ 2 + 1.64 ^ 2 * 100 ^ 2 * 0.0015 ^ 2 / (1 + 100 - 82) ^ 2) by
                norm_num]

private lemma stdParams_hetero_coord_ge_one {ω xi ybar : ℝ}
    (hω_lo : 2 / 5 ≤ ω) (hω_hi : ω ≤ 3 / 5)
    (hxi : 1 ≤ xi) (hybar : ybar ≤ 100) :
    1 ≤ (ω / xi ^ 2 +
      (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hω0 : 0 ≤ ω := by linarith
  have h1ω : 0 ≤ 1 - ω := by linarith
  have hxi0 : 0 < xi := by linarith
  have hybarγ : 0 < 1 + stdParams.γ - ybar := by simp only [stdParams_γ]; linarith
  set D : ℝ := ω / xi ^ 2 +
    (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
      (1 + stdParams.γ - ybar) ^ 2
  have hD_pos : 0 < D := by
    rw [show D = ω / xi ^ 2 +
      (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2 from rfl]
    positivity [stdParams.hα, stdParams.hγ, stdParams.hSigma, hω0, h1ω, hxi0, hybarγ]
  have hD_le_one : D ≤ 1 := by
    have hxi_sq : 1 ≤ xi ^ 2 := by nlinarith
    have h1 : ω / xi ^ 2 ≤ ω := by
      rw [div_le_iff₀ (sq_pos_of_pos hxi0)]
      nlinarith
    have h2 : (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2 ≤ 1 - ω := by
      rw [div_le_iff₀ (sq_pos_of_pos hybarγ)]
      simp only [stdParams_α, stdParams_γ, stdParams_sigmaEps] at hybarγ ⊢
      nlinarith
    rw [show D = ω / xi ^ 2 +
      (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2 from rfl]
    linarith
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hD_pos hD_le_one (by norm_num)

private lemma stdParams_hetero_coord_le_rpow {ω xi ybar : ℝ}
    (hω_lo : 2 / 5 ≤ ω) (hω_hi : ω ≤ 3 / 5)
    (hxi : 1 ≤ xi) (hybar : ybar ≤ 100) :
    (ω / xi ^ 2 +
      (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      ((2 / 5) * (1 / xi ^ 2 +
        stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - ybar) ^ 2)) ^ (-(1 / 2 : ℝ)) := by
  have hxi0 : 0 < xi := by linarith
  have hybarγ : 0 < 1 + stdParams.γ - ybar := by simp only [stdParams_γ]; linarith
  have hlow_pos : 0 < (2 / 5 : ℝ) * (1 / xi ^ 2 +
      stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2) := by
    positivity [stdParams.hα, stdParams.hγ, stdParams.hSigma, hxi0, hybarγ]
  have hle : (2 / 5 : ℝ) * (1 / xi ^ 2 +
      stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2) ≤
      ω / xi ^ 2 +
        (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - ybar) ^ 2 := by
    have h1 : (2 / 5 : ℝ) * (1 / xi ^ 2) ≤ ω / xi ^ 2 := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hω_lo (sq_nonneg xi)
    have h2 : (2 / 5 : ℝ) * (stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2) ≤
        (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - ybar) ^ 2 := by
      have hnum : (2 / 5 : ℝ) * (stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps) ≤
          (1 - ω) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps := by
        have hC : 0 ≤ stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps := by
          positivity [stdParams.hα, stdParams.hγ, stdParams.hSigma]
        nlinarith
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    linarith
  exact Real.rpow_le_rpow_of_nonpos hlow_pos hle (by norm_num : -(1 / 2 : ℝ) ≤ 0)

/-- Non-vacuity of the viability set `ViableSet` in the heterogeneous regime
(`main.tex`, line 456): at `stdParams`, for all $\omega_1, \omega_2 \in [2/5, 3/5]$ and all
weights $\pi_1, \pi_2 \ge 0$ with $\pi_1 + \pi_2 = 1$, the square $[1, 100]^2$ lies inside
the forward-invariant strip $\{\lambda \in [1, \infty)^2 : \pi_1 \lambda_1 + \pi_2 \lambda_2
\le 100\}$ and is therefore contained in `ViableSet stdParams ω₁ ω₂ π₁ π₂`. -/
theorem stdParams_heterogeneous_viableSet_nonempty {ω₁ ω₂ π₁ π₂ : ℝ}
    (hω₁_lo : 2 / 5 ≤ ω₁) (hω₁_hi : ω₁ ≤ 3 / 5)
    (hω₂_lo : 2 / 5 ≤ ω₂) (hω₂_hi : ω₂ ≤ 3 / 5)
    (hπ₁ : 0 ≤ π₁) (hπ₂ : 0 ≤ π₂) (hπ_sum : π₁ + π₂ = 1) :
    Set.Icc (1 : ℝ) 100 ×ˢ Set.Icc (1 : ℝ) 100 ⊆
      ViableSet stdParams ω₁ ω₂ π₁ π₂ := by
  let S : Set (ℝ × ℝ) := {x | 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ π₁ * x.1 + π₂ * x.2 ≤ 100}
  have hsubS : Set.Icc (1 : ℝ) 100 ×ˢ Set.Icc (1 : ℝ) 100 ⊆ S := by
    intro x hx
    refine ⟨hx.1.1, hx.2.1, ?_⟩
    nlinarith [hx.1.2, hx.2.2]
  have hS_step : ∀ x ∈ S, twoBankStep stdParams ω₁ ω₂ π₁ π₂ x ∈ S := by
    intro x hx
    rcases hx with ⟨hx1, hx2, hybar_hi⟩
    set ybar : ℝ := π₁ * x.1 + π₂ * x.2
    have hybar_lo : 1 ≤ ybar := by dsimp [ybar]; nlinarith
    have hybarγ : 0 < 1 + stdParams.γ - ybar := by simp only [stdParams_γ]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [twoBankStep_def]
      exact stdParams_hetero_coord_ge_one hω₁_lo hω₁_hi hx1 hybar_hi
    · rw [twoBankStep_def]
      exact stdParams_hetero_coord_ge_one hω₂_lo hω₂_hi hx2 hybar_hi
    · set B : ℝ := stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - ybar) ^ 2
      have hB_pos : 0 < B := by
        rw [show B = stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
          (1 + stdParams.γ - ybar) ^ 2 from rfl]
        positivity [stdParams.hα, stdParams.hγ, stdParams.hSigma, hybarγ]
      have hx1_pos : 0 < x.1 := by linarith
      have hx2_pos : 0 < x.2 := by linarith
      have hybar_pos : 0 < ybar := by linarith
      have hc1 : (twoBankStep stdParams ω₁ ω₂ π₁ π₂ x).1 ≤
          ((2 / 5) * (1 / x.1 ^ 2 + B)) ^ (-(1 / 2 : ℝ)) := by
        rw [twoBankStep_def]
        exact stdParams_hetero_coord_le_rpow hω₁_lo hω₁_hi hx1 hybar_hi
      have hc2 : (twoBankStep stdParams ω₁ ω₂ π₁ π₂ x).2 ≤
          ((2 / 5) * (1 / x.2 ^ 2 + B)) ^ (-(1 / 2 : ℝ)) := by
        rw [twoBankStep_def]
        exact stdParams_hetero_coord_le_rpow hω₂_lo hω₂_hi hx2 hybar_hi
      have hs1_inv : 0 ≤ (Real.sqrt (2 / 5))⁻¹ := by positivity
      have hmean_le : ((2 / 5) * (1 / ybar ^ 2 + B)) ^ (-(1 / 2 : ℝ)) ≤ 100 := by
        have h100 : (100 : ℝ) = ((1 / 100 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast (1 / 100 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h100]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num)
          (stdParams_hetero_mean_lower_bound hybar_lo hybar_hi) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      calc
        π₁ * (twoBankStep stdParams ω₁ ω₂ π₁ π₂ x).1 +
            π₂ * (twoBankStep stdParams ω₁ ω₂ π₁ π₂ x).2
            ≤ π₁ * ((2 / 5) * (1 / x.1 ^ 2 + B)) ^ (-(1 / 2 : ℝ)) +
                π₂ * ((2 / 5) * (1 / x.2 ^ 2 + B)) ^ (-(1 / 2 : ℝ)) := by gcongr
        _ = (Real.sqrt (2 / 5))⁻¹ *
              (π₁ * (x.1 / Real.sqrt (1 + B * x.1 ^ 2)) +
                π₂ * (x.2 / Real.sqrt (1 + B * x.2 ^ 2))) := by
              rw [rpow_neg_half_weighted_sum_eq hB_pos hx1_pos,
                rpow_neg_half_weighted_sum_eq hB_pos hx2_pos]
              ring
        _ ≤ (Real.sqrt (2 / 5))⁻¹ * (ybar / Real.sqrt (1 + B * ybar ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (convex_comb_div_sqrt_one_add_mul_sq_le hB_pos.le hπ₁ hπ₂ hπ_sum
                  hx1_pos.le hx2_pos.le) hs1_inv
        _ = ((2 / 5) * (1 / ybar ^ 2 + B)) ^ (-(1 / 2 : ℝ)) :=
              (rpow_neg_half_weighted_sum_eq hB_pos hybar_pos).symm
        _ ≤ 100 := hmean_le
  intro x hx
  have horb : ∀ t : ℕ, (twoBankStep stdParams ω₁ ω₂ π₁ π₂)^[t] x ∈ S := by
    intro t
    induction t with
    | zero => simpa using hsubS hx
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hS_step _ ih
  intro t
  have ht := horb t
  refine ⟨ht.1, ht.2.1, ?_⟩
  simp only [stdParams_γ]
  linarith [ht.2.2]

/-- Open-rectangle containment in `ViableSet` in the heterogeneous regime (`main.tex`, line 456):
at `stdParams`, for all $\omega_1, \omega_2 \in [2/5, 3/5]$ and weights $\pi_1, \pi_2 \ge 0$ with
$\pi_1 + \pi_2 = 1$, the open rectangle $(1, 100)^2$ lies in `ViableSet stdParams ω₁ ω₂ π₁ π₂`. -/
theorem stdParams_heterogeneous_viableSet_open_rect {ω₁ ω₂ π₁ π₂ : ℝ}
    (hω₁_lo : 2 / 5 ≤ ω₁) (hω₁_hi : ω₁ ≤ 3 / 5)
    (hω₂_lo : 2 / 5 ≤ ω₂) (hω₂_hi : ω₂ ≤ 3 / 5)
    (hπ₁ : 0 ≤ π₁) (hπ₂ : 0 ≤ π₂) (hπ_sum : π₁ + π₂ = 1) :
    Set.Ioo (1 : ℝ) 100 ×ˢ Set.Ioo (1 : ℝ) 100 ⊆
      ViableSet stdParams ω₁ ω₂ π₁ π₂ :=
  (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self).trans
    (stdParams_heterogeneous_viableSet_nonempty hω₁_lo hω₁_hi hω₂_lo hω₂_hi hπ₁ hπ₂ hπ_sum)

/-- Concrete normalization counterexample on `stdParams` ($\alpha = 1.64, \gamma = 100,
\Sigma_\varepsilon = 0.0015^2$, $\omega_1 = \omega_2 = 1/2$). -/
theorem stdParams_unscaledRandomFixedPoint_counterexample :
    ∃ (yStar : ℝ) (_ : yStar ∈ Set.Icc (1 : ℝ) 100)
      (hfix : singleMap stdParams (1 / 2) yStar = yStar),
      let η : NaturalExt stdParams (1 / 2) {yStar} := ⟨fun _ ↦ yStar, fun _ ↦ ⟨rfl, hfix⟩⟩
      fiberMap stdParams (1 / 2) (η.1 0) (unscaledRandomFixedPoint stdParams (1 / 2) η.1) ≠
        unscaledRandomFixedPoint stdParams (1 / 2)
          (naturalExtShift stdParams (1 / 2) {yStar} η).1 := by
  rcases stdParams_exists_fixedPt with ⟨yStar, hyMem, hfix⟩
  have hyγ : yStar < 1 + stdParams.γ := by simp only [stdParams_γ]; linarith [hyMem.2]
  exact ⟨yStar, hyMem, hfix,
    unscaledRandomFixedPoint_not_invariance stdParams (by norm_num) (by norm_num) hyγ hfix⟩

/-- Witness on `stdParams` ($\omega_1 = \omega_2 = 1/2$) showing that `randomFixedPointLimsup`
satisfies the invariance equation `\label{thm:fixed}` (`main.tex`, line 561) while differing
strictly from `unscaledRandomFixedPoint` (`main.tex`, line 563). -/
theorem stdParams_randomFixedPointLimsup_ne_unscaled :
    ∃ (yStar : ℝ) (_ : yStar ∈ Set.Icc (1 : ℝ) 100)
      (hfix : singleMap stdParams (1 / 2) yStar = yStar),
      let η : NaturalExt stdParams (1 / 2) {yStar} := ⟨fun _ ↦ yStar, fun _ ↦ ⟨rfl, hfix⟩⟩
      fiberMap stdParams (1 / 2) (η.1 0)
          (randomFixedPointLimsup stdParams (1 / 2) (1 / 2) {yStar} η) =
        randomFixedPointLimsup stdParams (1 / 2) (1 / 2) {yStar}
          (naturalExtShift stdParams (1 / 2) {yStar} η) ∧
        randomFixedPointLimsup stdParams (1 / 2) (1 / 2) {yStar} η ≠
          unscaledRandomFixedPoint stdParams (1 / 2) η.1 := by
  rcases stdParams_exists_fixedPt with ⟨yStar, hyMem, hfix⟩
  have hsub : ({yStar} : Set ℝ) ⊆ Set.Icc (1 : ℝ) 100 := Set.singleton_subset_iff.mpr hyMem
  have hM₂ : (100 : ℝ) < 1 + stdParams.γ := by simp [stdParams_γ]
  have hyγ : yStar < 1 + stdParams.γ := by simp only [stdParams_γ]; linarith [hyMem.2]
  let η : NaturalExt stdParams (1 / 2) {yStar} := ⟨fun _ ↦ yStar, fun _ ↦ ⟨rfl, hfix⟩⟩
  have hinv :=
    randomFixedPointLimsup_invariance stdParams (ω₁ := 1 / 2) (by norm_num) (by norm_num)
      hM₂ hsub η
  have hne_inv :=
    unscaledRandomFixedPoint_not_invariance stdParams (ω₁ := 1 / 2) (by norm_num) (by norm_num)
      hyγ hfix
  refine ⟨yStar, hyMem, hfix, ?_⟩
  dsimp only
  refine ⟨hinv, fun heq ↦ hne_inv ?_⟩
  have hshift : randomFixedPointLimsup stdParams (1 / 2) (1 / 2) {yStar}
      (naturalExtShift stdParams (1 / 2) {yStar} η) =
      randomFixedPointLimsup stdParams (1 / 2) (1 / 2) {yStar} η := by
    rw [randomFixedPointLimsup_eq stdParams (ω₁ := 1 / 2) (by norm_num) (by norm_num) hM₂ hsub,
      randomFixedPointLimsup_eq stdParams (ω₁ := 1 / 2) (by norm_num) (by norm_num) hM₂ hsub]
    rfl
  calc
    fiberMap stdParams (1 / 2) (η.1 0) (unscaledRandomFixedPoint stdParams (1 / 2) η.1)
        = fiberMap stdParams (1 / 2) (η.1 0)
            (randomFixedPointLimsup stdParams (1 / 2) (1 / 2) {yStar} η) := by rw [heq]
    _ = randomFixedPointLimsup stdParams (1 / 2) (1 / 2) {yStar}
          (naturalExtShift stdParams (1 / 2) {yStar} η) := hinv
    _ = randomFixedPointLimsup stdParams (1 / 2) (1 / 2) {yStar} η := hshift
    _ = unscaledRandomFixedPoint stdParams (1 / 2) η.1 := heq
    _ = unscaledRandomFixedPoint stdParams (1 / 2)
          (naturalExtShift stdParams (1 / 2) {yStar} η).1 := rfl

end

end Papers.arxiv_2601_01505
