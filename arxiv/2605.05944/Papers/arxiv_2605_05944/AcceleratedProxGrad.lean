module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang, Alp Yurtsever, "Universal
   Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation", arXiv:2605.05944 (v1),
   https://arxiv.org/abs/2605.05944v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2605_05944.ProximalRegularity

import Mathlib.Tactic.Positivity

/-!
# Accelerated Adaptive Proximal Gradient Algorithm

This module formalizes the adaptive accelerated proximal gradient method of Wang and Yurtsever
(`arXiv:2605.05944v1`) on canonical Hilbert-space proximal and Nesterov carriers
(`TauCeti.proxGradStep`, `TauCeti.nesterovWeight`), together with polynomial bounds on the
Nesterov weights, primal convex-combination updates, mirror proximal argmin and subdifferential
optimality conditions, cumulative mirror gradient-mapping identities, and stochastic filtration
adaptedness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.nesterovWeight_le_add_two`,
  `Papers.arxiv_2605_05944.sum_nesterovWeight_sq_le`: linear and cubic bounds on
  `TauCeti.nesterovWeight`.
* `Papers.arxiv_2605_05944.accAdaProxX`, `Papers.arxiv_2605_05944.accAdaProxY`,
  `Papers.arxiv_2605_05944.accAdaProxZ`, `Papers.arxiv_2605_05944.accAdaProxScale`,
  `Papers.arxiv_2605_05944.accAdaProxMirrorStep`, `Papers.arxiv_2605_05944.accAdaProxStepSize`,
  `Papers.arxiv_2605_05944.accAdaProxGradMap`: adaptive accelerated proximal gradient sequences,
  denominator scales, and mirror gradient mappings.
* `Papers.arxiv_2605_05944.accAdaProxY_succ_eq_comb`,
  `Papers.arxiv_2605_05944.isMinOn_iff_eq_accAdaProxZ_succ`,
  `Papers.arxiv_2605_05944.neg_add_mem_subdifferential_accAdaProxZ_succ`,
  `Papers.arxiv_2605_05944.accAdaProxScale_sq_eq_add_sum`,
  `Papers.arxiv_2605_05944.stronglyAdapted_accAdaProx_of_seq`: convex combination identity,
  mirror subproblem optimality, cumulative mirror gradient-mapping identity, and stochastic
  adaptedness.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{Alg:acc-adaprox}`,
  `\label{eq:alpha-property}` (`main.tex:967-1010, 1052-1054, 1132-1135`): `accAdaProxX`,
  `accAdaProxY`, `accAdaProxZ`, `accAdaProxScale`, `accAdaProxStepSize`, `accAdaProxGradMap`,
  `accAdaProxY_succ_eq_comb`, `isMinOn_iff_eq_accAdaProxZ_succ`,
  `neg_add_mem_subdifferential_accAdaProxZ_succ`, `accAdaProxScale_sq_eq_add_sum`,
  `nesterovWeight_le_add_two`, `sum_nesterovWeight_sq_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

/-! ### Nesterov Momentum Polynomial Bounds -/

/-- Linear upper bound `nesterovWeight k ≤ k + 2` for the Nesterov momentum sequence
(`nesterovWeight 0 = 1`, `nesterovWeight (k + 1) = (1 + √(1 + 4 * nesterovWeight k ^ 2)) / 2`). -/
theorem nesterovWeight_le_add_two (k : ℕ) : nesterovWeight k ≤ (k : ℝ) + 2 := by
  induction k with
  | zero => simp [nesterovWeight_zero]
  | succ k ih =>
    rw [nesterovWeight_succ]
    have hnn : 0 ≤ nesterovWeight k := (nesterovWeight_pos k).le
    have hrad : 1 + 4 * nesterovWeight k ^ 2 ≤ (2 * (k : ℝ) + 5) ^ 2 := by
      have hsq : nesterovWeight k ^ 2 ≤ ((k : ℝ) + 2) ^ 2 :=
        pow_le_pow_left₀ hnn ih 2
      nlinarith
    have hsqrt : Real.sqrt (1 + 4 * nesterovWeight k ^ 2) ≤ 2 * (k : ℝ) + 5 := by
      calc Real.sqrt (1 + 4 * nesterovWeight k ^ 2)
          ≤ Real.sqrt ((2 * (k : ℝ) + 5) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = 2 * (k : ℝ) + 5 := Real.sqrt_sq (by positivity)
    push_cast
    linarith

/-- Cubic upper bound `∑_{k=0}^{t-1} (nesterovWeight k)^2 ≤ 4 * t^3` for `t ≥ 1`. -/
theorem sum_nesterovWeight_sq_le {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ range t, (nesterovWeight k) ^ 2 ≤ 4 * (t : ℝ) ^ 3 := by
  calc ∑ k ∈ range t, (nesterovWeight k) ^ 2
      ≤ ∑ _k ∈ range t, (2 * (t : ℝ)) ^ 2 := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < t := mem_range.1 hk
        have hk_le : (k : ℝ) + 2 ≤ 2 * (t : ℝ) := by
          have : (k : ℝ) + 1 ≤ t := by exact_mod_cast hk_lt
          have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht
          linarith
        exact pow_le_pow_left₀ (nesterovWeight_pos k).le
          ((nesterovWeight_le_add_two k).trans hk_le) 2
    _ = 4 * (t : ℝ) ^ 3 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-! ### Accelerated Adaptive Proximal Gradient Method -/

section AcceleratedAdaptiveProximalGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def accAdaProxRec (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) :
    ℕ → H × H × ℝ
  | 0 => (z₀, z₀, γ)
  | k + 1 =>
    let st := accAdaProxRec stepGrad h γ η z₀ k
    let yk := st.1
    let zk := st.2.1
    let Sk := st.2.2
    let θk := (nesterovWeight k)⁻¹
    let xk := (1 - θk) • yk + θk • zk
    let τz : ℝ≥0 := Real.toNNReal (nesterovWeight k * η / Sk)
    let zNext := proxGradStep (fun _ ↦ stepGrad k xk) h τz zk
    let yNext := xk + θk • (zNext - zk)
    let sNext := Sk * Real.sqrt (1 + ‖zNext - zk‖ ^ 2 / η ^ 2)
    (yNext, zNext, sNext)

/-- Primal output sequence `y_k` of the adaptive accelerated proximal gradient method. -/
def accAdaProxY (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) : H :=
  (accAdaProxRec stepGrad h γ η z₀ k).1

/-- Mirror sequence `z_k` of the adaptive accelerated proximal gradient method. -/
def accAdaProxZ (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) : H :=
  (accAdaProxRec stepGrad h γ η z₀ k).2.1

/-- Denominator scale sequence `S_k` of the adaptive accelerated proximal gradient method. -/
def accAdaProxScale (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) : ℝ :=
  (accAdaProxRec stepGrad h γ η z₀ k).2.2

/-- Interpolated query point `x_k = (1 - θ_k) • y_k + θ_k • z_k` with
`θ_k = (nesterovWeight k)⁻¹`. -/
def accAdaProxX (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) : H :=
  let θk := (nesterovWeight k)⁻¹
  (1 - θk) • accAdaProxY stepGrad h γ η z₀ k + θk • accAdaProxZ stepGrad h γ η z₀ k

/-- Effective mirror proximal parameter `τ_{z,k} = Real.toNNReal (nesterovWeight k * η / S_k)`. -/
def accAdaProxMirrorStep (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) :
    ℝ≥0 :=
  Real.toNNReal (nesterovWeight k * η / accAdaProxScale stepGrad h γ η z₀ k)

/-- Base adaptive step size `η_k = η / S_k` of the accelerated method. -/
def accAdaProxStepSize (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) : ℝ :=
  η / accAdaProxScale stepGrad h γ η z₀ k

/-- Mirror gradient mapping `G̃_{z,k} = (S_k / η) • (z_k - z_{k+1})`. -/
def accAdaProxGradMap (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) : H :=
  (accAdaProxScale stepGrad h γ η z₀ k / η) •
    (accAdaProxZ stepGrad h γ η z₀ k - accAdaProxZ stepGrad h γ η z₀ (k + 1))

@[simp]
theorem accAdaProxY_zero (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) :
    accAdaProxY stepGrad h γ η z₀ 0 = z₀ := by rfl

@[simp]
theorem accAdaProxZ_zero (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) :
    accAdaProxZ stepGrad h γ η z₀ 0 = z₀ := by rfl

@[simp]
theorem accAdaProxScale_zero (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) :
    accAdaProxScale stepGrad h γ η z₀ 0 = γ := by rfl

theorem accAdaProxX_apply (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) :
    accAdaProxX stepGrad h γ η z₀ k =
      (1 - (nesterovWeight k)⁻¹) • accAdaProxY stepGrad h γ η z₀ k +
        (nesterovWeight k)⁻¹ • accAdaProxZ stepGrad h γ η z₀ k := by rfl

@[simp]
theorem accAdaProxX_zero (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) :
    accAdaProxX stepGrad h γ η z₀ 0 = z₀ := by
  simp [accAdaProxX_apply, nesterovWeight_zero]

theorem accAdaProxMirrorStep_apply (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H)
    (k : ℕ) :
    accAdaProxMirrorStep stepGrad h γ η z₀ k =
      Real.toNNReal (nesterovWeight k * η / accAdaProxScale stepGrad h γ η z₀ k) := by rfl

theorem accAdaProxStepSize_apply (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H)
    (k : ℕ) :
    accAdaProxStepSize stepGrad h γ η z₀ k = η / accAdaProxScale stepGrad h γ η z₀ k := by rfl

theorem accAdaProxZ_succ (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) :
    accAdaProxZ stepGrad h γ η z₀ (k + 1) =
      proxGradStep (fun _ ↦ stepGrad k (accAdaProxX stepGrad h γ η z₀ k)) h
        (accAdaProxMirrorStep stepGrad h γ η z₀ k) (accAdaProxZ stepGrad h γ η z₀ k) := by rfl

theorem accAdaProxY_succ (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) :
    accAdaProxY stepGrad h γ η z₀ (k + 1) =
      accAdaProxX stepGrad h γ η z₀ k +
        (nesterovWeight k)⁻¹ •
          (accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k) := by rfl

theorem accAdaProxScale_succ (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H) (k : ℕ) :
    accAdaProxScale stepGrad h γ η z₀ (k + 1) =
      accAdaProxScale stepGrad h γ η z₀ k *
        Real.sqrt (1 + ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) -
          accAdaProxZ stepGrad h γ η z₀ k‖ ^ 2 / η ^ 2) := by rfl

theorem accAdaProxGradMap_apply (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H)
    (k : ℕ) :
    accAdaProxGradMap stepGrad h γ η z₀ k =
      (accAdaProxScale stepGrad h γ η z₀ k / η) •
        (accAdaProxZ stepGrad h γ η z₀ k - accAdaProxZ stepGrad h γ η z₀ (k + 1)) := by rfl

/-- Convex combination identity `y_{k+1} = θ_k • z_{k+1} + (1 - θ_k) • y_k`. -/
theorem accAdaProxY_succ_eq_comb (stepGrad : ℕ → H → H) (h : H → EReal) (γ η : ℝ) (z₀ : H)
    (k : ℕ) :
    accAdaProxY stepGrad h γ η z₀ (k + 1) =
      (nesterovWeight k)⁻¹ • accAdaProxZ stepGrad h γ η z₀ (k + 1) +
        (1 - (nesterovWeight k)⁻¹) • accAdaProxY stepGrad h γ η z₀ k := by
  rw [accAdaProxY_succ, accAdaProxX_apply, smul_sub]
  abel

/-- Positivity of `S_k` in the accelerated method for `γ > 0`. -/
theorem accAdaProxScale_pos (stepGrad : ℕ → H → H) (h : H → EReal) {γ : ℝ} (hγ : 0 < γ)
    (η : ℝ) (z₀ : H) (k : ℕ) :
    0 < accAdaProxScale stepGrad h γ η z₀ k := by
  induction k with
  | zero => simpa using hγ
  | succ k ih =>
    rw [accAdaProxScale_succ]
    have hrad : 0 < 1 + ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) -
        accAdaProxZ stepGrad h γ η z₀ k‖ ^ 2 / η ^ 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) (sq_nonneg _))
    exact mul_pos ih (Real.sqrt_pos.2 hrad)

/-- Monotonicity of `k ↦ S_k` in the accelerated method for `γ > 0`. -/
theorem accAdaProxScale_mono (stepGrad : ℕ → H → H) (h : H → EReal) {γ : ℝ} (hγ : 0 < γ)
    (η : ℝ) (z₀ : H) :
    Monotone (accAdaProxScale stepGrad h γ η z₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [accAdaProxScale_succ]
  have hpos := (accAdaProxScale_pos stepGrad h hγ η z₀ k).le
  have hge1 : 1 ≤ Real.sqrt (1 + ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) -
      accAdaProxZ stepGrad h γ η z₀ k‖ ^ 2 / η ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) -
            accAdaProxZ stepGrad h γ η z₀ k‖ ^ 2 / η ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact le_mul_of_one_le_right hpos hge1

/-- Uniform lower bound `γ ≤ S_k` in the accelerated method. -/
theorem le_accAdaProxScale (stepGrad : ℕ → H → H) (h : H → EReal) {γ : ℝ} (hγ : 0 < γ)
    (η : ℝ) (z₀ : H) (k : ℕ) :
    γ ≤ accAdaProxScale stepGrad h γ η z₀ k := by
  simpa using accAdaProxScale_mono stepGrad h hγ η z₀ (Nat.zero_le k)

/-- Positivity of the mirror proximal parameter `τ_{z,k}` for `γ, η > 0`. -/
theorem accAdaProxMirrorStep_pos (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (z₀ : H) (k : ℕ) :
    0 < accAdaProxMirrorStep stepGrad h γ η z₀ k :=
  Real.toNNReal_pos.2 (div_pos (mul_pos (nesterovWeight_pos k) hη)
    (accAdaProxScale_pos stepGrad h hγ η z₀ k))

/-- Real coercion `(accAdaProxMirrorStep ... k : ℝ) = nesterovWeight k * η / S_k`. -/
theorem coe_accAdaProxMirrorStep (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 ≤ η) (z₀ : H) (k : ℕ) :
    (accAdaProxMirrorStep stepGrad h γ η z₀ k : ℝ) =
      nesterovWeight k * η / accAdaProxScale stepGrad h γ η z₀ k :=
  Real.coe_toNNReal _ (div_nonneg (mul_nonneg (nesterovWeight_pos k).le hη)
    (accAdaProxScale_pos stepGrad h hγ η z₀ k).le)

/-- Argmin characterization of the mirror step `z_{k+1}`: `z = z_{k+1}` if and only if `z`
minimizes `w ↦ ⟪g_k, w⟫ + (θ_k * S_k / (2 * η)) * ‖w - z_k‖^2 + h w`. -/
theorem isMinOn_iff_eq_accAdaProxZ_succ [CompleteSpace H] {stepGrad : ℕ → H → H} {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (z₀ : H) (k : ℕ) (z : H) :
    let xk := accAdaProxX stepGrad h γ η z₀ k
    let zk := accAdaProxZ stepGrad h γ η z₀ k
    let Sk := accAdaProxScale stepGrad h γ η z₀ k
    let θk := (nesterovWeight k)⁻¹
    IsMinOn (fun w : H ↦
        ((⟪stepGrad k xk, w⟫ + (θk * Sk) / (2 * η) * ‖w - zk‖ ^ 2 : ℝ) : EReal) + h w) univ z ↔
      z = accAdaProxZ stepGrad h γ η z₀ (k + 1) := by
  intro xk zk Sk θk
  have hτ : 0 < accAdaProxMirrorStep stepGrad h γ η z₀ k :=
    accAdaProxMirrorStep_pos stepGrad h hγ hη z₀ k
  have hSk : 0 < Sk := accAdaProxScale_pos stepGrad h hγ η z₀ k
  have hα : 0 < nesterovWeight k := nesterovWeight_pos k
  have hcoe : (accAdaProxMirrorStep stepGrad h γ η z₀ k : ℝ) = nesterovWeight k * η / Sk :=
    coe_accAdaProxMirrorStep stepGrad h hγ hη.le z₀ k
  have hfn : (fun w : H ↦
      ((⟪stepGrad k xk, w⟫ + (θk * Sk) / (2 * η) * ‖w - zk‖ ^ 2 : ℝ) : EReal) + h w) =
      (fun w : H ↦ ((⟪stepGrad k xk, w⟫ +
        ‖w - zk‖ ^ 2 / (2 * (accAdaProxMirrorStep stepGrad h γ η z₀ k : ℝ)) : ℝ) : EReal) +
        h w) := by
    ext w; congr 2
    rw [hcoe]
    change ⟪stepGrad k xk, w⟫ + ((nesterovWeight k)⁻¹ * Sk) / (2 * η) * ‖w - zk‖ ^ 2 =
      ⟪stepGrad k xk, w⟫ + ‖w - zk‖ ^ 2 / (2 * (nesterovWeight k * η / Sk))
    field_simp [hη.ne', hSk.ne', hα.ne']
  rw [hfn, accAdaProxZ_succ]
  exact isMinOn_model_iff_eq_proxGradStep hh hlsc hconv hτ (stepGrad k xk) zk z

/-- Subgradient optimality condition for `z_{k+1}`:
`-(g_k + (θ_k / η_k) • (z_{k+1} - z_k)) ∈ subdifferential (innerₗ H) h z_{k+1}`. -/
theorem neg_add_mem_subdifferential_accAdaProxZ_succ [CompleteSpace H] {stepGrad : ℕ → H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (z₀ : H) (k : ℕ) :
    let xk := accAdaProxX stepGrad h γ η z₀ k
    let zk := accAdaProxZ stepGrad h γ η z₀ k
    let zNext := accAdaProxZ stepGrad h γ η z₀ (k + 1)
    let ηk := accAdaProxStepSize stepGrad h γ η z₀ k
    let θk := (nesterovWeight k)⁻¹
    (-(stepGrad k xk + (θk / ηk) • (zNext - zk))) ∈ subdifferential (innerₗ H) h zNext := by
  intro xk zk zNext ηk θk
  have hτ : 0 < accAdaProxMirrorStep stepGrad h γ η z₀ k :=
    accAdaProxMirrorStep_pos stepGrad h hγ hη z₀ k
  have hmem := gradMapping_sub_mem_subdifferential (fun _ ↦ stepGrad k xk) hh hlsc hconv hτ zk
  have hcoe := coe_accAdaProxMirrorStep stepGrad h hγ hη.le z₀ k
  have hSk : 0 < accAdaProxScale stepGrad h γ η z₀ k :=
    accAdaProxScale_pos stepGrad h hγ η z₀ k
  have hα : 0 < nesterovWeight k := nesterovWeight_pos k
  rw [gradMapping_of_pos _ h hτ, hcoe] at hmem
  change (nesterovWeight k * η / accAdaProxScale stepGrad h γ η z₀ k)⁻¹ • (zk - zNext) -
      stepGrad k xk ∈ subdifferential (innerₗ H) h zNext at hmem
  have hscalar : (nesterovWeight k * η / accAdaProxScale stepGrad h γ η z₀ k)⁻¹ = θk / ηk := by
    change (nesterovWeight k * η / accAdaProxScale stepGrad h γ η z₀ k)⁻¹ =
      (nesterovWeight k)⁻¹ / (η / accAdaProxScale stepGrad h γ η z₀ k)
    field_simp [hη.ne', hSk.ne', hα.ne']
  have hvec : (θk / ηk) • (zk - zNext) - stepGrad k xk =
      -(stepGrad k xk + (θk / ηk) • (zNext - zk)) := by
    rw [smul_sub, smul_sub]
    abel
  rwa [hscalar, hvec] at hmem

/-- Mirror norm identity `‖z_{k+1} - z_k‖ = (η / S_k) * ‖G̃_{z,k}‖`. -/
theorem norm_accAdaProxZ_succ_sub (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (z₀ : H) (k : ℕ) :
    ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ =
      (η / accAdaProxScale stepGrad h γ η z₀ k) * ‖accAdaProxGradMap stepGrad h γ η z₀ k‖ := by
  have hSk : 0 < accAdaProxScale stepGrad h γ η z₀ k :=
    accAdaProxScale_pos stepGrad h hγ η z₀ k
  rw [accAdaProxGradMap_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hSk hη),
    norm_sub_rev]
  field_simp [hη.ne', hSk.ne']

/-- One-step squared scale recursion `S_{k+1}^2 = S_k^2 + ‖G̃_{z,k}‖^2` for the accelerated
method. -/
theorem accAdaProxScale_succ_sq (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (z₀ : H) (k : ℕ) :
    (accAdaProxScale stepGrad h γ η z₀ (k + 1)) ^ 2 =
      (accAdaProxScale stepGrad h γ η z₀ k) ^ 2 +
        ‖accAdaProxGradMap stepGrad h γ η z₀ k‖ ^ 2 := by
  rw [accAdaProxScale_succ, mul_pow, Real.sq_sqrt (by positivity),
    norm_accAdaProxZ_succ_sub stepGrad h hγ hη z₀ k]
  have hSk : accAdaProxScale stepGrad h γ η z₀ k ≠ 0 :=
    (accAdaProxScale_pos stepGrad h hγ η z₀ k).ne'
  field_simp [hη.ne', hSk]

/-- Cumulative mirror gradient-mapping norm identity `S_k^2 = γ^2 + ∑_{j=0}^{k-1} ‖G̃_{z,j}‖^2`. -/
theorem accAdaProxScale_sq_eq_add_sum (stepGrad : ℕ → H → H) (h : H → EReal) {γ η : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (z₀ : H) (k : ℕ) :
    (accAdaProxScale stepGrad h γ η z₀ k) ^ 2 =
      γ ^ 2 + ∑ j ∈ range k, ‖accAdaProxGradMap stepGrad h γ η z₀ j‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accAdaProxScale_succ_sq stepGrad h hγ hη z₀ k, ih, sum_range_succ, add_assoc]

/-- Domain preservation `h (z_k) ≠ ⊤` and `h (y_k) ≠ ⊤` for all `k` when `h z₀ ≠ ⊤`, together with
the epigraph convexity inequality `(h (y_{k+1})).toReal ≤ θ_k * (h (z_{k+1})).toReal +
(1 - θ_k) * (h (y_k)).toReal`. -/
theorem apply_accAdaProx_ne_top_and_convex_le [CompleteSpace H] {stepGrad : ℕ → H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ : H} (hz₀ : h z₀ ≠ ⊤) :
    (∀ k, h (accAdaProxZ stepGrad h γ η z₀ k) ≠ ⊤) ∧
    (∀ k, h (accAdaProxY stepGrad h γ η z₀ k) ≠ ⊤) ∧
    (∀ k, (h (accAdaProxY stepGrad h γ η z₀ (k + 1))).toReal ≤
      (nesterovWeight k)⁻¹ * (h (accAdaProxZ stepGrad h γ η z₀ (k + 1))).toReal +
        (1 - (nesterovWeight k)⁻¹) * (h (accAdaProxY stepGrad h γ η z₀ k)).toReal) := by
  have hz : ∀ k, h (accAdaProxZ stepGrad h γ η z₀ k) ≠ ⊤ := by
    intro k
    cases k with
    | zero => simpa using hz₀
    | succ k =>
      rw [accAdaProxZ_succ]
      exact apply_proxGradStep_ne_top _ hh hlsc hconv
        (accAdaProxMirrorStep_pos stepGrad h hγ hη z₀ k) _
  have hconv_tr : ConvexOn ℝ {x : H | h x ≠ ⊤} (fun x ↦ (h x).toReal) := by
    have h0 := convexOn_compositeObj (f := (0 : H → ℝ)) (convexOn_const 0 convex_univ) hconv
      hh.ne_bot
    have heq : compositeObj (0 : H → ℝ) h = fun x ↦ (h x).toReal := by
      ext x; simp [compositeObj_def]
    rwa [heq] at h0
  have hy_step : ∀ k, h (accAdaProxY stepGrad h γ η z₀ k) ≠ ⊤ →
      h (accAdaProxY stepGrad h γ η z₀ (k + 1)) ≠ ⊤ ∧
      (h (accAdaProxY stepGrad h γ η z₀ (k + 1))).toReal ≤
        (nesterovWeight k)⁻¹ * (h (accAdaProxZ stepGrad h γ η z₀ (k + 1))).toReal +
          (1 - (nesterovWeight k)⁻¹) * (h (accAdaProxY stepGrad h γ η z₀ k)).toReal := by
    intro k hyk
    have hθ_nn : 0 ≤ (nesterovWeight k)⁻¹ := inv_nonneg.2 (nesterovWeight_pos k).le
    have h1θ_nn : 0 ≤ 1 - (nesterovWeight k)⁻¹ :=
      sub_nonneg.2 (isNesterovWeightSeq_nesterovWeight.inv_le_one k)
    have hsum : (nesterovWeight k)⁻¹ + (1 - (nesterovWeight k)⁻¹) = 1 := add_sub_cancel _ _
    have hz1 : accAdaProxZ stepGrad h γ η z₀ (k + 1) ∈ {x : H | h x ≠ ⊤} := hz (k + 1)
    have hyk_mem : accAdaProxY stepGrad h γ η z₀ k ∈ {x : H | h x ≠ ⊤} := hyk
    rw [accAdaProxY_succ_eq_comb]
    exact ⟨hconv_tr.1 hz1 hyk_mem hθ_nn h1θ_nn hsum,
      hconv_tr.2 hz1 hyk_mem hθ_nn h1θ_nn hsum⟩
  have hy : ∀ k, h (accAdaProxY stepGrad h γ η z₀ k) ≠ ⊤ := by
    intro k
    induction k with
    | zero => simpa using hz₀
    | succ k ih => exact (hy_step k ih).1
  exact ⟨hz, hy, fun k ↦ (hy_step k (hy k)).2⟩

/-- Under bounded mirror increments `‖z_{k+1} - z_k‖ ≤ D`, the mirror gradient mapping satisfies
`‖G̃_{z,k}‖^2 ≤ (D^2 / η^2) * S_k^2`. -/
theorem norm_accAdaProxGradMap_sq_le {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ : H} {k : ℕ}
    (hbd : ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ ≤ D) :
    ‖accAdaProxGradMap stepGrad h γ η z₀ k‖ ^ 2 ≤
      (D ^ 2 / η ^ 2) * (accAdaProxScale stepGrad h γ η z₀ k) ^ 2 := by
  have hSk : 0 < accAdaProxScale stepGrad h γ η z₀ k :=
    accAdaProxScale_pos stepGrad h hγ η z₀ k
  rw [accAdaProxGradMap_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hSk hη),
    norm_sub_rev, mul_pow]
  have hsq : ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ ^ 2 ≤
      D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
  calc (accAdaProxScale stepGrad h γ η z₀ k / η) ^ 2 *
        ‖accAdaProxZ stepGrad h γ η z₀ (k + 1) - accAdaProxZ stepGrad h γ η z₀ k‖ ^ 2
      ≤ (accAdaProxScale stepGrad h γ η z₀ k / η) ^ 2 * D ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (D ^ 2 / η ^ 2) * (accAdaProxScale stepGrad h γ η z₀ k) ^ 2 := by ring

/-- Geometric upper bound `S_k ≤ γ * (√(1 + D^2 / η^2))^k` for the accelerated method under
`‖z_{j+1} - z_j‖ ≤ D`. -/
theorem accAdaProxScale_le_geom {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {z₀ : H} (k : ℕ)
    (hbd : ∀ j < k,
      ‖accAdaProxZ stepGrad h γ η z₀ (j + 1) - accAdaProxZ stepGrad h γ η z₀ j‖ ≤ D) :
    accAdaProxScale stepGrad h γ η z₀ k ≤ γ * (Real.sqrt (1 + D ^ 2 / η ^ 2)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accAdaProxScale_succ, pow_succ _ k, ← mul_assoc]
    refine mul_le_mul (ih fun j hj ↦ hbd j (Nat.lt_succ_of_lt hj)) ?_ (Real.sqrt_nonneg _)
      (by positivity)
    apply Real.sqrt_le_sqrt
    gcongr
    exact hbd k (Nat.lt_succ_self k)

/-- Adaptedness of `x_k`, `y_k`, `z_k`, `S_k`, and `G̃_{z,k}` for the accelerated adaptive
proximal gradient method driven by `g : ℕ → Ω → H` with `g k` strongly `ℱ (k + 1)`-measurable. -/
theorem stronglyAdapted_accAdaProx_of_seq [CompleteSpace H] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {g : ℕ → Ω → H}
    (hg : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (z₀ : H) :
    StronglyAdapted ℱ (fun k ω ↦ accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) ∧
    StronglyAdapted ℱ (fun k ω ↦ accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ k) ∧
    StronglyAdapted ℱ (fun k ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k) ∧
    StronglyAdapted ℱ (fun k ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ k) ∧
    (∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ accAdaProxGradMap (fun j _ ↦ g j ω) h γ η z₀ k)) := by
  have hyzS : ∀ k,
      StronglyMeasurable[ℱ k] (fun ω ↦ accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ k) ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k) ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ k) := by
    intro k
    induction k with
    | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ k ih =>
      rcases ih with ⟨hyk, hzk, hSk⟩
      have hyk' := hyk.mono (ℱ.mono (Nat.le_succ k))
      have hzk' := hzk.mono (ℱ.mono (Nat.le_succ k))
      have hSk' := hSk.mono (ℱ.mono (Nat.le_succ k))
      have hxk' : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) := by
        have hsm := (hyk'.const_smul (1 - (nesterovWeight k)⁻¹)).add
          (hzk'.const_smul (nesterovWeight k)⁻¹)
        rw [show (fun ω ↦ accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) =
            ((1 - (nesterovWeight k)⁻¹) • (fun ω ↦ accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ k) +
              (nesterovWeight k)⁻¹ • (fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k)) by
          ext ω; simp [accAdaProxX_apply]]
        exact hsm
      have hτ_sm : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ accAdaProxMirrorStep (fun j _ ↦ g j ω) h γ η z₀ k) :=
        continuous_real_toNNReal.comp_stronglyMeasurable
          (stronglyMeasurable_const.div hSk')
      have hzin : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k -
            (accAdaProxMirrorStep (fun j _ ↦ g j ω) h γ η z₀ k : ℝ) • g k ω) :=
        hzk'.sub ((NNReal.continuous_coe.comp_stronglyMeasurable hτ_sm).smul (hg k))
      have hzNext : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1)) := by
        have hsm := stronglyMeasurable_proximalMap_comp hh hlsc hconv hτ_sm
          (fun ω ↦ accAdaProxMirrorStep_pos (fun j _ ↦ g j ω) h hγ hη z₀ k) hzin
        rw [show (fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1)) =
            (fun ω ↦ proximalMap h (accAdaProxMirrorStep (fun j _ ↦ g j ω) h γ η z₀ k)
              (accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k -
                (accAdaProxMirrorStep (fun j _ ↦ g j ω) h γ η z₀ k : ℝ) • g k ω)) by
          ext ω; rw [accAdaProxZ_succ, proxGradStep_def]]
        exact hsm
      have hyNext : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ (k + 1)) := by
        have hsm := hxk'.add ((hzNext.sub hzk').const_smul (nesterovWeight k)⁻¹)
        rw [show (fun ω ↦ accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ (k + 1)) =
            ((fun ω ↦ accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) +
              (nesterovWeight k)⁻¹ •
                ((fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1)) -
                  fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k)) by
          ext ω; simp [accAdaProxY_succ]]
        exact hsm
      have hsNext : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ (k + 1)) := by
        have hnorm_sq := (stronglyMeasurable_const (b := (1 : ℝ))).add
          (((hzNext.sub hzk').norm.pow 2).div (stronglyMeasurable_const (b := η ^ 2)))
        have hmul := hSk'.mul (Real.continuous_sqrt.comp_stronglyMeasurable hnorm_sq)
        rw [show (fun ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ (k + 1)) =
            ((fun ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ k) *
              (Real.sqrt ∘ ((fun _ : Ω ↦ (1 : ℝ)) +
                ((fun ω ↦ ‖accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1) -
                  accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k‖ ^ 2) /
                  fun _ : Ω ↦ η ^ 2)))) by
          ext ω; simp [accAdaProxScale_succ]]
        exact hmul
      exact ⟨hyNext, hzNext, hsNext⟩
  have hx : StronglyAdapted ℱ (fun k ω ↦ accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) := fun k ↦ by
    change StronglyMeasurable[ℱ k] (fun ω ↦ accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k)
    have hsm := ((hyzS k).1.const_smul (1 - (nesterovWeight k)⁻¹)).add
      ((hyzS k).2.1.const_smul (nesterovWeight k)⁻¹)
    rw [show (fun ω ↦ accAdaProxX (fun j _ ↦ g j ω) h γ η z₀ k) =
        ((1 - (nesterovWeight k)⁻¹) • (fun ω ↦ accAdaProxY (fun j _ ↦ g j ω) h γ η z₀ k) +
          (nesterovWeight k)⁻¹ • (fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k)) by
      ext ω; simp [accAdaProxX_apply]]
    exact hsm
  refine ⟨hx, fun k ↦ (hyzS k).1, fun k ↦ (hyzS k).2.1, fun k ↦ (hyzS k).2.2, fun k ↦ ?_⟩
  have hSk' := (hyzS k).2.2.mono (ℱ.mono (Nat.le_succ k))
  have hzk' := (hyzS k).2.1.mono (ℱ.mono (Nat.le_succ k))
  have hsm := (hSk'.div (stronglyMeasurable_const (b := η))).smul (hzk'.sub (hyzS (k + 1)).2.1)
  rw [show (fun ω ↦ accAdaProxGradMap (fun j _ ↦ g j ω) h γ η z₀ k) =
      (((fun ω ↦ accAdaProxScale (fun j _ ↦ g j ω) h γ η z₀ k) / fun _ : Ω ↦ η) •
        ((fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ k) -
          fun ω ↦ accAdaProxZ (fun j _ ↦ g j ω) h γ η z₀ (k + 1))) by
    ext ω; simp [accAdaProxGradMap_apply]]
  exact hsm

end AcceleratedAdaptiveProximalGradient

end Papers.arxiv_2605_05944
