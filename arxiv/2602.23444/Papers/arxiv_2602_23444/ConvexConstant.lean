module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang and Alp Yurtsever,
"Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization",
arXiv:2602.23444 (v1), https://arxiv.org/abs/2602.23444. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_23444.Defs

import Mathlib.MeasureTheory.Function.Holder

/-!
# Constant-Parameter Convex Convergence of Generalized SGDM

Ergodic suboptimality bounds for generalized stochastic gradient descent with momentum (G-SGDM)
under constant momentum and step-size parameters on smooth convex objectives, covering both the
filtered bounded-variance stochastic setting and the exact-gradient deterministic setting together
with momentum step-size expansion properties and specializations to Polyak's heavy-ball and
constant-parameter Nesterov accelerated gradient methods, from Section 4.1 of Zimeng Wang and Alp
Yurtsever, *Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization*
(`arXiv:2602.23444v1`).

## Main declarations

* `Papers.arxiv_2602_23444.avg_suboptimality_convex_const`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_convex_const`: expected average-gap and ergodic
  objective suboptimality bounds of order `O(1 / t + σ ^ 2)` for constant-parameter stochastic
  G-SGDM on `L`-smooth convex functions under `γ ≤ 1 / L` and `0 < γ + η ≤ 1 / L`.
* `Papers.arxiv_2602_23444.avg_suboptimality_convex_const_det_of_eq`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_convex_const_det_of_eq`,
  `Papers.arxiv_2602_23444.avg_suboptimality_convex_const_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_convex_const_det`: `O(1 / t)` average-gap and
  ergodic suboptimality bounds for deterministic constant-parameter G-SGDM under the relaxed
  step-size condition `0 ≤ γ ≤ 1 / L` and `-γ < η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ`.
* `Papers.arxiv_2602_23444.detStepUpperBound`,
  `Papers.arxiv_2602_23444.monotoneOn_detStepUpperBound`,
  `Papers.arxiv_2602_23444.strictMonoOn_detStepUpperBound`,
  `Papers.arxiv_2602_23444.inv_lt_detStepUpperBound_of_half_lt`: admissible deterministic
  step-size upper bound `1 / L + (2 * β - 1) / (1 - β) * γ`, its monotonicity on `[0, 1)`, and
  strict expansion beyond `1 / L` for `β ∈ (1 / 2, 1)`.
* `Papers.arxiv_2602_23444.ergodic_suboptimality_heavyBall_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_nag_const_det`: unified deterministic `O(1 / t)`
  ergodic convergence rates for Polyak's heavy-ball method (`γ = 0`) and constant-parameter
  Nesterov accelerated gradient (`η = β * γ / (1 - β)`).

## Source correspondence

From `main.tex` (Section 4.1, lines 289–520):

* `\label{thm:cvx-const}`, `\eqref{eq:cvx-const-opt}`:
  `Papers.arxiv_2602_23444.avg_suboptimality_convex_const`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_convex_const`.
* `\label{thm:cvx-const-deter}`, `\eqref{eq:cvx-deter-lr}`, `\eqref{eq:cvx-deter-3}`:
  `Papers.arxiv_2602_23444.avg_suboptimality_convex_const_det_of_eq`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_convex_const_det_of_eq`,
  `Papers.arxiv_2602_23444.avg_suboptimality_convex_const_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_convex_const_det`.
* Section 4.1, first remark (lines 503–506): `Papers.arxiv_2602_23444.detStepUpperBound`,
  `Papers.arxiv_2602_23444.monotoneOn_detStepUpperBound`,
  `Papers.arxiv_2602_23444.strictMonoOn_detStepUpperBound`,
  `Papers.arxiv_2602_23444.inv_lt_detStepUpperBound_of_half_lt`.
* Section 4.1, second remark (`\eqref{eq:conv-hb-deter}`, `\eqref{eq:conv-nes-deter}`,
  lines 508–519): `Papers.arxiv_2602_23444.ergodic_suboptimality_heavyBall_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_nag_const_det`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2602_23444

/-! ### Private algebraic and telescoping helpers -/

private lemma telescope_lyapunov_sum {W D : ℕ → ℝ} {a b c₁ c : ℝ}
    (h1 : W 2 ≤ W 1 - a * D 1 + c₁)
    (hstep : ∀ k, 2 ≤ k → W (k + 1) ≤ W k - a * D k - b * (D k - D (k - 1)) + c)
    {t : ℕ} (ht : 1 ≤ t) :
    W (t + 1) + b * D t + a * ∑ k ∈ Finset.Icc 1 t, D k ≤
      W 1 + b * D 1 + c₁ + ((t - 1 : ℕ) : ℝ) * c := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Nat.cast_zero,
      zero_mul, add_zero]
    linarith
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hs := hstep (n + 1 + 1) (by omega)
    rw [Nat.add_sub_cancel, mul_sub] at hs
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1), mul_add]
    have hcast : ((n + 1 + 1 - 1 : ℕ) : ℝ) = ((n + 1 - 1 : ℕ) : ℝ) + 1 := by simp
    rw [hcast, add_mul, one_mul]
    linarith [ih hn1]

private lemma gsgdmAuxW_sub_eq_of_two_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {β : ℝ} (γ η : ℝ) (hβ : β ≠ 1) (x₁ xStar : E) (g : ℕ → E) {k : ℕ} (hk : 2 ≤ k) :
    gsgdmAuxW β γ η x₁ g k - xStar =
      (gsgdmConstIter β γ η x₁ g k - xStar) +
        (β / (1 - β)) • (gsgdmConstIter β γ η x₁ g k - gsgdmConstIter β γ η x₁ g (k - 1)) +
        (β * γ / (1 - β)) • g (k - 1) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [gsgdmAuxW_of_two_le β γ η x₁ g hk]
  have hx : xStar = (1 / (1 - β)) • ((1 - β) • xStar) := by
    rw [smul_smul, one_div_mul_cancel h1β, one_smul]
  nth_rw 1 [hx]
  have hcomb :
      (gsgdmConstIter β γ η x₁ g k - β • gsgdmConstIter β γ η x₁ g (k - 1) +
          (β * γ) • g (k - 1)) - (1 - β) • xStar =
        (1 - β) • (gsgdmConstIter β γ η x₁ g k - xStar) +
          β • (gsgdmConstIter β γ η x₁ g k - gsgdmConstIter β γ η x₁ g (k - 1)) +
          (β * γ) • g (k - 1) := by module
  rw [← smul_sub, hcomb, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    one_div_mul_cancel h1β, one_smul, one_div_mul_eq_div, one_div_mul_eq_div]

private lemma norm_gsgdmAuxW_succ_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (γ η : ℝ) (hβ : β ≠ 1) (x₁ xStar : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    ‖gsgdmAuxW β γ η x₁ g (k + 1) - xStar‖ ^ 2 =
      ‖gsgdmAuxW β γ η x₁ g k - xStar‖ ^ 2 -
        2 * (γ + η) * ⟪g k, gsgdmAuxW β γ η x₁ g k - xStar⟫_ℝ +
        (γ + η) ^ 2 * ‖g k‖ ^ 2 := by
  rw [gsgdmAuxW_succ γ η hβ x₁ g hk,
    show gsgdmAuxW β γ η x₁ g k - (γ + η) • g k - xStar =
      (gsgdmAuxW β γ η x₁ g k - xStar) - (γ + η) • g k by abel,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm (g k), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma integrable_inner_of_memLp_two {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω}
    {U V : Ω → E} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU hV)

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Integrable (F i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, F i ω) P ∧
      (∫ ω, ∑ i ∈ s, F i ω ∂P) = ∑ i ∈ s, ∫ ω, F i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, integral_zero]
    exact ⟨integrable_zero Ω ℝ P, trivial⟩
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have ha_int := hF a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hint_s, by rw [integral_add ha_int hint_s, heq_s]⟩

/-! ### Stochastic constant-parameter ergodic convergence -/

section StochasticConstant

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma pointwise_stoch_step_ge_two {f : E → ℝ} {L β γ η : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f) (hconv : ConvexOn ℝ Set.univ f) (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1) (hγ0 : 0 ≤ γ) (hγL : γ ≤ 1 / L)
    (hγη_pos : 0 < γ + η) (hγηL : γ + η ≤ 1 / L)
    (gseq : ℕ → E) {k : ℕ} (hk : 2 ≤ k) :
    -2 * (γ + η) * ⟪gradient f (gsgdmConstIter β γ η x₁ gseq k),
        gsgdmAuxW β γ η x₁ gseq k - xStar⟫_ℝ +
        (γ + η) ^ 2 * ‖gradient f (gsgdmConstIter β γ η x₁ gseq k)‖ ^ 2 ≤
      -2 * (γ + η) * (f (gsgdmConstIter β γ η x₁ gseq k) - f xStar) -
        2 * β * (γ + η) / (1 - β) *
          ((f (gsgdmConstIter β γ η x₁ gseq k) - f xStar) -
            (f (gsgdmConstIter β γ η x₁ gseq (k - 1)) - f xStar)) +
        β * γ * (γ + η) / (1 - β) *
          ‖gseq (k - 1) - gradient f (gsgdmConstIter β γ η x₁ gseq (k - 1))‖ ^ 2 := by
  set xk := gsgdmConstIter β γ η x₁ gseq k
  set xk1 := gsgdmConstIter β γ η x₁ gseq (k - 1)
  set u := gradient f xk
  set v := gradient f xk1
  set ε := gseq (k - 1) - v
  have hL : 0 < L := hsmooth.pos
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hw_decomp : ⟪u, gsgdmAuxW β γ η x₁ gseq k - xStar⟫_ℝ =
      ⟪u, xk - xStar⟫_ℝ + (β / (1 - β)) * ⟪u, xk - xk1⟫_ℝ +
        (β * γ / (1 - β)) * (⟪u, v⟫_ℝ + ⟪u, ε⟫_ℝ) := by
    rw [gsgdmAuxW_sub_eq_of_two_le γ η hβ.2.ne x₁ xStar gseq hk, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right,
      show gseq (k - 1) = v + ε by simp only [ε, add_sub_cancel], inner_add_right]
  have hco1 := mul_le_mul_of_nonneg_left
    (hsmooth.div_two_mul_norm_grad_sq_add_sub_le_inner hconv hmin xk)
    (by positivity : 0 ≤ 2 * (γ + η))
  have hco2 := mul_le_mul_of_nonneg_left
    (hsmooth.div_two_mul_norm_grad_sub_sq_add_sub_le_inner hconv xk xk1)
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ.1) hγη_pos.le) h1β.le)
  have hyoung0 : -(1 / 2 * ‖u‖ ^ 2 + 1 / 2 * ‖ε‖ ^ 2) ≤ ⟪u, ε⟫_ℝ := by
    have hsq : 0 ≤ ‖u + ε‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hsq
    linarith
  have hyoung := mul_le_mul_of_nonneg_left hyoung0
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ.1) hγ0) hγη_pos.le) h1β.le)
  have huv : ⟪u, v⟫_ℝ = (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2 := by
    linarith [norm_sub_sq_real u v]
  have hstep1 :
      -2 * (γ + η) * ⟪u, gsgdmAuxW β γ η x₁ gseq k - xStar⟫_ℝ + (γ + η) ^ 2 * ‖u‖ ^ 2 ≤
        -2 * (γ + η) * (1 / (2 * L) * ‖u‖ ^ 2 + (f xk - f xStar)) -
          2 * β * (γ + η) / (1 - β) * (1 / (2 * L) * ‖u - v‖ ^ 2 + (f xk - f xk1)) -
          2 * β * γ * (γ + η) / (1 - β) *
            ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2 - (1 / 2 * ‖u‖ ^ 2 + 1 / 2 * ‖ε‖ ^ 2)) +
          (γ + η) ^ 2 * ‖u‖ ^ 2 := by
    rw [hw_decomp, huv]
    have hlin : -2 * (γ + η) *
        (⟪u, xk - xStar⟫_ℝ + β / (1 - β) * ⟪u, xk - xk1⟫_ℝ +
          β * γ / (1 - β) * ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2 + ⟪u, ε⟫_ℝ)) =
      -(2 * (γ + η) * ⟪u, xk - xStar⟫_ℝ) -
        (2 * β * (γ + η) / (1 - β)) * ⟪u, xk - xk1⟫_ℝ -
        2 * β * γ * (γ + η) / (1 - β) * ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2) -
        (2 * β * γ * (γ + η) / (1 - β)) * ⟪u, ε⟫_ℝ := by ring
    rw [hlin]
    linarith
  have halg :
      -2 * (γ + η) * (1 / (2 * L) * ‖u‖ ^ 2 + (f xk - f xStar)) -
          2 * β * (γ + η) / (1 - β) * (1 / (2 * L) * ‖u - v‖ ^ 2 + (f xk - f xk1)) -
          2 * β * γ * (γ + η) / (1 - β) *
            ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2 - (1 / 2 * ‖u‖ ^ 2 + 1 / 2 * ‖ε‖ ^ 2)) +
          (γ + η) ^ 2 * ‖u‖ ^ 2 =
        -2 * (γ + η) * (f xk - f xStar) -
          2 * β * (γ + η) / (1 - β) * ((f xk - f xStar) - (f xk1 - f xStar)) +
          β * γ * (γ + η) / (1 - β) * ‖ε‖ ^ 2 -
          (γ + η) * (1 / L - (γ + η)) * ‖u‖ ^ 2 -
          (β * γ * (γ + η) / (1 - β)) * ‖v‖ ^ 2 -
          (1 / L - γ) * (β * (γ + η) / (1 - β)) * ‖u - v‖ ^ 2 := by
    have hL0 : L ≠ 0 := hL.ne'
    have h1β0 : 1 - β ≠ 0 := h1β.ne'
    field_simp [hL0, h1β0]
    ring
  have hterm1 : 0 ≤ (γ + η) * (1 / L - (γ + η)) * ‖u‖ ^ 2 :=
    mul_nonneg (mul_nonneg hγη_pos.le (sub_nonneg.mpr hγηL)) (sq_nonneg _)
  have hterm2 : 0 ≤ (β * γ * (γ + η) / (1 - β)) * ‖v‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hβ.1 hγ0) hγη_pos.le) h1β.le) (sq_nonneg _)
  have hterm3 : 0 ≤ (1 / L - γ) * (β * (γ + η) / (1 - β)) * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hγL)
      (div_nonneg (mul_nonneg hβ.1 hγη_pos.le) h1β.le)) (sq_nonneg _)
  linarith

/-- Expected average suboptimality bound for constant-parameter generalized SGDM on a convex
`L`-smooth objective `f` with global minimizer `xStar` under a filtered unbiased stochastic
gradient oracle of variance at most `σ ^ 2`, momentum `β ∈ [0, 1)`, and step sizes satisfying
`0 ≤ γ ≤ 1 / L` and `0 < γ + η ≤ 1 / L`. -/
theorem avg_suboptimality_convex_const
    {f : E → ℝ} {L σ β γ η : ℝ} {x₁ xStar : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1)
    (hγ0 : 0 ≤ γ)
    (hγL : γ ≤ 1 / L)
    (hγη_pos : 0 < γ + η)
    (hγηL : γ + η ≤ 1 / L)
    {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        (∫ ω, (f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k) - f xStar) ∂P) ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * t) +
        β * (f x₁ - f xStar) / ((1 - β) * t) +
        (3 * β * γ / (2 * (1 - β)) + (γ + η) / 2) * σ ^ 2 := by
  have ho := horacle.isStochasticGradOracle
  have hsmooth : IsLSmooth L f := ho.isLSmooth
  have hσ0 : 0 ≤ σ := ho.sigma_nonneg
  have hL : 0 < L := hsmooth.pos
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  let x : ℕ → Ω → E := fun k ω ↦ gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k
  let w : ℕ → Ω → E := fun k ω ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k
  let W : ℕ → ℝ := fun k ↦ ∫ ω, ‖w k ω - xStar‖ ^ 2 ∂P
  let D : ℕ → ℝ := fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂P
  have hw_sub_L2 : ∀ k, MemLp (fun ω ↦ w k ω - xStar) 2 P := fun k ↦
    (horacle.memLp_gsgdmAuxW k).sub (memLp_const xStar)
  have hw_sq_int : ∀ k, Integrable (fun ω ↦ ‖w k ω - xStar‖ ^ 2) P := fun k ↦
    (hw_sub_L2 k).integrable_norm_pow (by norm_num)
  have hf_int : ∀ k, Integrable (fun ω ↦ f (x k ω)) P := fun k ↦ by
    simpa only [x, gsgdmConstIter_eq] using ho.integrable_apply_gsgdmIter k
  have hD_int : ∀ k, Integrable (fun ω ↦ f (x k ω) - f xStar) P := fun k ↦
    (hf_int k).sub (integrable_const (f xStar))
  have hgrad_L2 : ∀ k, MemLp (fun ω ↦ gradient f (x k ω)) 2 P := fun k ↦ by
    simpa only [x, gsgdmConstIter_eq] using ho.memLp_gradient_gsgdmIter k
  have hW_expand : ∀ {k : ℕ}, 1 ≤ k →
      W (k + 1) = W k - 2 * (γ + η) * (∫ ω, ⟪gradient f (x k ω), w k ω - xStar⟫_ℝ ∂P) +
        (γ + η) ^ 2 * ∫ ω, ‖g k ω‖ ^ 2 ∂P := fun {k} hk ↦ by
    have hg_sq_int : Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P :=
      (ho.memLp_grad hk).integrable_norm_pow (by norm_num)
    have hgw_int : Integrable (fun ω ↦ ⟪g k ω, w k ω - xStar⟫_ℝ) P :=
      integrable_inner_of_memLp_two (ho.memLp_grad hk) (hw_sub_L2 k)
    have hfun : (fun ω ↦ ‖w (k + 1) ω - xStar‖ ^ 2) =
        fun ω ↦ (‖w k ω - xStar‖ ^ 2 - 2 * (γ + η) * ⟪g k ω, w k ω - xStar⟫_ℝ) +
          (γ + η) ^ 2 * ‖g k ω‖ ^ 2 := by
      ext ω
      exact norm_gsgdmAuxW_succ_sub_sq γ η hβ.2.ne x₁ xStar (fun j ↦ g j ω) hk
    have htower : ∫ ω, ⟪g k ω, w k ω - xStar⟫_ℝ ∂P =
        ∫ ω, ⟪gradient f (x k ω), w k ω - xStar⟫_ℝ ∂P := by
      have hw_meas : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ w k ω - xStar) :=
        (horacle.stronglyMeasurable_gsgdmAuxW hk).sub stronglyMeasurable_const
      simpa only [x, gsgdmConstIter_eq] using
        ho.integral_inner_stochGrad_right_eq hk hw_meas (hw_sub_L2 k)
    have h2gw_int : Integrable (fun ω ↦ 2 * (γ + η) * ⟪g k ω, w k ω - xStar⟫_ℝ) P :=
      hgw_int.const_mul (2 * (γ + η))
    have h12_int : Integrable
        (fun ω ↦ ‖w k ω - xStar‖ ^ 2 - 2 * (γ + η) * ⟪g k ω, w k ω - xStar⟫_ℝ) P :=
      (hw_sq_int k).sub h2gw_int
    have h3_int : Integrable (fun ω ↦ (γ + η) ^ 2 * ‖g k ω‖ ^ 2) P :=
      hg_sq_int.const_mul ((γ + η) ^ 2)
    dsimp only [W]
    rw [hfun, integral_add h12_int h3_int, integral_sub (hw_sq_int k) h2gw_int,
      integral_const_mul, integral_const_mul, htower]
  have hW1 : W 1 = ‖x₁ - xStar‖ ^ 2 := by
    simp only [W, w, gsgdmAuxW_one, integral_const, probReal_univ, one_smul]
  have hD1 : D 1 = f x₁ - f xStar := by
    simp only [D, x, gsgdmConstIter_one, integral_const, probReal_univ, one_smul]
  have hstep1 : W 2 ≤ W 1 - 2 * (γ + η) * D 1 + (γ + η) ^ 2 * σ ^ 2 := by
    rw [hW_expand le_rfl, hW1, hD1]
    have hinner1 : (∫ ω, ⟪gradient f (x 1 ω), w 1 ω - xStar⟫_ℝ ∂P) =
        ⟪gradient f x₁, x₁ - xStar⟫_ℝ := by
      simp only [x, w, gsgdmConstIter_one, gsgdmAuxW_one, integral_const, probReal_univ, one_smul]
    have hg1 : ∫ ω, ‖g 1 ω‖ ^ 2 ∂P ≤ ‖gradient f x₁‖ ^ 2 + σ ^ 2 := by
      have hbd := ho.integral_norm_stochGrad_sq_le (k := 1) le_rfl
      simpa only [gsgdmIter_one, integral_const, probReal_univ, one_smul] using hbd
    have hco1 := mul_le_mul_of_nonneg_left
      (hsmooth.div_two_mul_norm_grad_sq_add_sub_le_inner hconv hmin x₁)
      (by positivity : 0 ≤ 2 * (γ + η))
    have hg1_mul := mul_le_mul_of_nonneg_left hg1 (sq_nonneg (γ + η))
    have hdrop : 0 ≤ (γ + η) * (1 / L - (γ + η)) * ‖gradient f x₁‖ ^ 2 :=
      mul_nonneg (mul_nonneg hγη_pos.le (sub_nonneg.mpr hγηL)) (sq_nonneg _)
    have halg : 2 * (γ + η) * (1 / (2 * L) * ‖gradient f x₁‖ ^ 2 + (f x₁ - f xStar)) -
        (γ + η) ^ 2 * ‖gradient f x₁‖ ^ 2 =
      2 * (γ + η) * (f x₁ - f xStar) + (γ + η) * (1 / L - (γ + η)) * ‖gradient f x₁‖ ^ 2 := by
      have hL0 : L ≠ 0 := hL.ne'
      field_simp [hL0]; ring
    rw [hinner1]
    linarith
  have hstep_ge : ∀ k, 2 ≤ k →
      W (k + 1) ≤ W k - 2 * (γ + η) * D k -
        2 * β * (γ + η) / (1 - β) * (D k - D (k - 1)) +
        (3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2 := fun k hk ↦ by
    have hk1 : 1 ≤ k := by omega
    have hk_prev : 1 ≤ k - 1 := by omega
    rw [hW_expand hk1]
    have hg_bd : ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ (∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P) + σ ^ 2 := by
      simpa only [x, gsgdmConstIter_eq] using ho.integral_norm_stochGrad_sq_le hk1
    have hg_mul := mul_le_mul_of_nonneg_left hg_bd (sq_nonneg (γ + η))
    let ε_prev : Ω → E := stochGradNoise f (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g (k - 1)
    have hε_int : Integrable (fun ω ↦ ‖ε_prev ω‖ ^ 2) P :=
      (ho.memLp_stochGradNoise hk_prev).integrable_norm_pow (by norm_num)
    have hgrad_sq_int : Integrable (fun ω ↦ ‖gradient f (x k ω)‖ ^ 2) P :=
      (hgrad_L2 k).integrable_norm_pow (by norm_num)
    have hinner_int : Integrable (fun ω ↦ ⟪gradient f (x k ω), w k ω - xStar⟫_ℝ) P :=
      integrable_inner_of_memLp_two (hgrad_L2 k) (hw_sub_L2 k)
    have h1_lhs : Integrable (fun ω ↦ -2 * (γ + η) * ⟪gradient f (x k ω), w k ω - xStar⟫_ℝ) P :=
      hinner_int.const_mul (-2 * (γ + η))
    have h2_lhs : Integrable (fun ω ↦ (γ + η) ^ 2 * ‖gradient f (x k ω)‖ ^ 2) P :=
      hgrad_sq_int.const_mul ((γ + η) ^ 2)
    have hLHS_int : Integrable
        (fun ω ↦ -2 * (γ + η) * ⟪gradient f (x k ω), w k ω - xStar⟫_ℝ +
          (γ + η) ^ 2 * ‖gradient f (x k ω)‖ ^ 2) P := h1_lhs.add h2_lhs
    have hdiff_int : Integrable
        (fun ω ↦ (f (x k ω) - f xStar) - (f (x (k - 1) ω) - f xStar)) P :=
      (hD_int k).sub (hD_int (k - 1))
    have h1_rhs : Integrable (fun ω ↦ -2 * (γ + η) * (f (x k ω) - f xStar)) P :=
      (hD_int k).const_mul (-2 * (γ + η))
    have h2_rhs : Integrable
        (fun ω ↦ 2 * β * (γ + η) / (1 - β) *
          ((f (x k ω) - f xStar) - (f (x (k - 1) ω) - f xStar))) P :=
      hdiff_int.const_mul (2 * β * (γ + η) / (1 - β))
    have h12_rhs : Integrable
        (fun ω ↦ -2 * (γ + η) * (f (x k ω) - f xStar) -
          2 * β * (γ + η) / (1 - β) *
            ((f (x k ω) - f xStar) - (f (x (k - 1) ω) - f xStar))) P := h1_rhs.sub h2_rhs
    have h3_rhs : Integrable (fun ω ↦ β * γ * (γ + η) / (1 - β) * ‖ε_prev ω‖ ^ 2) P :=
      hε_int.const_mul (β * γ * (γ + η) / (1 - β))
    have hRHS_int : Integrable
        (fun ω ↦ -2 * (γ + η) * (f (x k ω) - f xStar) -
          2 * β * (γ + η) / (1 - β) * ((f (x k ω) - f xStar) - (f (x (k - 1) ω) - f xStar)) +
          β * γ * (γ + η) / (1 - β) * ‖ε_prev ω‖ ^ 2) P := h12_rhs.add h3_rhs
    have hpw : ∀ ω,
        -2 * (γ + η) * ⟪gradient f (x k ω), w k ω - xStar⟫_ℝ +
            (γ + η) ^ 2 * ‖gradient f (x k ω)‖ ^ 2 ≤
          -2 * (γ + η) * (f (x k ω) - f xStar) -
            2 * β * (γ + η) / (1 - β) * ((f (x k ω) - f xStar) - (f (x (k - 1) ω) - f xStar)) +
            β * γ * (γ + η) / (1 - β) * ‖ε_prev ω‖ ^ 2 := fun ω ↦ by
      simpa only [x, w, ε_prev, stochGradNoise_apply, ← gsgdmConstIter_eq] using
        pointwise_stoch_step_ge_two hsmooth hconv hmin hβ hγ0 hγL hγη_pos hγηL (fun j ↦ g j ω) hk
    have hint_mono := integral_mono hLHS_int hRHS_int hpw
    rw [integral_add h1_lhs h2_lhs, integral_const_mul, integral_const_mul,
      integral_add h12_rhs h3_rhs, integral_sub h1_rhs h2_rhs,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (hD_int k) (hD_int (k - 1))] at hint_mono
    rw [mul_add] at hg_mul
    have hε_bd := mul_le_mul_of_nonneg_left (ho.integral_norm_stochGradNoise_sq_le hk_prev)
      (div_nonneg (mul_nonneg (mul_nonneg hβ.1 hγ0) hγη_pos.le) h1β.le)
    have hextra : 0 ≤ 2 * (β * γ * (γ + η) / (1 - β)) * σ ^ 2 :=
      mul_nonneg (mul_nonneg zero_le_two
        (div_nonneg (mul_nonneg (mul_nonneg hβ.1 hγ0) hγη_pos.le) h1β.le)) (sq_nonneg σ)
    have hnoise_split : (3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2 =
        β * γ * (γ + η) / (1 - β) * σ ^ 2 + 2 * (β * γ * (γ + η) / (1 - β)) * σ ^ 2 +
          (γ + η) ^ 2 * σ ^ 2 := by ring
    dsimp only [D, ε_prev] at hint_mono hε_bd ⊢
    linarith
  have htel := telescope_lyapunov_sum hstep1 hstep_ge ht
  have hW_nonneg : 0 ≤ W (t + 1) := integral_nonneg fun ω ↦ sq_nonneg _
  have hDt_nonneg : 0 ≤ D t :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (isMinOn_univ_iff.mp hmin (x t ω))
  have hbDt_nonneg : 0 ≤ 2 * β * (γ + η) / (1 - β) * D t :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ.1) hγη_pos.le) h1β.le) hDt_nonneg
  have hc_le : (γ + η) ^ 2 * σ ^ 2 +
      ((t - 1 : ℕ) : ℝ) * ((3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2) ≤
      (t : ℝ) * ((3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2) := by
    have ht_cast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel ht
    have hc_gap : 0 ≤ 3 * β * γ * (γ + η) / (1 - β) * σ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hβ.1) hγ0) hγη_pos.le) h1β.le) (sq_nonneg σ)
    have hsplit : (3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2 =
        3 * β * γ * (γ + η) / (1 - β) * σ ^ 2 + (γ + η) ^ 2 * σ ^ 2 := by ring
    linarith [hsplit, show (t : ℝ) * ((3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2) =
      ((t - 1 : ℕ) : ℝ) * ((3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2) +
        (3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2 by rw [← ht_cast]; ring]
  have hsum_bd : 2 * (γ + η) * ∑ k ∈ Finset.Icc 1 t, D k ≤
      ‖x₁ - xStar‖ ^ 2 + 2 * β * (γ + η) / (1 - β) * (f x₁ - f xStar) +
        (t : ℝ) * ((3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2) := by
    rw [hW1, hD1] at htel
    linarith [hσ0]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < 2 * (γ + η) * (t : ℝ) := by positivity
  have hdiv := (div_le_div_iff_of_pos_right hdenom_pos).mpr hsum_bd
  have hLHS : (2 * (γ + η) * ∑ k ∈ Finset.Icc 1 t, D k) / (2 * (γ + η) * (t : ℝ)) =
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, D k := by
    have hγη0 : γ + η ≠ 0 := hγη_pos.ne'
    have ht0 : (t : ℝ) ≠ 0 := ht_pos.ne'
    field_simp [hγη0, ht0]
  have hRHS : (‖x₁ - xStar‖ ^ 2 + 2 * β * (γ + η) / (1 - β) * (f x₁ - f xStar) +
        (t : ℝ) * ((3 * β * γ * (γ + η) / (1 - β) + (γ + η) ^ 2) * σ ^ 2)) /
        (2 * (γ + η) * (t : ℝ)) =
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * (t : ℝ)) +
        β * (f x₁ - f xStar) / ((1 - β) * (t : ℝ)) +
        (3 * β * γ / (2 * (1 - β)) + (γ + η) / 2) * σ ^ 2 := by
    have hγη0 : γ + η ≠ 0 := hγη_pos.ne'
    have ht0 : (t : ℝ) ≠ 0 := ht_pos.ne'
    have h1β0 : 1 - β ≠ 0 := h1β.ne'
    field_simp [hγη0, ht0, h1β0]
  rwa [hLHS, hRHS] at hdiv

/-- Ergodic objective suboptimality bound for constant-parameter generalized SGDM on a convex
`L`-smooth objective `f` with global minimizer `xStar` under a filtered unbiased stochastic
gradient oracle of variance at most `σ ^ 2`, momentum `β ∈ [0, 1)`, and step sizes satisfying
`0 ≤ γ ≤ 1 / L` and `0 < γ + η ≤ 1 / L`. -/
theorem ergodic_suboptimality_convex_const
    {f : E → ℝ} {L σ β γ η : ℝ} {x₁ xStar : E} {g : ℕ → Ω → E}
    (horacle : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1)
    (hγ0 : 0 ≤ γ)
    (hγL : γ ≤ 1 / L)
    (hγη_pos : 0 < γ + η)
    (hγηL : γ + η ≤ 1 / L)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, f (ergodicAvg (fun k ↦ gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k) t) ∂P - f xStar ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * t) +
        β * (f x₁ - f xStar) / ((1 - β) * t) +
        (3 * β * γ / (2 * (1 - β)) + (γ + η) / 2) * σ ^ 2 := by
  have ho := horacle.isStochasticGradOracle
  have havg := avg_suboptimality_convex_const horacle hconv hmin hβ hγ0 hγL hγη_pos hγηL ht
  have herg_int : Integrable
      (fun ω ↦ f (ergodicAvg (fun k ↦ gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k) t)) P := by
    simpa only [gsgdmConstIter_eq] using ho.integrable_apply_ergodicAvg_gsgdmIter t
  have hk_int : ∀ k, Integrable
      (fun ω ↦ f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k)) P := fun k ↦ by
    simpa only [gsgdmConstIter_eq] using ho.integrable_apply_gsgdmIter k
  obtain ⟨hsum_raw_int, hsum_integral⟩ :=
    integrable_and_integral_finset_sum (Finset.Icc 1 t) fun k _ ↦ hk_int k
  have hsum_int : Integrable
      (fun ω ↦ (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k)) P :=
    hsum_raw_int.const_mul (t : ℝ)⁻¹
  have hjensen := integral_mono herg_int hsum_int fun ω ↦
    apply_ergodicAvg_le_of_convexOn hconv
      (fun k ↦ gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k) ht
  rw [integral_const_mul, hsum_integral] at hjensen
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hgap_eq : (t : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 t,
        ∫ ω, f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k) ∂P) - f xStar =
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        (∫ ω, (f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k) - f xStar) ∂P) := by
    have hsub : ∀ k ∈ Finset.Icc 1 t,
        (∫ ω, (f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k) - f xStar) ∂P) =
          (∫ ω, f (gsgdmConstIter β γ η x₁ (fun j ↦ g j ω) k) ∂P) - f xStar := fun k _ ↦ by
      rw [integral_sub (hk_int k) (integrable_const (f xStar)), integral_const, probReal_univ,
        one_smul]
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show t + 1 - 1 = t by omega, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ ht_pos.ne']
  linarith

end StochasticConstant

/-! ### Admissible deterministic step-size region and momentum expansion -/

section StepSizeRegion

/-- Maximal admissible second step-size parameter `1 / L + (2 * β - 1) / (1 - β) * γ` in the
deterministic constant-parameter convex convergence analysis as a function of `β`. -/
def detStepUpperBound (L γ β : ℝ) : ℝ :=
  1 / L + (2 * β - 1) / (1 - β) * γ

theorem detStepUpperBound_def (L γ : ℝ) :
    detStepUpperBound L γ = fun β ↦ 1 / L + (2 * β - 1) / (1 - β) * γ := rfl

@[simp, grind =] theorem detStepUpperBound_apply (L γ β : ℝ) :
    detStepUpperBound L γ β = 1 / L + (2 * β - 1) / (1 - β) * γ := rfl

private lemma detStepUpperBound_sub_eq (L γ : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1) :
    detStepUpperBound L γ β₂ - detStepUpperBound L γ β₁ =
      (β₂ - β₁) / ((1 - β₁) * (1 - β₂)) * γ := by
  have h1 : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  have h2 : 1 - β₂ ≠ 0 := sub_ne_zero.mpr hβ₂.symm
  rw [detStepUpperBound_apply, detStepUpperBound_apply]
  field_simp [h1, h2]
  ring

/-- Strict monotonicity of `β ↦ detStepUpperBound L γ β` on `Set.Ico 0 1` whenever `0 < γ`. -/
theorem strictMonoOn_detStepUpperBound (L : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (detStepUpperBound L γ) (Set.Ico 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : 0 < 1 - β₁ := sub_pos.mpr hβ₁.2
  have h2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂.2
  have hdiff : 0 < detStepUpperBound L γ β₂ - detStepUpperBound L γ β₁ := by
    rw [detStepUpperBound_sub_eq L γ hβ₁.2.ne hβ₂.2.ne]
    exact mul_pos (div_pos (sub_pos.mpr hlt) (mul_pos h1 h2)) hγ
  linarith

/-- Monotonicity of `β ↦ detStepUpperBound L γ β` on `Set.Ico 0 1` whenever `0 ≤ γ`. -/
theorem monotoneOn_detStepUpperBound (L : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    MonotoneOn (detStepUpperBound L γ) (Set.Ico 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  have h1 : 0 < 1 - β₁ := sub_pos.mpr hβ₁.2
  have h2 : 0 < 1 - β₂ := sub_pos.mpr hβ₂.2
  have hdiff : 0 ≤ detStepUpperBound L γ β₂ - detStepUpperBound L γ β₁ := by
    rw [detStepUpperBound_sub_eq L γ hβ₁.2.ne hβ₂.2.ne]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hle) (mul_pos h1 h2).le) hγ
  linarith

/-- For any `0 < γ` and momentum `β ∈ (1 / 2, 1)`, the admissible deterministic step-size upper
bound `detStepUpperBound L γ β` strictly exceeds the gradient-descent threshold `1 / L`. -/
theorem inv_lt_detStepUpperBound_of_half_lt (L : ℝ) {γ β : ℝ}
    (hγ : 0 < γ) (hβ_half : 1 / 2 < β) (hβ_one : β < 1) :
    1 / L < detStepUpperBound L γ β := by
  rw [detStepUpperBound_apply]
  have hnum : 0 < 2 * β - 1 := by linarith
  have hden : 0 < 1 - β := sub_pos.mpr hβ_one
  linarith [mul_pos (div_pos hnum hden) hγ]

end StepSizeRegion

/-! ### Deterministic constant-parameter ergodic convergence and special cases -/

section DeterministicConstant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Average objective suboptimality bound for open-loop constant-parameter generalized SGDM driven
by exact gradients `g k = gradient f (x_k)` on a convex `L`-smooth objective `f` under `β ∈ [0, 1)`,
`0 ≤ γ ≤ 1 / L`, and `-γ < η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ`. -/
theorem avg_suboptimality_convex_const_det_of_eq
    {f : E → ℝ} {L β γ η : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1)
    (hγ0 : 0 ≤ γ)
    (hγL : γ ≤ 1 / L)
    (hη_gt : -γ < η)
    (hη_le : η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ)
    {g : ℕ → E}
    (hgrad : ∀ k, 1 ≤ k → g k = gradient f (gsgdmConstIter β γ η x₁ g k))
    {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, (f (gsgdmConstIter β γ η x₁ g k) - f xStar) ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * t) +
        β * (f x₁ - f xStar + γ * ‖gradient f x₁‖ ^ 2 / 2) / ((1 - β) * t) := by
  have hL : 0 < L := hsmooth.pos
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hγη_pos : 0 < γ + η := by linarith
  let x : ℕ → E := gsgdmConstIter β γ η x₁ g
  let w : ℕ → E := gsgdmAuxW β γ η x₁ g
  let W : ℕ → ℝ := fun k ↦ ‖w k - xStar‖ ^ 2
  let D : ℕ → ℝ := fun k ↦ f (x k) - f xStar
  have hW1 : W 1 = ‖x₁ - xStar‖ ^ 2 := by simp only [W, w, gsgdmAuxW_one]
  have hD1 : D 1 = f x₁ - f xStar := by simp only [D, x, gsgdmConstIter_one]
  have hstep1 : W 2 ≤ W 1 - 2 * (γ + η) * D 1 +
      β * γ * (γ + η) / (1 - β) * ‖gradient f x₁‖ ^ 2 := by
    have hexp := norm_gsgdmAuxW_succ_sub_sq γ η hβ.2.ne x₁ xStar g (k := 1) le_rfl
    have hg1 : g 1 = gradient f x₁ := by
      simpa only [gsgdmConstIter_one] using hgrad 1 le_rfl
    rw [gsgdmAuxW_one, hg1] at hexp
    have hco1 := mul_le_mul_of_nonneg_left
      (hsmooth.div_two_mul_norm_grad_sq_add_sub_le_inner hconv hmin x₁)
      (by positivity : 0 ≤ 2 * (γ + η))
    have hcoef_nonneg : 0 ≤ (γ + η) * (1 / L + (2 * β - 1) / (1 - β) * γ - η) *
        ‖gradient f x₁‖ ^ 2 :=
      mul_nonneg (mul_nonneg hγη_pos.le (sub_nonneg.mpr hη_le)) (sq_nonneg _)
    have halg :
        -2 * (γ + η) * (1 / (2 * L) * ‖gradient f x₁‖ ^ 2 + (f x₁ - f xStar)) +
            (γ + η) ^ 2 * ‖gradient f x₁‖ ^ 2 =
          -2 * (γ + η) * (f x₁ - f xStar) +
            β * γ * (γ + η) / (1 - β) * ‖gradient f x₁‖ ^ 2 -
            (γ + η) * (1 / L + (2 * β - 1) / (1 - β) * γ - η) * ‖gradient f x₁‖ ^ 2 := by
      have hL0 : L ≠ 0 := hL.ne'
      have h1β0 : 1 - β ≠ 0 := h1β.ne'
      field_simp [hL0, h1β0]
      ring
    rw [hW1, hD1]
    dsimp only [W, w]
    rw [hexp]
    linarith
  have hstep_ge : ∀ k, 2 ≤ k →
      W (k + 1) ≤ W k - 2 * (γ + η) * D k -
        2 * β * (γ + η) / (1 - β) * (D k - D (k - 1)) + 0 := fun k hk ↦ by
    have hk1 : 1 ≤ k := by omega
    have hk_prev : 1 ≤ k - 1 := by omega
    have hexp := norm_gsgdmAuxW_succ_sub_sq γ η hβ.2.ne x₁ xStar g hk1
    rw [hgrad k hk1] at hexp
    set u := gradient f (x k)
    set v := gradient f (x (k - 1))
    have hw_decomp : ⟪u, w k - xStar⟫_ℝ =
        ⟪u, x k - xStar⟫_ℝ + (β / (1 - β)) * ⟪u, x k - x (k - 1)⟫_ℝ +
          (β * γ / (1 - β)) * ⟪u, v⟫_ℝ := by
      rw [show w k - xStar = gsgdmAuxW β γ η x₁ g k - xStar from rfl,
        gsgdmAuxW_sub_eq_of_two_le γ η hβ.2.ne x₁ xStar g hk, hgrad (k - 1) hk_prev,
        inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hco1 := mul_le_mul_of_nonneg_left
      (hsmooth.div_two_mul_norm_grad_sq_add_sub_le_inner hconv hmin (x k))
      (by positivity : 0 ≤ 2 * (γ + η))
    have hco2 := mul_le_mul_of_nonneg_left
      (hsmooth.div_two_mul_norm_grad_sub_sq_add_sub_le_inner hconv (x k) (x (k - 1)))
      (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ.1) hγη_pos.le) h1β.le)
    have huv : ⟪u, v⟫_ℝ = (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2 := by
      linarith [norm_sub_sq_real u v]
    have hquad_le :
        -2 * (γ + η) * ⟪u, w k - xStar⟫_ℝ + (γ + η) ^ 2 * ‖u‖ ^ 2 ≤
          -2 * (γ + η) * (1 / (2 * L) * ‖u‖ ^ 2 + (f (x k) - f xStar)) -
            2 * β * (γ + η) / (1 - β) * (1 / (2 * L) * ‖u - v‖ ^ 2 + (f (x k) - f (x (k - 1)))) -
            2 * β * γ * (γ + η) / (1 - β) * ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2) +
            (γ + η) ^ 2 * ‖u‖ ^ 2 := by
      rw [hw_decomp, huv]
      have hlin : -2 * (γ + η) *
          (⟪u, x k - xStar⟫_ℝ + β / (1 - β) * ⟪u, x k - x (k - 1)⟫_ℝ +
            β * γ / (1 - β) * ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2)) =
        -(2 * (γ + η) * ⟪u, x k - xStar⟫_ℝ) -
          (2 * β * (γ + η) / (1 - β)) * ⟪u, x k - x (k - 1)⟫_ℝ -
          2 * β * γ * (γ + η) / (1 - β) * ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2) := by ring
      rw [hlin]
      linarith
    have halg :
        -2 * (γ + η) * (1 / (2 * L) * ‖u‖ ^ 2 + (f (x k) - f xStar)) -
            2 * β * (γ + η) / (1 - β) * (1 / (2 * L) * ‖u - v‖ ^ 2 + (f (x k) - f (x (k - 1)))) -
            2 * β * γ * (γ + η) / (1 - β) * ((‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2) +
            (γ + η) ^ 2 * ‖u‖ ^ 2 =
          -2 * (γ + η) * D k - 2 * β * (γ + η) / (1 - β) * (D k - D (k - 1)) -
            (γ + η) * (1 / L + (2 * β - 1) / (1 - β) * γ - η) * ‖u‖ ^ 2 -
            (β * γ * (γ + η) / (1 - β)) * ‖v‖ ^ 2 -
            (1 / L - γ) * (β * (γ + η) / (1 - β)) * ‖u - v‖ ^ 2 := by
      have hL0 : L ≠ 0 := hL.ne'
      have h1β0 : 1 - β ≠ 0 := h1β.ne'
      dsimp only [D]
      field_simp [hL0, h1β0]
      ring
    have hterm1 : 0 ≤ (γ + η) * (1 / L + (2 * β - 1) / (1 - β) * γ - η) * ‖u‖ ^ 2 :=
      mul_nonneg (mul_nonneg hγη_pos.le (sub_nonneg.mpr hη_le)) (sq_nonneg _)
    have hterm2 : 0 ≤ (β * γ * (γ + η) / (1 - β)) * ‖v‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hβ.1 hγ0) hγη_pos.le) h1β.le) (sq_nonneg _)
    have hterm3 : 0 ≤ (1 / L - γ) * (β * (γ + η) / (1 - β)) * ‖u - v‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hγL)
        (div_nonneg (mul_nonneg hβ.1 hγη_pos.le) h1β.le)) (sq_nonneg _)
    dsimp only [W, w]
    rw [hexp]
    linarith
  have htel := telescope_lyapunov_sum hstep1 hstep_ge ht
  have hW_nonneg : 0 ≤ W (t + 1) := sq_nonneg _
  have hDt_nonneg : 0 ≤ D t := sub_nonneg.mpr (isMinOn_univ_iff.mp hmin (x t))
  have hbDt_nonneg : 0 ≤ 2 * β * (γ + η) / (1 - β) * D t :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two hβ.1) hγη_pos.le) h1β.le) hDt_nonneg
  have hsum_bd : 2 * (γ + η) * ∑ k ∈ Finset.Icc 1 t, D k ≤
      ‖x₁ - xStar‖ ^ 2 + 2 * β * (γ + η) / (1 - β) * (f x₁ - f xStar) +
        β * γ * (γ + η) / (1 - β) * ‖gradient f x₁‖ ^ 2 := by
    rw [hW1, hD1, mul_zero, add_zero] at htel
    linarith
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < 2 * (γ + η) * (t : ℝ) := by positivity
  have hdiv := (div_le_div_iff_of_pos_right hdenom_pos).mpr hsum_bd
  have hLHS : (2 * (γ + η) * ∑ k ∈ Finset.Icc 1 t, D k) / (2 * (γ + η) * (t : ℝ)) =
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, D k := by
    have hγη0 : γ + η ≠ 0 := hγη_pos.ne'
    have ht0 : (t : ℝ) ≠ 0 := ht_pos.ne'
    field_simp [hγη0, ht0]
  have hRHS : (‖x₁ - xStar‖ ^ 2 + 2 * β * (γ + η) / (1 - β) * (f x₁ - f xStar) +
        β * γ * (γ + η) / (1 - β) * ‖gradient f x₁‖ ^ 2) / (2 * (γ + η) * (t : ℝ)) =
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * (t : ℝ)) +
        β * (f x₁ - f xStar + γ * ‖gradient f x₁‖ ^ 2 / 2) / ((1 - β) * (t : ℝ)) := by
    have hγη0 : γ + η ≠ 0 := hγη_pos.ne'
    have ht0 : (t : ℝ) ≠ 0 := ht_pos.ne'
    have h1β0 : 1 - β ≠ 0 := h1β.ne'
    field_simp [hγη0, ht0, h1β0]
    ring
  rwa [hLHS, hRHS] at hdiv

/-- Ergodic objective suboptimality bound for open-loop constant-parameter generalized SGDM driven
by exact gradients `g k = gradient f (x_k)` on a convex `L`-smooth objective `f` under `β ∈ [0, 1)`,
`0 ≤ γ ≤ 1 / L`, and `-γ < η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ`. -/
theorem ergodic_suboptimality_convex_const_det_of_eq
    {f : E → ℝ} {L β γ η : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1)
    (hγ0 : 0 ≤ γ)
    (hγL : γ ≤ 1 / L)
    (hη_gt : -γ < η)
    (hη_le : η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ)
    {g : ℕ → E}
    (hgrad : ∀ k, 1 ≤ k → g k = gradient f (gsgdmConstIter β γ η x₁ g k))
    {t : ℕ} (ht : 1 ≤ t) :
    f (ergodicAvg (gsgdmConstIter β γ η x₁ g) t) - f xStar ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * t) +
        β * (f x₁ - f xStar + γ * ‖gradient f x₁‖ ^ 2 / 2) / ((1 - β) * t) := by
  have havg := avg_suboptimality_convex_const_det_of_eq hsmooth hconv hmin hβ hγ0 hγL hη_gt hη_le
    hgrad ht
  have hj := apply_ergodicAvg_le_of_convexOn hconv (gsgdmConstIter β γ η x₁ g) ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hgap : (t : ℝ)⁻¹ * (∑ k ∈ Finset.Icc 1 t, f (gsgdmConstIter β γ η x₁ g k)) - f xStar =
      (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, (f (gsgdmConstIter β γ η x₁ g k) - f xStar) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ ht_pos.ne']
  linarith

/-- Average objective suboptimality bound for closed-loop deterministic constant-parameter
generalized SGDM on a convex `L`-smooth objective `f` under `β ∈ [0, 1)`, `0 ≤ γ ≤ 1 / L`, and
`-γ < η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ`. -/
theorem avg_suboptimality_convex_const_det
    {f : E → ℝ} {L β γ η : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1)
    (hγ0 : 0 ≤ γ)
    (hγL : γ ≤ 1 / L)
    (hη_gt : -γ < η)
    (hη_le : η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ)
    {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        (f (gsgdmConstDetIter β γ η x₁ (gradient f) k) - f xStar) ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * t) +
        β * (f x₁ - f xStar + γ * ‖gradient f x₁‖ ^ 2 / 2) / ((1 - β) * t) := by
  let gDet : ℕ → E := fun k ↦ gradient f (gsgdmConstDetIter β γ η x₁ (gradient f) k)
  have heq : gsgdmConstDetIter β γ η x₁ (gradient f) = gsgdmConstIter β γ η x₁ gDet :=
    gsgdmConstDetIter_eq_gsgdmConstIter β γ η x₁ (gradient f)
  have hgrad : ∀ k, 1 ≤ k → gDet k = gradient f (gsgdmConstIter β γ η x₁ gDet k) := fun k _ ↦
    congrArg (fun u : ℕ → E ↦ gradient f (u k)) heq
  simpa only [← heq] using avg_suboptimality_convex_const_det_of_eq hsmooth hconv hmin hβ hγ0 hγL
    hη_gt hη_le hgrad ht

/-- Ergodic objective suboptimality bound for closed-loop deterministic constant-parameter
generalized SGDM on a convex `L`-smooth objective `f` under `β ∈ [0, 1)`, `0 ≤ γ ≤ 1 / L`, and
`-γ < η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ`. -/
theorem ergodic_suboptimality_convex_const_det
    {f : E → ℝ} {L β γ η : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1)
    (hγ0 : 0 ≤ γ)
    (hγL : γ ≤ 1 / L)
    (hη_gt : -γ < η)
    (hη_le : η ≤ 1 / L + (2 * β - 1) / (1 - β) * γ)
    {t : ℕ} (ht : 1 ≤ t) :
    f (ergodicAvg (gsgdmConstDetIter β γ η x₁ (gradient f)) t) - f xStar ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * t) +
        β * (f x₁ - f xStar + γ * ‖gradient f x₁‖ ^ 2 / 2) / ((1 - β) * t) := by
  let gDet : ℕ → E := fun k ↦ gradient f (gsgdmConstDetIter β γ η x₁ (gradient f) k)
  have heq : gsgdmConstDetIter β γ η x₁ (gradient f) = gsgdmConstIter β γ η x₁ gDet :=
    gsgdmConstDetIter_eq_gsgdmConstIter β γ η x₁ (gradient f)
  have hgrad : ∀ k, 1 ≤ k → gDet k = gradient f (gsgdmConstIter β γ η x₁ gDet k) := fun k _ ↦
    congrArg (fun u : ℕ → E ↦ gradient f (u k)) heq
  simpa only [← heq] using ergodic_suboptimality_convex_const_det_of_eq hsmooth hconv hmin hβ hγ0
    hγL hη_gt hη_le hgrad ht

/-- Deterministic `O(1 / t)` ergodic suboptimality bound for Polyak's heavy-ball method (`γ = 0`)
on a convex `L`-smooth objective `f` for any momentum `β ∈ [0, 1)` and step size `0 < η ≤ 1 / L`. -/
theorem ergodic_suboptimality_heavyBall_det
    {f : E → ℝ} {L β η : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1)
    (hη_pos : 0 < η)
    (hηL : η ≤ 1 / L)
    {t : ℕ} (ht : 1 ≤ t) :
    f (ergodicAvg (gsgdmConstDetIter β 0 η x₁ (gradient f)) t) - f xStar ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * η * t) + β * (f x₁ - f xStar) / ((1 - β) * t) := by
  have hdet := ergodic_suboptimality_convex_const_det (x₁ := x₁) hsmooth hconv hmin hβ le_rfl
    (one_div_nonneg.mpr hsmooth.pos.le) (by simpa only [neg_zero] using hη_pos)
    (by simpa only [mul_zero, add_zero] using hηL) ht
  simpa only [zero_add, zero_mul, zero_div, add_zero] using hdet

/-- Deterministic `O(1 / t)` ergodic suboptimality bound for constant-parameter Nesterov
accelerated gradient (`η = β * γ / (1 - β)`) on a convex `L`-smooth objective `f` for any momentum
`β ∈ [0, 1)` and step size `0 < γ ≤ 1 / L`. -/
theorem ergodic_suboptimality_nag_const_det
    {f : E → ℝ} {L β γ : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hmin : IsMinOn f Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1)
    (hγ_pos : 0 < γ)
    (hγL : γ ≤ 1 / L)
    {t : ℕ} (ht : 1 ≤ t) :
    f (ergodicAvg (gsgdmConstDetIter β γ (β * γ / (1 - β)) x₁ (gradient f)) t) - f xStar ≤
      (1 - β) * ‖x₁ - xStar‖ ^ 2 / (2 * γ * t) +
        β * (f x₁ - f xStar + γ * ‖gradient f x₁‖ ^ 2 / 2) / ((1 - β) * t) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hη_gt : -γ < β * γ / (1 - β) :=
    lt_of_lt_of_le (neg_lt_zero.mpr hγ_pos) (div_nonneg (mul_nonneg hβ.1 hγ_pos.le) h1β.le)
  have hη_eq : β * γ / (1 - β) = γ + (2 * β - 1) / (1 - β) * γ := by
    have h1β0 : 1 - β ≠ 0 := h1β.ne'
    field_simp [h1β0]; ring
  have hη_le : β * γ / (1 - β) ≤ 1 / L + (2 * β - 1) / (1 - β) * γ := by
    rw [hη_eq]; linarith
  have hdet := ergodic_suboptimality_convex_const_det (x₁ := x₁) hsmooth hconv hmin hβ hγ_pos.le
    hγL hη_gt hη_le ht
  have hfirst : ‖x₁ - xStar‖ ^ 2 / (2 * (γ + β * γ / (1 - β)) * (t : ℝ)) =
      (1 - β) * ‖x₁ - xStar‖ ^ 2 / (2 * γ * (t : ℝ)) := by
    have h1β0 : 1 - β ≠ 0 := h1β.ne'
    have hγ0 : γ ≠ 0 := hγ_pos.ne'
    have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    field_simp [h1β0, hγ0, ht0]; ring
  rwa [hfirst] at hdet

end DeterministicConstant

end Papers.arxiv_2602_23444

end
