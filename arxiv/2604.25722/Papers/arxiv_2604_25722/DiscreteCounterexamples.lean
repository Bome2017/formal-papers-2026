module

/- Source paper attribution (adapted work):
P. N. Vabishchevich, "Computational homogenization of unsteady flows in a periodic porous medium",
arXiv:2604.25722 (v1, 2026-04-28), https://arxiv.org/abs/2604.25722v1.
Copyright © 2026 P. N. Vabishchevich. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2604_25722.DiscreteScheme
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Sharpness and Counterexamples for the Two-Level $\sigma$-Weighted Scheme

Formalizes concrete Sobolev-space witnesses on $Y = (0, 1)^2 \subset \mathbb{R}^2$ for Section 4
of P. N. Vabishchevich (*"Computational homogenization of unsteady flows in a
periodic porous medium"*, `arXiv:2604.25722v1`):

- Sharpness of the stability threshold `1 / 2 ≤ σ` in Theorem `\label{t-2}`
  (`exists_discreteTwoLevel_energy_violation_of_lt_half`);
- Counterexample to the literal RHS `((\widetilde{K}^m)^{-1} \nabla \bm{g}^{n+\sigma},
  \nabla \bm{g}^{n+\sigma})` printed in Equation `\eqref{4.11}`
  (`exists_counterexample_literal_eq_4_11`);
- Counterexample to the literal Schur-complement equation `\eqref{4.17}` at `σ = 1 / 2`
  (`exists_counterexample_literal_eq_4_17`);
- Nonnegativity of diagonal modal outer entries `D^k_{ii} = (a^k_i)^2 ≥ 0`, refuting negative
  diagonal values in Table `\ref{tab-3}` (`modalOuterMatrix_diag_nonneg`,
  `modalOuterMatrix_diag_ne_of_neg`).

## Main declarations

- `exists_discreteTwoLevel_energy_violation_of_lt_half`
- `exists_counterexample_literal_eq_4_11`
- `exists_counterexample_literal_eq_4_17`, `exists_counterexample_literal_eq_4_17_nonzero_history`
- `modalOuterMatrix_diag_nonneg`, `modalOuterMatrix_diag_ne_of_neg`

## Source correspondence

- `arXiv:2604.25722v1` (`filtrMem.tex`), §4: sharpness of Theorem `\label{t-2}`
  and counterexamples to literal `\eqref{4.11}` and `\eqref{4.17}`; §5 Table `\ref{tab-3}`
  diagonal-entry sign consistency.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2604_25722

open InnerProductSpace Matrix MeasureTheory NumericalAnalysis Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace

section SharpnessAndCounterexamples

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Y2" => unitPeriodCell 2

private def e0_2 : Euc2 := EuclideanSpace.single (0 : Fin 2) 1

private lemma posDef_one_mat2 : (1 : Mat2).PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one, fun x hx ↦ by
      simp only [Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two]
      by_contra h
      have hx0 : x 0 = 0 := by nlinarith
      have hx1 : x 1 = 0 := by nlinarith
      exact hx (funext fun i ↦ by fin_cases i <;> simpa)⟩

private lemma isBounded_unitPeriodCell2 : Bornology.IsBounded (Y2 : Set Euc2) := by
  refine (Metric.isBounded_ball (x := (0 : Euc2)) (r := 2)).subset fun y hy ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]
  have hy0 := mem_unitPeriodCell.mp hy 0
  have hy1 := mem_unitPeriodCell.mp hy 1
  have hsq : ‖y‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [hy0.1, hy0.2, hy1.1, hy1.2, Real.norm_eq_abs (y 0), Real.norm_eq_abs (y 1),
      abs_of_pos hy0.1, abs_of_pos hy1.1]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private lemma isFiniteMeasure_unitPeriodCell2 :
    IsFiniteMeasure (volume.restrict (Y2 : Set Euc2)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitPeriodCell 2]; exact ENNReal.one_lt_top⟩

private def constL2Vec2 (v : Euc2) : DomainL2Vec Y2 :=
  have := isFiniteMeasure_unitPeriodCell2
  Lp.const 2 (volume.restrict (Y2 : Set Euc2)) v

private lemma coeFn_constL2Vec2 (v : Euc2) :
    (constL2Vec2 v : Euc2 → Euc2) =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ v :=
  have := isFiniteMeasure_unitPeriodCell2
  Lp.coeFn_const 2 (volume.restrict (Y2 : Set Euc2)) v

private lemma exists_coord0_sobolev :
    ∃ u₀ : SobolevH1 Y2,
      TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2 := by
  obtain ⟨u₀, _, hugrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2)
      isBounded_unitPeriodCell2 (innerSL ℝ e0_2)
  have hdual : (InnerProductSpace.toDual ℝ Euc2).symm (innerSL ℝ e0_2) = e0_2 :=
    ext_inner_right ℝ fun w ↦ by
      rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  exact ⟨u₀, by simpa only [hdual] using hugrad⟩

private lemma inner_mulVec_e0_2 (K : Mat2) :
    ⟪WithLp.toLp 2 (K *ᵥ e0_2.ofLp), e0_2⟫_ℝ = K 0 0 := by
  rw [e0_2, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
  change (K *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp) 0 = K 0 0
  simp [Matrix.mulVec, dotProduct, PiLp.single_apply]

private lemma sobolevGradForm_coord0_smul {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (K : Mat2) (c₁ c₂ : ℝ) :
    sobolevGradForm Y2 K (c₁ • u₀) (c₂ • u₀) = c₁ * c₂ * K 0 0 := by
  have := isFiniteMeasure_unitPeriodCell2
  rw [sobolevGradForm_smul_left, sobolevGradForm_smul_right]
  have hbase : sobolevGradForm Y2 K u₀ u₀ = K 0 0 := by
    rw [sobolevGradForm_apply]
    have hcongr : ∫ x in (Y2 : Set Euc2),
        ⟪WithLp.toLp 2 (K *ᵥ (TauCeti.W1p.gradient u₀ x).ofLp), TauCeti.W1p.gradient u₀ x⟫_ℝ =
        ∫ _ in (Y2 : Set Euc2), K 0 0 :=
      integral_congr_ae (by filter_upwards [hu₀] with x hx; rw [hx, inner_mulVec_e0_2 K])
    rw [hcongr, setIntegral_const, Measure.real, volume_unitPeriodCell 2, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
  rw [hbase]; ring

private lemma sobolevForcingPairing_constL2Vec2 {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (c d : ℝ) : sobolevForcingPairing Y2 (constL2Vec2 (c • e0_2)) (d • u₀) = c * d := by
  have := isFiniteMeasure_unitPeriodCell2
  rw [map_smul, smul_eq_mul, sobolevForcingPairing_apply]
  have hcongr : ∫ x in (Y2 : Set Euc2),
      ⟪constL2Vec2 (c • e0_2) x, TauCeti.W1p.gradient u₀ x⟫_ℝ = ∫ _ in (Y2 : Set Euc2), c := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_constL2Vec2 (c • e0_2), hu₀] with x hgx hx
    rw [hgx, hx, real_inner_smul_left, e0_2, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_one, one_mul, PiLp.single_apply]; simp
  rw [hcongr, setIntegral_const, Measure.real, volume_unitPeriodCell 2, ENNReal.toReal_one,
    smul_eq_mul, one_mul]; ring

private lemma domainL2QuadForm_constL2Vec2 (K : Mat2) (c : ℝ) :
    domainL2QuadForm Y2 K (constL2Vec2 (c • e0_2)) = c ^ 2 * K 0 0 := by
  have := isFiniteMeasure_unitPeriodCell2
  rw [domainL2QuadForm_apply]
  have hcongr : ∫ x in (Y2 : Set Euc2),
      ⟪WithLp.toLp 2 (K *ᵥ (constL2Vec2 (c • e0_2) x).ofLp), constL2Vec2 (c • e0_2) x⟫_ℝ =
      ∫ _ in (Y2 : Set Euc2), c ^ 2 * K 0 0 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_constL2Vec2 (c • e0_2)] with x hgx
    rw [hgx]
    have hmul : WithLp.toLp 2 (K *ᵥ (c • e0_2).ofLp) = c • WithLp.toLp 2 (K *ᵥ e0_2.ofLp) := by
      ext i; simp [Matrix.mulVec_smul]
    rw [hmul, real_inner_smul_left, real_inner_smul_right, inner_mulVec_e0_2 K]; ring
  rw [hcongr, setIntegral_const, Measure.real, volume_unitPeriodCell 2, ENNReal.toReal_one,
    smul_eq_mul, one_mul]

private lemma unitSpan_ne_bot {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2) :
    Submodule.span ℝ ({u₀} : Set (SobolevH1 Y2)) ≠ ⊥ := by
  intro hbot
  have h0 : u₀ = 0 :=
    (Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton u₀))
  have hg := sobolevGradForm_coord0_smul hu₀ 1 1 1
  rw [one_smul, h0, sobolevGradForm_zero_right] at hg; norm_num at hg

private lemma span_coord0_elim {u₀ z : SobolevH1 Y2}
    (hz : z ∈ Submodule.span ℝ ({u₀} : Set (SobolevH1 Y2))) : ∃ c : ℝ, z = c • u₀ := by
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩; exact ⟨c, rfl⟩

private lemma modalOuter_e0_00 (k : ℕ) :
    modalOuterMatrix (fun _ ↦ e0_2.ofLp) k 0 0 = 1 := by
  simp [e0_2, modalOuterMatrix_apply]

private lemma scaledModalOuter_e0_00 (lam : ℕ → ℝ) (k : ℕ) :
    scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) lam k 0 0 = 1 / lam k := by
  simp [e0_2, scaledModalOuterMatrix_apply]

private def witnessVh (u₀ : SobolevH1 Y2) : Submodule ℝ (SobolevH1 Y2) :=
  Submodule.span ℝ ({u₀} : Set (SobolevH1 Y2))

private def twoStepTraj (c₀ c₁ : ℝ) (u₀ : SobolevH1 Y2) (n : ℕ) : SobolevH1 Y2 :=
  if n = 0 then c₀ • u₀ else c₁ • u₀

private lemma twoStepTraj_mem (c₀ c₁ : ℝ) (u₀ : SobolevH1 Y2) (n : ℕ) :
    twoStepTraj c₀ c₁ u₀ n ∈ witnessVh u₀ := by
  have hu : u₀ ∈ witnessVh u₀ := Submodule.subset_span (Set.mem_singleton u₀)
  dsimp only [twoStepTraj]; split_ifs <;> exact (witnessVh u₀).smul_mem _ hu

private lemma twoStepTraj_sigmaWeight (σ c₀ c₁ : ℝ) (u₀ : SobolevH1 Y2) :
    sigmaWeight σ (twoStepTraj c₀ c₁ u₀ 0) (twoStepTraj c₀ c₁ u₀ 1) =
      (σ * c₁ + (1 - σ) * c₀) • u₀ := by
  change sigmaWeight σ (c₀ • u₀) (c₁ • u₀) = _
  rw [sigmaWeight_def, smul_smul, smul_smul, ← add_smul]

private lemma twoStepTraj_diffQuot (τ c₀ c₁ : ℝ) (u₀ : SobolevH1 Y2) :
    (1 / τ) • (twoStepTraj c₀ c₁ u₀ 1 - twoStepTraj c₀ c₁ u₀ 0) =
      ((c₁ - c₀) / τ) • u₀ := by
  change (1 / τ) • (c₁ • u₀ - c₀ • u₀) = _
  rw [← sub_smul, smul_smul, one_div_mul_eq_div]

private lemma twoStepTraj_init (c₁ : ℝ) (u₀ zk : SobolevH1 Y2) :
    ⟪TauCeti.W1p.value (twoStepTraj 0 c₁ u₀ 0), TauCeti.W1p.value zk⟫_ℝ = 0 := by
  change ⟪TauCeti.W1p.value ((0 : ℝ) • u₀), TauCeti.W1p.value zk⟫_ℝ = 0
  rw [zero_smul, ← TauCeti.W1p.valueL_apply, map_zero, inner_zero_left]

private lemma twoStepTraj_primal {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (σ v₀ v₁ k₀ k₁ gval : ℝ)
    (heq : (σ * v₁ + (1 - σ) * v₀) + (σ * k₁ + (1 - σ) * k₀) = gval) :
    ∀ z ∈ witnessVh u₀,
      sobolevGradForm Y2 1 (sigmaWeight σ (twoStepTraj v₀ v₁ u₀ 0) (twoStepTraj v₀ v₁ u₀ 1)) z +
        sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
          (sigmaWeight σ (twoStepTraj k₀ k₁ u₀ 0) (twoStepTraj k₀ k₁ u₀ 1)) z =
        sobolevForcingPairing Y2 (constL2Vec2 (gval • e0_2)) z := by
  intro z hz
  rcases span_coord0_elim hz with ⟨c, rfl⟩
  rw [twoStepTraj_sigmaWeight, twoStepTraj_sigmaWeight,
    sobolevGradForm_coord0_smul hu₀ 1 _ c,
    sobolevGradForm_coord0_smul hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) _ c,
    sobolevForcingPairing_constL2Vec2 hu₀ gval c, modalOuter_e0_00 0, Matrix.one_apply_eq]
  linear_combination c * heq

private lemma twoStepTraj_aux {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (lam : ℕ → ℝ) (k : ℕ) (σ τ v₀ v₁ k₀ k₁ : ℝ)
    (heq : (k₁ - k₀) / τ + lam k * (σ * k₁ + (1 - σ) * k₀) - (σ * v₁ + (1 - σ) * v₀) = 0) :
    ∀ zk ∈ witnessVh u₀,
      sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) lam k)
          ((1 / τ) • (twoStepTraj k₀ k₁ u₀ 1 - twoStepTraj k₀ k₁ u₀ 0)) zk +
        lam k * sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) lam k)
          (sigmaWeight σ (twoStepTraj k₀ k₁ u₀ 0) (twoStepTraj k₀ k₁ u₀ 1)) zk -
        sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) lam k)
          (sigmaWeight σ (twoStepTraj v₀ v₁ u₀ 0) (twoStepTraj v₀ v₁ u₀ 1)) zk = 0 := by
  intro zk hzk
  rcases span_coord0_elim hzk with ⟨c, rfl⟩
  rw [twoStepTraj_diffQuot, twoStepTraj_sigmaWeight, twoStepTraj_sigmaWeight,
    sobolevGradForm_coord0_smul hu₀ (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) lam k) _ c,
    sobolevGradForm_coord0_smul hu₀ (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) lam k) _ c,
    sobolevGradForm_coord0_smul hu₀ (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) lam k) _ c,
    scaledModalOuter_e0_00 lam k]
  linear_combination (1 / lam k) * c * heq

private lemma twoStepTraj_gradForm_sigmaWeight {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (K : Mat2) (σ c₀ c₁ c : ℝ) :
    sobolevGradForm Y2 K
        (sigmaWeight σ (twoStepTraj c₀ c₁ u₀ 0) (twoStepTraj c₀ c₁ u₀ 1)) (c • u₀) =
      (σ * c₁ + (1 - σ) * c₀) * c * K 0 0 := by
  rw [twoStepTraj_sigmaWeight, sobolevGradForm_coord0_smul hu₀ K _ c]

private lemma twoStepTraj_gradForm_sigmaWeight_self {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (K : Mat2) (σ c₀ c₁ : ℝ) :
    sobolevGradForm Y2 K
        (sigmaWeight σ (twoStepTraj c₀ c₁ u₀ 0) (twoStepTraj c₀ c₁ u₀ 1))
        (sigmaWeight σ (twoStepTraj c₀ c₁ u₀ 0) (twoStepTraj c₀ c₁ u₀ 1)) =
      (σ * c₁ + (1 - σ) * c₀) * (σ * c₁ + (1 - σ) * c₀) * K 0 0 := by
  rw [twoStepTraj_sigmaWeight, sobolevGradForm_coord0_smul hu₀ K]

private lemma twoStepTraj_forcing_sigmaWeight {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (σ c₀ c₁ gval : ℝ) :
    sobolevForcingPairing Y2 (constL2Vec2 (gval • e0_2))
        (sigmaWeight σ (twoStepTraj c₀ c₁ u₀ 0) (twoStepTraj c₀ c₁ u₀ 1)) =
      gval * (σ * c₁ + (1 - σ) * c₀) := by
  rw [twoStepTraj_sigmaWeight, sobolevForcingPairing_constL2Vec2 hu₀]

private lemma twoStepTraj_gradForm_zero {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (K : Mat2) (c₀ c₁ c : ℝ) :
    sobolevGradForm Y2 K (twoStepTraj c₀ c₁ u₀ 0) (c • u₀) = c₀ * c * K 0 0 :=
  sobolevGradForm_coord0_smul hu₀ K c₀ c

private lemma twoStepTraj_gradForm_one_self {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (K : Mat2) (c₀ c₁ : ℝ) :
    sobolevGradForm Y2 K (twoStepTraj c₀ c₁ u₀ 1) (twoStepTraj c₀ c₁ u₀ 1) = c₁ * c₁ * K 0 0 :=
  sobolevGradForm_coord0_smul hu₀ K c₁ c₁

private lemma lt_half_energy_arith {σ lam : ℝ} (hσ : σ < 1 / 2) (hlam : 0 < lam) :
    let denom : ℝ := 2 * (σ ^ 2 * (2 * lam + 1) + 1)
    let τ : ℝ := (1 - 2 * σ) / denom
    let u : ℝ := 1 + σ * lam * τ
    let gval : ℝ := u + σ * τ
    0 < τ ∧ τ * (u * u * 1) + τ * τ * 1 > τ * (gval ^ 2 * 1) := by
  intro denom τ u gval
  have hdenom : 0 < denom := by positivity
  have h12 : 0 < 1 - 2 * σ := by linarith
  have hτ : 0 < τ := div_pos h12 hdenom
  refine ⟨hτ, ?_⟩
  have hsmall : σ ^ 2 * (2 * lam + 1) * τ < 1 - 2 * σ := by
    have hdiv : σ ^ 2 * (2 * lam + 1) / denom ≤ 1 / 2 :=
      (div_le_iff₀ hdenom).2 (by dsimp only [denom]; linarith)
    calc σ ^ 2 * (2 * lam + 1) * τ
        = (1 - 2 * σ) * (σ ^ 2 * (2 * lam + 1) / denom) := by dsimp only [τ]; ring
      _ ≤ (1 - 2 * σ) * (1 / 2) := mul_le_mul_of_nonneg_left hdiv h12.le
      _ < 1 - 2 * σ := by linarith
  have hid : τ * (u * u * 1) + τ * τ * 1 - τ * (gval ^ 2 * 1) =
      τ ^ 2 * ((1 - 2 * σ) - σ ^ 2 * (2 * lam + 1) * τ) := by dsimp only [u, gval]; ring
  have hpos : 0 < τ ^ 2 * ((1 - 2 * σ) - σ ^ 2 * (2 * lam + 1) * τ) :=
    mul_pos (sq_pos_of_ne_zero hτ.ne') (by linarith)
  linarith

private lemma lt_half_primal {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    (σ τ u gval : ℝ) (hg : u + σ * τ = gval) :
    ∀ n < 1, ∀ z ∈ witnessVh u₀,
      sobolevGradForm Y2 1
          (sigmaWeight σ (twoStepTraj u u u₀ n) (twoStepTraj u u u₀ (n + 1))) z +
        ∑ k ∈ Finset.range 1, sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) k)
          (sigmaWeight σ (twoStepTraj 0 τ u₀ n) (twoStepTraj 0 τ u₀ (n + 1))) z =
        sobolevForcingPairing Y2 (constL2Vec2 (gval • e0_2)) z := by
  intro n hn z hz
  rcases Nat.lt_one_iff.mp hn with rfl
  rw [Finset.sum_range_one]
  exact twoStepTraj_primal hu₀ σ u u 0 τ gval (by linarith) z hz

private lemma lt_half_aux {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    {σ lam τ u : ℝ} (hτ : τ ≠ 0) (hu : u = 1 + σ * lam * τ) :
    ∀ k ∈ Finset.range 1, ∀ n < 1, ∀ zk ∈ witnessVh u₀,
      sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ lam) k)
          ((1 / τ) • (twoStepTraj 0 τ u₀ (n + 1) - twoStepTraj 0 τ u₀ n)) zk +
        lam * sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ lam) k)
          (sigmaWeight σ (twoStepTraj 0 τ u₀ n) (twoStepTraj 0 τ u₀ (n + 1))) zk -
        sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ lam) k)
          (sigmaWeight σ (twoStepTraj u u u₀ n) (twoStepTraj u u u₀ (n + 1))) zk = 0 := by
  intro k _ n hn zk hzk
  rcases Nat.lt_one_iff.mp hn with rfl
  exact twoStepTraj_aux hu₀ (fun _ ↦ lam) k σ τ u u 0 τ
    (by rw [sub_zero, div_self hτ, hu]; ring) zk hzk

private lemma lt_half_energy_gt {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2)
    {σ τ u gval : ℝ} (hviol : τ * (u * u * 1) + τ * τ * 1 > τ * (gval ^ 2 * 1)) :
    τ * ∑ n ∈ Finset.range 1, sobolevGradForm Y2 1
        (sigmaWeight σ (twoStepTraj u u u₀ n) (twoStepTraj u u u₀ (n + 1)))
        (sigmaWeight σ (twoStepTraj u u u₀ n) (twoStepTraj u u u₀ (n + 1))) +
      ∑ k ∈ Finset.range 1, sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) k)
        (twoStepTraj 0 τ u₀ 1) (twoStepTraj 0 τ u₀ 1) >
      τ * ∑ _n ∈ Finset.range 1, domainL2QuadForm Y2 (1 : Mat2)⁻¹ (constL2Vec2 (gval • e0_2)) := by
  simp only [Finset.sum_range_one]
  rw [twoStepTraj_gradForm_sigmaWeight_self hu₀ 1 σ u u,
    twoStepTraj_gradForm_one_self hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) 0 τ,
    inv_one, domainL2QuadForm_constL2Vec2 1 gval, modalOuter_e0_00 0, Matrix.one_apply_eq]
  have hu_eq : σ * u + (1 - σ) * u = u := by ring
  rw [hu_eq]
  exact hviol

private lemma lt_half_exists_inner {σ lam : ℝ} (hσ : σ < 1 / 2) (hlam : 0 < lam)
    {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2) :
    let τ : ℝ := (1 - 2 * σ) / (2 * (σ ^ 2 * (2 * lam + 1) + 1))
    ∃ (v : ℕ → SobolevH1 Y2) (vk : ℕ → ℕ → SobolevH1 Y2) (g_sig : ℕ → DomainL2Vec Y2),
      0 < τ ∧ witnessVh u₀ ≠ ⊥ ∧ (1 : Mat2).PosDef ∧
      (∀ n ≤ 1, v n ∈ witnessVh u₀) ∧
      (∀ k ∈ Finset.range 1, ∀ n ≤ 1, vk k n ∈ witnessVh u₀) ∧
      (∀ n < 1, ∀ z ∈ witnessVh u₀,
        sobolevGradForm Y2 1 (sigmaWeight σ (v n) (v (n + 1))) z +
          ∑ k ∈ Finset.range 1, sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) k)
            (sigmaWeight σ (vk k n) (vk k (n + 1))) z =
          sobolevForcingPairing Y2 (g_sig n) z) ∧
      (∀ k ∈ Finset.range 1, ∀ n < 1, ∀ zk ∈ witnessVh u₀,
        sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ lam) k)
            ((1 / τ) • (vk k (n + 1) - vk k n)) zk +
          lam * sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ lam) k)
            (sigmaWeight σ (vk k n) (vk k (n + 1))) zk -
          sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ lam) k)
            (sigmaWeight σ (v n) (v (n + 1))) zk = 0) ∧
      (∀ k < 1, ∀ zk ∈ witnessVh u₀,
        ⟪TauCeti.W1p.value (vk k 0), TauCeti.W1p.value zk⟫_ℝ = 0) ∧
      τ * ∑ n ∈ Finset.range 1, sobolevGradForm Y2 1
          (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
        ∑ k ∈ Finset.range 1, sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) k)
          (vk k 1) (vk k 1) >
        τ * ∑ n ∈ Finset.range 1, domainL2QuadForm Y2 (1 : Mat2)⁻¹ (g_sig n) := by
  intro τ
  let u : ℝ := 1 + σ * lam * τ
  let gval : ℝ := u + σ * τ
  obtain ⟨hτ, hviol⟩ := lt_half_energy_arith hσ hlam
  exact ⟨twoStepTraj u u u₀, fun _ ↦ twoStepTraj 0 τ u₀,
    fun _ ↦ constL2Vec2 (gval • e0_2),
    hτ, unitSpan_ne_bot hu₀, posDef_one_mat2,
    fun n _ ↦ twoStepTraj_mem u u u₀ n, fun _ _ n _ ↦ twoStepTraj_mem 0 τ u₀ n,
    lt_half_primal hu₀ σ τ u gval rfl,
    lt_half_aux hu₀ hτ.ne' rfl,
    fun _ _ zk _ ↦ twoStepTraj_init τ u₀ zk,
    lt_half_energy_gt hu₀ hviol⟩

/-- **Sharpness of `1 / 2 ≤ σ`**: for every `σ < 1 / 2` and `0 < lam`, there exist `τ > 0`, a
nontrivial 1D FEM subspace `Vh ⊆ H¹(Y)`, `Ktilde.PosDef`, and a two-level trajectory satisfying
the primal, auxiliary, and initial equations at `m = 1, N = 1` whose discrete energy strictly
exceeds the stability upper bound. -/
theorem exists_discreteTwoLevel_energy_violation_of_lt_half {σ lam : ℝ}
    (hσ : σ < 1 / 2) (hlam : 0 < lam) :
    ∃ (τ : ℝ) (Vh : Submodule ℝ (SobolevH1 Y2)) (Ktilde : Mat2) (a : ℕ → Fin 2 → ℝ)
      (v : ℕ → SobolevH1 Y2) (vk : ℕ → ℕ → SobolevH1 Y2) (g_sig : ℕ → DomainL2Vec Y2),
      0 < τ ∧ Vh ≠ ⊥ ∧ Ktilde.PosDef ∧
      (∀ n ≤ 1, v n ∈ Vh) ∧ (∀ k ∈ Finset.range 1, ∀ n ≤ 1, vk k n ∈ Vh) ∧
      (∀ n < 1, ∀ z ∈ Vh,
        sobolevGradForm Y2 Ktilde (sigmaWeight σ (v n) (v (n + 1))) z +
          ∑ k ∈ Finset.range 1, sobolevGradForm Y2 (modalOuterMatrix a k)
            (sigmaWeight σ (vk k n) (vk k (n + 1))) z =
          sobolevForcingPairing Y2 (g_sig n) z) ∧
      (∀ k ∈ Finset.range 1, ∀ n < 1, ∀ zk ∈ Vh,
        sobolevGradForm Y2 (scaledModalOuterMatrix a (fun _ ↦ lam) k)
            ((1 / τ) • (vk k (n + 1) - vk k n)) zk +
          lam * sobolevGradForm Y2 (scaledModalOuterMatrix a (fun _ ↦ lam) k)
            (sigmaWeight σ (vk k n) (vk k (n + 1))) zk -
          sobolevGradForm Y2 (scaledModalOuterMatrix a (fun _ ↦ lam) k)
            (sigmaWeight σ (v n) (v (n + 1))) zk = 0) ∧
      (∀ k < 1, ∀ zk ∈ Vh,
        ⟪TauCeti.W1p.value (vk k 0), TauCeti.W1p.value zk⟫_ℝ = 0) ∧
      τ * ∑ n ∈ Finset.range 1, sobolevGradForm Y2 Ktilde
          (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
        ∑ k ∈ Finset.range 1, sobolevGradForm Y2 (modalOuterMatrix a k) (vk k 1) (vk k 1) >
        τ * ∑ n ∈ Finset.range 1, domainL2QuadForm Y2 Ktilde⁻¹ (g_sig n) := by
  obtain ⟨u₀, hu₀⟩ := exists_coord0_sobolev
  exact ⟨(1 - 2 * σ) / (2 * (σ ^ 2 * (2 * lam + 1) + 1)), witnessVh u₀, 1, fun _ ↦ e0_2.ofLp,
    lt_half_exists_inner hσ hlam hu₀⟩

private lemma eq_4_11_init_primal {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2) :
    SatisfiesDiscreteTwoLevelInitPrimal Y2 (witnessVh u₀) 1
      (constL2Vec2 ((1 : ℝ) • e0_2)) (twoStepTraj 1 (2 / 3) u₀ 0) := by
  refine ⟨twoStepTraj_mem 1 (2 / 3) u₀ 0, fun z hz ↦ ?_⟩
  rcases span_coord0_elim hz with ⟨c, rfl⟩
  rw [twoStepTraj_gradForm_zero hu₀ 1 1 (2 / 3) c, sobolevForcingPairing_constL2Vec2 hu₀ 1 c,
    Matrix.one_apply_eq]; ring

private lemma eq_4_11_grad_rhs_zero :
    ∫ x in (Y2 : Set Euc2), ∑ i : Fin 2,
      ⟪WithLp.toLp 2 ((1 : Mat2)⁻¹ *ᵥ (∇ (fun _ : Euc2 ↦ e0_2.ofLp i) x).ofLp),
        ∇ (fun _ : Euc2 ↦ e0_2.ofLp i) x⟫_ℝ = 0 := by
  have hgrad0 : ∀ i : Fin 2, ∀ x : Euc2, ∇ (fun _ : Euc2 ↦ e0_2.ofLp i) x = 0 := fun i x ↦
    gradient_const x (e0_2.ofLp i)
  simp only [hgrad0, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, inner_zero_right,
    Finset.sum_const_zero, integral_zero]

private lemma eq_4_11_energy_lhs {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2) :
    (1 : ℝ) * sobolevGradForm Y2 1
        (sigmaWeight 1 (twoStepTraj 1 (2 / 3) u₀ 0) (twoStepTraj 1 (2 / 3) u₀ 1))
        (sigmaWeight 1 (twoStepTraj 1 (2 / 3) u₀ 0) (twoStepTraj 1 (2 / 3) u₀ 1)) +
      sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
        (twoStepTraj 0 (1 / 3) u₀ 1) (twoStepTraj 0 (1 / 3) u₀ 1) = 5 / 9 := by
  rw [twoStepTraj_gradForm_sigmaWeight_self hu₀ 1 1 1 (2 / 3),
    twoStepTraj_gradForm_one_self hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) 0 (1 / 3),
    modalOuter_e0_00 0, Matrix.one_apply_eq]
  norm_num

private lemma eq_4_11_repaired_rhs :
    (1 : ℝ) * domainL2QuadForm Y2 (1 : Mat2)⁻¹ (constL2Vec2 ((1 : ℝ) • e0_2)) = 1 := by
  rw [inv_one, domainL2QuadForm_constL2Vec2 1 1, Matrix.one_apply_eq]; norm_num

/-- **Counterexample to literal Eq. (4.11)**: on `Y = (0, 1)²` with `m = 1, N = 1, σ = 1, τ = 1`,
`Ktilde = 1`, and constant forcing `g_fn x = e₀` (`fderiv ℝ g_fn x = 0` everywhere), all scheme
equations (4.7)–(4.10) hold, the gradient-based literal RHS vanishes (`= 0`), yet the discrete
energy LHS equals `5 / 9 > 0`, whereas the repaired RHS equals `1 ≥ 5 / 9`. -/
theorem exists_counterexample_literal_eq_4_11 :
    ∃ (Vh : Submodule ℝ (SobolevH1 Y2)) (Ktilde : Mat2) (a : ℕ → Fin 2 → ℝ) (lam : ℕ → ℝ)
      (v : ℕ → SobolevH1 Y2) (vk : ℕ → ℕ → SobolevH1 Y2)
      (g_fn : Euc2 → Euc2) (g_L2 : DomainL2Vec Y2),
      Vh ≠ ⊥ ∧ Ktilde.PosDef ∧ (∀ k ∈ Finset.range 1, 0 < lam k) ∧
      (∀ n ≤ 1, v n ∈ Vh) ∧ (∀ k ∈ Finset.range 1, ∀ n ≤ 1, vk k n ∈ Vh) ∧
      ((g_L2 : Euc2 → Euc2) =ᵐ[volume.restrict (Y2 : Set Euc2)] g_fn) ∧
      (∀ z ∈ Vh,
        sobolevGradForm Y2 Ktilde (sigmaWeight 1 (v 0) (v 1)) z +
          sobolevGradForm Y2 (modalOuterMatrix a 0) (sigmaWeight 1 (vk 0 0) (vk 0 1)) z =
          sobolevForcingPairing Y2 g_L2 z) ∧
      (∀ zk ∈ Vh,
        sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0) ((1 / 1 : ℝ) • (vk 0 1 - vk 0 0)) zk +
          lam 0 * sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0)
            (sigmaWeight 1 (vk 0 0) (vk 0 1)) zk -
          sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0)
            (sigmaWeight 1 (v 0) (v 1)) zk = 0) ∧
      SatisfiesDiscreteTwoLevelInitPrimal Y2 Vh Ktilde g_L2 (v 0) ∧
      (∀ zk ∈ Vh, ⟪TauCeti.W1p.value (vk 0 0), TauCeti.W1p.value zk⟫_ℝ = 0) ∧
      (∀ x, fderiv ℝ g_fn x = 0) ∧
      (∫ x in (Y2 : Set Euc2), ∑ i : Fin 2,
        ⟪WithLp.toLp 2 (Ktilde⁻¹ *ᵥ (∇ (fun y ↦ g_fn y i) x).ofLp),
          ∇ (fun y ↦ g_fn y i) x⟫_ℝ = 0) ∧
      (1 : ℝ) * sobolevGradForm Y2 Ktilde (sigmaWeight 1 (v 0) (v 1)) (sigmaWeight 1 (v 0) (v 1)) +
        sobolevGradForm Y2 (modalOuterMatrix a 0) (vk 0 1) (vk 0 1) = 5 / 9 ∧
      (1 : ℝ) * domainL2QuadForm Y2 Ktilde⁻¹ g_L2 = 1 := by
  obtain ⟨u₀, hu₀⟩ := exists_coord0_sobolev
  exact ⟨witnessVh u₀, 1, fun _ ↦ e0_2.ofLp, fun _ ↦ 1, twoStepTraj 1 (2 / 3) u₀,
    fun _ ↦ twoStepTraj 0 (1 / 3) u₀, fun _ ↦ e0_2, constL2Vec2 ((1 : ℝ) • e0_2),
    unitSpan_ne_bot hu₀, posDef_one_mat2, fun _ _ ↦ zero_lt_one,
    fun n _ ↦ twoStepTraj_mem 1 (2 / 3) u₀ n, fun _ _ n _ ↦ twoStepTraj_mem 0 (1 / 3) u₀ n,
    by rw [one_smul]; exact coeFn_constL2Vec2 e0_2,
    twoStepTraj_primal hu₀ 1 1 (2 / 3) 0 (1 / 3) 1 (by norm_num),
    twoStepTraj_aux hu₀ (fun _ ↦ 1) 0 1 1 1 (2 / 3) 0 (1 / 3) (by norm_num),
    eq_4_11_init_primal hu₀,
    fun zk _ ↦ twoStepTraj_init (1 / 3) u₀ zk,
    fun x ↦ fderiv_const_apply _,
    eq_4_11_grad_rhs_zero,
    eq_4_11_energy_lhs hu₀,
    eq_4_11_repaired_rhs⟩

private lemma eq_4_17_zero_checks {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2) :
    (sobolevGradForm Y2 1
        (sigmaWeight (1 / 2) (twoStepTraj 0 3 u₀ 0) (twoStepTraj 0 3 u₀ 1)) ((1 : ℝ) • u₀) +
      ((1 : ℝ) / (1 + (1 / 2) * (1 : ℝ) * 1)) *
        sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
          (sigmaWeight (1 / 2) (twoStepTraj 0 3 u₀ 0) (twoStepTraj 0 3 u₀ 1))
          ((1 : ℝ) • u₀) = 5 / 2) ∧
    (sobolevForcingPairing Y2 (constL2Vec2 ((2 : ℝ) • e0_2))
        (sigmaWeight (1 / 2) (twoStepTraj 0 3 u₀ 0) (twoStepTraj 0 3 u₀ 1)) -
      ((1 - (1 - (1 / 2)) * (1 : ℝ) * 1) / (1 + (1 / 2) * (1 : ℝ) * 1)) *
        sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
          (twoStepTraj 0 1 u₀ 0) ((1 : ℝ) • u₀) = 3) ∧
    (sobolevForcingPairing Y2 (constL2Vec2 ((2 : ℝ) • e0_2)) ((1 : ℝ) • u₀) -
      ((1 - (1 - (1 / 2)) * (1 : ℝ) * 1) / (1 + (1 / 2) * (1 : ℝ) * 1)) *
        sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
          (twoStepTraj 0 1 u₀ 0) ((1 : ℝ) • u₀) = 2) ∧
    (sobolevGradForm Y2 1
        (sigmaWeight (1 / 2) (twoStepTraj 0 3 u₀ 0) (twoStepTraj 0 3 u₀ 1)) ((1 : ℝ) • u₀) +
      ((1 / 2) * (1 : ℝ) / (1 + (1 / 2) * (1 : ℝ) * 1)) *
        sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
          (sigmaWeight (1 / 2) (twoStepTraj 0 3 u₀ 0) (twoStepTraj 0 3 u₀ 1)) ((1 : ℝ) • u₀) =
      sobolevForcingPairing Y2 (constL2Vec2 ((2 : ℝ) • e0_2)) ((1 : ℝ) • u₀) -
        (1 / (1 + (1 / 2) * (1 : ℝ) * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
            (twoStepTraj 0 1 u₀ 0) ((1 : ℝ) • u₀)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoStepTraj_gradForm_sigmaWeight hu₀ 1 (1 / 2) 0 3 1,
      twoStepTraj_gradForm_sigmaWeight hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) (1 / 2) 0 3 1,
      modalOuter_e0_00 0, Matrix.one_apply_eq]
    norm_num
  · rw [twoStepTraj_forcing_sigmaWeight hu₀ (1 / 2) 0 3 2,
      twoStepTraj_gradForm_zero hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) 0 1 1]
    norm_num
  · rw [sobolevForcingPairing_constL2Vec2 hu₀ 2 1,
      twoStepTraj_gradForm_zero hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) 0 1 1]
    norm_num
  · rw [twoStepTraj_gradForm_sigmaWeight hu₀ 1 (1 / 2) 0 3 1,
      twoStepTraj_gradForm_sigmaWeight hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) (1 / 2) 0 3 1,
      sobolevForcingPairing_constL2Vec2 hu₀ 2 1,
      twoStepTraj_gradForm_zero hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) 0 1 1,
      modalOuter_e0_00 0, Matrix.one_apply_eq]
    norm_num

private lemma eq_4_17_exists_inner {u₀ : SobolevH1 Y2}
    (hu₀ : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (Y2 : Set Euc2)] fun _ ↦ e0_2) :
    ∃ (v : ℕ → SobolevH1 Y2) (vk : ℕ → ℕ → SobolevH1 Y2) (g_sig : DomainL2Vec Y2)
      (z : SobolevH1 Y2),
      witnessVh u₀ ≠ ⊥ ∧ (1 : Mat2).PosDef ∧ ((fun _ : ℕ ↦ (1 : ℝ)) 0 = 1) ∧ z ∈ witnessVh u₀ ∧
      v 0 ∈ witnessVh u₀ ∧ v 1 ∈ witnessVh u₀ ∧ vk 0 0 ∈ witnessVh u₀ ∧ vk 0 1 ∈ witnessVh u₀ ∧
      (∀ u ∈ witnessVh u₀,
        sobolevGradForm Y2 1 (sigmaWeight (1 / 2) (v 0) (v 1)) u +
          sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
            (sigmaWeight (1 / 2) (vk 0 0) (vk 0 1)) u =
          sobolevForcingPairing Y2 g_sig u) ∧
      (∀ zk ∈ witnessVh u₀,
        sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ 1) 0)
            ((1 / 1 : ℝ) • (vk 0 1 - vk 0 0)) zk +
          (fun _ : ℕ ↦ (1 : ℝ)) 0 *
            sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ 1) 0)
              (sigmaWeight (1 / 2) (vk 0 0) (vk 0 1)) zk -
          sobolevGradForm Y2 (scaledModalOuterMatrix (fun _ ↦ e0_2.ofLp) (fun _ ↦ 1) 0)
            (sigmaWeight (1 / 2) (v 0) (v 1)) zk = 0) ∧
      (∀ zk ∈ witnessVh u₀, ⟪TauCeti.W1p.value (vk 0 0), TauCeti.W1p.value zk⟫_ℝ = 0) ∧
      (sobolevGradForm Y2 1 (sigmaWeight (1 / 2) (v 0) (v 1)) z +
        ((1 : ℝ) / (1 + (1 / 2) * (fun _ : ℕ ↦ (1 : ℝ)) 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
            (sigmaWeight (1 / 2) (v 0) (v 1)) z = 5 / 2) ∧
      (sobolevForcingPairing Y2 g_sig (sigmaWeight (1 / 2) (v 0) (v 1)) -
        ((1 - (1 - (1 / 2)) * (fun _ : ℕ ↦ (1 : ℝ)) 0 * 1) /
          (1 + (1 / 2) * (fun _ : ℕ ↦ (1 : ℝ)) 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) (vk 0 0) z = 3) ∧
      (sobolevForcingPairing Y2 g_sig z -
        ((1 - (1 - (1 / 2)) * (fun _ : ℕ ↦ (1 : ℝ)) 0 * 1) /
          (1 + (1 / 2) * (fun _ : ℕ ↦ (1 : ℝ)) 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) (vk 0 0) z = 2) ∧
      (sobolevGradForm Y2 1 (sigmaWeight (1 / 2) (v 0) (v 1)) z +
        ((1 / 2) * (1 : ℝ) / (1 + (1 / 2) * (fun _ : ℕ ↦ (1 : ℝ)) 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0)
            (sigmaWeight (1 / 2) (v 0) (v 1)) z =
        sobolevForcingPairing Y2 g_sig z -
          (1 / (1 + (1 / 2) * (fun _ : ℕ ↦ (1 : ℝ)) 0 * 1)) *
            sobolevGradForm Y2 (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) (vk 0 0) z) := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := eq_4_17_zero_checks hu₀
  exact ⟨twoStepTraj 0 3 u₀, fun _ ↦ twoStepTraj 0 1 u₀, constL2Vec2 ((2 : ℝ) • e0_2),
    (1 : ℝ) • u₀, unitSpan_ne_bot hu₀, posDef_one_mat2, rfl,
    (witnessVh u₀).smul_mem 1 (Submodule.subset_span (Set.mem_singleton u₀)),
    twoStepTraj_mem 0 3 u₀ 0, twoStepTraj_mem 0 3 u₀ 1,
    twoStepTraj_mem 0 1 u₀ 0, twoStepTraj_mem 0 1 u₀ 1,
    twoStepTraj_primal hu₀ (1 / 2) 0 3 0 1 2 (by norm_num),
    twoStepTraj_aux hu₀ (fun _ ↦ 1) 0 (1 / 2) 1 0 3 0 1 (by norm_num),
    fun zk _ ↦ twoStepTraj_init 1 u₀ zk, hc1, hc2, hc3, hc4⟩

/-- **Counterexample to literal Eq. (4.17) (zero initial memory)**: on `Y = (0, 1)²` at
`σ = 1 / 2`, `τ = 1`, `m = 1`, `lam 0 = 1`, `Ktilde = 1`, and zero initial memory (`vk 0 0 = 0`),
literal Eq. (4.17) fails both with `(g_sig, ∇ v^{n+σ})` (`5 / 2 ≠ 3`) and with `(g_sig, ∇ z)`
(`5 / 2 ≠ 2`), whereas repaired Eq. (4.17) holds (`2 = 2`). -/
theorem exists_counterexample_literal_eq_4_17 :
    ∃ (Vh : Submodule ℝ (SobolevH1 Y2)) (Ktilde : Mat2) (a : ℕ → Fin 2 → ℝ) (lam : ℕ → ℝ)
      (v : ℕ → SobolevH1 Y2) (vk : ℕ → ℕ → SobolevH1 Y2) (g_sig : DomainL2Vec Y2)
      (z : SobolevH1 Y2),
      Vh ≠ ⊥ ∧ Ktilde.PosDef ∧ lam 0 = 1 ∧ z ∈ Vh ∧
      v 0 ∈ Vh ∧ v 1 ∈ Vh ∧ vk 0 0 ∈ Vh ∧ vk 0 1 ∈ Vh ∧
      (∀ u ∈ Vh,
        sobolevGradForm Y2 Ktilde (sigmaWeight (1 / 2) (v 0) (v 1)) u +
          sobolevGradForm Y2 (modalOuterMatrix a 0) (sigmaWeight (1 / 2) (vk 0 0) (vk 0 1)) u =
          sobolevForcingPairing Y2 g_sig u) ∧
      (∀ zk ∈ Vh,
        sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0) ((1 / 1 : ℝ) • (vk 0 1 - vk 0 0)) zk +
          lam 0 * sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0)
            (sigmaWeight (1 / 2) (vk 0 0) (vk 0 1)) zk -
          sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0)
            (sigmaWeight (1 / 2) (v 0) (v 1)) zk = 0) ∧
      (∀ zk ∈ Vh, ⟪TauCeti.W1p.value (vk 0 0), TauCeti.W1p.value zk⟫_ℝ = 0) ∧
      (sobolevGradForm Y2 Ktilde (sigmaWeight (1 / 2) (v 0) (v 1)) z +
        ((1 : ℝ) / (1 + (1 / 2) * lam 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix a 0) (sigmaWeight (1 / 2) (v 0) (v 1)) z = 5 / 2) ∧
      (sobolevForcingPairing Y2 g_sig (sigmaWeight (1 / 2) (v 0) (v 1)) -
        ((1 - (1 - (1 / 2)) * lam 0 * 1) / (1 + (1 / 2) * lam 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix a 0) (vk 0 0) z = 3) ∧
      (sobolevForcingPairing Y2 g_sig z -
        ((1 - (1 - (1 / 2)) * lam 0 * 1) / (1 + (1 / 2) * lam 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix a 0) (vk 0 0) z = 2) ∧
      (sobolevGradForm Y2 Ktilde (sigmaWeight (1 / 2) (v 0) (v 1)) z +
        ((1 / 2) * (1 : ℝ) / (1 + (1 / 2) * lam 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix a 0) (sigmaWeight (1 / 2) (v 0) (v 1)) z =
        sobolevForcingPairing Y2 g_sig z -
          (1 / (1 + (1 / 2) * lam 0 * 1)) *
            sobolevGradForm Y2 (modalOuterMatrix a 0) (vk 0 0) z) := by
  obtain ⟨u₀, hu₀⟩ := exists_coord0_sobolev
  exact ⟨witnessVh u₀, 1, fun _ ↦ e0_2.ofLp, fun _ ↦ 1, eq_4_17_exists_inner hu₀⟩

/-- **Counterexample to literal Eq. (4.17) (nonzero history coefficient)**: on `Y = (0, 1)²` at
`σ = 1 / 2`, `τ = 1`, `m = 1`, `lam 0 = 1`, `Ktilde = 1`, a nonzero-history state `wk 0 0 = u₀`
isolates the history-coefficient discrepancy (`2 ≠ 7 / 3`) between the literal
`(1 - (1 - σ) λ_k τ) / (1 + σ λ_k τ)` factor and the exact Schur factor `1 / (1 + σ λ_k τ)`. -/
theorem exists_counterexample_literal_eq_4_17_nonzero_history :
    ∃ (Vh : Submodule ℝ (SobolevH1 Y2)) (Ktilde : Mat2) (a : ℕ → Fin 2 → ℝ) (lam : ℕ → ℝ)
      (w : ℕ → SobolevH1 Y2) (wk : ℕ → ℕ → SobolevH1 Y2) (g_hist : DomainL2Vec Y2)
      (z : SobolevH1 Y2),
      Vh ≠ ⊥ ∧ Ktilde.PosDef ∧ lam 0 = 1 ∧ z ∈ Vh ∧
      w 0 ∈ Vh ∧ w 1 ∈ Vh ∧ wk 0 0 ∈ Vh ∧ wk 0 1 ∈ Vh ∧
      (∀ u ∈ Vh,
        sobolevGradForm Y2 Ktilde (sigmaWeight (1 / 2) (w 0) (w 1)) u +
          sobolevGradForm Y2 (modalOuterMatrix a 0) (sigmaWeight (1 / 2) (wk 0 0) (wk 0 1)) u =
          sobolevForcingPairing Y2 g_hist u) ∧
      (∀ zk ∈ Vh,
        sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0) ((1 / 1 : ℝ) • (wk 0 1 - wk 0 0)) zk +
          lam 0 * sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0)
            (sigmaWeight (1 / 2) (wk 0 0) (wk 0 1)) zk -
          sobolevGradForm Y2 (scaledModalOuterMatrix a lam 0)
            (sigmaWeight (1 / 2) (w 0) (w 1)) zk = 0) ∧
      (sobolevGradForm Y2 Ktilde (sigmaWeight (1 / 2) (w 0) (w 1)) z +
        ((1 / 2) * (1 : ℝ) / (1 + (1 / 2) * lam 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix a 0) (sigmaWeight (1 / 2) (w 0) (w 1)) z = 2) ∧
      (sobolevForcingPairing Y2 g_hist z -
        ((1 - (1 - (1 / 2)) * lam 0 * 1) / (1 + (1 / 2) * lam 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix a 0) (wk 0 0) z = 7 / 3) ∧
      (sobolevForcingPairing Y2 g_hist z -
        (1 / (1 + (1 / 2) * lam 0 * 1)) *
          sobolevGradForm Y2 (modalOuterMatrix a 0) (wk 0 0) z = 2) := by
  obtain ⟨u₀, hu₀⟩ := exists_coord0_sobolev
  refine ⟨witnessVh u₀, 1, fun _ ↦ e0_2.ofLp, fun _ ↦ 1, twoStepTraj 0 3 u₀,
    fun _ ↦ twoStepTraj 1 (4 / 3) u₀, constL2Vec2 ((8 / 3 : ℝ) • e0_2), (1 : ℝ) • u₀,
    unitSpan_ne_bot hu₀, posDef_one_mat2, rfl,
    (witnessVh u₀).smul_mem 1 (Submodule.subset_span (Set.mem_singleton u₀)),
    twoStepTraj_mem 0 3 u₀ 0, twoStepTraj_mem 0 3 u₀ 1,
    twoStepTraj_mem 1 (4 / 3) u₀ 0, twoStepTraj_mem 1 (4 / 3) u₀ 1,
    twoStepTraj_primal hu₀ (1 / 2) 0 3 1 (4 / 3) (8 / 3) (by norm_num),
    twoStepTraj_aux hu₀ (fun _ ↦ 1) 0 (1 / 2) 1 0 3 1 (4 / 3) (by norm_num), ?_, ?_, ?_⟩
  · rw [twoStepTraj_gradForm_sigmaWeight hu₀ 1 (1 / 2) 0 3 1,
      twoStepTraj_gradForm_sigmaWeight hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) (1 / 2) 0 3 1,
      modalOuter_e0_00 0, Matrix.one_apply_eq]
    norm_num
  · rw [sobolevForcingPairing_constL2Vec2 hu₀ (8 / 3) 1,
      twoStepTraj_gradForm_zero hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) 1 (4 / 3) 1,
      modalOuter_e0_00 0]
    norm_num
  · rw [sobolevForcingPairing_constL2Vec2 hu₀ (8 / 3) 1,
      twoStepTraj_gradForm_zero hu₀ (modalOuterMatrix (fun _ ↦ e0_2.ofLp) 0) 1 (4 / 3) 1,
      modalOuter_e0_00 0]
    norm_num

/-- Every diagonal entry $D^k_{ii} = (a_i^k)^2$ of `modalOuterMatrix a k` is nonnegative. -/
theorem modalOuterMatrix_diag_nonneg {d : ℕ} (a : ℕ → Fin d → ℝ) (k : ℕ) (i : Fin d) :
    0 ≤ modalOuterMatrix a k i i := by
  rw [modalOuterMatrix_apply]; exact mul_self_nonneg (a k i)

/-- No diagonal entry $D^k_{ii} = (a_i^k)^2$ of `modalOuterMatrix a k` can equal a strictly
negative real number (ruling out the negative diagonal entries printed under $D^k_{11} = D^k_{22}$
in Table 3 of the source). -/
theorem modalOuterMatrix_diag_ne_of_neg {d : ℕ} (a : ℕ → Fin d → ℝ) (k : ℕ) (i : Fin d) {x : ℝ}
    (hx : x < 0) : modalOuterMatrix a k i i ≠ x :=
  ne_of_gt (lt_of_lt_of_le hx (modalOuterMatrix_diag_nonneg a k i))

end SharpnessAndCounterexamples
end Papers.arxiv_2604_25722
