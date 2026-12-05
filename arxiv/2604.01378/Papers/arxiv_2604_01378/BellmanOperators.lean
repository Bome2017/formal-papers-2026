module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu and Xian Yu, "Residuals-based Offline Reinforcement Learning", arXiv:2604.01378 (v1),
https://arxiv.org/abs/2604.01378. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2604.01378/README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Papers.arxiv_2604_01378.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Residuals-Based and Full-Information Bellman Operators, Contractions, and Lipschitz Regularity

This module formalizes the ER-SAA empirical residuals, empirical and full-information Bellman
optimality operators, their contraction and unique fixed-point properties, and uniform
state-Lipschitz regularity of the full-information and true fixed points from Sections 2.2 and 3.1
of Qing Zhu and Xian Yu, "Residuals-based Offline Reinforcement Learning" (`arXiv:2604.01378v1`):

1. **Empirical residuals and ER-SAA objective** (`\label{sec:pre}`, `\label{eq:ersaa}`,
   `\label{eq:hat epsilon - epsilon}`): `Papers.«arxiv-2604.01378».empiricalResidual`,
   `Papers.«arxiv-2604.01378».trueResidual`,
   `Papers.«arxiv-2604.01378».empiricalResidual_sub_trueResidual`, and
   `Papers.«arxiv-2604.01378».erSaaObjective`.
2. **Residuals-based and full-information Bellman optimality operators** (`\label{sec:operator}`,
   `\label{eq:empirical bellman operator}`, `\label{eq:full info bellman operator}`):
   `Papers.«arxiv-2604.01378».empiricalTransitionKernel`,
   `Papers.«arxiv-2604.01378».residualsBellmanOp`,
   `Papers.«arxiv-2604.01378».fullInfoTransitionKernel`,
   `Papers.«arxiv-2604.01378».fullInfoBellmanOp`, with both finite-sum and empirical-measure
   integral representations.
3. **Contraction mappings and unique fixed points** (`\label{thm:contraction}`):
   `Papers.«arxiv-2604.01378».norm_residualsBellmanOp_sub_le`,
   `Papers.«arxiv-2604.01378».contractingWith_residualsBellmanOp`,
   `Papers.«arxiv-2604.01378».residualsQ`, `Papers.«arxiv-2604.01378».residualsV`,
   `Papers.«arxiv-2604.01378».norm_fullInfoBellmanOp_sub_le`,
   `Papers.«arxiv-2604.01378».contractingWith_fullInfoBellmanOp`,
   `Papers.«arxiv-2604.01378».fullInfoQ`, and `Papers.«arxiv-2604.01378».fullInfoV`.
4. **Uniform state-Lipschitz continuity of $Q_N^\star$ and $Q^\star$** (`\label{prop:QNs_lip}`,
   `\label{ass:P1}`, `\label{prop: Q lip continuous}`):
   `Papers.«arxiv-2604.01378».isUnifStateLipQ_fullInfoQ`,
   `Papers.«arxiv-2604.01378».abs_fullInfoV_sub_le`,
   `Papers.«arxiv-2604.01378».IsUnifWassersteinLipKernel`,
   `Papers.«arxiv-2604.01378».isUnifWassersteinLipKernel_additiveNoise`,
   `Papers.«arxiv-2604.01378».isUnifStateLipQ_trueQ`,
   and `Papers.«arxiv-2604.01378».abs_trueV_sub_le`.

## Main declarations

* `Papers.«arxiv-2604.01378».empiricalResidual`, `Papers.«arxiv-2604.01378».trueResidual`,
  `Papers.«arxiv-2604.01378».empiricalResidual_sub_trueResidual`,
  `Papers.«arxiv-2604.01378».erSaaObjective`.
* `Papers.«arxiv-2604.01378».empiricalTransitionKernel`,
  `Papers.«arxiv-2604.01378».residualsBellmanOp`,
  `Papers.«arxiv-2604.01378».residualsBellmanOp_eq_integral`,
  `Papers.«arxiv-2604.01378».fullInfoTransitionKernel`,
  `Papers.«arxiv-2604.01378».fullInfoBellmanOp`,
  `Papers.«arxiv-2604.01378».fullInfoBellmanOp_eq_integral`.
* `Papers.«arxiv-2604.01378».norm_residualsBellmanOp_sub_le`,
  `Papers.«arxiv-2604.01378».contractingWith_residualsBellmanOp`,
  `Papers.«arxiv-2604.01378».residualsQ`, `Papers.«arxiv-2604.01378».residualsV`,
  `Papers.«arxiv-2604.01378».norm_fullInfoBellmanOp_sub_le`,
  `Papers.«arxiv-2604.01378».contractingWith_fullInfoBellmanOp`,
  `Papers.«arxiv-2604.01378».fullInfoQ`, `Papers.«arxiv-2604.01378».fullInfoV`.
* `Papers.«arxiv-2604.01378».isUnifStateLipQ_fullInfoQ`,
  `Papers.«arxiv-2604.01378».abs_fullInfoV_sub_le`.
* `Papers.«arxiv-2604.01378».IsUnifWassersteinLipKernel`,
  `Papers.«arxiv-2604.01378».isUnifWassersteinLipKernel_additiveNoise`,
  `Papers.«arxiv-2604.01378».isUnifStateLipQ_trueQ`, `Papers.«arxiv-2604.01378».abs_trueV_sub_le`.

## Source correspondence

* `main.tex` (`arXiv:2604.01378v1`):
  * `\label{eq:ersaa}`, `\label{eq:hat epsilon - epsilon}`:
    `Papers.«arxiv-2604.01378».erSaaObjective`,
    `Papers.«arxiv-2604.01378».empiricalResidual_sub_trueResidual`.
  * `\label{eq:empirical bellman operator}`: `Papers.«arxiv-2604.01378».empiricalTransitionKernel`,
    `Papers.«arxiv-2604.01378».residualsBellmanOp`,
    `Papers.«arxiv-2604.01378».residualsBellmanOp_eq_integral`.
  * `\label{eq:full info bellman operator}`: `Papers.«arxiv-2604.01378».fullInfoTransitionKernel`,
    `Papers.«arxiv-2604.01378».fullInfoBellmanOp`,
    `Papers.«arxiv-2604.01378».fullInfoBellmanOp_eq_integral`.
  * `\label{thm:contraction}`: `Papers.«arxiv-2604.01378».norm_residualsBellmanOp_sub_le`,
    `Papers.«arxiv-2604.01378».contractingWith_residualsBellmanOp`,
    `Papers.«arxiv-2604.01378».norm_fullInfoBellmanOp_sub_le`,
    `Papers.«arxiv-2604.01378».contractingWith_fullInfoBellmanOp`.
  * `\label{prop:QNs_lip}`: `Papers.«arxiv-2604.01378».isUnifStateLipQ_fullInfoQ`,
    `Papers.«arxiv-2604.01378».abs_fullInfoV_sub_le`.
  * `\label{ass:P1}`: `Papers.«arxiv-2604.01378».IsUnifWassersteinLipKernel`.
  * `\label{prop: Q lip continuous}`: `Papers.«arxiv-2604.01378».isUnifStateLipQ_trueQ`,
    `Papers.«arxiv-2604.01378».abs_trueV_sub_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2604_01378

/-! ### 1. Empirical residuals and ER-SAA objective -/

section ResidualsAndERSAA

/-- Empirical residual `ε̂_N = s' - f̂_N(s, a)` between an observed next state `s'` and a
regression point prediction `f̂_N(s, a)`. -/
def empiricalResidual {S A E : Type*} [Sub E]
    (fHat : S × A → E) (s : S) (a : A) (s' : E) : E :=
  s' - fHat (s, a)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».empiricalResidual`. -/
theorem empiricalResidual_def {S A E : Type*} [Sub E]
    (fHat : S × A → E) (s : S) (a : A) (s' : E) :
    empiricalResidual fHat s a s' = s' - fHat (s, a) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».empiricalResidual`. -/
@[simp, grind =]
theorem empiricalResidual_apply {S A E : Type*} [Sub E]
    (fHat : S × A → E) (s : S) (a : A) (s' : E) :
    empiricalResidual fHat s a s' = s' - fHat (s, a) := rfl

/-- True noise residual `ε = s' - f⋆(s, a)` between an observed next state `s'` and the
ground-truth regression value `f⋆(s, a)`. -/
def trueResidual {S A E : Type*} [Sub E] (fStar : S × A → E) (s : S) (a : A) (s' : E) : E :=
  s' - fStar (s, a)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».trueResidual`. -/
theorem trueResidual_def {S A E : Type*} [Sub E]
    (fStar : S × A → E) (s : S) (a : A) (s' : E) :
    trueResidual fStar s a s' = s' - fStar (s, a) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».trueResidual`. -/
@[simp, grind =]
theorem trueResidual_apply {S A E : Type*} [Sub E]
    (fStar : S × A → E) (s : S) (a : A) (s' : E) :
    trueResidual fStar s a s' = s' - fStar (s, a) := rfl

/-- Residual difference identity (`\label{eq:hat epsilon - epsilon}`):
`ε̂_N^{(i)} - ε^{(i)} = f⋆(s^{(i)}, a^{(i)}) - f̂_N(s^{(i)}, a^{(i)})`. -/
theorem empiricalResidual_sub_trueResidual {S A E : Type*} [AddCommGroup E]
    (fHat fStar : S × A → E) (s : S) (a : A) (s' : E) :
    empiricalResidual fHat s a s' - trueResidual fStar s a s' = fStar (s, a) - fHat (s, a) := by
  simp only [empiricalResidual_apply, trueResidual_apply]
  abel

/-- Empirical residuals-based sample average approximation (ER-SAA) objective (`\label{eq:ersaa}`):
`N⁻¹ ∑ k, c(z, Π_Y(f̂_N(x) + ε̂_N^k))`. -/
noncomputable def erSaaObjective {X Y Z : Type*} [Add Y] (projY : Y → Z) (cost : X → Z → ℝ)
    {N : ℕ} (fHat : X → Y) (epsHat : Fin N → Y) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, cost x (projY (fHat x + epsHat k))

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».erSaaObjective`. -/
theorem erSaaObjective_def {X Y Z : Type*} [Add Y] (projY : Y → Z) (cost : X → Z → ℝ) {N : ℕ}
    (fHat : X → Y) (epsHat : Fin N → Y) (x : X) :
    erSaaObjective projY cost fHat epsHat x =
      (N : ℝ)⁻¹ * ∑ k : Fin N, cost x (projY (fHat x + epsHat k)) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2604.01378».erSaaObjective`. -/
@[simp, grind =]
theorem erSaaObjective_apply {X Y Z : Type*} [Add Y] (projY : Y → Z) (cost : X → Z → ℝ) {N : ℕ}
    (fHat : X → Y) (epsHat : Fin N → Y) (x : X) :
    erSaaObjective projY cost fHat epsHat x =
      (N : ℝ)⁻¹ * ∑ k : Fin N, cost x (projY (fHat x + epsHat k)) := rfl

/-- Integral representation of `Papers.«arxiv-2604.01378».erSaaObjective` against the
uniform empirical distribution over `k ↦ Π_Y(f̂_N(x) + ε̂_N^k)`. -/
theorem erSaaObjective_eq_integral {X Y Z : Type*} [Add Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (projY : Y → Z) (cost : X → Z → ℝ) {N : ℕ}
    (fHat : X → Y) (epsHat : Fin N → Y) (x : X) :
    erSaaObjective projY cost fHat epsHat x =
      ∫ y, cost x y ∂
        (MeasureTheory.uniformProbMeasure fun k : Fin N ↦ projY (fHat x + epsHat k)) := by
  rw [erSaaObjective_apply,
    MeasureTheory.integral_uniformProbMeasure
      (fun k : Fin N ↦ projY (fHat x + epsHat k)) (cost x)]
  simp [smul_eq_mul]

end ResidualsAndERSAA

/-! ### 2. Empirical and full-information transition kernels and Bellman operators -/

section EmpiricalKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S) {A : Type*}

/-- Empirical transition kernel `P̂_N(· | s, a) = N⁻¹ ∑ i, δ_{Π_S(f̂_N(s, a) + ε̂_N^{(i)})}`
supported on the projected residual scenarios (`\label{eq:empirical bellman operator}`). -/
noncomputable def empiricalTransitionKernel (fHat : S × A → E) {N : ℕ}
    (epsHat : Fin N → E) (p : S × A) : Measure S :=
  MeasureTheory.uniformProbMeasure
    (fun i : Fin N ↦ stateProj S hSne hScomp hSconv (fHat p + epsHat i))

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».empiricalTransitionKernel`. -/
theorem empiricalTransitionKernel_def (fHat : S × A → E) {N : ℕ}
    (epsHat : Fin N → E) (p : S × A) :
    empiricalTransitionKernel S hSne hScomp hSconv fHat epsHat p =
      MeasureTheory.uniformProbMeasure
        (fun i : Fin N ↦ stateProj S hSne hScomp hSconv (fHat p + epsHat i)) := rfl

/-- For `0 < N`, `Papers.«arxiv-2604.01378».empiricalTransitionKernel` is a probability
measure at every state-action pair. -/
theorem isProbabilityMeasure_empiricalTransitionKernel (fHat : S × A → E) {N : ℕ} (hN : 0 < N)
    (epsHat : Fin N → E) (p : S × A) :
    IsProbabilityMeasure (empiricalTransitionKernel S hSne hScomp hSconv fHat epsHat p) := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact @MeasureTheory.isProbabilityMeasure_uniformProbMeasure _ _ _ _ hne _

end EmpiricalKernel

section FullInfoKernel

variable {E : Type*} [Add E] [MeasurableSpace E] (S : Set E) {A : Type*}

/-- Full-information transition kernel `P_N^\star(· | s, a) = N⁻¹ ∑ i, δ_{f⋆(s, a) + ε^{(i)}}`
(`\label{eq:full info bellman operator}`). -/
noncomputable def fullInfoTransitionKernel (fStar : S × A → E) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (p : S × A) : Measure S :=
  MeasureTheory.uniformProbMeasure
    (fun i : Fin N ↦ (⟨fStar p + eps i, hmem p.1 p.2 i⟩ : S))

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».fullInfoTransitionKernel`. -/
theorem fullInfoTransitionKernel_def (fStar : S × A → E) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (p : S × A) :
    fullInfoTransitionKernel S fStar eps hmem p =
      MeasureTheory.uniformProbMeasure
        (fun i : Fin N ↦ (⟨fStar p + eps i, hmem p.1 p.2 i⟩ : S)) := rfl

/-- For `0 < N`, `Papers.«arxiv-2604.01378».fullInfoTransitionKernel` is a probability
measure at every state-action pair. -/
theorem isProbabilityMeasure_fullInfoTransitionKernel (fStar : S × A → E) {N : ℕ} (hN : 0 < N)
    (eps : Fin N → E) (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (p : S × A) :
    IsProbabilityMeasure (fullInfoTransitionKernel S fStar eps hmem p) := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact @MeasureTheory.isProbabilityMeasure_uniformProbMeasure _ _ _ _ hne _

end FullInfoKernel

private lemma abs_inv_nat_sum_le {N : ℕ} (f : Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i : Fin N, |f i| ≤ M) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, f i| ≤ M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hM
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    calc
      (N : ℝ)⁻¹ * |∑ i : Fin N, f i|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |f i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs f Finset.univ)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hNne]

section EmpiricalBellmanOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Residuals-based Bellman optimality operator `T̂_N` (`\label{eq:empirical bellman operator}`):
`(T̂_N Q)(s, a) = c(s, a) + (γ / N) ∑ i, min_{a'} Q(Π_S(f̂_N(s, a) + ε̂_N^{(i)}), a')`. -/
noncomputable def residualsBellmanOp (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E)
    (Q : (S × A) →ᵇ ℝ) : (S × A) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : S × A ↦
      c p + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue Q (stateProj S hSne hScomp hSconv (fHat p + epsHat i))))
    (by
      have h1 := (actionInfValue Q).continuous
      have h2 := continuous_stateProj S hSne hScomp hSconv
      have h3 := c.continuous
      fun_prop)
    (‖c‖ + |γ| * ‖Q‖)
    fun p ↦ by
      have havg : |(N : ℝ)⁻¹ * ∑ i : Fin N,
          actionInfValue Q (stateProj S hSne hScomp hSconv (fHat p + epsHat i))| ≤ ‖Q‖ :=
        abs_inv_nat_sum_le _ (norm_nonneg Q) fun i ↦
          ((actionInfValue Q).norm_coe_le_norm _).trans (norm_actionInfValue_le Q)
      calc
        ‖c p + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            actionInfValue Q (stateProj S hSne hScomp hSconv (fHat p + epsHat i)))‖
            ≤ ‖c p‖ + ‖γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
                actionInfValue Q (stateProj S hSne hScomp hSconv (fHat p + epsHat i)))‖ :=
              norm_add_le _ _
        _ ≤ ‖c‖ + |γ| * ‖Q‖ := by
            rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact add_le_add (c.norm_coe_le_norm p)
              (mul_le_mul_of_nonneg_left havg (abs_nonneg γ))

/-- Pointwise finite-sum evaluation of `Papers.«arxiv-2604.01378».residualsBellmanOp`. -/
@[simp, grind =]
theorem residualsBellmanOp_apply (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E)
    (Q : (S × A) →ᵇ ℝ) (s : S) (a : A) :
    residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat Q (s, a) =
      c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue Q (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i))) :=
  rfl

/-- Integral representation of `Papers.«arxiv-2604.01378».residualsBellmanOp` against
`Papers.«arxiv-2604.01378».empiricalTransitionKernel` (`\label{eq:empirical bellman operator}`). -/
theorem residualsBellmanOp_eq_integral [MeasurableSpace E] [BorelSpace E]
    (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E)
    (Q : (S × A) →ᵇ ℝ) (s : S) (a : A) :
    residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat Q (s, a) =
      c (s, a) + γ * ∫ s', actionInfValue Q s' ∂
        (empiricalTransitionKernel S hSne hScomp hSconv fHat epsHat (s, a)) := by
  rw [residualsBellmanOp_apply, empiricalTransitionKernel_def,
    MeasureTheory.integral_uniformProbMeasure
      (fun i : Fin N ↦ stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i))
      (actionInfValue Q)]
  simp [smul_eq_mul]

end EmpiricalBellmanOperator

section FullInfoBellmanOperator

variable {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
  (S : Set E) {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Full-information Bellman optimality operator `T_N^\star`
(`\label{eq:full info bellman operator}`):
`(T_N^\star Q)(s, a) = c(s, a) + (γ / N) ∑ i, min_{a'} Q(f⋆(s, a) + ε^{(i)}, a')`. -/
noncomputable def fullInfoBellmanOp (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (Q : (S × A) →ᵇ ℝ) : (S × A) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : S × A ↦
      c p + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue Q ⟨fStar p + eps i, hmem p.1 p.2 i⟩))
    (by
      have h1 := (actionInfValue Q).continuous
      have h3 := c.continuous
      fun_prop)
    (‖c‖ + |γ| * ‖Q‖)
    fun p ↦ by
      have havg : |(N : ℝ)⁻¹ * ∑ i : Fin N,
          actionInfValue Q ⟨fStar p + eps i, hmem p.1 p.2 i⟩| ≤ ‖Q‖ :=
        abs_inv_nat_sum_le _ (norm_nonneg Q) fun i ↦
          ((actionInfValue Q).norm_coe_le_norm _).trans (norm_actionInfValue_le Q)
      calc
        ‖c p + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
            actionInfValue Q ⟨fStar p + eps i, hmem p.1 p.2 i⟩)‖
            ≤ ‖c p‖ + ‖γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
                actionInfValue Q ⟨fStar p + eps i, hmem p.1 p.2 i⟩)‖ :=
              norm_add_le _ _
        _ ≤ ‖c‖ + |γ| * ‖Q‖ := by
            rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact add_le_add (c.norm_coe_le_norm p)
              (mul_le_mul_of_nonneg_left havg (abs_nonneg γ))

/-- Pointwise finite-sum evaluation of `Papers.«arxiv-2604.01378».fullInfoBellmanOp`. -/
@[simp, grind =]
theorem fullInfoBellmanOp_apply (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (Q : (S × A) →ᵇ ℝ) (s : S) (a : A) :
    fullInfoBellmanOp S c γ fStar hfStar eps hmem Q (s, a) =
      c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue Q ⟨fStar (s, a) + eps i, hmem s a i⟩) :=
  rfl

/-- Integral representation of `Papers.«arxiv-2604.01378».fullInfoBellmanOp` against
`Papers.«arxiv-2604.01378».fullInfoTransitionKernel`. -/
theorem fullInfoBellmanOp_eq_integral [MeasurableSpace E] [MeasurableSingletonClass S]
    (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (Q : (S × A) →ᵇ ℝ) (s : S) (a : A) :
    fullInfoBellmanOp S c γ fStar hfStar eps hmem Q (s, a) =
      c (s, a) + γ * ∫ s', actionInfValue Q s' ∂
        (fullInfoTransitionKernel S fStar eps hmem (s, a)) := by
  rw [fullInfoBellmanOp_apply, fullInfoTransitionKernel_def,
    MeasureTheory.integral_uniformProbMeasure
      (fun i : Fin N ↦ (⟨fStar (s, a) + eps i, hmem s a i⟩ : S))
      (actionInfValue Q)]
  simp [smul_eq_mul]

end FullInfoBellmanOperator

section BellmanBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Because `f⋆(s, a) + ε^{(i)} ∈ S`, `fullInfoBellmanOp` coincides with `residualsBellmanOp`
evaluated at `(f⋆, ε)`. -/
theorem fullInfoBellmanOp_eq_residualsBellmanOp (c : (S × A) →ᵇ ℝ) (γ : ℝ)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (Q : (S × A) →ᵇ ℝ) :
    fullInfoBellmanOp S c γ fStar hfStar eps hmem Q =
      residualsBellmanOp S hSne hScomp hSconv c γ fStar hfStar eps Q := by
  ext ⟨s, a⟩
  rw [fullInfoBellmanOp_apply S, residualsBellmanOp_apply S]
  refine congrArg (fun x : ℝ ↦ c (s, a) + γ * ((N : ℝ)⁻¹ * x)) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe := stateProj_coe S hSne hScomp hSconv (⟨fStar (s, a) + eps i, hmem s a i⟩ : S)
  exact congrArg (actionInfValue Q) hcoe.symm

end BellmanBridge

/-! ### 3. Contraction mappings and unique fixed points -/

section Contractions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Supremum-norm Lipschitz bound for `Papers.«arxiv-2604.01378».residualsBellmanOp`
(`\label{thm:contraction}`): `‖T̂_N Q₁ - T̂_N Q₂‖ ≤ γ * ‖Q₁ - Q₂‖` for `0 ≤ γ`. -/
theorem norm_residualsBellmanOp_sub_le (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E)
    (Q₁ Q₂ : (S × A) →ᵇ ℝ) :
    ‖residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat Q₁ -
        residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat Q₂‖ ≤
      γ * ‖Q₁ - Q₂‖ := by
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hγ0 (norm_nonneg (Q₁ - Q₂)))]
  intro ⟨s, a⟩
  rw [FunLike.coe_sub, Pi.sub_apply, residualsBellmanOp_apply, residualsBellmanOp_apply]
  have hsub :
      (c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue Q₁ (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)))) -
      (c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue Q₂ (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)))) =
      γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (actionInfValue Q₁ (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)) -
         actionInfValue Q₂ (stateProj S hSne hScomp hSconv (fHat (s, a) + epsHat i)))) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  exact abs_inv_nat_sum_le _ (norm_nonneg (Q₁ - Q₂)) fun i ↦
    abs_actionInfValue_sub_le_norm Q₁ Q₂ _

/-- For `0 ≤ γ < 1`, the residuals-based Bellman optimality operator `T̂_N` is a `γ`-contraction on
`(S × A) →ᵇ ℝ` (`\label{thm:contraction}`). -/
theorem contractingWith_residualsBellmanOp (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E) :
    ContractingWith γ.toNNReal
      (residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat) := by
  refine ⟨Real.toNNReal_lt_one.mpr hγ1, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ0]
  exact norm_residualsBellmanOp_sub_le S hSne hScomp hSconv c hγ0 fHat hfHat epsHat Q₁ Q₂

/-- Unique Banach fixed point `Q̂_N` of the residuals-based Bellman optimality operator `T̂_N`. -/
noncomputable def residualsQ (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E) :
    (S × A) →ᵇ ℝ :=
  (contractingWith_residualsBellmanOp S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat).fixedPoint
    (residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat)

/-- Residuals-based state value function `V̂_N(s) = min_{a ∈ A} Q̂_N(s, a)`. -/
noncomputable def residualsV (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E) : S →ᵇ ℝ :=
  actionInfValue (residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat)

/-- Fixed-point equation `T̂_N Q̂_N = Q̂_N`. -/
theorem residualsBellmanOp_residualsQ (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E) :
    residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat
        (residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat) =
      residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat :=
  (contractingWith_residualsBellmanOp S hSne hScomp hSconv c hγ0 hγ1
    fHat hfHat epsHat).fixedPoint_isFixedPt

/-- Uniqueness of `Papers.«arxiv-2604.01378».residualsQ`. -/
theorem eq_residualsQ_of_isFixedPt (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fHat : S × A → E) (hfHat : Continuous fHat) {N : ℕ} (epsHat : Fin N → E)
    {Q : (S × A) →ᵇ ℝ}
    (hQ : residualsBellmanOp S hSne hScomp hSconv c γ fHat hfHat epsHat Q = Q) :
    Q = residualsQ S hSne hScomp hSconv c hγ0 hγ1 fHat hfHat epsHat :=
  (contractingWith_residualsBellmanOp S hSne hScomp hSconv c hγ0 hγ1
    fHat hfHat epsHat).fixedPoint_unique hQ

end Contractions

section FullInfoContractions

variable {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
  (S : Set E) {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Supremum-norm Lipschitz bound for `Papers.«arxiv-2604.01378».fullInfoBellmanOp`
(`\label{thm:contraction}`): `‖T_N^\star Q₁ - T_N^\star Q₂‖ ≤ γ * ‖Q₁ - Q₂‖` for `0 ≤ γ`. -/
theorem norm_fullInfoBellmanOp_sub_le (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (Q₁ Q₂ : (S × A) →ᵇ ℝ) :
    ‖fullInfoBellmanOp S c γ fStar hfStar eps hmem Q₁ -
        fullInfoBellmanOp S c γ fStar hfStar eps hmem Q₂‖ ≤
      γ * ‖Q₁ - Q₂‖ := by
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hγ0 (norm_nonneg (Q₁ - Q₂)))]
  intro ⟨s, a⟩
  rw [FunLike.coe_sub, Pi.sub_apply, fullInfoBellmanOp_apply, fullInfoBellmanOp_apply]
  have hsub :
      (c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue Q₁ ⟨fStar (s, a) + eps i, hmem s a i⟩)) -
      (c (s, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        actionInfValue Q₂ ⟨fStar (s, a) + eps i, hmem s a i⟩)) =
      γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (actionInfValue Q₁ ⟨fStar (s, a) + eps i, hmem s a i⟩ -
         actionInfValue Q₂ ⟨fStar (s, a) + eps i, hmem s a i⟩)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  exact abs_inv_nat_sum_le _ (norm_nonneg (Q₁ - Q₂)) fun i ↦
    abs_actionInfValue_sub_le_norm Q₁ Q₂ _

/-- For `0 ≤ γ < 1`, the full-information Bellman optimality operator `T_N^\star` is a
`γ`-contraction on `(S × A) →ᵇ ℝ` (`\label{thm:contraction}`). -/
theorem contractingWith_fullInfoBellmanOp (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S) :
    ContractingWith γ.toNNReal (fullInfoBellmanOp S c γ fStar hfStar eps hmem) := by
  refine ⟨Real.toNNReal_lt_one.mpr hγ1, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ0]
  exact norm_fullInfoBellmanOp_sub_le S c hγ0 fStar hfStar eps hmem Q₁ Q₂

/-- Unique Banach fixed point `Q_N^\star` of the full-information Bellman optimality operator
`T_N^\star`. -/
noncomputable def fullInfoQ (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S) :
    (S × A) →ᵇ ℝ :=
  (contractingWith_fullInfoBellmanOp S c hγ0 hγ1 fStar hfStar eps hmem).fixedPoint
    (fullInfoBellmanOp S c γ fStar hfStar eps hmem)

/-- Full-information state value function `V_N^\star(s) = min_{a ∈ A} Q_N^\star(s, a)`. -/
noncomputable def fullInfoV (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S) : S →ᵇ ℝ :=
  actionInfValue (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem)

/-- Fixed-point equation `T_N^\star Q_N^\star = Q_N^\star`. -/
theorem fullInfoBellmanOp_fullInfoQ (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S) :
    fullInfoBellmanOp S c γ fStar hfStar eps hmem
        (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem) =
      fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem :=
  (contractingWith_fullInfoBellmanOp S c hγ0 hγ1 fStar hfStar eps hmem).fixedPoint_isFixedPt

/-- Uniqueness of `Papers.«arxiv-2604.01378».fullInfoQ`. -/
theorem eq_fullInfoQ_of_isFixedPt (c : (S × A) →ᵇ ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (fStar : S × A → E) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    {Q : (S × A) →ᵇ ℝ}
    (hQ : fullInfoBellmanOp S c γ fStar hfStar eps hmem Q = Q) :
    Q = fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem :=
  (contractingWith_fullInfoBellmanOp S c hγ0 hγ1 fStar hfStar eps hmem).fixedPoint_unique hQ

end FullInfoContractions

/-! ### 4. Uniform state-Lipschitz continuity of $Q_N^\star$ and $Q^\star$ -/

section LipschitzFixedPoints

variable {E : Type*} [NormedAddCommGroup E] (S : Set E) {A : Type*} [TopologicalSpace A]

private lemma isClosed_setOf_isUnifStateLipQ (L : ℝ) :
    IsClosed {Q : (S × A) →ᵇ ℝ | IsUnifStateLipQ S Q L} := by
  have heq : {Q : (S × A) →ᵇ ℝ | IsUnifStateLipQ S Q L} =
      ⋂ (s₁ : S) (s₂ : S) (a : A),
        {Q : (S × A) →ᵇ ℝ | |Q (s₁, a) - Q (s₂, a)| ≤ L * ‖(s₁ : E) - s₂‖} := by
    ext Q
    simp only [mem_ofPred_eq, mem_iInter, isUnifStateLipQ_iff]
  rw [heq]
  refine isClosed_iInter fun s₁ ↦ isClosed_iInter fun s₂ ↦ isClosed_iInter fun a ↦ ?_
  have hcont : Continuous (fun Q : (S × A) →ᵇ ℝ ↦ |Q (s₁, a) - Q (s₂, a)|) := by
    fun_prop
  exact isClosed_Iic.preimage hcont

private lemma isUnifStateLipQ_zero {L : ℝ} (hL : 0 ≤ L) :
    IsUnifStateLipQ S (0 : (S × A) →ᵇ ℝ) L := fun s₁ s₂ _ ↦ by
  simpa only [FunLike.coe_zero, Pi.zero_apply, sub_zero, abs_zero] using
    mul_nonneg hL (norm_nonneg ((s₁ : E) - s₂))

private lemma isUnifStateLipQ_fixedPoint_of_mapsTo {T : ((S × A) →ᵇ ℝ) → ((S × A) →ᵇ ℝ)}
    {K : ℝ≥0} (hT : ContractingWith K T) {L : ℝ} (hL : 0 ≤ L)
    (hmaps : ∀ Q : (S × A) →ᵇ ℝ, IsUnifStateLipQ S Q L → IsUnifStateLipQ S (T Q) L) :
    IsUnifStateLipQ S (hT.fixedPoint T) L := by
  have hiter : ∀ k : ℕ, IsUnifStateLipQ S (T^[k] 0) L := fun k ↦ by
    induction k with
    | zero => exact isUnifStateLipQ_zero S hL
    | succ k ih => exact Function.iterate_succ_apply' T k 0 ▸ hmaps (T^[k] 0) ih
  exact (isClosed_setOf_isUnifStateLipQ S L).mem_of_tendsto
    (hT.tendsto_iterate_fixedPoint 0) (Eventually.of_forall hiter)

end LipschitzFixedPoints

section FullInfoLipschitz

variable {E : Type*} [NormedAddCommGroup E] (S : Set E) {A : Type*}
  [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Uniform state-Lipschitz continuity of the full-information fixed point `Q_N^\star`
(`\label{prop:QNs_lip}`): under Assumptions 1 and 2 with `γ * L_f < 1`,
`|Q_N^\star(s₁, a) - Q_N^\star(s₂, a)| ≤ (L_c / (1 - γ * L_f)) * ‖s₁ - s₂‖`. -/
theorem isUnifStateLipQ_fullInfoQ (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S) :
    IsUnifStateLipQ S (fullInfoQ S c hγ0 hγ1 fStar hfStar eps hmem) (Lc / (1 - γ * Lf)) := by
  by_cases hsub : Subsingleton S
  · intro s₁ s₂ a
    obtain rfl : s₁ = s₂ := Subsingleton.elim s₁ s₂
    simp
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨s₀, s₀', hs₀⟩ := exists_pair_ne S
    have hnorm_pos : 0 < ‖(s₀ : E) - s₀'‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hs₀))
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hLc0 : 0 ≤ Lc := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hCost s₀ s₀' a₀)) hnorm_pos
    have hLf0 : 0 ≤ Lf := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hMap s₀ s₀' a₀)) hnorm_pos
    have hden_pos : 0 < 1 - γ * Lf := sub_pos.mpr hγLf
    let L : ℝ := Lc / (1 - γ * Lf)
    have hL0 : 0 ≤ L := div_nonneg hLc0 hden_pos.le
    refine isUnifStateLipQ_fixedPoint_of_mapsTo S
      (contractingWith_fullInfoBellmanOp S c hγ0 hγ1 fStar hfStar eps hmem) hL0 fun Q hQ ↦ ?_
    intro s₁ s₂ a
    rw [fullInfoBellmanOp_apply, fullInfoBellmanOp_apply]
    have hdiff :
        (c (s₁, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          actionInfValue Q ⟨fStar (s₁, a) + eps i, hmem s₁ a i⟩)) -
        (c (s₂, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          actionInfValue Q ⟨fStar (s₂, a) + eps i, hmem s₂ a i⟩)) =
        (c (s₁, a) - c (s₂, a)) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          (actionInfValue Q ⟨fStar (s₁, a) + eps i, hmem s₁ a i⟩ -
           actionInfValue Q ⟨fStar (s₂, a) + eps i, hmem s₂ a i⟩)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hterm_bd : ∀ i : Fin N,
        |actionInfValue Q ⟨fStar (s₁, a) + eps i, hmem s₁ a i⟩ -
         actionInfValue Q ⟨fStar (s₂, a) + eps i, hmem s₂ a i⟩| ≤
          L * (Lf * ‖(s₁ : E) - s₂‖) := fun i ↦ by
      have hV := abs_actionInfValue_sub_state_le S hQ
        ⟨fStar (s₁, a) + eps i, hmem s₁ a i⟩ ⟨fStar (s₂, a) + eps i, hmem s₂ a i⟩
      have hsub_eps : (fStar (s₁, a) + eps i) - (fStar (s₂, a) + eps i) =
          fStar (s₁, a) - fStar (s₂, a) := by abel
      rw [hsub_eps] at hV
      exact hV.trans (mul_le_mul_of_nonneg_left (hMap s₁ s₂ a) hL0)
    have havg : |(N : ℝ)⁻¹ * ∑ i : Fin N,
        (actionInfValue Q ⟨fStar (s₁, a) + eps i, hmem s₁ a i⟩ -
         actionInfValue Q ⟨fStar (s₂, a) + eps i, hmem s₂ a i⟩)| ≤
        L * (Lf * ‖(s₁ : E) - s₂‖) :=
      abs_inv_nat_sum_le _ (mul_nonneg hL0 (mul_nonneg hLf0 (norm_nonneg _))) hterm_bd
    have hrec : Lc + γ * (L * Lf) = L := by
      dsimp only [L]
      field_simp [hden_pos.ne']
      ring
    calc
      |(c (s₁, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          actionInfValue Q ⟨fStar (s₁, a) + eps i, hmem s₁ a i⟩)) -
       (c (s₂, a) + γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          actionInfValue Q ⟨fStar (s₂, a) + eps i, hmem s₂ a i⟩))|
          ≤ |c (s₁, a) - c (s₂, a)| +
            |γ * ((N : ℝ)⁻¹ * ∑ i : Fin N,
              (actionInfValue Q ⟨fStar (s₁, a) + eps i, hmem s₁ a i⟩ -
               actionInfValue Q ⟨fStar (s₂, a) + eps i, hmem s₂ a i⟩))| := by
            rw [hdiff]
            exact abs_add_le _ _
      _ ≤ Lc * ‖(s₁ : E) - s₂‖ + γ * (L * (Lf * ‖(s₁ : E) - s₂‖)) := by
            rw [abs_mul, abs_of_nonneg hγ0]
            exact add_le_add (hCost s₁ s₂ a) (mul_le_mul_of_nonneg_left havg hγ0)
      _ = (Lc + γ * (L * Lf)) * ‖(s₁ : E) - s₂‖ := by ring
      _ = L * ‖(s₁ : E) - s₂‖ := by rw [hrec]

/-- Uniform Lipschitz continuity of the full-information state value function `V_N^\star`
(`\label{prop:QNs_lip}`). -/
theorem abs_fullInfoV_sub_le (c : (S × A) →ᵇ ℝ) {γ Lc Lf : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hCost : IsUnifStateLipCost S c Lc) {fStar : S × A → E} (hMap : IsUnifStateLipMap S fStar Lf)
    (hγLf : γ * Lf < 1) (hfStar : Continuous fStar) {N : ℕ} (eps : Fin N → E)
    (hmem : ∀ (s : S) (a : A) (i : Fin N), fStar (s, a) + eps i ∈ S)
    (s₁ s₂ : S) :
    |fullInfoV S c hγ0 hγ1 fStar hfStar eps hmem s₁ -
      fullInfoV S c hγ0 hγ1 fStar hfStar eps hmem s₂| ≤
      (Lc / (1 - γ * Lf)) * ‖(s₁ : E) - s₂‖ :=
  abs_actionInfValue_sub_state_le S
    (isUnifStateLipQ_fullInfoQ S c hγ0 hγ1 hCost hMap hγLf hfStar eps hmem) s₁ s₂

end FullInfoLipschitz

section WassersteinKernelLipschitz

/-- Uniform 1-Wasserstein Lipschitz continuity of the transition kernel `P(· | s, a)` in `s`
over `a ∈ A` (`\label{ass:P1}`): `0 ≤ L_p` and
`W_1(P(· | s₁, a), P(· | s₂, a)) ≤ L_p * ‖s₁ - s₂‖` for all `s₁, s₂ ∈ S` and `a ∈ A`. -/
def IsUnifWassersteinLipKernel {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (S : Set E) {A : Type*} (P : S × A → Measure E) (Lp : ℝ) : Prop :=
  0 ≤ Lp ∧ ∀ s₁ s₂ : S, ∀ a : A,
    TauCeti.wassersteinEDist 1 (P (s₁, a)) (P (s₂, a)) ≤
      ENNReal.ofReal (Lp * ‖(s₁ : E) - s₂‖)

/-- Definitional unfolding of `Papers.«arxiv-2604.01378».IsUnifWassersteinLipKernel`. -/
theorem isUnifWassersteinLipKernel_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (S : Set E) {A : Type*} (P : S × A → Measure E) (Lp : ℝ) :
    IsUnifWassersteinLipKernel S P Lp =
      (0 ≤ Lp ∧ ∀ s₁ s₂ : S, ∀ a : A,
        TauCeti.wassersteinEDist 1 (P (s₁, a)) (P (s₂, a)) ≤
          ENNReal.ofReal (Lp * ‖(s₁ : E) - s₂‖)) := rfl

/-- Characterization of `Papers.«arxiv-2604.01378».IsUnifWassersteinLipKernel`. -/
@[simp, grind =]
theorem isUnifWassersteinLipKernel_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {S : Set E} {A : Type*} {P : S × A → Measure E} {Lp : ℝ} :
    IsUnifWassersteinLipKernel S P Lp ↔
      0 ≤ Lp ∧ ∀ s₁ s₂ : S, ∀ a : A,
        TauCeti.wassersteinEDist 1 (P (s₁, a)) (P (s₂, a)) ≤
          ENNReal.ofReal (Lp * ‖(s₁ : E) - s₂‖) := Iff.rfl

/-- An additive-noise transition kernel `P(s, a) = P_ε.map (f⋆(s, a) + ·)` with `L_f`-Lipschitz
drift `f⋆` (`0 ≤ L_f`) satisfies `Papers.«arxiv-2604.01378».IsUnifWassersteinLipKernel` with
constant `L_f`. -/
theorem isUnifWassersteinLipKernel_additiveNoise {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (S : Set E) {A : Type*} (fStar : S × A → E) (P_eps : Measure E)
    [IsProbabilityMeasure P_eps] {Lf : ℝ} (hLf0 : 0 ≤ Lf)
    (hMap : IsUnifStateLipMap S fStar Lf) :
    IsUnifWassersteinLipKernel S
      (fun p : S × A ↦ P_eps.map (fun eps : E ↦ fStar p + eps)) Lf := by
  refine ⟨hLf0, fun s₁ s₂ a ↦ ?_⟩
  let g₁ : E → E := fun eps ↦ fStar (s₁, a) + eps
  let g₂ : E → E := fun eps ↦ fStar (s₂, a) + eps
  have hg₁ : Measurable g₁ := (continuous_const.add continuous_id).measurable
  have hg₂ : Measurable g₂ := (continuous_const.add continuous_id).measurable
  let π : Measure (E × E) := P_eps.map (fun eps ↦ (g₁ eps, g₂ eps))
  have hπ : TauCeti.IsCoupling π (P_eps.map g₁) (P_eps.map g₂) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hg₁.aemeasurable hg₂.aemeasurable rfl rfl
  have hw := TauCeti.wassersteinEDist_le hπ 1
  have hae : AEStronglyMeasurable (fun z : E × E ↦ edist z.1 z.2) π :=
    measurable_edist.aestronglyMeasurable
  have heq : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 1 π =
      ‖fStar (s₁, a) - fStar (s₂, a)‖ₑ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hae]
    simp only [eNorm_eq_self]
    rw [lintegral_map measurable_edist (hg₁.prodMk hg₂)]
    have hconst : (fun eps : E ↦ edist (g₁ eps) (g₂ eps)) =
        fun _ ↦ ‖fStar (s₁, a) - fStar (s₂, a)‖ₑ := by
      funext eps
      simp [g₁, g₂, eDist_eq_eNorm_sub]
    rw [hconst, lintegral_const, measure_univ, mul_one]
  rw [heq] at hw
  refine hw.trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hMap s₁ s₂ a)

/-- Continuity of `p ↦ ∫ z, u z ∂(P p)` for an additive-noise kernel
`P(s, a) = P_ε.map (f⋆(s, a) + ·)` whenever `f⋆` is continuous and `P_ε` is a finite measure. -/
theorem continuous_integral_additiveNoise {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {S A : Type*} [TopologicalSpace S] [TopologicalSpace A]
    (fStar : S × A → E) (hfStar : Continuous fStar) (P_eps : Measure E) [IsFiniteMeasure P_eps]
    (u : E →ᵇ ℝ) :
    Continuous (fun p : S × A ↦ ∫ z, u z ∂(P_eps.map (fun eps : E ↦ fStar p + eps))) := by
  have heq : (fun p : S × A ↦ ∫ z, u z ∂(P_eps.map (fun eps : E ↦ fStar p + eps))) =
      (fun y : E ↦ ∫ eps, u (y + eps) ∂P_eps) ∘ fStar := by
    funext p
    exact integral_map (continuous_const.add continuous_id).aemeasurable
      u.continuous.aestronglyMeasurable
  rw [heq]
  refine Continuous.comp ?_ hfStar
  refine continuous_of_dominated
    (fun y ↦ (u.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all P_eps fun eps ↦ u.norm_coe_le_norm _)
    (integrable_const _)
    (ae_of_all P_eps fun eps ↦ u.continuous.comp (continuous_id.add continuous_const))

/-- Kantorovich–Rubinstein expectation Lipschitz bound for bounded Lipschitz test functions under
`Papers.«arxiv-2604.01378».IsUnifWassersteinLipKernel`. -/
theorem abs_integral_sub_integral_le_of_isUnifWassersteinLipKernel {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} {A : Type*} {P : S × A → Measure E} [∀ p, IsProbabilityMeasure (P p)]
    {Lp : ℝ} (hKer : IsUnifWassersteinLipKernel S P Lp)
    {V : E →ᵇ ℝ} {L : ℝ} (hL : 0 ≤ L) (hV : LipschitzWith L.toNNReal V)
    (s₁ s₂ : S) (a : A) :
    |∫ z, V z ∂(P (s₁, a)) - ∫ z, V z ∂(P (s₂, a))| ≤ L * Lp * ‖(s₁ : E) - s₂‖ := by
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · have hV0 : LipschitzWith 0 V := by simpa using hV
    have hconst : ∀ z : E, V z = V 0 := fun z ↦ by
      simpa [edist_eq_zero] using hV0 z 0
    simp only [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero, zero_mul]
    rfl
  · let g : E → ℝ := fun z ↦ L⁻¹ * V z
    have hg : LipschitzWith 1 g := by
      refine LipschitzWith.of_le_add fun z₁ z₂ ↦ ?_
      have hdist := hV.dist_le_mul z₁ z₂
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL] at hdist
      have hsub : g z₁ - g z₂ = L⁻¹ * (V z₁ - V z₂) := by dsimp [g]; ring
      have hle : L⁻¹ * (V z₁ - V z₂) ≤ L⁻¹ * (L * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdist) (inv_nonneg.mpr hL)
      rw [← hsub, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul] at hle
      rw [dist_eq_norm]
      linarith
    have hg_cont : Continuous g := continuous_const.mul V.continuous
    have hg_bdd : ∀ z : E, ‖g z‖ ≤ L⁻¹ * ‖V‖ := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL)]
      exact mul_le_mul_of_nonneg_left (V.norm_coe_le_norm z) (inv_nonneg.mpr hL)
    have hint : ∀ p : S × A, Integrable g (P p) := fun p ↦
      Integrable.of_bound hg_cont.aestronglyMeasurable (L⁻¹ * ‖V‖) (ae_of_all _ hg_bdd)
    have hdir : ∀ x y : S,
        ∫ z, g z ∂(P (x, a)) - ∫ z, g z ∂(P (y, a)) ≤ Lp * ‖(x : E) - y‖ :=
      fun x y ↦ by
        have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
          hg (hint (x, a)) (hint (y, a))
        have hw := hkr.trans (hKer.2 x y a)
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKer.1 (norm_nonneg _))).mp hw
    have habs : |∫ z, g z ∂(P (s₁, a)) - ∫ z, g z ∂(P (s₂, a))| ≤ Lp * ‖(s₁ : E) - s₂‖ := by
      refine abs_sub_le_iff.mpr ⟨hdir s₁ s₂, ?_⟩
      simpa only [norm_sub_rev] using hdir s₂ s₁
    have hpul : ∫ z, V z ∂(P (s₁, a)) - ∫ z, V z ∂(P (s₂, a)) =
        L * (∫ z, g z ∂(P (s₁, a)) - ∫ z, g z ∂(P (s₂, a))) := by
      have h1 : ∫ z, g z ∂(P (s₁, a)) = L⁻¹ * ∫ z, V z ∂(P (s₁, a)) :=
        integral_const_mul L⁻¹ _
      have h2 : ∫ z, g z ∂(P (s₂, a)) = L⁻¹ * ∫ z, V z ∂(P (s₂, a)) :=
        integral_const_mul L⁻¹ _
      rw [h1, h2]
      field_simp [hLpos.ne']
    rw [hpul, abs_mul, abs_of_nonneg hL]
    calc
      L * |∫ z, g z ∂(P (s₁, a)) - ∫ z, g z ∂(P (s₂, a))|
          ≤ L * (Lp * ‖(s₁ : E) - s₂‖) := mul_le_mul_of_nonneg_left habs hL
      _ = L * Lp * ‖(s₁ : E) - s₂‖ := by ring

end WassersteinKernelLipschitz

section TrueQLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (S : Set E) (hSne : S.Nonempty) (hScomp : IsComplete S) (hSconv : Convex ℝ S)
  {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]

/-- Uniform state-Lipschitz continuity of the true fixed point `Q^\star`
(`\label{prop: Q lip continuous}`): under Assumptions 1 and 3 with `γ * L_p < 1`,
`|Q^\star(s₁, a) - Q^\star(s₂, a)| ≤ (L_c / (1 - γ * L_p)) * ‖s₁ - s₂‖`. -/
theorem isUnifStateLipQ_trueQ (c : (S × A) →ᵇ ℝ) {γ Lc Lp : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hCost : IsUnifStateLipCost S c Lc)
    (hKer : IsUnifWassersteinLipKernel S P Lp)
    (hγLp : γ * Lp < 1) :
    IsUnifStateLipQ S (trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont) (Lc / (1 - γ * Lp)) := by
  by_cases hsub : Subsingleton S
  · intro s₁ s₂ a
    obtain rfl : s₁ = s₂ := Subsingleton.elim s₁ s₂
    simp
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨s₀, s₀', hs₀⟩ := exists_pair_ne S
    have hnorm_pos : 0 < ‖(s₀ : E) - s₀'‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hs₀))
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hLc0 : 0 ≤ Lc := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hCost s₀ s₀' a₀)) hnorm_pos
    have hden_pos : 0 < 1 - γ * Lp := sub_pos.mpr hγLp
    let L : ℝ := Lc / (1 - γ * Lp)
    have hL0 : 0 ≤ L := div_nonneg hLc0 hden_pos.le
    refine isUnifStateLipQ_fixedPoint_of_mapsTo S
      (contractingWith_trueBellmanOp S hSne hScomp hSconv c hγ0 hγ1 P hPcont) hL0 fun Q hQ ↦ ?_
    intro s₁ s₂ a
    rw [trueBellmanOp_apply, trueBellmanOp_apply]
    let VExt : E →ᵇ ℝ := extendValue S hSne hScomp hSconv (actionInfValue Q)
    have hVExt : LipschitzWith L.toNNReal VExt :=
      lipschitzWith_extendValue S hSne hScomp hSconv hL0 (abs_actionInfValue_sub_state_le S hQ)
    have hint_diff : |∫ z, VExt z ∂(P (s₁, a)) - ∫ z, VExt z ∂(P (s₂, a))| ≤
        L * Lp * ‖(s₁ : E) - s₂‖ :=
      abs_integral_sub_integral_le_of_isUnifWassersteinLipKernel hKer hL0 hVExt s₁ s₂ a
    have hdiff :
        (c (s₁, a) + γ * ∫ z, VExt z ∂(P (s₁, a))) -
        (c (s₂, a) + γ * ∫ z, VExt z ∂(P (s₂, a))) =
        (c (s₁, a) - c (s₂, a)) +
          γ * (∫ z, VExt z ∂(P (s₁, a)) - ∫ z, VExt z ∂(P (s₂, a))) := by
      ring
    have hrec : Lc + γ * (L * Lp) = L := by
      dsimp only [L]
      field_simp [hden_pos.ne']
      ring
    calc
      |(c (s₁, a) + γ * ∫ z, VExt z ∂(P (s₁, a))) -
       (c (s₂, a) + γ * ∫ z, VExt z ∂(P (s₂, a)))|
          ≤ |c (s₁, a) - c (s₂, a)| +
            |γ * (∫ z, VExt z ∂(P (s₁, a)) - ∫ z, VExt z ∂(P (s₂, a)))| := by
            rw [hdiff]
            exact abs_add_le _ _
      _ ≤ Lc * ‖(s₁ : E) - s₂‖ + γ * (L * Lp * ‖(s₁ : E) - s₂‖) := by
            rw [abs_mul, abs_of_nonneg hγ0]
            exact add_le_add (hCost s₁ s₂ a) (mul_le_mul_of_nonneg_left hint_diff hγ0)
      _ = (Lc + γ * (L * Lp)) * ‖(s₁ : E) - s₂‖ := by ring
      _ = L * ‖(s₁ : E) - s₂‖ := by rw [hrec]

/-- Uniform Lipschitz continuity of the true optimal value function `V^\star`
(`\label{prop: Q lip continuous}`). -/
theorem abs_trueV_sub_le (c : (S × A) →ᵇ ℝ) {γ Lc Lp : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (P : S × A → Measure E) [∀ p, IsProbabilityMeasure (P p)]
    (hPcont : ∀ u : E →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ z, u z ∂(P p)))
    (hCost : IsUnifStateLipCost S c Lc)
    (hKer : IsUnifWassersteinLipKernel S P Lp)
    (hγLp : γ * Lp < 1) (s₁ s₂ : S) :
    |trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s₁ -
      trueV S hSne hScomp hSconv c hγ0 hγ1 P hPcont s₂| ≤
      (Lc / (1 - γ * Lp)) * ‖(s₁ : E) - s₂‖ :=
  abs_actionInfValue_sub_state_le S
    (isUnifStateLipQ_trueQ S hSne hScomp hSconv c hγ0 hγ1 P hPcont hCost hKer hγLp) s₁ s₂

end TrueQLipschitz

end Papers.arxiv_2604_01378
