module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Alp Biyikoglu, R. Srikant,
   "Non-Ergodic Markovian Mirror Descent with Unbounded Noise", arXiv:2610.34433,
   https://arxiv.org/abs/2610.34433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34433.CountableChains
public import Papers.arxiv_2610_34433.Convergence
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Countable-State Poisson Equation, Cross-Moment Bounds, and Period-2 Witness

Formalizes Sections 6.6–6.8 and Appendix C (lines 627–680, 917–1025) of `arXiv:2610.34433`,
together with a countably infinite period-2 witness via `reflectedNatWalk` satisfying
Assumptions 3.1–3.5 and instantiating Corollary 4.2(ii) under standard Lean axioms.

## Source correspondence

- Assumption 6.6 (lines 629–633): `IsSqrtLyapunovSubgradBounded`
- Theorem 6.7 (lines 635–658, 917–978, eqs. 929–930): `countablePoissonPotential`,
  `countablePoissonBoundB₁` (`countablePoissonBoundB₁_def`), `countablePoissonBoundB₂`
  (`countablePoissonBoundB₂_def`), `isPoissonRegular_countable`,
  `exists_isPoissonRegular_countable`
- Theorem 6.8 (lines 660–680, 980–1025, eqs. 982–985): `countableCrossBoundC₁`..`C₄`
  (`countableCrossBoundC₁_def`, `countableCrossBoundC₂_def`, `countableCrossBoundC₃_def`,
  `countableCrossBoundC₄_def`), `hasCrossMomentBounds_countable`,
  `countable_assumptions_3_4_3_5`, `exists_countable_assumptions_3_4_3_5`
- Countably infinite period-2 witness: `reflectedNatWalk_period_eq_two`,
  `reflectedNatWalk_period2_mmd_witness`
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Gradient

namespace Papers.arxiv_2610_34433

/-! ### Section 6.6: Assumption 6.6 and explicit Poisson / cross-moment bounds -/

section Bounds

/-- Assumption 6.6 (lines 629–633): square-root Lyapunov upper bounds on the state-dependent
subgradient norm and Lipschitz coefficient `A₁, A₂ ≤ Dᵢ √W`. -/
structure IsSqrtLyapunovSubgradBounded {X : Type*} (W A₁ A₂ : X → ℝ) (D₁ D₂ : ℝ) : Prop where
  pos_D₁ : 0 < D₁
  pos_D₂ : 0 < D₂
  bound_A₁ : ∀ x, A₁ x ≤ D₁ * Real.sqrt (W x)
  bound_A₂ : ∀ x, A₂ x ≤ D₂ * Real.sqrt (W x)

theorem IsSqrtLyapunovSubgradBounded.nonneg_D₁ {X : Type*} {W A₁ A₂ : X → ℝ} {D₁ D₂ : ℝ}
    (h : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂) : 0 ≤ D₁ := h.pos_D₁.le

theorem IsSqrtLyapunovSubgradBounded.nonneg_D₂ {X : Type*} {W A₁ A₂ : X → ℝ} {D₁ D₂ : ℝ}
    (h : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂) : 0 ≤ D₂ := h.pos_D₂.le

/-- Hitting-time Poisson potential `V_θ(x) = κ.hittingPoissonSolution z (g θ) x`. -/
@[expose] noncomputable def countablePoissonPotential {n : ℕ} {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (z : X)
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) (x : X) : EuclideanSpace ℝ (Fin n) :=
  κ.hittingPoissonSolution z (g θ) x

theorem countablePoissonPotential_def {n : ℕ} {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (z : X)
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)) :
    countablePoissonPotential κ z g = fun θ x ↦ κ.hittingPoissonSolution z (g θ) x := rfl

@[simp]
theorem countablePoissonPotential_apply {n : ℕ} {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (z : X)
    (g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) (x : X) :
    countablePoissonPotential κ z g θ x = κ.hittingPoissonSolution z (g θ) x := rfl

/-- Explicit state-dependent dual-norm bound `B₁(x)` for Theorem 6.7 (eq. 929). -/
@[expose] noncomputable def countablePoissonBoundB₁ {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ)
    (z x : X) : ℝ :=
  D₁ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
    (Real.sqrt (W x) + Real.sqrt K * L - 1)) / (1 - Real.sqrt lam) ^ 2

theorem countablePoissonBoundB₁_def {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ) (z : X) :
    countablePoissonBoundB₁ W lam K D₁ L z = fun x ↦
      D₁ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (Real.sqrt (W x) + Real.sqrt K * L - 1)) / (1 - Real.sqrt lam) ^ 2 := rfl

@[simp]
theorem countablePoissonBoundB₁_apply {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ) (z x : X) :
    countablePoissonBoundB₁ W lam K D₁ L z x =
      D₁ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (Real.sqrt (W x) + Real.sqrt K * L - 1)) / (1 - Real.sqrt lam) ^ 2 := rfl

/-- Explicit state-dependent Lipschitz bound `B₂(x)` for Theorem 6.7 (eq. 930). -/
@[expose] noncomputable def countablePoissonBoundB₂ {X : Type*} (W : X → ℝ) (lam K D₂ L : ℝ)
    (z x : X) : ℝ :=
  D₂ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
    (Real.sqrt (W x) + Real.sqrt K * L - 1)) / (1 - Real.sqrt lam) ^ 2

theorem countablePoissonBoundB₂_def {X : Type*} (W : X → ℝ) (lam K D₂ L : ℝ) (z : X) :
    countablePoissonBoundB₂ W lam K D₂ L z = fun x ↦
      D₂ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (Real.sqrt (W x) + Real.sqrt K * L - 1)) / (1 - Real.sqrt lam) ^ 2 := rfl

@[simp]
theorem countablePoissonBoundB₂_apply {X : Type*} (W : X → ℝ) (lam K D₂ L : ℝ) (z x : X) :
    countablePoissonBoundB₂ W lam K D₂ L z x =
      D₂ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (Real.sqrt (W x) + Real.sqrt K * L - 1)) / (1 - Real.sqrt lam) ^ 2 := rfl

private lemma countablePoissonBoundB₂_eq_B₁ {X : Type*} (W : X → ℝ) (lam K D₂ L : ℝ) (z : X) :
    countablePoissonBoundB₂ W lam K D₂ L z = countablePoissonBoundB₁ W lam K D₂ L z :=
  funext fun x ↦ by rw [countablePoissonBoundB₂_apply, countablePoissonBoundB₁_apply]

private lemma sqrt_factor_nonneg {a K lam : ℝ} (ha : 1 ≤ a) (hK : 1 ≤ K) (hlam : lam < 1) :
    0 ≤ Real.sqrt a + Real.sqrt K - Real.sqrt lam := by
  have ha1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha
  have hK1 : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK
  have hlam1 : Real.sqrt lam < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hlam)
  linarith

private lemma sqrt_visit_factor_nonneg {a K L : ℝ} (ha : 1 ≤ a) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    0 ≤ Real.sqrt a + Real.sqrt K * L - 1 := by
  have ha1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha
  have hK1 : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hK
  nlinarith

theorem countablePoissonBoundB₁_nonneg {X : Type*} {W : X → ℝ} {lam K D₁ L : ℝ} {z x : X}
    (hWz : 1 ≤ W z) (hWx : 1 ≤ W x) (hlam1 : lam < 1) (hK : 1 ≤ K) (hD₁ : 0 ≤ D₁)
    (hL : 1 ≤ L) :
    0 ≤ countablePoissonBoundB₁ W lam K D₁ L z x := by
  rw [countablePoissonBoundB₁_apply]
  have h1 := sqrt_factor_nonneg hWz hK hlam1
  have h2 := sqrt_visit_factor_nonneg hWx hK hL
  positivity

theorem countablePoissonBoundB₂_nonneg {X : Type*} {W : X → ℝ} {lam K D₂ L : ℝ} {z x : X}
    (hWz : 1 ≤ W z) (hWx : 1 ≤ W x) (hlam1 : lam < 1) (hK : 1 ≤ K) (hD₂ : 0 ≤ D₂)
    (hL : 1 ≤ L) :
    0 ≤ countablePoissonBoundB₂ W lam K D₂ L z x := by
  rw [countablePoissonBoundB₂_apply]
  have h1 := sqrt_factor_nonneg hWz hK hlam1
  have h2 := sqrt_visit_factor_nonneg hWx hK hL
  positivity

/-- Explicit cross-moment bound `C₁(x)` for Theorem 6.8 (eq. 982). -/
@[expose] noncomputable def countableCrossBoundC₁ {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ)
    (z x : X) : ℝ :=
  D₁ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
    (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam) + Real.sqrt K * L - 1)) /
    (1 - Real.sqrt lam) ^ 2

theorem countableCrossBoundC₁_def {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ) (z : X) :
    countableCrossBoundC₁ W lam K D₁ L z = fun x ↦
      D₁ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam) + Real.sqrt K * L - 1)) /
        (1 - Real.sqrt lam) ^ 2 := rfl

@[simp]
theorem countableCrossBoundC₁_apply {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ) (z x : X) :
    countableCrossBoundC₁ W lam K D₁ L z x =
      D₁ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam) + Real.sqrt K * L - 1)) /
        (1 - Real.sqrt lam) ^ 2 := rfl

/-- Explicit second-moment bound `C₂(x)` for Theorem 6.8 (eq. 983). -/
@[expose] noncomputable def countableCrossBoundC₂ {X : Type*} (W : X → ℝ) (lam K D₁ : ℝ)
    (x : X) : ℝ :=
  D₁ ^ 2 * (W x + K / (1 - lam))

theorem countableCrossBoundC₂_def {X : Type*} (W : X → ℝ) (lam K D₁ : ℝ) :
    countableCrossBoundC₂ W lam K D₁ = fun x ↦ D₁ ^ 2 * (W x + K / (1 - lam)) := rfl

@[simp]
theorem countableCrossBoundC₂_apply {X : Type*} (W : X → ℝ) (lam K D₁ : ℝ) (x : X) :
    countableCrossBoundC₂ W lam K D₁ x = D₁ ^ 2 * (W x + K / (1 - lam)) := rfl

/-- Explicit cross-moment bound `C₃(x)` for Theorem 6.8 (eq. 984). -/
@[expose] noncomputable def countableCrossBoundC₃ {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ)
    (z x : X) : ℝ :=
  D₁ ^ 2 * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
    (W x + K / (1 - lam) +
      (Real.sqrt K * L - 1) * (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam)))) /
    (1 - Real.sqrt lam) ^ 2

theorem countableCrossBoundC₃_def {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ) (z : X) :
    countableCrossBoundC₃ W lam K D₁ L z = fun x ↦
      D₁ ^ 2 * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (W x + K / (1 - lam) +
          (Real.sqrt K * L - 1) * (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam)))) /
        (1 - Real.sqrt lam) ^ 2 := rfl

@[simp]
theorem countableCrossBoundC₃_apply {X : Type*} (W : X → ℝ) (lam K D₁ L : ℝ) (z x : X) :
    countableCrossBoundC₃ W lam K D₁ L z x =
      D₁ ^ 2 * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (W x + K / (1 - lam) +
          (Real.sqrt K * L - 1) * (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam)))) /
        (1 - Real.sqrt lam) ^ 2 := rfl

/-- Explicit cross-moment bound `C₄(x)` for Theorem 6.8 (eq. 985). -/
@[expose] noncomputable def countableCrossBoundC₄ {X : Type*} (W : X → ℝ) (lam K D₁ D₂ L : ℝ)
    (z x : X) : ℝ :=
  D₁ * D₂ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
    (W x + K / (1 - lam) +
      (Real.sqrt K * L - 1) * (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam)))) /
    (1 - Real.sqrt lam) ^ 2

theorem countableCrossBoundC₄_def {X : Type*} (W : X → ℝ) (lam K D₁ D₂ L : ℝ) (z : X) :
    countableCrossBoundC₄ W lam K D₁ D₂ L z = fun x ↦
      D₁ * D₂ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (W x + K / (1 - lam) +
          (Real.sqrt K * L - 1) * (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam)))) /
        (1 - Real.sqrt lam) ^ 2 := rfl

@[simp]
theorem countableCrossBoundC₄_apply {X : Type*} (W : X → ℝ) (lam K D₁ D₂ L : ℝ) (z x : X) :
    countableCrossBoundC₄ W lam K D₁ D₂ L z x =
      D₁ * D₂ * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (W x + K / (1 - lam) +
          (Real.sqrt K * L - 1) * (Real.sqrt (W x) + Real.sqrt K / (1 - Real.sqrt lam)))) /
        (1 - Real.sqrt lam) ^ 2 := rfl

end Bounds

/-! ### Bochner integral norm inequalities and Theorem 6.7 -/

section Theorem6_7

/-- Bochner triangle inequality for the dual norm `‖∫ φ dμ‖_* ≤ ∫ ‖φ‖_* dμ`. -/
theorem dualNorm_integral_le_integral_dualNorm {n : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hp : IsNormSeminorm p)
    {φ : X → EuclideanSpace ℝ (Fin n)} (hφ : Integrable φ μ) :
    dualNorm p (∫ y, φ y ∂μ) ≤ ∫ y, dualNorm p (φ y) ∂μ := by
  obtain ⟨_, _, C, _, hbd⟩ := exists_dualNorm_bounds hp
  have hdn_int : Integrable (fun y ↦ dualNorm p (φ y)) μ :=
    (hφ.norm.const_mul C).mono' ((continuous_dualNorm hp).comp_aestronglyMeasurable hφ.1)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (dualNorm_nonneg p _)]; exact (hbd _).2)
  rw [dualNorm_def]
  refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hcomp : ∫ y, (innerSL ℝ u) (φ y) ∂μ = (innerSL ℝ u) (∫ y, φ y ∂μ) :=
    (innerSL ℝ u).integral_comp_comm hφ
  have hcomm : ⟪∫ y, φ y ∂μ, u⟫_ℝ = ∫ y, ⟪φ y, u⟫_ℝ ∂μ := by
    rw [real_inner_comm]; simpa [innerSL_apply_apply, real_inner_comm] using hcomp.symm
  have hint_u : Integrable (fun y ↦ ⟪φ y, u⟫_ℝ) μ :=
    ((innerSL ℝ u).integrable_comp hφ).congr (Filter.Eventually.of_forall fun y ↦ by
      simp [innerSL_apply_apply, real_inner_comm])
  dsimp only
  rw [hcomm]
  refine integral_mono hint_u hdn_int fun y ↦ ?_
  exact (inner_le_dualNorm_mul hp (φ y) u).trans
    (mul_le_of_le_one_right (dualNorm_nonneg p _) hu)

/-- Bochner triangle inequality for any primal seminorm `p` on a countable discrete space. -/
theorem seminorm_integral_le_integral_seminorm {n : ℕ} {X : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] {μ : Measure X}
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) {φ : X → EuclideanSpace ℝ (Fin n)}
    (hφ : Integrable φ μ) :
    p (∫ y, φ y ∂μ) ≤ ∫ y, p (φ y) ∂μ := by
  obtain ⟨C, _, hbd⟩ := exists_seminorm_le_mul_norm p
  have hp_int : Integrable (fun y ↦ p (φ y)) μ :=
    (hφ.norm.const_mul C).mono' ((continuous_seminorm p).comp_aestronglyMeasurable hφ.1)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg p _)]; exact hbd _)
  have hφ' := hφ
  have hp' := hp_int
  rw [← Measure.sum_smul_dirac μ] at hφ' hp'
  have hs1 : HasSum (fun y : X ↦ μ.real {y} • φ y) (∫ y, φ y ∂μ) := by
    simpa [integral_smul_measure, integral_dirac, Measure.sum_smul_dirac, measureReal_def]
      using hasSum_integral_measure hφ'
  have hs2 : HasSum (fun y : X ↦ μ.real {y} * p (φ y)) (∫ y, p (φ y) ∂μ) := by
    simpa [integral_smul_measure, integral_dirac, Measure.sum_smul_dirac, measureReal_def,
      smul_eq_mul] using hasSum_integral_measure hp'
  have hfin : ∀ s : Finset X, p (∑ y ∈ s, μ.real {y} • φ y) ≤
      ∑ y ∈ s, μ.real {y} * p (φ y) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (map_add_le_add p _ _).trans (add_le_add ?_ ih)
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact le_of_tendsto_of_tendsto ((continuous_seminorm p).continuousAt.tendsto.comp hs1)
    hs2 (Filter.Eventually.of_forall hfin)

private lemma integrable_of_countable_le {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {μ : Measure X} {f g : X → ℝ} (hg : Integrable g μ)
    (hnonneg : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : Integrable f μ :=
  hg.mono' (measurable_of_countable f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]; exact hle x)

private lemma integrable_subgrad_excursion {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {n : ℕ} {κ : Kernel X X} [IsMarkovKernel κ] {F : Set X}
    {W A₁ A₂ : X → ℝ} {lam K D₁ D₂ : ℝ} {θTilde : Set (EuclideanSpace ℝ (Fin n))}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)} {z : X} {L : ℝ}
    (hd : IsFosterLyapunovDrift κ F W lam K) (hp : IsNormSeminorm p)
    (hg_meas : Measurable (Function.uncurry g))
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (h66 : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂)
    (hL_bd : ∀ x : X, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) {z} 1 ω)).untopD 0),
        F.indicator (1 : X → ℝ) (ω t) ∂markovChainLaw (Measure.dirac x) κ ≤ L)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ θTilde) (x : X) :
    Integrable (g θ) (κ.excursionSetMeasure {z} x) := by
  obtain ⟨c, hc, _, _, hbd⟩ := exists_dualNorm_bounds hp
  have hw_int := (hd.hitting_sqrt_W_bounds hL_bd x).2.2.2.2.1
  have hm : Measurable (g θ) := hg_meas.comp (measurable_const.prodMk measurable_id)
  refine (hw_int.const_mul (D₁ / c)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have h1 : c * ‖g θ y‖ ≤ dualNorm p (g θ y) := (hbd (g θ y)).1
  have h2 : dualNorm p (g θ y) ≤ A₁ y := hsub.dualNorm_le hθ y
  have h3 : A₁ y ≤ D₁ * Real.sqrt (W y) := h66.bound_A₁ y
  have hc_le := h1.trans (h2.trans h3)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hc).mpr hc_le

private lemma integral_hittingAfter_eq_excursionSetMeasure {n : ℕ} {X : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] (κ : Kernel X X) [IsMarkovKernel κ]
    {z x : X} (hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      hittingAfter (fun k ω ↦ ω k) {z} 1 ω ≠ ⊤)
    {c : X → EuclideanSpace ℝ (Fin n)} (hc : Integrable c (κ.excursionSetMeasure {z} x)) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range
      ((hittingAfter (fun k ω ↦ ω k) {z} 1 ω).untopD 0), c (ω t))
      (markovChainLaw (Measure.dirac x) κ) ∧
      ∫ ω, ∑ t ∈ Finset.range ((hittingAfter (fun k ω ↦ ω k) {z} 1 ω).untopD 0), c (ω t)
          ∂markovChainLaw (Measure.dirac x) κ =
        ∫ y, c y ∂(κ.excursionSetMeasure {z} x) := by
  let P := markovChainLaw (Measure.dirac x) κ
  let τ := hittingAfter (fun k (ω : ℕ → X) ↦ ω k) {z} 1
  have hτ_meas : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton z)).measurable'
  have hc_meas : Measurable c := measurable_of_countable c
  let μs : ℕ → Measure X := fun t ↦
    (P.restrict {ω | (t : WithTop ℕ) < τ ω}).map (fun ω ↦ ω t)
  have hsum_eq : κ.excursionSetMeasure {z} x = Measure.sum μs :=
    Kernel.excursionSetMeasure_def κ {z} x
  have hEt (t : ℕ) : MeasurableSet {ω : ℕ → X | (t : WithTop ℕ) < τ ω} :=
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (t : WithTop ℕ))).preimage hτ_meas
  let F : ℕ → (ℕ → X) → EuclideanSpace ℝ (Fin n) := fun t ω ↦
    {w | (t : WithTop ℕ) < τ w}.indicator (fun w ↦ c (w t)) ω
  have hF_meas (t : ℕ) : Measurable (F t) :=
    (hc_meas.comp (measurable_pi_apply t)).indicator (hEt t)
  have hnorm_t (t : ℕ) :
      ∫⁻ ω, ‖F t ω‖ₑ ∂P = ∫⁻ y, ‖c y‖ₑ ∂(μs t) := by
    have he1 : ∫⁻ ω, ‖F t ω‖ₑ ∂P = ∫⁻ ω in {ω | (t : WithTop ℕ) < τ ω}, ‖c (ω t)‖ₑ ∂P := by
      rw [← lintegral_indicator (hEt t)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases h : (t : WithTop ℕ) < τ ω <;> simp [F, h]
    rw [he1]
    dsimp only [μs]
    rw [lintegral_map hc_meas.eNorm (measurable_pi_apply t)]
  have hfin_tsum : ∑' t : ℕ, ∫⁻ ω, ‖F t ω‖ₑ ∂P ≠ ∞ := by
    simp_rw [hnorm_t]
    rw [← lintegral_sum_measure (fun y ↦ ‖c y‖ₑ) μs, ← hsum_eq]
    exact hc.2.ne
  have hF_eq_ite : ∀ᵐ ω ∂P,
      (∀ t : ℕ, F t ω = if t < (τ ω).untopD 0 then c (ω t) else 0) := by
    filter_upwards [hae] with ω hω
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
    have hum : (τ ω).untopD 0 = m := by dsimp only [τ]; rw [← hm]; rfl
    intro t
    rw [hum]
    by_cases ht : t < m
    · have hlt : (t : WithTop ℕ) < τ ω := by
        dsimp only [τ]; rw [← hm]; simpa [WithTop.some_eq_coe] using ht
      rw [show F t ω = c (ω t) from Set.indicator_of_mem hlt _,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · have hnot : ¬ (t : WithTop ℕ) < τ ω := by
        dsimp only [τ]; rw [← hm]; simpa [WithTop.some_eq_coe] using ht
      rw [show F t ω = 0 from Set.indicator_of_notMem hnot _,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  have htsum_ae : ∀ᵐ ω ∂P,
      ∑' t : ℕ, F t ω = ∑ t ∈ Finset.range ((τ ω).untopD 0), c (ω t) := by
    filter_upwards [hF_eq_ite] with ω hω
    simp_rw [hω]
    rw [tsum_eq_sum (s := Finset.range ((τ ω).untopD 0)) fun t ht ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) ht]
    exact Finset.sum_congr rfl fun t ht ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ht) h
  have htend_ae : ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, F t ω) atTop
        (𝓝 (∑ t ∈ Finset.range ((τ ω).untopD 0), c (ω t))) := by
    filter_upwards [hF_eq_ite] with ω hω
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨(τ ω).untopD 0, fun N hN ↦ ?_⟩
    simp_rw [hω]
    rw [← Finset.sum_filter]
    refine (Finset.sum_congr (Finset.ext fun t ↦ ?_) fun _ _ ↦ rfl).symm
    simp only [Finset.mem_range, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun ht ↦ ⟨ht.trans_le hN, ht⟩⟩
  have hsum_meas :
      AEStronglyMeasurable (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD 0), c (ω t)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (Finset.measurable_sum (Finset.range N) fun t _ ↦
        hF_meas t).aestronglyMeasurable)
      htend_ae
  have hsum_fin : HasFiniteIntegral
      (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD 0), c (ω t)) P := by
    rw [HasFiniteIntegral]
    calc ∫⁻ ω, ‖∑ t ∈ Finset.range ((τ ω).untopD 0), c (ω t)‖ₑ ∂P
        = ∫⁻ ω, ‖∑' t : ℕ, F t ω‖ₑ ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [htsum_ae] with ω hω
            rw [hω]
      _ ≤ ∫⁻ ω, ∑' t : ℕ, ‖F t ω‖ₑ ∂P := lintegral_mono fun ω ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' t : ℕ, ∫⁻ ω, ‖F t ω‖ₑ ∂P :=
            lintegral_tsum fun t ↦ (hF_meas t).eNorm.aemeasurable
      _ < ∞ := lt_top_iff_ne_top.mpr hfin_tsum
  have hint_sum :
      Integrable (fun ω ↦ ∑ t ∈ Finset.range ((τ ω).untopD 0), c (ω t)) P :=
    ⟨hsum_meas, hsum_fin⟩
  refine ⟨hint_sum, ?_⟩
  rw [← integral_congr_ae htsum_ae,
    integral_tsum (fun t ↦ (hF_meas t).aestronglyMeasurable) hfin_tsum]
  have hc_sum : Integrable c (Measure.sum μs) := hsum_eq ▸ hc
  have hhas := hasSum_integral_measure hc_sum
  have hterm (t : ℕ) : ∫ ω, F t ω ∂P = ∫ y, c y ∂(μs t) := by
    have he1 : ∫ ω, F t ω ∂P = ∫ ω in {ω | (t : WithTop ℕ) < τ ω}, c (ω t) ∂P := by
      rw [← integral_indicator (hEt t)]
    rw [he1]
    dsimp only [μs]
    rw [integral_map (measurable_pi_apply t).aemeasurable hc_meas.aestronglyMeasurable]
  simp_rw [hterm]
  rw [hhas.tsum_eq, ← hsum_eq]

private lemma common_excursion_factor_le {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {κ : Kernel X X} [IsMarkovKernel κ] {F : Set X} {W : X → ℝ}
    {lam K : ℝ} {z : X} {L : ℝ} (hd : IsFosterLyapunovDrift κ F W lam K)
    (hL_bd : ∀ x : X, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) {z} 1 ω)).untopD 0),
        F.indicator (1 : X → ℝ) (ω t) ∂markovChainLaw (Measure.dirac x) κ ≤ L)
    (x : X) :
    ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x) +
        ((κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal) *
          ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} z) ≤
      ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
        (Real.sqrt (W x) + Real.sqrt K * L - 1)) / (1 - Real.sqrt lam) ^ 2 := by
  have htx := hd.hitting_sqrt_W_bounds hL_bd x
  have htz := hd.hitting_sqrt_W_bounds hL_bd z
  set Ex := ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} x)
  set Ez := ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} z)
  set mx := (κ.meanSetReturnTime {z} x).toReal
  set mz := (κ.meanReturnTime z).toReal
  have hmz_eq : (κ.meanSetReturnTime {z} z).toReal = mz := by
    rw [Kernel.meanSetReturnTime_singleton]
  have hEx_nn : 0 ≤ Ex := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hEz_nn : 0 ≤ Ez := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hmx_nn : 0 ≤ mx := ENNReal.toReal_nonneg
  have hmz_pos : 0 < mz := by linarith [htz.2.2.1, hmz_eq]
  have h1lam : 0 < 1 - Real.sqrt lam := hd.one_sub_sqrt_lam_pos
  have hEz_div : Ez / mz ≤ (Real.sqrt (W z) + Real.sqrt K - 1) / (1 - Real.sqrt lam) := by
    simpa only [hmz_eq] using htz.2.2.2.2.2.2.2.2.2
  have hmx_le : mx ≤ Ex := htx.2.2.2.2.2.2.2.1
  have hEx_le : Ex ≤ (Real.sqrt (W x) + Real.sqrt K * L - 1) / (1 - Real.sqrt lam) :=
    htx.2.2.2.2.2.2.2.2.1
  have hstep1 : Ex + (mx / mz) * Ez ≤
      (1 + (Real.sqrt (W z) + Real.sqrt K - 1) / (1 - Real.sqrt lam)) * Ex := by
    have hmul : (mx / mz) * Ez = mx * (Ez / mz) := by ring
    have hle1 : mx * (Ez / mz) ≤
        Ex * ((Real.sqrt (W z) + Real.sqrt K - 1) / (1 - Real.sqrt lam)) :=
      mul_le_mul hmx_le hEz_div (div_nonneg hEz_nn hmz_pos.le) hEx_nn
    linarith
  have hcoef_eq : 1 + (Real.sqrt (W z) + Real.sqrt K - 1) / (1 - Real.sqrt lam) =
      (Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) / (1 - Real.sqrt lam) := by
    field_simp [h1lam.ne']; ring
  have hcoef_nn : 0 ≤ (Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) / (1 - Real.sqrt lam) :=
    div_nonneg (sqrt_factor_nonneg (hd.one_le_W z) hd.one_le_K hd.lam_lt_one) h1lam.le
  rw [hcoef_eq] at hstep1
  refine hstep1.trans ((mul_le_mul_of_nonneg_left hEx_le hcoef_nn).trans_eq ?_)
  rw [div_mul_div_comm, ← sq]

/-- **Theorem 6.7 (hitting-time formula, eqs. 637–641, 919–925)**: `countablePoissonPotential`
equals the hitting-time excursion difference, `hittingPoissonSolution` of `g θ - ḡ θ`, and
the path-space stopped sum `𝔼_x[∑_{t=0}^{τ_z - 1} (g(θ, X_t) - ḡ(θ))]`. -/
theorem countablePoissonPotential_eq_hitting_formulas {X : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] {n : ℕ} {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {F : Set X} {W A₁ A₂ : X → ℝ}
    {lam K D₁ D₂ : ℝ} {θTilde : Set (EuclideanSpace ℝ (Fin n))}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)} {z : X} {L : ℝ}
    (hd : IsFosterLyapunovDrift κ F W lam K) (hp : IsNormSeminorm p)
    (hg_meas : Measurable (Function.uncurry g))
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (h66 : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂)
    (hL_bd : ∀ x : X, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) {z} 1 ω)).untopD 0),
        F.indicator (1 : X → ℝ) (ω t) ∂markovChainLaw (Measure.dirac x) κ ≤ L)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ θTilde) (x : X) :
    countablePoissonPotential κ z g θ x =
        (∫ y, g θ y ∂(κ.excursionSetMeasure {z} x)) -
          ((κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal) •
            (∫ y, g θ y ∂(κ.excursionSetMeasure {z} z)) ∧
      countablePoissonPotential κ z g θ x =
        κ.hittingPoissonSolution z (fun y ↦ g θ y - stationarySubgrad π g θ) x ∧
      countablePoissonPotential κ z g θ x =
        ∫ ω, ∑ t ∈ Finset.range ((hittingAfter (fun k ω ↦ ω k) {z} 1 ω).untopD 0),
          (g θ (ω t) - stationarySubgrad π g θ) ∂markovChainLaw (Measure.dirac x) κ := by
  have := hd.irreducible
  have htx := hd.hitting_sqrt_W_bounds hL_bd x
  have htz := hd.hitting_sqrt_W_bounds hL_bd z
  have hz_pos : κ.IsPositiveRecurrent z := hπ.isPositiveRecurrent_of_isIrreducible z
  have hfin_x : κ.meanSetReturnTime {z} x ≠ ∞ := htx.2.1
  have hcx : Integrable (g θ) (κ.excursionSetMeasure {z} x) :=
    integrable_subgrad_excursion hd hp hg_meas hsub h66 hL_bd hθ x
  have hcz : Integrable (g θ) (κ.excursionSetMeasure {z} z) :=
    integrable_subgrad_excursion hd hp hg_meas hsub h66 hL_bd hθ z
  have hpi := Kernel.integrable_of_integrable_excursionSetMeasure κ hπ z hcz
  have hfin_meas : IsFiniteMeasure (κ.excursionSetMeasure {z} x) :=
    Kernel.isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top κ hfin_x
  have hcx_sub : Integrable (fun y ↦ g θ y - stationarySubgrad π g θ)
      (κ.excursionSetMeasure {z} x) := hcx.sub (integrable_const _)
  have hpath := integral_hittingAfter_eq_excursionSetMeasure κ htx.1 hcx_sub
  have heq_sub : ∫ y, (g θ y - stationarySubgrad π g θ) ∂(κ.excursionSetMeasure {z} x) =
      countablePoissonPotential κ z g θ x := by
    rw [integral_sub hcx (integrable_const _), integral_const, measureReal_def,
      Kernel.excursionSetMeasure_univ κ (measurableSet_singleton z) x,
      countablePoissonPotential_apply, Kernel.hittingPoissonSolution_apply,
      stationarySubgrad_apply, hpi.2, smul_smul, div_eq_mul_inv]
  refine ⟨rfl, ?_, (hpath.2.trans heq_sub).symm⟩
  rw [countablePoissonPotential_apply,
    Kernel.hittingPoissonSolution_sub_const_eq κ hz_pos hfin_x hcx hcz]

/-- **Theorem 6.7 (Assumption 3.4 & stationary integrability, eqs. 929–930)**:
under Assumption 3.3, Theorem 6.5, Assumption 6.6, and invariant probability measure `π`,
`countablePoissonPotential κ z g` satisfies `IsPoissonRegular` with bounds `B₁, B₂` and
`g θ` is `π`-integrable for all `θ ∈ θTilde`. -/
theorem isPoissonRegular_countable {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {n : ℕ} {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {F : Set X} {W A₁ A₂ : X → ℝ}
    {lam K D₁ D₂ : ℝ} {θTilde : Set (EuclideanSpace ℝ (Fin n))}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)} {z : X} {L : ℝ}
    (hd : IsFosterLyapunovDrift κ F W lam K) (hp : IsNormSeminorm p)
    (hg_meas : Measurable (Function.uncurry g))
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (h66 : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂) (hL : 1 ≤ L)
    (hL_bd : ∀ x : X, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) {z} 1 ω)).untopD 0),
        F.indicator (1 : X → ℝ) (ω t) ∂markovChainLaw (Measure.dirac x) κ ≤ L) :
    IsPoissonRegular κ π θTilde p g (countablePoissonPotential κ z g)
        (countablePoissonBoundB₁ W lam K D₁ L z) (countablePoissonBoundB₂ W lam K D₂ L z) ∧
      (∀ ⦃θ⦄, θ ∈ θTilde → Integrable (g θ) π) := by
  have := hd.irreducible
  have hz_pos : κ.IsPositiveRecurrent z := hπ.isPositiveRecurrent_of_isIrreducible z
  have hfin (x : X) : κ.meanSetReturnTime {z} x ≠ ∞ :=
    (hd.hitting_sqrt_W_bounds hL_bd x).2.1
  have hmeas_V : Measurable (Function.uncurry (countablePoissonPotential κ z g)) := by
    intro s hs
    have hV_x (x : X) : Measurable (fun θ ↦ countablePoissonPotential κ z g θ x) := by
      have hm1 : Measurable fun θ ↦ ∫ y, g θ y ∂(κ.excursionSetMeasure {z} x) := by
        have : IsFiniteMeasure (κ.excursionSetMeasure {z} x) :=
          Kernel.isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top κ (hfin x)
        exact hg_meas.stronglyMeasurable.integral_prod_right.measurable
      have hm2 : Measurable fun θ ↦ ∫ y, g θ y ∂(κ.excursionSetMeasure {z} z) := by
        have : IsFiniteMeasure (κ.excursionSetMeasure {z} z) :=
          hz_pos.isFiniteMeasure_excursionMeasure
        exact hg_meas.stronglyMeasurable.integral_prod_right.measurable
      simp only [countablePoissonPotential_apply, Kernel.hittingPoissonSolution_apply]
      have hm3 : Measurable fun θ ↦
          ((κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal) •
            ∫ y, g θ y ∂(κ.excursionSetMeasure {z} z) :=
        hm2.const_smul ((κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal)
      exact hm1.sub hm3
    have hpre : (Function.uncurry (countablePoissonPotential κ z g)) ⁻¹' s =
        ⋃ x : X, ((fun θ ↦ countablePoissonPotential κ z g θ x) ⁻¹' s) ×ˢ ({x} : Set X) := by
      ext ⟨θ, y⟩
      simp only [Set.mem_preimage, Function.uncurry_apply_pair, Set.mem_iUnion, Set.mem_prod,
        Set.mem_singleton_iff, exists_eq_right']
    rw [hpre]
    exact MeasurableSet.iUnion fun x ↦ (hV_x x hs).prod (measurableSet_singleton x)
  have hcx (θ : EuclideanSpace ℝ (Fin n)) (hθ : θ ∈ θTilde) (x : X) :
      Integrable (g θ) (κ.excursionSetMeasure {z} x) :=
    integrable_subgrad_excursion hd hp hg_meas hsub h66 hL_bd hθ x
  have hstep_eq (θ : EuclideanSpace ℝ (Fin n)) (hθ : θ ∈ θTilde) (x : X) :=
    Kernel.hittingPoissonSolution_sub_integral_eq κ hπ z x (hfin x) (hcx θ hθ x) (hcx θ hθ z)
  have h_ex_w_int (x : X) : Integrable (fun y ↦ Real.sqrt (W y)) (κ.excursionSetMeasure {z} x) :=
    (hd.hitting_sqrt_W_bounds hL_bd x).2.2.2.2.1
  have hA₁_int (x : X) : Integrable A₁ (κ.excursionSetMeasure {z} x) :=
    integrable_of_countable_le ((h_ex_w_int x).const_mul D₁) hsub.nonneg_A₁ h66.bound_A₁
  have hA₂_int (x : X) : Integrable A₂ (κ.excursionSetMeasure {z} x) :=
    integrable_of_countable_le ((h_ex_w_int x).const_mul D₂) hsub.nonneg_A₂ h66.bound_A₂
  have hB₁_bd (θ : EuclideanSpace ℝ (Fin n)) (hθ : θ ∈ θTilde) (x : X) :
      dualNorm p (countablePoissonPotential κ z g θ x) ≤
        countablePoissonBoundB₁ W lam K D₁ L z x := by
    rw [countablePoissonPotential_apply, Kernel.hittingPoissonSolution_apply]
    set I₁ := ∫ y, g θ y ∂(κ.excursionSetMeasure {z} x)
    set I₂ := ∫ y, g θ y ∂(κ.excursionSetMeasure {z} z)
    set c := (κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal
    have hc_nn : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have htri : dualNorm p (I₁ - c • I₂) ≤ dualNorm p I₁ + c * dualNorm p I₂ := by
      calc dualNorm p (I₁ - c • I₂)
          = dualNorm p (I₁ + -(c • I₂)) := by rw [sub_eq_add_neg]
        _ ≤ dualNorm p I₁ + dualNorm p (-(c • I₂)) := dualNorm_add_le hp _ _
        _ = dualNorm p I₁ + c * dualNorm p I₂ := by
            rw [dualNorm_neg, dualNorm_smul hp, abs_of_nonneg hc_nn]
    have hdn_int (w : X) : Integrable (fun y ↦ dualNorm p (g θ y))
        (κ.excursionSetMeasure {z} w) := by
      obtain ⟨_, _, C, _, hbd⟩ := exists_dualNorm_bounds hp
      exact ((hcx θ hθ w).norm.const_mul C).mono'
        ((continuous_dualNorm hp).comp_aestronglyMeasurable (hcx θ hθ w).1)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (dualNorm_nonneg p _)]; exact (hbd _).2)
    have hI (w : X) : dualNorm p (∫ y, g θ y ∂(κ.excursionSetMeasure {z} w)) ≤
        D₁ * ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} w) := by
      calc dualNorm p (∫ y, g θ y ∂(κ.excursionSetMeasure {z} w))
          ≤ ∫ y, dualNorm p (g θ y) ∂(κ.excursionSetMeasure {z} w) :=
            dualNorm_integral_le_integral_dualNorm hp (hcx θ hθ w)
        _ ≤ ∫ y, A₁ y ∂(κ.excursionSetMeasure {z} w) :=
            integral_mono (hdn_int w) (hA₁_int w) (fun y ↦ hsub.dualNorm_le hθ y)
        _ ≤ ∫ y, D₁ * Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} w) :=
            integral_mono (hA₁_int w) ((h_ex_w_int w).const_mul D₁) h66.bound_A₁
        _ = D₁ * ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} w) := integral_const_mul _ _
    have hcomb := htri.trans (add_le_add (hI x) (mul_le_mul_of_nonneg_left (hI z) hc_nn))
    have hfact := common_excursion_factor_le hd hL_bd x
    have hmul := mul_le_mul_of_nonneg_left hfact h66.nonneg_D₁
    refine hcomb.trans (le_trans (le_of_eq (by dsimp only [c]; ring)) (hmul.trans_eq ?_))
    rw [countablePoissonBoundB₁_apply]; ring
  have hB₂_bd (θ : EuclideanSpace ℝ (Fin n)) (hθ : θ ∈ θTilde)
      (θ' : EuclideanSpace ℝ (Fin n)) (hθ' : θ' ∈ θTilde) (x : X) :
      p (countablePoissonPotential κ z g θ' x - countablePoissonPotential κ z g θ x) ≤
        countablePoissonBoundB₂ W lam K D₂ L z x * p (θ' - θ) := by
    obtain ⟨r, hr_lip⟩ := hsub.exists_decomp
    have h_sub_shift (ψ : EuclideanSpace ℝ (Fin n)) (hψ : ψ ∈ θTilde) :
        countablePoissonPotential κ z g ψ x =
          κ.hittingPoissonSolution z (fun y ↦ g ψ y - r ψ) x := by
      rw [countablePoissonPotential_apply,
        Kernel.hittingPoissonSolution_sub_const_eq κ hz_pos (hfin x) (hcx ψ hψ x) (hcx ψ hψ z)]
    have hfin_w (w : X) : IsFiniteMeasure (κ.excursionSetMeasure {z} w) :=
      Kernel.isFiniteMeasure_excursionSetMeasure_of_meanSetReturnTime_ne_top κ (hfin w)
    have hsub_int (ψ : EuclideanSpace ℝ (Fin n)) (hψ : ψ ∈ θTilde) (w : X) :
        Integrable (fun y ↦ g ψ y - r ψ) (κ.excursionSetMeasure {z} w) :=
      (hcx ψ hψ w).sub (integrable_const _)
    set Δ : X → EuclideanSpace ℝ (Fin n) := fun y ↦ (g θ' y - r θ') - (g θ y - r θ)
    have hΔ_int (w : X) : Integrable Δ (κ.excursionSetMeasure {z} w) :=
      (hsub_int θ' hθ' w).sub (hsub_int θ hθ w)
    set c := (κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal
    have hc_nn : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hdiff_eq :
        countablePoissonPotential κ z g θ' x - countablePoissonPotential κ z g θ x =
          (∫ y, Δ y ∂(κ.excursionSetMeasure {z} x)) -
            c • (∫ y, Δ y ∂(κ.excursionSetMeasure {z} z)) := by
      rw [h_sub_shift θ' hθ', h_sub_shift θ hθ, Kernel.hittingPoissonSolution_apply,
        Kernel.hittingPoissonSolution_apply, sub_sub_sub_comm, ← smul_sub,
        ← integral_sub (hsub_int θ' hθ' x) (hsub_int θ hθ x),
        ← integral_sub (hsub_int θ' hθ' z) (hsub_int θ hθ z)]
    have htri : p (countablePoissonPotential κ z g θ' x - countablePoissonPotential κ z g θ x) ≤
        p (∫ y, Δ y ∂(κ.excursionSetMeasure {z} x)) +
          c * p (∫ y, Δ y ∂(κ.excursionSetMeasure {z} z)) := by
      rw [hdiff_eq]
      calc p ((∫ y, Δ y ∂(κ.excursionSetMeasure {z} x)) -
              c • (∫ y, Δ y ∂(κ.excursionSetMeasure {z} z)))
          = p ((∫ y, Δ y ∂(κ.excursionSetMeasure {z} x)) +
              -(c • (∫ y, Δ y ∂(κ.excursionSetMeasure {z} z)))) := by rw [sub_eq_add_neg]
        _ ≤ p (∫ y, Δ y ∂(κ.excursionSetMeasure {z} x)) +
              p (-(c • (∫ y, Δ y ∂(κ.excursionSetMeasure {z} z)))) := map_add_le_add p _ _
        _ = p (∫ y, Δ y ∂(κ.excursionSetMeasure {z} x)) +
              c * p (∫ y, Δ y ∂(κ.excursionSetMeasure {z} z)) := by
            rw [map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
    have hpΔ_int (w : X) : Integrable (fun y ↦ p (Δ y)) (κ.excursionSetMeasure {z} w) := by
      obtain ⟨C, _, hbd⟩ := exists_seminorm_le_mul_norm p
      exact ((hΔ_int w).norm.const_mul C).mono'
        ((continuous_seminorm p).comp_aestronglyMeasurable (hΔ_int w).1)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg p _)]; exact hbd _)
    have hp_I (w : X) : p (∫ y, Δ y ∂(κ.excursionSetMeasure {z} w)) ≤
        D₂ * p (θ' - θ) * ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} w) := by
      calc p (∫ y, Δ y ∂(κ.excursionSetMeasure {z} w))
          ≤ ∫ y, p (Δ y) ∂(κ.excursionSetMeasure {z} w) :=
            seminorm_integral_le_integral_seminorm p (hΔ_int w)
        _ ≤ ∫ y, A₂ y * p (θ' - θ) ∂(κ.excursionSetMeasure {z} w) :=
            integral_mono (hpΔ_int w) ((hA₂_int w).mul_const _) fun y ↦ hr_lip hθ hθ' y
        _ ≤ ∫ y, (D₂ * Real.sqrt (W y)) * p (θ' - θ) ∂(κ.excursionSetMeasure {z} w) :=
            integral_mono ((hA₂_int w).mul_const _) (((h_ex_w_int w).const_mul D₂).mul_const _)
              fun y ↦ mul_le_mul_of_nonneg_right (h66.bound_A₂ y) (apply_nonneg p _)
        _ = D₂ * p (θ' - θ) * ∫ y, Real.sqrt (W y) ∂(κ.excursionSetMeasure {z} w) := by
            rw [integral_mul_const, integral_const_mul]; ring
    have hcomb := htri.trans (add_le_add (hp_I x) (mul_le_mul_of_nonneg_left (hp_I z) hc_nn))
    have hfact := common_excursion_factor_le hd hL_bd x
    have hmul := mul_le_mul_of_nonneg_left hfact
      (mul_nonneg h66.nonneg_D₂ (apply_nonneg p (θ' - θ)))
    refine hcomb.trans (le_trans (le_of_eq (by dsimp only [c]; ring)) (hmul.trans_eq ?_))
    rw [countablePoissonBoundB₂_apply]; ring
  refine ⟨⟨hmeas_V, fun θ hθ x ↦ (hstep_eq θ hθ x).1, fun θ hθ x ↦ ?_,
    fun x ↦ countablePoissonBoundB₁_nonneg (hd.one_le_W z) (hd.one_le_W x) hd.lam_lt_one
      hd.one_le_K h66.nonneg_D₁ hL,
    fun x ↦ countablePoissonBoundB₂_nonneg (hd.one_le_W z) (hd.one_le_W x) hd.lam_lt_one
      hd.one_le_K h66.nonneg_D₂ hL,
    hB₁_bd, fun θ hθ θ' hθ' x ↦ hB₂_bd θ hθ θ' hθ' x⟩, fun θ hθ ↦ (hstep_eq θ hθ z).2.1⟩
  rw [stationarySubgrad_apply, countablePoissonPotential_apply]
  exact (hstep_eq θ hθ x).2.2.symm

/-- **Theorem 6.7 (existential form via Lemma 6.4)**: guarantees `z ∈ F` and `L ≥ 1` satisfying
Assumption 3.4, stationary integrability, and the hitting-time representation formulas. -/
theorem exists_isPoissonRegular_countable {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {n : ℕ} {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {F : Set X} {W A₁ A₂ : X → ℝ}
    {lam K D₁ D₂ : ℝ} {θTilde : Set (EuclideanSpace ℝ (Fin n))}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    (hd : IsFosterLyapunovDrift κ F W lam K) (hp : IsNormSeminorm p)
    (hg_meas : Measurable (Function.uncurry g))
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (h66 : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂) :
    ∃ z ∈ F, ∃ L : ℝ, 1 ≤ L ∧
      IsPoissonRegular κ π θTilde p g (countablePoissonPotential κ z g)
        (countablePoissonBoundB₁ W lam K D₁ L z) (countablePoissonBoundB₂ W lam K D₂ L z) ∧
      (∀ ⦃θ⦄, θ ∈ θTilde → Integrable (g θ) π) ∧
      (∀ ⦃θ⦄, θ ∈ θTilde → ∀ x : X,
        countablePoissonPotential κ z g θ x =
            (∫ y, g θ y ∂(κ.excursionSetMeasure {z} x)) -
              ((κ.meanSetReturnTime {z} x).toReal / (κ.meanReturnTime z).toReal) •
                (∫ y, g θ y ∂(κ.excursionSetMeasure {z} z)) ∧
          countablePoissonPotential κ z g θ x =
            κ.hittingPoissonSolution z (fun y ↦ g θ y - stationarySubgrad π g θ) x ∧
          countablePoissonPotential κ z g θ x =
            ∫ ω, ∑ t ∈ Finset.range ((hittingAfter (fun k ω ↦ ω k) {z} 1 ω).untopD 0),
              (g θ (ω t) - stationarySubgrad π g θ) ∂markovChainLaw (Measure.dirac x) κ) := by
  obtain ⟨z, hz, L, hL, hL_bd⟩ := hd.exists_mem_bound_sum_indicator_lt_hittingAfter
  obtain ⟨hreg, hint⟩ := isPoissonRegular_countable hπ hd hp hg_meas hsub h66 hL
    fun x ↦ (hL_bd x).2.1
  exact ⟨z, hz, L, hL, hreg, hint, fun _ hθ x ↦
    countablePoissonPotential_eq_hitting_formulas hπ hd hp hg_meas hsub h66
      (fun y ↦ (hL_bd y).2.1) hθ x⟩

end Theorem6_7

/-! ### Section 6.8 & Appendix C: Theorem 6.8 (cross-moment bounds) -/

section Theorem6_8

private lemma integrable_and_integral_sqrt_mul_succ_le {X : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] {κ : Kernel X X} [IsMarkovKernel κ]
    {F : Set X} {W : X → ℝ} {lam K : ℝ} (hd : IsFosterLyapunovDrift κ F W lam K)
    (x₀ : X) (t : ℕ) :
    Integrable (fun ω : ℕ → X ↦ Real.sqrt (W (ω t)) * Real.sqrt (W (ω (t + 1))))
        (markovChainLaw (Measure.dirac x₀) κ) ∧
      ∫ ω : ℕ → X, Real.sqrt (W (ω t)) * Real.sqrt (W (ω (t + 1)))
          ∂markovChainLaw (Measure.dirac x₀) κ ≤ W x₀ + K / (1 - lam) := by
  let P := markovChainLaw (Measure.dirac x₀) κ
  have hsq_t := hd.memLp_and_integral_sqrt_W_eval_le x₀ t
  have hsq_1 := hd.memLp_and_integral_sqrt_W_eval_le x₀ (t + 1)
  have hW_t := hd.integrable_and_integral_W_eval_le x₀ t
  have hW_1 := hd.integrable_and_integral_W_eval_le x₀ (t + 1)
  have hint : Integrable (fun ω : ℕ → X ↦ Real.sqrt (W (ω t)) * Real.sqrt (W (ω (t + 1)))) P :=
    hsq_t.1.integrable_mul hsq_1.1
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hsq_t.1 hsq_1.1
  have hsq_eq (s : ℕ) :
      ∫ ω : ℕ → X, Real.sqrt (W (ω s)) ^ 2 ∂P = ∫ ω : ℕ → X, W (ω s) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Real.sq_sqrt (hd.nonneg_W (ω s)))
  rw [hsq_eq t, hsq_eq (t + 1)] at hcs
  have hB_nn : 0 ≤ W x₀ + K / (1 - lam) :=
    add_nonneg (hd.nonneg_W x₀) (div_nonneg (zero_le_one.trans hd.one_le_K)
      (sub_pos.mpr hd.lam_lt_one).le)
  have hI_nn : 0 ≤ ∫ ω : ℕ → X, Real.sqrt (W (ω t)) * Real.sqrt (W (ω (t + 1))) ∂P :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 : ∫ ω : ℕ → X, W (ω t) ∂P ≤ W x₀ + K / (1 - lam) := hW_t.2.1.trans hW_t.2.2
  have h2 : ∫ ω : ℕ → X, W (ω (t + 1)) ∂P ≤ W x₀ + K / (1 - lam) := hW_1.2.1.trans hW_1.2.2
  have hsq_le : (∫ ω : ℕ → X, Real.sqrt (W (ω t)) * Real.sqrt (W (ω (t + 1))) ∂P) ^ 2 ≤
      (W x₀ + K / (1 - lam)) ^ 2 := by
    calc (∫ ω : ℕ → X, Real.sqrt (W (ω t)) * Real.sqrt (W (ω (t + 1))) ∂P) ^ 2
        ≤ (∫ ω : ℕ → X, W (ω t) ∂P) * (∫ ω : ℕ → X, W (ω (t + 1)) ∂P) := hcs
      _ ≤ (W x₀ + K / (1 - lam)) * (W x₀ + K / (1 - lam)) :=
          mul_le_mul h1 h2 (integral_nonneg fun _ ↦ hd.nonneg_W _) hB_nn
      _ = (W x₀ + K / (1 - lam)) ^ 2 := (sq _).symm
  refine ⟨hint, ?_⟩
  nlinarith

private lemma integrable_and_integral_A₁_mul_B_le {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {κ : Kernel X X} [IsMarkovKernel κ] {F : Set X} {W A₁ : X → ℝ}
    {lam K D₁ D L : ℝ} (hd : IsFosterLyapunovDrift κ F W lam K)
    (hA₁_nn : ∀ x, 0 ≤ A₁ x) (hA₁_bd : ∀ x, A₁ x ≤ D₁ * Real.sqrt (W x))
    (hD₁ : 0 ≤ D₁) (hD : 0 ≤ D) (hL : 1 ≤ L) (z x₀ : X) (t : ℕ) :
    let P := markovChainLaw (Measure.dirac x₀) κ
    let B : X → ℝ := countablePoissonBoundB₁ W lam K D L z
    Integrable (fun ω : ℕ → X ↦ A₁ (ω t) * B (ω (t + 1))) P ∧
      ∫ ω : ℕ → X, A₁ (ω t) * B (ω (t + 1)) ∂P ≤
        D₁ * D * ((Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam) *
          (W x₀ + K / (1 - lam) +
            (Real.sqrt K * L - 1) * (Real.sqrt (W x₀) + Real.sqrt K / (1 - Real.sqrt lam)))) /
          (1 - Real.sqrt lam) ^ 2 := by
  intro P B
  have hsq_t := hd.memLp_and_integral_sqrt_W_eval_le x₀ t
  have hcs := integrable_and_integral_sqrt_mul_succ_le hd x₀ t
  set S := Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam
  set d := (1 - Real.sqrt lam) ^ 2
  set M_KL := Real.sqrt K * L - 1
  have hS_nn : 0 ≤ S := sqrt_factor_nonneg (hd.one_le_W z) hd.one_le_K hd.lam_lt_one
  have hd_pos : 0 < d := pow_pos hd.one_sub_sqrt_lam_pos 2
  have hM_nn : 0 ≤ M_KL :=
    sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hd.one_le_K) hL)
  have hc₁_nn : 0 ≤ D₁ * D * S / d := by positivity
  have hc₂_nn : 0 ≤ D₁ * D * S * M_KL / d := by positivity
  have hB_nn (y : X) : 0 ≤ B y :=
    countablePoissonBoundB₁_nonneg (hd.one_le_W z) (hd.one_le_W y) hd.lam_lt_one hd.one_le_K
      hD hL
  have hdom_int : Integrable (fun ω : ℕ → X ↦
      (D₁ * D * S / d) * (Real.sqrt (W (ω t)) * Real.sqrt (W (ω (t + 1)))) +
      (D₁ * D * S * M_KL / d) * Real.sqrt (W (ω t))) P :=
    (hcs.1.const_mul _).add (hsq_t.2.1.const_mul _)
  have hpt (ω : ℕ → X) : A₁ (ω t) * B (ω (t + 1)) ≤
      (D₁ * D * S / d) * (Real.sqrt (W (ω t)) * Real.sqrt (W (ω (t + 1)))) +
      (D₁ * D * S * M_KL / d) * Real.sqrt (W (ω t)) := by
    have hmul := mul_le_mul (hA₁_bd (ω t)) le_rfl (hB_nn (ω (t + 1)))
      (mul_nonneg hD₁ (Real.sqrt_nonneg _))
    refine hmul.trans_eq ?_
    dsimp only [B, S, d, M_KL]
    rw [countablePoissonBoundB₁_apply]
    ring
  have hm_AB : Measurable (fun ω : ℕ → X ↦ A₁ (ω t) * B (ω (t + 1))) :=
    ((measurable_of_countable A₁).comp (measurable_pi_apply t)).mul
      ((measurable_of_countable B).comp (measurable_pi_apply (t + 1)))
  have hint_AB : Integrable (fun ω : ℕ → X ↦ A₁ (ω t) * B (ω (t + 1))) P :=
    hdom_int.mono' hm_AB.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA₁_nn (ω t)) (hB_nn (ω (t + 1))))]
      exact hpt ω)
  refine ⟨hint_AB, ?_⟩
  have hmono := integral_mono hint_AB hdom_int hpt
  rw [integral_add (hcs.1.const_mul _) (hsq_t.2.1.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hbd_int := add_le_add (mul_le_mul_of_nonneg_left hcs.2 hc₁_nn)
    (mul_le_mul_of_nonneg_left hsq_t.2.2 hc₂_nn)
  refine hmono.trans (hbd_int.trans_eq ?_)
  dsimp only [S, d, M_KL]; ring

/-- **Theorem 6.8 (Assumption 3.5, eqs. 982–985)**: uniform-in-time cross-moment bounds
from Assumption 6.1 and Assumption 6.6. -/
theorem hasCrossMomentBounds_countable {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {κ : Kernel X X} [IsMarkovKernel κ] {F : Set X} {W A₁ A₂ : X → ℝ}
    {lam K D₁ D₂ : ℝ} (hd : IsFosterLyapunovDrift κ F W lam K) (hA₁_nn : ∀ x, 0 ≤ A₁ x)
    (h66 : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂) (z : X) {L : ℝ} (hL : 1 ≤ L) :
    HasCrossMomentBounds κ A₁ (countablePoissonBoundB₁ W lam K D₁ L z)
      (countablePoissonBoundB₂ W lam K D₂ L z) (countableCrossBoundC₁ W lam K D₁ L z)
      (countableCrossBoundC₂ W lam K D₁) (countableCrossBoundC₃ W lam K D₁ L z)
      (countableCrossBoundC₄ W lam K D₁ D₂ L z) := by
  intro x₀
  let P := markovChainLaw (Measure.dirac x₀) κ
  have hS_nn : 0 ≤ Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam :=
    sqrt_factor_nonneg (hd.one_le_W z) hd.one_le_K hd.lam_lt_one
  have h1lam_pos : 0 < 1 - Real.sqrt lam := hd.one_sub_sqrt_lam_pos
  have h1lam_w_pos : 0 < 1 - lam := sub_pos.mpr hd.lam_lt_one
  have hKL_nn : 0 ≤ Real.sqrt K * L - 1 :=
    sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hd.one_le_K) hL)
  have hWx_nn : 0 ≤ W x₀ := hd.nonneg_W x₀
  have hK_nn : 0 ≤ K := zero_le_one.trans hd.one_le_K
  have hC₁_nn : 0 ≤ countableCrossBoundC₁ W lam K D₁ L z x₀ := by
    rw [countableCrossBoundC₁_apply]
    have hWx1 : 1 ≤ Real.sqrt (W x₀) := hd.one_le_sqrt_W x₀
    have hK1 : 0 ≤ Real.sqrt K / (1 - Real.sqrt lam) :=
      div_nonneg (Real.sqrt_nonneg K) h1lam_pos.le
    have hmid : 0 ≤ Real.sqrt (W x₀) + Real.sqrt K / (1 - Real.sqrt lam) +
        Real.sqrt K * L - 1 := by nlinarith [Real.one_le_sqrt.mpr hd.one_le_K]
    have hD₁ := h66.nonneg_D₁
    positivity
  have hC₂_nn : 0 ≤ countableCrossBoundC₂ W lam K D₁ x₀ := by
    rw [countableCrossBoundC₂_apply]; positivity
  have hC₃_nn : 0 ≤ countableCrossBoundC₃ W lam K D₁ L z x₀ := by
    rw [countableCrossBoundC₃_apply]; have hD₁ := h66.nonneg_D₁; positivity
  have hC₄_nn : 0 ≤ countableCrossBoundC₄ W lam K D₁ D₂ L z x₀ := by
    rw [countableCrossBoundC₄_apply]
    have hD₁ := h66.nonneg_D₁; have hD₂ := h66.nonneg_D₂; positivity
  have hB₁ (t : ℕ) :
      Integrable (fun ω ↦ countablePoissonBoundB₁ W lam K D₁ L z (ω t)) P ∧
        ∫ ω, countablePoissonBoundB₁ W lam K D₁ L z (ω t) ∂P ≤
          countableCrossBoundC₁ W lam K D₁ L z x₀ := by
    have hsq := hd.memLp_and_integral_sqrt_W_eval_le x₀ t
    set S := Real.sqrt (W z) + Real.sqrt K - Real.sqrt lam
    set d := (1 - Real.sqrt lam) ^ 2
    set M_KL := Real.sqrt K * L - 1
    have hc_nn : 0 ≤ D₁ * S / d := by have hD₁ := h66.nonneg_D₁; positivity
    have heq (ω : ℕ → X) : countablePoissonBoundB₁ W lam K D₁ L z (ω t) =
        (D₁ * S / d) * Real.sqrt (W (ω t)) + D₁ * S * M_KL / d := by
      rw [countablePoissonBoundB₁_apply]; dsimp only [S, d, M_KL]; ring
    simp_rw [heq]
    refine ⟨(hsq.2.1.const_mul _).add (integrable_const _), ?_⟩
    rw [integral_add (hsq.2.1.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    have hle := add_le_add (mul_le_mul_of_nonneg_left hsq.2.2 hc_nn) (le_refl (D₁ * S * M_KL / d))
    refine hle.trans_eq ?_
    rw [countableCrossBoundC₁_apply]; dsimp only [S, d, M_KL]; ring
  have hA₁_sq (t : ℕ) : Integrable (fun ω ↦ A₁ (ω t) ^ 2) P ∧
      ∫ ω, A₁ (ω t) ^ 2 ∂P ≤ countableCrossBoundC₂ W lam K D₁ x₀ := by
    have hW := hd.integrable_and_integral_W_eval_le x₀ t
    have hpt (ω : ℕ → X) : A₁ (ω t) ^ 2 ≤ D₁ ^ 2 * W (ω t) := by
      have h1 : A₁ (ω t) ^ 2 ≤ (D₁ * Real.sqrt (W (ω t))) ^ 2 :=
        sq_le_sq'
          (by linarith [hA₁_nn (ω t), mul_nonneg h66.nonneg_D₁ (Real.sqrt_nonneg (W (ω t)))])
          (h66.bound_A₁ (ω t))
      rwa [mul_pow, Real.sq_sqrt (hd.nonneg_W (ω t))] at h1
    have hint : Integrable (fun ω ↦ A₁ (ω t) ^ 2) P :=
      (hW.1.const_mul (D₁ ^ 2)).mono'
        (((measurable_of_countable (fun y ↦ A₁ y ^ 2)).comp
          (measurable_pi_apply t)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨hint, ?_⟩
    have hmono := (integral_mono hint (hW.1.const_mul _) hpt).trans_eq (integral_const_mul _ _)
    refine hmono.trans ((mul_le_mul_of_nonneg_left (hW.2.1.trans hW.2.2) (sq_nonneg D₁)).trans_eq
      ?_)
    rw [countableCrossBoundC₂_apply]
  have hAB₁ (t : ℕ) := integrable_and_integral_A₁_mul_B_le hd hA₁_nn h66.bound_A₁
    h66.nonneg_D₁ h66.nonneg_D₁ hL z x₀ t
  have hAB₂ (t : ℕ) := integrable_and_integral_A₁_mul_B_le hd hA₁_nn h66.bound_A₁
    h66.nonneg_D₁ h66.nonneg_D₂ hL z x₀ t
  refine ⟨hC₁_nn, hC₂_nn, hC₃_nn, hC₄_nn, fun t ↦ (hB₁ t).1, fun t ↦ (hA₁_sq t).1,
    fun t ↦ (hAB₁ t).1, fun t ↦ ?_, fun t ↦ (hB₁ t).2, fun t ↦ (hA₁_sq t).2,
    fun t ↦ (hAB₁ t).2.trans_eq (by rw [countableCrossBoundC₃_apply, ← sq D₁]), fun t ↦ ?_⟩
  · rw [countablePoissonBoundB₂_eq_B₁]; exact (hAB₂ t).1
  · rw [countablePoissonBoundB₂_eq_B₁, countableCrossBoundC₄_apply]; exact (hAB₂ t).2

/-- Combined Theorems 6.7 and 6.8: delivers `IsPoissonRegular`, `HasCrossMomentBounds`, and
stationary integrability of `g θ` for all `θ ∈ θTilde`. -/
theorem countable_assumptions_3_4_3_5 {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {n : ℕ} {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {F : Set X} {W A₁ A₂ : X → ℝ}
    {lam K D₁ D₂ : ℝ} {θTilde : Set (EuclideanSpace ℝ (Fin n))}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)} {z : X} {L : ℝ}
    (hd : IsFosterLyapunovDrift κ F W lam K) (hp : IsNormSeminorm p)
    (hg_meas : Measurable (Function.uncurry g))
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (h66 : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂) (hL : 1 ≤ L)
    (hL_bd : ∀ x : X, ∀ N : ℕ, 1 ≤ N →
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) {z} 1 ω)).untopD 0),
        F.indicator (1 : X → ℝ) (ω t) ∂markovChainLaw (Measure.dirac x) κ ≤ L) :
    IsPoissonRegular κ π θTilde p g (countablePoissonPotential κ z g)
        (countablePoissonBoundB₁ W lam K D₁ L z) (countablePoissonBoundB₂ W lam K D₂ L z) ∧
      HasCrossMomentBounds κ A₁ (countablePoissonBoundB₁ W lam K D₁ L z)
        (countablePoissonBoundB₂ W lam K D₂ L z) (countableCrossBoundC₁ W lam K D₁ L z)
        (countableCrossBoundC₂ W lam K D₁) (countableCrossBoundC₃ W lam K D₁ L z)
        (countableCrossBoundC₄ W lam K D₁ D₂ L z) ∧
      (∀ ⦃θ⦄, θ ∈ θTilde → Integrable (g θ) π) :=
  let ⟨hp_reg, hg_int⟩ := isPoissonRegular_countable hπ hd hp hg_meas hsub h66 hL hL_bd
  ⟨hp_reg, hasCrossMomentBounds_countable hd hsub.nonneg_A₁ h66 z hL, hg_int⟩

/-- **Theorem 6.8 (existential form via Lemma 6.4)**: guarantees `z ∈ F` and `L ≥ 1`
satisfying `IsPoissonRegular`, `HasCrossMomentBounds`, and stationary integrability. -/
theorem exists_countable_assumptions_3_4_3_5 {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {n : ℕ} {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {F : Set X} {W A₁ A₂ : X → ℝ}
    {lam K D₁ D₂ : ℝ} {θTilde : Set (EuclideanSpace ℝ (Fin n))}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → X → EuclideanSpace ℝ (Fin n)}
    (hd : IsFosterLyapunovDrift κ F W lam K) (hp : IsNormSeminorm p)
    (hg_meas : Measurable (Function.uncurry g))
    (hsub : IsSubgradDecomposableBounded θTilde p g A₁ A₂)
    (h66 : IsSqrtLyapunovSubgradBounded W A₁ A₂ D₁ D₂) :
    ∃ z ∈ F, ∃ L : ℝ, 1 ≤ L ∧
      IsPoissonRegular κ π θTilde p g (countablePoissonPotential κ z g)
        (countablePoissonBoundB₁ W lam K D₁ L z) (countablePoissonBoundB₂ W lam K D₂ L z) ∧
      HasCrossMomentBounds κ A₁ (countablePoissonBoundB₁ W lam K D₁ L z)
        (countablePoissonBoundB₂ W lam K D₂ L z) (countableCrossBoundC₁ W lam K D₁ L z)
        (countableCrossBoundC₂ W lam K D₁) (countableCrossBoundC₃ W lam K D₁ L z)
        (countableCrossBoundC₄ W lam K D₁ D₂ L z) ∧
      (∀ ⦃θ⦄, θ ∈ θTilde → Integrable (g θ) π) :=
  let ⟨z, hz, L, hL, hL_bd⟩ := hd.exists_mem_bound_sum_indicator_lt_hittingAfter
  ⟨z, hz, L, hL, countable_assumptions_3_4_3_5 hπ hd hp hg_meas hsub h66 hL
    fun x ↦ (hL_bd x).2.1⟩

end Theorem6_8

/-! ### Countably Infinite Period-2 Non-Ergodic Witness (`reflectedNatWalk`) -/

section ReflectedNatWalkWitness

private lemma reflectedNatWalk_pow_parity (p : unitInterval) :
    ∀ n x y : ℕ, 0 < (ProbabilityTheory.Kernel.reflectedNatWalk p ^ n) x {y} →
      y % 2 = (x + n) % 2 := by
  intro n
  induction n with
  | zero =>
    intro x y hy
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply] at hy
    by_cases hxy : x = y
    · omega
    · simp [hxy] at hy
  | succ n ih =>
    intro x y hy
    have hcomp : (ProbabilityTheory.Kernel.reflectedNatWalk p ^ (n + 1)) x {y} =
        ((ProbabilityTheory.Kernel.reflectedNatWalk p ^ n) x).bind
          (ProbabilityTheory.Kernel.reflectedNatWalk p) {y} := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
    rw [hcomp, Measure.bind_apply (measurableSet_singleton y) (Kernel.measurable _).aemeasurable]
      at hy
    have hsum : ∫⁻ w : ℕ, ProbabilityTheory.Kernel.reflectedNatWalk p w {y}
        ∂((ProbabilityTheory.Kernel.reflectedNatWalk p ^ n) x) =
        ∑' w : ℕ, ((ProbabilityTheory.Kernel.reflectedNatWalk p ^ n) x) {w} *
          ProbabilityTheory.Kernel.reflectedNatWalk p w {y} := by
      conv_lhs =>
        rw [← Measure.sum_smul_dirac ((ProbabilityTheory.Kernel.reflectedNatWalk p ^ n) x)]
      rw [lintegral_sum_measure (fun w ↦ ProbabilityTheory.Kernel.reflectedNatWalk p w {y})]
      refine tsum_congr fun w ↦ ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [hsum] at hy
    obtain ⟨w, hw⟩ : ∃ w : ℕ, 0 < ((ProbabilityTheory.Kernel.reflectedNatWalk p ^ n) x) {w} *
        ProbabilityTheory.Kernel.reflectedNatWalk p w {y} := by
      by_contra h0; push Not at h0
      exact (tsum_eq_zero_iff.mpr fun w ↦ nonpos_iff_eq_zero.mp (h0 w)).not_gt hy
    have hwx : 0 < ((ProbabilityTheory.Kernel.reflectedNatWalk p ^ n) x) {w} :=
      pos_iff_ne_zero.mpr (left_ne_zero_of_mul hw.ne')
    have hwy : 0 < ProbabilityTheory.Kernel.reflectedNatWalk p w {y} :=
      pos_iff_ne_zero.mpr (right_ne_zero_of_mul hw.ne')
    have ihw := ih x w hwx
    cases w with
    | zero =>
      rw [ProbabilityTheory.Kernel.reflectedNatWalk_zero,
        Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply] at hwy
      by_cases hy1 : 1 = y
      · omega
      · simp [hy1] at hwy
    | succ m =>
      rw [ProbabilityTheory.Kernel.reflectedNatWalk_succ, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
        Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply,
        Set.indicator_apply] at hwy
      by_cases h1 : m + 2 = y
      · omega
      · by_cases h2 : m = y
        · omega
        · simp [h1, h2] at hwy

/-- For `(p : ℝ) < 1`, `reflectedNatWalk p` has period `2` and vanishes on all odd-step
self-return probabilities from `0`. -/
theorem reflectedNatWalk_period_eq_two (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    (ProbabilityTheory.Kernel.reflectedNatWalk p).period 0 = 2 ∧
      0 < (ProbabilityTheory.Kernel.reflectedNatWalk p ^ 2) 0 {0} ∧
      ∀ k : ℕ, (ProbabilityTheory.Kernel.reflectedNatWalk p ^ (2 * k + 1)) 0 {0} = 0 := by
  let κ := ProbabilityTheory.Kernel.reflectedNatWalk p
  have h2_pos : 0 < (κ ^ 2) 0 {0} := by
    have h2 : (κ ^ 2) 0 {0} = ((κ 0).bind κ) {0} := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply]
    rw [h2, show κ 0 = Measure.dirac 1 from Kernel.reflectedNatWalk_zero p,
      Measure.dirac_bind κ.measurable, Kernel.reflectedNatWalk_succ, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp [ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)]
  have h2_mem : 2 ∈ κ.returnLengths 0 := Kernel.mem_returnLengths.mpr ⟨by omega, h2_pos⟩
  have hdvd1 : κ.period 0 ∣ 2 := Kernel.period_dvd_of_mem_returnLengths h2_mem
  have hdvd2 : 2 ∣ κ.period 0 := Kernel.dvd_period_iff.mpr fun n hn ↦ by
    have hpar := reflectedNatWalk_pow_parity p n 0 0 (Kernel.mem_returnLengths.mp hn).2
    omega
  have hodd (k : ℕ) : (κ ^ (2 * k + 1)) 0 {0} = 0 := by
    by_contra hne
    have hpar := reflectedNatWalk_pow_parity p (2 * k + 1) 0 0 (pos_iff_ne_zero.mpr hne)
    omega
  exact ⟨Nat.dvd_antisymm hdvd1 hdvd2, h2_pos, hodd⟩

private lemma dualNorm_normSeminorm_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    dualNorm (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) y = ‖y‖ := by
  let p := normSeminorm ℝ (EuclideanSpace ℝ (Fin n))
  have hp : IsNormSeminorm p := fun x hx ↦ norm_eq_zero.mp hx
  have hle : dualNorm p y ≤ ‖y‖ := by
    rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (real_inner_le_norm y z).trans (mul_le_of_le_one_right (norm_nonneg y) hz)
  have hge : ‖y‖ ≤ dualNorm p y := by
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hz : ‖y‖⁻¹ • y ∈ {z | p z ≤ 1} := by
        change ‖‖y‖⁻¹ • y‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
          inv_mul_cancel₀ hy_pos.ne']
      have hsup := le_csSup (bddAbove_dualNorm_image hp y) ⟨‖y‖⁻¹ • y, hz, rfl⟩
      dsimp only at hsup
      rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hy_pos.ne', one_mul] at hsup
  exact le_antisymm hle hge

private lemma finOne_norm_eq_abs (θ : EuclideanSpace ℝ (Fin 1)) : ‖θ‖ = |θ 0| := by
  have hsq : ‖θ‖ ^ 2 = |θ 0| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Finset.univ_unique, Real.norm_eq_abs]
  nlinarith [norm_nonneg θ, abs_nonneg (θ 0)]

private lemma finOne_norm_sq_eq (θ : EuclideanSpace ℝ (Fin 1)) : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by
  rw [finOne_norm_eq_abs, sq_abs]

private lemma reflectedNatWalk_foster_drift :
    IsFosterLyapunovDrift (ProbabilityTheory.Kernel.reflectedNatWalk ⟨1 / 3, by constructor <;>
      norm_num⟩) ({0} : Set ℕ) (fun n : ℕ ↦ (3 / 2 : ℝ) ^ n) (17 / 18) 1 := by
  let p : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  let κ := ProbabilityTheory.Kernel.reflectedNatWalk p
  let W : ℕ → ℝ := fun n ↦ (3 / 2 : ℝ) ^ n
  have hdir (k : ℕ) : Integrable W (Measure.dirac k) := integrable_dirac eNorm_lt_top
  have hW_int (n : ℕ) : Integrable W (κ n) := by
    cases n with
    | zero =>
      rw [show κ 0 = Measure.dirac 1 from Kernel.reflectedNatWalk_zero p]
      exact hdir 1
    | succ m =>
      rw [show κ (m + 1) = ENNReal.ofReal (p : ℝ) • Measure.dirac (m + 2) +
          ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac m from
        Kernel.reflectedNatWalk_succ p m]
      exact ((hdir (m + 2)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((hdir m).smul_measure ENNReal.ofReal_ne_top)
  refine ⟨Kernel.isIrreducible_reflectedNatWalk p (by norm_num [p]) (by norm_num [p]),
    Set.finite_singleton 0, Set.singleton_nonempty 0, fun n ↦ one_le_pow₀ (by norm_num),
    by norm_num, by norm_num, le_rfl, hW_int, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [show κ 0 = Measure.dirac 1 from Kernel.reflectedNatWalk_zero p, integral_dirac]
    simp; norm_num
  | succ m =>
    have hm_not : m + 1 ∉ ({0} : Set ℕ) := by simp
    rw [Set.indicator_of_notMem hm_not, mul_zero, add_zero,
      show κ (m + 1) = ENNReal.ofReal (p : ℝ) • Measure.dirac (m + 2) +
          ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac m from
        Kernel.reflectedNatWalk_succ p m,
      integral_add_measure
        ((hdir (m + 2)).smul_measure ENNReal.ofReal_ne_top)
        ((hdir m).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), smul_eq_mul,
      smul_eq_mul]
    dsimp only [W, p]
    ring_nf; norm_num

private lemma coe_untopD_min_eq {N : ℕ} (t : WithTop ℕ) :
    WithTop.some ((min (N : WithTop ℕ) t).untopD (0 : ℕ)) = min (N : WithTop ℕ) t := by
  cases hm : min (N : WithTop ℕ) t with
  | top => exact absurd hm (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
  | coe m => rfl

private lemma lt_untopD_min_iff {N : ℕ} {t : WithTop ℕ} {k : ℕ} (hk : k < N) :
    k < (min (N : WithTop ℕ) t).untopD (0 : ℕ) ↔ (k : WithTop ℕ) < t := by
  have hk' : (k : WithTop ℕ) < N := WithTop.coe_lt_coe.mpr hk
  rw [← WithTop.coe_lt_coe, coe_untopD_min_eq, lt_min_iff]
  simp [hk']

private lemma sum_range_untopD_min_eq {N : ℕ} (t : WithTop ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range ((min (N : WithTop ℕ) t).untopD (0 : ℕ)), f k =
      ∑ k ∈ Finset.range N, if (k : WithTop ℕ) < t then f k else 0 := by
  have hle : (min (N : WithTop ℕ) t).untopD (0 : ℕ) ≤ N :=
    WithTop.coe_le_coe.mp ((coe_untopD_min_eq t).trans_le (min_le_left _ _))
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_range, Finset.mem_filter]
  exact ⟨fun hk ↦ ⟨hk.trans_le hle, (lt_untopD_min_iff (hk.trans_le hle)).mp hk⟩,
    fun ⟨hkN, hkt⟩ ↦ (lt_untopD_min_iff hkN).mpr hkt⟩

private lemma reflectedNatWalk_hitting_zero_indicator_le_one
    (p : unitInterval) (x N : ℕ) (hN : 1 ≤ N) :
    ∫ ω : ℕ → ℕ, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
        (hittingAfter (fun k ω ↦ ω k) ({0} : Set ℕ) 1 ω)).untopD 0),
        ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (ω t)
      ∂markovChainLaw (Measure.dirac x) (ProbabilityTheory.Kernel.reflectedNatWalk p) ≤ 1 := by
  let κ := ProbabilityTheory.Kernel.reflectedNatWalk p
  let P := markovChainLaw (Measure.dirac x) κ
  let τ := hittingAfter (fun k (ω : ℕ → ℕ) ↦ ω k) ({0} : Set ℕ) 1
  have hpt (ω : ℕ → ℕ) :
      ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD 0),
        ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (ω t) ≤ 1 := by
    let m := (min (N : WithTop ℕ) (τ ω)).untopD 0
    have hm_eq : WithTop.some m = min (N : WithTop ℕ) (τ ω) := coe_untopD_min_eq (τ ω)
    have hm1 : 1 ≤ m := by
      refine WithTop.coe_le_coe.mp ?_
      rw [← WithTop.some_eq_coe, hm_eq]
      exact le_min (WithTop.coe_le_coe.mpr hN) (le_hittingAfter ω)
    have hm_le : WithTop.some m ≤ τ ω := by rw [hm_eq]; exact min_le_right _ _
    have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hzero : ∑ t ∈ Finset.Ico 1 m, ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (ω t) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        simp only [Finset.mem_Ico] at ht
        have hlt : WithTop.some t < τ ω := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ht.2) hm_le
        exact Set.indicator_of_notMem (notMem_of_lt_hittingAfter hlt ht.1) _
    rw [hzero, add_zero]
    exact Set.indicator_le_self' (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) (ω 0)
  have hsum_int : Integrable (fun ω : ℕ → ℕ ↦
      ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD 0),
        ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (ω t)) P := by
    have hτ_m : Measurable τ :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter
        (measurableSet_singleton 0)).measurable'
    have hsum_eq : (fun ω : ℕ → ℕ ↦
        ∑ t ∈ Finset.range ((min (N : WithTop ℕ) (τ ω)).untopD 0),
          ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (ω t)) =
        fun ω ↦ ∑ t ∈ Finset.range N,
          if (t : WithTop ℕ) < τ ω then ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (ω t) else 0 :=
      funext fun ω ↦ sum_range_untopD_min_eq (τ ω) _
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    · rw [hsum_eq]
      refine (Finset.measurable_sum (Finset.range N) fun t _ ↦ ?_).aestronglyMeasurable
      exact Measurable.ite
        ((measurableSet_Ioi : MeasurableSet (Set.Ioi (t : WithTop ℕ))).preimage hτ_m)
        ((measurable_of_countable (fun y : ℕ ↦ ({0} : Set ℕ).indicator (1 : ℕ → ℝ) y)).comp
          (measurable_pi_apply t))
        measurable_const
    · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      exact hpt ω
  simpa [integral_const, smul_eq_mul, Measure.real_def] using
    integral_mono hsum_int (integrable_const (1 : ℝ)) hpt

/-- **Countably Infinite Period-2 Non-Ergodic MMD Witness**:
instantiates `reflectedNatWalk (1/3)` on `ℕ` (period 2, non-ergodic, infinite state space)
with unbounded square-root-Lyapunov subgradients on `EuclideanSpace ℝ (Fin 1)`, verifying
unique stationarity, Assumptions 3.1–3.5, `mmd_knownHorizon_bound`, and
`mmd_knownHorizon_isBigO`. -/
theorem reflectedNatWalk_period2_mmd_witness :
    let κ := ProbabilityTheory.Kernel.reflectedNatWalk ⟨1 / 3, by constructor <;> norm_num⟩
    let W : ℕ → ℝ := fun n ↦ (3 / 2 : ℝ) ^ n
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Set.Icc (-1 : ℝ) 1}
    let p : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
    let f : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ := fun θ x ↦ Real.sqrt (W x) * (θ 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun θ x ↦ (2 * Real.sqrt (W x) * θ 0) • EuclideanSpace.single 0 1
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
    let A₁ : ℕ → ℝ := fun x ↦ 2 * Real.sqrt (W x)
    let V := countablePoissonPotential κ 0 g
    let B₁ := countablePoissonBoundB₁ W (17 / 18) 1 2 1 0
    let B₂ := countablePoissonBoundB₂ W (17 / 18) 1 2 1 0
    let C₁ := countableCrossBoundC₁ W (17 / 18) 1 2 1 0
    let C₂ := countableCrossBoundC₂ W (17 / 18) 1 2
    let C₃ := countableCrossBoundC₃ W (17 / 18) 1 2 1 0
    let C₄ := countableCrossBoundC₄ W (17 / 18) 1 2 2 1 0
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    Infinite ℕ ∧ κ.period 0 = 2 ∧
      (∀ k : ℕ, (κ ^ (2 * k + 1)) 0 {0} = 0) ∧ 0 < (κ ^ 2) 0 {0} ∧
      IsFosterLyapunovDrift κ ({0} : Set ℕ) W (17 / 18) 1 ∧
      ∃ π : Measure ℕ, IsUniqueStationary κ π ∧
        θ₀ ∈ intrinsicInterior ℝ Θ ∧
        θ₀ ≠ 0 ∧
        0 < stationaryObj π f θ₀ - stationaryObj π f 0 ∧
        IsMirrorDescentRegular Θ Θ p f g h π 1 2 2 2 θ₀ 0 ∧
        IsSubgradDecomposableBounded Θ p g A₁ A₁ ∧
        IsSqrtLyapunovSubgradBounded W A₁ A₁ 2 2 ∧
        IsPoissonRegular κ π Θ p g V B₁ B₂ ∧
        HasCrossMomentBounds κ A₁ B₁ B₂ C₁ C₂ C₃ C₄ ∧
        (∀ x₀ : ℕ, ∀ α : ℝ, 0 < α → ∀ T : ℕ,
          0 ≤ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h
              (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω) ∂(markovChainLaw (Measure.dirac x₀) κ) -
              stationaryObj π f 0 ∧
            ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h
                (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
                ∂(markovChainLaw (Measure.dirac x₀) κ) -
              stationaryObj π f 0 ≤
              2 / (α * Real.sqrt ((T : ℝ) + 1)) + 2 * C₁ x₀ * 2 / ((T : ℝ) + 1) +
                α * (C₂ x₀ / 2 + C₃ x₀ + 2 * C₄ x₀) / (1 * Real.sqrt ((T : ℝ) + 1))) ∧
        (∀ x₀ : ℕ, ∀ α : ℝ, 0 < α →
          (fun T : ℕ ↦ ∫ ω, stationaryObj π f (ergodicAvgIterate Θ g h
              (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω) ∂(markovChainLaw (Measure.dirac x₀) κ) -
              stationaryObj π f 0) =O[atTop] (fun T : ℕ ↦ (Real.sqrt T)⁻¹)) := by
  intro κ W Θ p f g h A₁ V B₁ B₂ C₁ C₂ C₃ C₄ θ₀
  have hd : IsFosterLyapunovDrift κ ({0} : Set ℕ) W (17 / 18) 1 := reflectedNatWalk_foster_drift
  obtain ⟨hper, h2pos, hodd⟩ :=
    reflectedNatWalk_period_eq_two ⟨1 / 3, by constructor <;> norm_num⟩ (by norm_num)
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩ := hd.existsUnique_invariant_probabilityMeasure
  have hus : IsUniqueStationary κ π := ⟨hπ_prob, hπ_inv, fun μ hμ1 hμ2 ↦ hπ_uniq μ ⟨hμ1, hμ2⟩⟩
  have hW_pi := hd.integrable_W_of_invariant hπ_inv
  have hsqrtW_pi : Integrable (fun x ↦ Real.sqrt (W x)) π :=
    integrable_of_countable_le hW_pi.1 (fun _ ↦ Real.sqrt_nonneg _) hd.sqrt_W_le_W
  have hΘ_conv : Convex ℝ Θ := by
    intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
    simp only [Θ, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hθ₁ hθ₂ ⊢
    constructor <;> nlinarith
  have hΘ_closed : IsClosed Θ :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hΘ_comp : IsCompact Θ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
      hΘ_closed fun θ hθ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, finOne_norm_eq_abs]
      exact abs_le.mpr hθ
  have hp_norm : IsNormSeminorm p := fun x hx ↦ norm_eq_zero.mp hx
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Θ := by simp [Θ]
  have hθ₀_0 : θ₀ 0 = 1 / 2 := by simp [θ₀]
  have hθ₀_mem : θ₀ ∈ Θ := by simp [Θ, hθ₀_0]; norm_num
  have hθ₀_int : θ₀ ∈ intrinsicInterior ℝ Θ := by
    let U : Set (affineSpan ℝ Θ) := {z | (z : EuclideanSpace ℝ (Fin 1)) 0 ∈ Set.Ioo (-1 : ℝ) 1}
    have hU_open : IsOpen U :=
      isOpen_Ioo.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        continuous_subtype_val)
    have hU_sub : U ⊆ Subtype.val ⁻¹' Θ := fun z hz ↦ Set.Ioo_subset_Icc_self hz
    have hyU : (⟨θ₀, subset_affineSpan ℝ Θ hθ₀_mem⟩ : affineSpan ℝ Θ) ∈ U := by
      change θ₀ 0 ∈ Set.Ioo (-1 : ℝ) 1; rw [hθ₀_0]; norm_num
    exact mem_intrinsicInterior.mpr ⟨_, mem_interior.mpr ⟨U, hU_sub, hU_open, hyU⟩, rfl⟩
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hθ₀_0] at this; norm_num at this
  have hf_meas : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun q : EuclideanSpace ℝ (Fin 1) × ℕ ↦ Real.sqrt (W q.2) :=
      (measurable_of_countable fun x ↦ Real.sqrt (W x)).comp measurable_snd
    have h2 : Measurable fun q : EuclideanSpace ℝ (Fin 1) × ℕ ↦ (q.1 0) ^ 2 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_fst).pow_const 2
    exact h1.mul h2
  have hg_meas : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun q : EuclideanSpace ℝ (Fin 1) × ℕ ↦
        2 * Real.sqrt (W q.2) * q.1 0 :=
      ((measurable_const.mul ((measurable_of_countable fun x ↦ Real.sqrt (W x)).comp
        measurable_snd)).mul ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
        measurable_fst))
    exact h1.smul measurable_const
  have hh_eq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = h :=
    funext fun y ↦ by dsimp only [h]; ring
  have hgradAt (θ : EuclideanSpace ℝ (Fin 1)) : HasGradientAt h ((1 : ℝ) • θ) θ :=
    hh_eq ▸ TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 θ
  have h_diff (θ : EuclideanSpace ℝ (Fin 1)) : DifferentiableAt ℝ h θ :=
    (hgradAt θ).differentiableAt
  have h_strong : TauCeti.IsStronglyConvexWrt Θ p 1 h := by
    refine TauCeti.isStronglyConvexWrt_iff.mpr ⟨hΘ_conv, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
    have h1 : ‖a • θ₁ + b • θ₂‖ ^ 2 = (a * θ₁ 0 + b * θ₂ 0) ^ 2 := by
      rw [finOne_norm_sq_eq]; simp
    have h2 : ‖θ₁ - θ₂‖ ^ 2 = (θ₁ 0 - θ₂ 0) ^ 2 := by
      rw [finOne_norm_sq_eq]; simp
    change (1 / 2 : ℝ) * ‖a • θ₁ + b • θ₂‖ ^ 2 ≤
      a * ((1 / 2 : ℝ) * ‖θ₁‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖θ₂‖ ^ 2) -
      a * b * ((1 : ℝ) / 2 * p (θ₁ - θ₂) ^ 2)
    have hp_sq : p (θ₁ - θ₂) ^ 2 = (θ₁ 0 - θ₂ 0) ^ 2 := by
      change ‖θ₁ - θ₂‖ ^ 2 = _; exact h2
    rw [h1, finOne_norm_sq_eq θ₁, finOne_norm_sq_eq θ₂, hp_sq]
    have hiden : a * ((1 / 2 : ℝ) * (θ₁ 0) ^ 2) + b * ((1 / 2 : ℝ) * (θ₂ 0) ^ 2) -
        a * b * ((1 : ℝ) / 2 * (θ₁ 0 - θ₂ 0) ^ 2) - (1 / 2 : ℝ) * (a * θ₁ 0 + b * θ₂ 0) ^ 2 =
        (1 / 2 : ℝ) * (a * (1 - (a + b)) * (θ₁ 0) ^ 2 + b * (1 - (a + b)) * (θ₂ 0) ^ 2) := by
      ring
    have hzero : (1 / 2 : ℝ) *
        (a * (1 - (a + b)) * (θ₁ 0) ^ 2 + b * (1 - (a + b)) * (θ₂ 0) ^ 2) = 0 := by
      rw [hab]; ring
    linarith
  have hc₀_ge : (1 : ℝ) ≤ ∫ x, Real.sqrt (W x) ∂π := by
    have h1 : ∫ _ : ℕ, (1 : ℝ) ∂π = 1 := by simp
    rw [← h1]
    exact integral_mono (integrable_const 1) hsqrtW_pi hd.one_le_sqrt_W
  have hfBar_eq (θ : EuclideanSpace ℝ (Fin 1)) :
      stationaryObj π f θ = (∫ x, Real.sqrt (W x) ∂π) * (θ 0) ^ 2 := by
    rw [stationaryObj_apply]; simp only [f]; rw [integral_mul_const]
  have hf_gap : 0 < stationaryObj π f θ₀ - stationaryObj π f 0 := by
    rw [hfBar_eq, hfBar_eq, hθ₀_0]; simp only [PiLp.zero_apply]; nlinarith
  have hgBar_eq (θ : EuclideanSpace ℝ (Fin 1)) :
      stationarySubgrad π g θ =
        (2 * (∫ x, Real.sqrt (W x) ∂π) * θ 0) • EuclideanSpace.single 0 1 := by
    rw [stationarySubgrad_apply]
    have heq : (fun x ↦ g θ x) = fun x ↦ Real.sqrt (W x) •
        ((2 * θ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := funext fun x ↦ by
      simp only [g, smul_smul]; ring_nf
    rw [heq, integral_smul_const, smul_smul]; ring_nf
  have hr : IsMirrorDescentRegular Θ Θ p f g h π 1 2 2 2 θ₀ 0 :=
    { convex_Θ := hΘ_conv
      compact_Θ := hΘ_comp
      norm_p := hp_norm
      pos_R := by norm_num
      pos_RStar := by norm_num
      diam_primal := fun θ₁ h₁ θ₂ h₂ ↦ by
        change ‖θ₂ - θ₁‖ ≤ 2
        have hn1 : ‖θ₁‖ ≤ 1 := by rw [finOne_norm_eq_abs]; exact abs_le.mpr h₁
        have hn2 : ‖θ₂‖ ≤ 1 := by rw [finOne_norm_eq_abs]; exact abs_le.mpr h₂
        exact (norm_sub_le θ₂ θ₁).trans (by linarith)
      diam_dual := fun θ₁ h₁ θ₂ h₂ ↦ by
        rw [dualNorm_normSeminorm_eq]
        have hn1 : ‖θ₁‖ ≤ 1 := by rw [finOne_norm_eq_abs]; exact abs_le.mpr h₁
        have hn2 : ‖θ₂‖ ≤ 1 := by rw [finOne_norm_eq_abs]; exact abs_le.mpr h₂
        exact (norm_sub_le θ₂ θ₁).trans (by linarith)
      measurable_f := hf_meas
      measurable_g := hg_meas
      pos_μ := zero_lt_one
      strongConvex_h := h_strong
      relint_subset := intrinsicInterior_subset
      θTilde_subset := Subset.rfl
      diffAt_h := fun θ _ ↦ h_diff θ
      integrable_f := fun θ _ ↦ hsqrtW_pi.mul_const _
      integrable_g := fun θ _ ↦ by
        have heq : g θ = fun x ↦ Real.sqrt (W x) •
            ((2 * θ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := funext fun x ↦ by
          simp only [g, smul_smul]; ring_nf
        rw [heq]; exact hsqrtW_pi.smul_const _
      convex_fBar := ⟨hΘ_conv, fun θ₁ _ θ₂ _ a b ha hb hab ↦ by
        simp only [smul_eq_mul, hfBar_eq]
        have hsq : (a * θ₁ 0 + b * θ₂ 0) ^ 2 ≤ a * (θ₁ 0) ^ 2 + b * (θ₂ 0) ^ 2 := by
          have hid : a * (θ₁ 0) ^ 2 + b * (θ₂ 0) ^ 2 - (a * θ₁ 0 + b * θ₂ 0) ^ 2 =
              a * b * (θ₁ 0 - θ₂ 0) ^ 2 + a * (1 - (a + b)) * (θ₁ 0) ^ 2 +
              b * (1 - (a + b)) * (θ₂ 0) ^ 2 := by ring
          rw [hab, sub_self] at hid
          nlinarith [mul_nonneg ha hb, sq_nonneg (θ₁ 0 - θ₂ 0)]
        have hcomp : (a • θ₁ + b • θ₂) 0 = a * θ₁ 0 + b * θ₂ 0 := by simp
        rw [hcomp]
        exact (mul_le_mul_of_nonneg_left hsq
          (by linarith [hc₀_ge] : 0 ≤ ∫ x, Real.sqrt (W x) ∂π)).trans_eq (by ring)⟩
      subgrad_gBar := fun θ hθ ↦ by
        rw [mem_subdifferentialOn_iff hθ]
        intro θ' _
        rw [hfBar_eq, hfBar_eq, hgBar_eq, real_inner_smul_left, EuclideanSpace.inner_single_left]
        simp only [conj_trivial, PiLp.sub_apply]
        nlinarith [sq_nonneg (θ' 0 - θ 0), hc₀_ge]
      θStar_mem := h0_mem
      isMinOn_θStar := fun θ _ ↦ by
        change stationaryObj π f 0 ≤ stationaryObj π f θ
        rw [hfBar_eq, hfBar_eq]
        simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        exact mul_nonneg (by linarith [hc₀_ge]) (sq_nonneg _)
      exists_step_mem := fun θCurr _ x ε _ ↦ by
        have heq : mmdStepObj (g θCurr x) h ε θCurr = fun θ ↦
            ⟪g θCurr x, θ⟫_ℝ + (1 / ε) * (h θ - h θCurr - ⟪(1 : ℝ) • θCurr, θ - θCurr⟫_ℝ) :=
          funext fun θ ↦ by
            rw [mmdStepObj_apply,
              Optimization.bregmanDivergence_eq_of_hasGradientAt h (hgradAt θCurr) θ]
        have hcont : Continuous (mmdStepObj (g θCurr x) h ε θCurr) := by
          rw [heq]; dsimp only [h]; fun_prop
        exact hΘ_comp.exists_isMinOn ⟨0, h0_mem⟩ hcont.continuousOn
      θ₀_mem := hθ₀_mem
      pos_M := by norm_num
      bregman_θ₀_le := fun θ hθ ↦ by
        rw [Optimization.bregmanDivergence_eq_of_hasGradientAt h (hgradAt θ₀) θ]
        have h1 : h θ = (1 / 2 : ℝ) * (θ 0) ^ 2 := by simp [h, finOne_norm_sq_eq]
        have h2 : h θ₀ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 := by simp [h, finOne_norm_sq_eq, hθ₀_0]
        have h3 : ⟪(1 : ℝ) • θ₀, θ - θ₀⟫_ℝ = (1 / 2 : ℝ) * (θ 0 - 1 / 2) := by
          simp [θ₀, EuclideanSpace.inner_single_left]
        rw [h1, h2, h3]
        obtain ⟨ha, hb⟩ := hθ
        nlinarith }
  have hsub : IsSubgradDecomposableBounded Θ p g A₁ A₁ :=
    { nonneg_A₁ := fun x ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      nonneg_A₂ := fun x ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      dualNorm_le := fun θ hθ x ↦ by
        rw [dualNorm_normSeminorm_eq]
        have he1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
          rw [finOne_norm_eq_abs]; simp
        rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.sqrt_nonneg _)]
        have hab : |θ 0| ≤ 1 := abs_le.mpr hθ
        exact mul_le_of_le_one_right (by positivity) hab
      exists_decomp := ⟨fun _ ↦ 0, fun θ _ θ' _ x ↦ by
        change ‖(g θ' x - 0) - (g θ x - 0)‖ ≤ A₁ x * ‖θ' - θ‖
        have he1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
          rw [finOne_norm_eq_abs]; simp
        have hdiff : (g θ' x - 0) - (g θ x - 0) =
            (2 * Real.sqrt (W x) * (θ' 0 - θ 0)) • EuclideanSpace.single 0 1 := by
          simp only [g, sub_zero, ← sub_smul]; congr 1; ring
        rw [hdiff, norm_smul, he1, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (W x)), finOne_norm_eq_abs]
        simp [A₁] ⟩ }
  have h66 : IsSqrtLyapunovSubgradBounded W A₁ A₁ 2 2 :=
    { pos_D₁ := by norm_num
      pos_D₂ := by norm_num
      bound_A₁ := fun _ ↦ le_rfl
      bound_A₂ := fun _ ↦ le_rfl }
  have hL_bd (x N : ℕ) (hN : 1 ≤ N) :
      ∫ ω, ∑ t ∈ Finset.range ((min (N : WithTop ℕ)
          (hittingAfter (fun k ω ↦ ω k) ({0} : Set ℕ) 1 ω)).untopD 0),
          ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (ω t)
        ∂markovChainLaw (Measure.dirac x) κ ≤ 1 :=
    reflectedNatWalk_hitting_zero_indicator_le_one _ x N hN
  obtain ⟨hp_reg, hcm, _⟩ :=
    countable_assumptions_3_4_3_5 hπ_inv hd hp_norm hg_meas hsub h66 le_rfl hL_bd
  refine ⟨inferInstance, hper, hodd, h2pos, hd, π, hus, hθ₀_int, hθ₀_ne, hf_gap, hr, hsub, h66,
    hp_reg, hcm, fun x₀ α hα T ↦ mmd_knownHorizon_bound hus hr hsub hp_reg (hcm x₀) hα T,
    fun x₀ α hα ↦ mmd_knownHorizon_isBigO hus hr hsub hp_reg (hcm x₀) hα⟩

end ReflectedNatWalkWitness

end Papers.arxiv_2610_34433
