module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungwon Lee, Xiaoou Li, "On the
   Asymptotics of Item Selection in Multidimensional Computerized Adaptive Testing",
   arXiv:2608.00201, https://arxiv.org/abs/2608.00201. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2608_00201.Criteria
public import Papers.arxiv_2608_00201.MartingaleLLN
public import Papers.arxiv_2608_00201.ModelBounds

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Regularity Conditions, Uniform Martingale LLN, and Consistency of the M2PL MLE

This module formalizes the regularity assumptions, modified conditions B.10--B.15, the M2PL
uniform martingale law of large numbers, Lemma B.6, and almost-sure consistency (Theorem 4.2(1))
for the multidimensional two-parameter logistic (M2PL) maximum likelihood estimator across both the
item-type reuse regime (R1) and the unique-item-parameter regime (R2):

1. **Assumptions and R1/R2 feasibility**: `Papers.«arxiv-2608.00201».AssCompact`,
`Papers.«arxiv-2608.00201».AssR1`,
   `Papers.«arxiv-2608.00201».AssR2`, `Papers.«arxiv-2608.00201».AssDimension`,
   `Papers.«arxiv-2608.00201».AssUniformBounds`, `Papers.«arxiv-2608.00201».AssEigenGrowth`,
   `Papers.«arxiv-2608.00201».AssInfoStabilization`,
   `Papers.«arxiv-2608.00201».IsWeightedAOptSelection`,
   `Papers.«arxiv-2608.00201».assUniformBounds_of_finiteTypes`,
   `Papers.«arxiv-2608.00201».assDimension_of_assEigenGrowth`, and cumulative Fisher
   eigenvalue/inverse
   trace bounds.
2. **Modified conditions (B.1, B.5, B.10--B.15), M2PL ULLN, and Lemma B.6**:
   `Papers.«arxiv-2608.00201».m2plResponseMeasure`,
   `Papers.«arxiv-2608.00201».m2plCondExpAvgLogLik`,
   `Papers.«arxiv-2608.00201».m2plReparamDensity`, `Papers.«arxiv-2608.00201».M2PLCondB5`,
   `Papers.«arxiv-2608.00201».M2PLModCondB10`--`M2PLModCondB15`,
   `Papers.«arxiv-2608.00201».m2pl_ae_tendsto_sSup_avgLogLik_sub_condExp_zero`, and
   `Papers.«arxiv-2608.00201».lemma6_r2_conditions_satisfied`.
3. **Theorem 4.2, Part 1 (Consistency) and R1/R2 consistency specializations**:
   `Papers.«arxiv-2608.00201».m2plMLE_tendsto_ae_of_eigenGrowth`,
   `Papers.«arxiv-2608.00201».m2plMLE_consistency_r1`, and
   `Papers.«arxiv-2608.00201».m2plMLE_consistency_r2`.

## Main declarations

- `Papers.«arxiv-2608.00201».AssCompact`, `Papers.«arxiv-2608.00201».AssR1`,
`Papers.«arxiv-2608.00201».AssR2`,
  `Papers.«arxiv-2608.00201».AssDimension`, `Papers.«arxiv-2608.00201».AssUniformBounds`,
  `Papers.«arxiv-2608.00201».AssEigenGrowth`, `Papers.«arxiv-2608.00201».AssInfoStabilization`,
  `Papers.«arxiv-2608.00201».IsWeightedAOptSelection`.
- `Papers.«arxiv-2608.00201».assEigenGrowth_iff_smul_one_le`,
  `Papers.«arxiv-2608.00201».assDimension_of_assEigenGrowth`,
  `Papers.«arxiv-2608.00201».m2plCumInfo_rayleigh_lower_of_minEigenvalue`,
  `Papers.«arxiv-2608.00201».m2plCumInfo_posDef_of_minEigenvalue_pos`,
  `Papers.«arxiv-2608.00201».m2plCumInfo_inv_trace_blocks_le_of_minEigenvalue`.
- `Papers.«arxiv-2608.00201».m2plResponseMeasure`, `Papers.«arxiv-2608.00201».m2plCondExpAvgLogLik`,
  `Papers.«arxiv-2608.00201».m2plReparamDensity`, `Papers.«arxiv-2608.00201».M2PLCondB5`,
  `Papers.«arxiv-2608.00201».M2PLModCondB10`, `Papers.«arxiv-2608.00201».M2PLModCondB11`,
  `Papers.«arxiv-2608.00201».M2PLModCondB12`, `Papers.«arxiv-2608.00201».M2PLModCondB13`,
  `Papers.«arxiv-2608.00201».M2PLModCondB14`, `Papers.«arxiv-2608.00201».M2PLModCondB15`,
  `Papers.«arxiv-2608.00201».m2pl_ae_tendsto_sSup_avgLogLik_sub_condExp_zero`,
  `Papers.«arxiv-2608.00201».lemma6_r2_conditions_satisfied`.
- `Papers.«arxiv-2608.00201».m2plMLE_tendsto_ae_of_eigenGrowth`,
  `Papers.«arxiv-2608.00201».m2plMLE_consistency_r1`,
  `Papers.«arxiv-2608.00201».m2plMLE_consistency_r2`.

## Source correspondence

From `main.tex` (`arXiv:2608.00201v1`):
- `\label{sec:theory}`: `\label{ass:r1}`, `\label{ass:r2}`, `\label{ass:compact}`,
  `\label{ass:dimension}`, `\label{ass:information1}`, `\label{ass:information2}`,
  `\label{ass:information3}`, `\label{e:wa-optimal}`.
- `\label{c:c2'}`--`\label{c:c7b'}` and `\label{lemma:lemma6}`:
  `M2PLModCondB10`--`M2PLModCondB15`, `m2pl_ae_tendsto_sSup_avgLogLik_sub_condExp_zero`, and
  `lemma6_r2_conditions_satisfied`.
- `\label{thm:normality}` (Part 1): `m2plMLE_tendsto_ae_of_eigenGrowth`,
  `m2plMLE_consistency_r1`, `m2plMLE_consistency_r2`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Papers.arxiv_2608_00201

open ProbabilityTheory

/-! ### 1. Regularity Assumptions and R1/R2 Feasibility -/

section Assumptions

/-- Assumption 3 (`\label{ass:compact}`): `Θ` is nonempty, compact, and convex with `θ_star` in
the interior of `Θ`. -/
def AssCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : Set E) (θ_star : E) : Prop :=
  Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧ θ_star ∈ interior Θ

theorem assCompact_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : Set E) (θ_star : E) :
    AssCompact Θ θ_star ↔ Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧ θ_star ∈ interior Θ :=
  Iff.rfl

@[simp, grind =]
theorem assCompact_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Θ : Set E} {θ_star : E} :
    AssCompact Θ θ_star ↔ Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧ θ_star ∈ interior Θ :=
  Iff.rfl

/-- Assumption 1 (`\label{ass:r1}`, item-type reuse regime): `M > 0` item types, pool sizes
`J_size r > 0` divisible by `M` with `T r ≤ J_size r / M`, and `J_size r → ∞`. -/
def AssR1 (M : ℕ) (J_size T : ℕ → ℕ) : Prop :=
  0 < M ∧ (∀ r, 0 < J_size r ∧ M ∣ J_size r ∧ T r ≤ J_size r / M) ∧ Tendsto J_size atTop atTop

theorem assR1_def (M : ℕ) (J_size T : ℕ → ℕ) :
    AssR1 M J_size T ↔
      0 < M ∧ (∀ r, 0 < J_size r ∧ M ∣ J_size r ∧ T r ≤ J_size r / M) ∧
        Tendsto J_size atTop atTop :=
  Iff.rfl

@[simp, grind =]
theorem assR1_iff {M : ℕ} {J_size T : ℕ → ℕ} :
    AssR1 M J_size T ↔
      0 < M ∧ (∀ r, 0 < J_size r ∧ M ∣ J_size r ∧ T r ≤ J_size r / M) ∧
        Tendsto J_size atTop atTop :=
  Iff.rfl

theorem AssR1.testLength_le_div {M : ℕ} {J_size T : ℕ → ℕ} (h : AssR1 M J_size T) (r : ℕ) :
    T r ≤ J_size r / M :=
  (h.2.1 r).2.2

theorem AssR1.testLength_le_poolSize {M : ℕ} {J_size T : ℕ → ℕ} (h : AssR1 M J_size T) (r : ℕ) :
    T r ≤ J_size r :=
  (h.testLength_le_div r).trans (Nat.div_le_self _ _)

/-- Assumption 2 (`\label{ass:r2}`, unique-item-parameter regime): nondecreasing pool sizes
`J_size r → ∞` with `T r ≤ J_size r`. -/
def AssR2 (J_size T : ℕ → ℕ) : Prop :=
  Monotone J_size ∧ Tendsto J_size atTop atTop ∧ ∀ r, T r ≤ J_size r

theorem assR2_def (J_size T : ℕ → ℕ) :
    AssR2 J_size T ↔ Monotone J_size ∧ Tendsto J_size atTop atTop ∧ ∀ r, T r ≤ J_size r :=
  Iff.rfl

@[simp, grind =]
theorem assR2_iff {J_size T : ℕ → ℕ} :
    AssR2 J_size T ↔ Monotone J_size ∧ Tendsto J_size atTop atTop ∧ ∀ r, T r ≤ J_size r :=
  Iff.rfl

theorem AssR2.testLength_le_poolSize {J_size T : ℕ → ℕ} (h : AssR2 J_size T) (r : ℕ) :
    T r ≤ J_size r :=
  h.2.2 r

/-- Assumption 4 (`\label{ass:dimension}`): the `M` item-type discrimination vectors span the full
ability space. -/
def AssDimension {M : ℕ} {ι : Type*} (α₀ : Fin M → EuclideanSpace ℝ ι) : Prop :=
  Submodule.span ℝ (Set.range α₀) = ⊤

theorem assDimension_def {M : ℕ} {ι : Type*} (α₀ : Fin M → EuclideanSpace ℝ ι) :
    AssDimension α₀ ↔ Submodule.span ℝ (Set.range α₀) = ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem assDimension_iff {M : ℕ} {ι : Type*} {α₀ : Fin M → EuclideanSpace ℝ ι} :
    AssDimension α₀ ↔ Submodule.span ℝ (Set.range α₀) = ⊤ :=
  Iff.rfl

/-- Assumption 7 (`\label{ass:information3}`): uniform boundedness of item discriminations `‖α a‖`
and difficulties `|b a|` over the item pool `J`. -/
def AssUniformBounds {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) : Prop :=
  ∃ C_α C_b : ℝ, 0 ≤ C_α ∧ 0 ≤ C_b ∧ (∀ a : J, ‖α a‖ ≤ C_α) ∧ (∀ a : J, |b a| ≤ C_b)

theorem assUniformBounds_def {J ι : Type*} [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) :
    AssUniformBounds α b ↔
      ∃ C_α C_b : ℝ, 0 ≤ C_α ∧ 0 ≤ C_b ∧ (∀ a : J, ‖α a‖ ≤ C_α) ∧ (∀ a : J, |b a| ≤ C_b) :=
  Iff.rfl

@[simp, grind =]
theorem assUniformBounds_iff {J ι : Type*} [Fintype ι]
    {α : J → EuclideanSpace ℝ ι} {b : J → ℝ} :
    AssUniformBounds α b ↔
      ∃ C_α C_b : ℝ, 0 ≤ C_α ∧ 0 ≤ C_b ∧ (∀ a : J, ‖α a‖ ≤ C_α) ∧ (∀ a : J, |b a| ≤ C_b) :=
  Iff.rfl

/-- Under item-type reuse (R1), finite calibrated types automatically imply
`AssUniformBounds`. -/
theorem assUniformBounds_of_finiteTypes {J ι : Type*} [Fintype ι] {M : ℕ}
    (τ : J → Fin M) (α₀ : Fin M → EuclideanSpace ℝ ι) (b₀ : Fin M → ℝ)
    {α : J → EuclideanSpace ℝ ι} {b : J → ℝ}
    (hα : α = α₀ ∘ τ) (hb : b = b₀ ∘ τ) : AssUniformBounds α b := by
  refine ⟨∑ k : Fin M, ‖α₀ k‖, ∑ k : Fin M, |b₀ k|,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [hα]; exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (α₀ k)) (Finset.mem_univ (τ a))
  · rw [hb]; exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (b₀ k)) (Finset.mem_univ (τ a))

/-- Assumption 5 (`\label{ass:information1}`, eigen growth): almost surely for all `r ≥ r₀`, the
minimum eigenvalue of `(T r)⁻¹ • Λ_{T r}(θ_hat (T r))` is bounded below by `c > 0`. -/
def AssEigenGrowth {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (P : Measure Ω)
    (j : ℕ → Ω → J) (T : ℕ → ℕ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ᵐ ω ∂P,
    c ≤ ((m2plCumInfo_isHermitian α b (j · ω) (T r) (θ_hat (T r) ω)).smul
      (star_trivial (T r : ℝ)⁻¹)).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem assEigenGrowth_def {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (P : Measure Ω)
    (j : ℕ → Ω → J) (T : ℕ → ℕ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ ι) :
    AssEigenGrowth α b P j T θ_hat ↔
      ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ᵐ ω ∂P,
        c ≤ ((m2plCumInfo_isHermitian α b (j · ω) (T r) (θ_hat (T r) ω)).smul
          (star_trivial (T r : ℝ)⁻¹)).eigenvalues₀
            ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  Iff.rfl

@[simp, grind =]
theorem assEigenGrowth_iff {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {α : J → EuclideanSpace ℝ ι} {b : J → ℝ} {P : Measure Ω}
    {j : ℕ → Ω → J} {T : ℕ → ℕ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι} :
    AssEigenGrowth α b P j T θ_hat ↔
      ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ᵐ ω ∂P,
        c ≤ ((m2plCumInfo_isHermitian α b (j · ω) (T r) (θ_hat (T r) ω)).smul
          (star_trivial (T r : ℝ)⁻¹)).eigenvalues₀
            ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  Iff.rfl

/-- Assumption 6 (`\label{ass:information2}`, stabilization): `(T r)⁻¹ • Λ_{T r}(θ_hat (T r))`
converges almost surely to a deterministic positive-definite matrix `I_infty`. -/
def AssInfoStabilization {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (P : Measure Ω)
    (j : ℕ → Ω → J) (T : ℕ → ℕ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ ι)
    (I_infty : Matrix ι ι ℝ) : Prop :=
  I_infty.PosDef ∧
    ∀ᵐ ω ∂P, Tendsto
      (fun r ↦ (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))
      atTop (𝓝 I_infty)

theorem assInfoStabilization_def {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (P : Measure Ω)
    (j : ℕ → Ω → J) (T : ℕ → ℕ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ ι)
    (I_infty : Matrix ι ι ℝ) :
    AssInfoStabilization α b P j T θ_hat I_infty ↔
      I_infty.PosDef ∧
        ∀ᵐ ω ∂P, Tendsto
          (fun r ↦ (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))
          atTop (𝓝 I_infty) :=
  Iff.rfl

@[simp, grind =]
theorem assInfoStabilization_iff {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {α : J → EuclideanSpace ℝ ι} {b : J → ℝ} {P : Measure Ω}
    {j : ℕ → Ω → J} {T : ℕ → ℕ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ ι}
    {I_infty : Matrix ι ι ℝ} :
    AssInfoStabilization α b P j T θ_hat I_infty ↔
      I_infty.PosDef ∧
        ∀ᵐ ω ∂P, Tendsto
          (fun r ↦ (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω))
          atTop (𝓝 I_infty) :=
  Iff.rfl

/-- Weighted A-optimal item-selection rule (`\label{e:wa-optimal}`): at each step `t ≥ 1`, `j t ω`
belongs to the remaining pool and minimizes `Φ_{1, δ}[{Λ_{t-1}(θ̂_{t-1}) + I_a(θ̂_{t-1})}⁻¹]`. -/
def IsWeightedAOptSelection {Ω J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (δ : ℝ) (pool : Set J) (j : ℕ → Ω → J)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) : Prop :=
  ∀ t, 1 ≤ t → ∀ ω,
    let avail : Set J := {a ∈ pool | ∀ s ∈ Finset.Icc 1 (t - 1), a ≠ j s ω}
    j t ω ∈ avail ∧
      IsMinOn (fun a ↦ weightedAOptCriterion δ
        (m2plCumInfo α b (j · ω) (t - 1) (θ_hat (t - 1) ω) +
          m2plItemInfo α b a (θ_hat (t - 1) ω))⁻¹) avail (j t ω)

theorem isWeightedAOptSelection_def {Ω J : Type*} {d_I d_N : ℕ}
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ)
    (δ : ℝ) (pool : Set J) (j : ℕ → Ω → J)
    (θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) :
    IsWeightedAOptSelection α b δ pool j θ_hat ↔
      ∀ t, 1 ≤ t → ∀ ω,
        let avail : Set J := {a ∈ pool | ∀ s ∈ Finset.Icc 1 (t - 1), a ≠ j s ω}
        j t ω ∈ avail ∧
          IsMinOn (fun a ↦ weightedAOptCriterion δ
            (m2plCumInfo α b (j · ω) (t - 1) (θ_hat (t - 1) ω) +
              m2plItemInfo α b a (θ_hat (t - 1) ω))⁻¹) avail (j t ω) :=
  Iff.rfl

@[simp, grind =]
theorem isWeightedAOptSelection_iff {Ω J : Type*} {d_I d_N : ℕ}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {δ : ℝ} {pool : Set J} {j : ℕ → Ω → J}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} :
    IsWeightedAOptSelection α b δ pool j θ_hat ↔
      ∀ t, 1 ≤ t → ∀ ω,
        let avail : Set J := {a ∈ pool | ∀ s ∈ Finset.Icc 1 (t - 1), a ≠ j s ω}
        j t ω ∈ avail ∧
          IsMinOn (fun a ↦ weightedAOptCriterion δ
            (m2plCumInfo α b (j · ω) (t - 1) (θ_hat (t - 1) ω) +
              m2plItemInfo α b a (θ_hat (t - 1) ω))⁻¹) avail (j t ω) :=
  Iff.rfl

end Assumptions

/-! ### Eigenvalue, Loewner, and Cumulative-Information Helpers -/

section EigenHelpers

private lemma eigenvalues₀_last_mul_norm_sq_le_inner {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (x : EuclideanSpace ℝ ι) :
    hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖x‖ ^ 2 ≤
      ⟪x, B.toEuclideanLin x⟫_ℝ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∑ k : Fin (Fintype.card ι), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x
  have hdiag : ⟪x, B.toEuclideanLin x⟫_ℝ =
      ∑ k : Fin (Fintype.card ι), hB.eigenvalues₀ k * ‖b.repr x k‖ ^ 2 := by
    rw [real_inner_comm]
    simpa only [RCLike.re_to_real, Matrix.IsHermitian.eigenvalues₀] using
      LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
        hT finrank_euclideanSpace x
  rw [hdiag, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (hB.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; have := k.isLt; omega)) (sq_nonneg _)

private lemma smul_one_le_iff_le_eigenvalues₀_last {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (c : ℝ) :
    c • (1 : Matrix ι ι ℝ) ≤ B ↔
      c ≤ hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have h1 : (c • (1 : Matrix ι ι ℝ)).IsHermitian :=
    Matrix.PosDef.one.isHermitian.smul (star_trivial c)
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpsd⟩
    have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
    set lastIdx : Fin (Fintype.card ι) :=
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    set v : EuclideanSpace ℝ ι := hT.eigenvectorBasis finrank_euclideanSpace lastIdx
    have hv_norm : ‖v‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).norm_eq_one lastIdx
    have hv_eig : B.toEuclideanLin v = hB.eigenvalues₀ lastIdx • v :=
      LinearMap.IsSymmetric.apply_eigenvectorBasis hT finrank_euclideanSpace lastIdx
    have hquad := hpsd v.ofLp
    have hinner : star v.ofLp ⬝ᵥ (B - c • (1 : Matrix ι ι ℝ)) *ᵥ v.ofLp =
        ⟪v, (B - c • (1 : Matrix ι ι ℝ)).toEuclideanLin v⟫_ℝ := by
      rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]; simp [star_trivial]
    have hone : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hinner, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone,
      inner_sub_right, hv_eig, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, mul_one] at hquad
    linarith
  · intro hle
    refine ⟨hB.sub h1, fun w ↦ ?_⟩
    set x : EuclideanSpace ℝ ι := WithLp.toLp 2 w
    have hinner : star w ⬝ᵥ (B - c • (1 : Matrix ι ι ℝ)) *ᵥ w =
        ⟪x, B.toEuclideanLin x⟫_ℝ - c * ‖x‖ ^ 2 := by
      rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
      simp [x, star_trivial, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    rw [hinner, sub_nonneg]
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans
      (eigenvalues₀_last_mul_norm_sq_le_inner hB x)

private lemma posDef_of_smul_one_le {ι : Type*} [DecidableEq ι] {B : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 < c) (hle : c • (1 : Matrix ι ι ℝ) ≤ B) : B.PosDef := by
  have hc1 : (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hc
  simpa only [add_sub_cancel] using hc1.add_posSemidef (Matrix.le_iff.mp hle)

private lemma inv_le_inv_smul_one_of_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (hB : B.PosDef)
    (hle : c • (1 : Matrix ι ι ℝ) ≤ B) :
    B⁻¹ ≤ c⁻¹ • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  have hsub : (c⁻¹ • B - (1 : Matrix ι ι ℝ)).PosSemidef := by
    have h1 : ((c⁻¹ * c) • (1 : Matrix ι ι ℝ)) ≤ c⁻¹ • B := by
      simpa only [smul_smul] using smul_le_smul_of_nonneg_left hle (inv_pos.mpr hc).le
    rw [inv_mul_cancel₀ hc.ne', one_smul] at h1
    exact Matrix.le_iff.mp h1
  have hconj := hsub.mul_mul_conjTranspose_same (CFC.sqrt B)⁻¹
  have hsqrt_t : ((CFC.sqrt B)⁻¹)ᴴ = (CFC.sqrt B)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hB.inv_cfc_sqrt_transpose]
  rw [hsqrt_t] at hconj
  have hsq : (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
    nth_rw 2 [← hB.inv_cfc_sqrt_transpose]
    exact hB.inv_cfc_sqrt_mul_transpose
  have hid : (CFC.sqrt B)⁻¹ * (c⁻¹ • B - 1) * (CFC.sqrt B)⁻¹ = c⁻¹ • 1 - B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hB.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt, Matrix.mul_one, hsq]
  rwa [hid] at hconj

/-- Transfer a minimum-eigenvalue lower bound at `θ₁` to a scaled Rayleigh lower bound at `θ₂`
via `m2plCumInfo_loewner_equiv`. -/
theorem m2plCumInfo_rayleigh_lower_of_minEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {J : Type*} (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (seq : ℕ → J) (t : ℕ)
    {θ₁ θ₂ : EuclideanSpace ℝ ι} {c : ℝ}
    (hc : c ≤ ((m2plCumInfo_isHermitian α b seq t θ₁).smul (star_trivial (t : ℝ)⁻¹)).eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h₁ : ∀ a, m2plScalarFisher α b a θ₁ ≤ m₂) (h₂ : ∀ a, m₁ ≤ m2plScalarFisher α b a θ₂)
    (h₁_lo : ∀ a, m₁ ≤ m2plScalarFisher α b a θ₁) (h₂_hi : ∀ a, m2plScalarFisher α b a θ₂ ≤ m₂)
    (v : EuclideanSpace ℝ ι) :
    (m₁ / m₂) * c * ‖v‖ ^ 2 ≤ ⟪v, ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ₂).toEuclideanLin v⟫_ℝ := by
  have hloew := (m2plCumInfo_loewner_equiv α b seq t hm₁ hm₂ θ₁ θ₂ h₁ h₂ h₁_lo h₂_hi).1
  have hloew_t : (m₁ / m₂) • ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ₁) ≤
      (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ₂ := by
    rw [smul_comm]
    exact smul_le_smul_of_nonneg_left hloew (inv_nonneg.mpr (Nat.cast_nonneg t))
  have hc_le := (smul_one_le_iff_le_eigenvalues₀_last
    ((m2plCumInfo_isHermitian α b seq t θ₁).smul (star_trivial (t : ℝ)⁻¹)) c).mpr hc
  have hchain : ((m₁ / m₂) * c) • (1 : Matrix ι ι ℝ) ≤ (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ₂ := by
    rw [← smul_smul]
    exact (smul_le_smul_of_nonneg_left hc_le (div_nonneg hm₁.le hm₂.le)).trans hloew_t
  have hB2 : ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ₂).IsHermitian :=
    (m2plCumInfo_isHermitian α b seq t θ₂).smul (star_trivial (t : ℝ)⁻¹)
  exact (eigenvalues₀_last_mul_norm_sq_le_inner hB2 v).trans' <|
    mul_le_mul_of_nonneg_right ((smul_one_le_iff_le_eigenvalues₀_last hB2 _).mp hchain)
      (sq_nonneg _)

/-- Positive minimum eigenvalue `0 < c ≤ λ_min((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ)` implies
`PosDef`, together with upper bounds on the intentional and nuisance inverse block traces. -/
theorem m2plCumInfo_posDef_and_inv_trace_blocks_le {J : Type*} {d_I d_N : ℕ} [NeZero d_I]
    (α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b : J → ℝ) (seq : ℕ → J) (t : ℕ)
    (θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) {c : ℝ} (hc : 0 < c)
    (hle : c ≤ ((m2plCumInfo_isHermitian α b seq t θ).smul (star_trivial (t : ℝ)⁻¹)).eigenvalues₀
      ⟨Fintype.card (Fin d_I ⊕ Fin d_N) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    ((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ).PosDef ∧
      (((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ)⁻¹).toBlocks₁₁.trace ≤ (d_I : ℝ) * c⁻¹ ∧
      (((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ)⁻¹).toBlocks₂₂.trace ≤ (d_N : ℝ) * c⁻¹ := by
  have hsmul : c • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤
      (t : ℝ)⁻¹ • m2plCumInfo α b seq t θ :=
    (smul_one_le_iff_le_eigenvalues₀_last _ c).mpr hle
  have hpd := posDef_of_smul_one_le hc hsmul
  have hinv_le := inv_le_inv_smul_one_of_smul_one_le hc hpd hsmul
  have hdiag : ∀ i : Fin d_I ⊕ Fin d_N, (((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ)⁻¹) i i ≤ c⁻¹ :=
    fun i ↦ by
      have hsub := (Matrix.le_iff.mp hinv_le).diag_nonneg (i := i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        sub_nonneg] at hsub
      exact hsub
  refine ⟨hpd, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.toBlocks₁₁, Matrix.of_apply]
    calc ∑ i : Fin d_I, (((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ)⁻¹) (Sum.inl i) (Sum.inl i)
        ≤ ∑ _ : Fin d_I, c⁻¹ := Finset.sum_le_sum fun i _ ↦ hdiag (Sum.inl i)
      _ = (d_I : ℝ) * c⁻¹ := by simp [nsmul_eq_mul]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.toBlocks₂₂, Matrix.of_apply]
    calc ∑ i : Fin d_N, (((t : ℝ)⁻¹ • m2plCumInfo α b seq t θ)⁻¹) (Sum.inr i) (Sum.inr i)
        ≤ ∑ _ : Fin d_N, c⁻¹ := Finset.sum_le_sum fun i _ ↦ hdiag (Sum.inr i)
      _ = (d_N : ℝ) * c⁻¹ := by simp [nsmul_eq_mul]

/-- Equivalent Rayleigh/Loewner formulation of `AssEigenGrowth`. -/
theorem assEigenGrowth_iff_smul_one_le {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (P : Measure Ω)
    (j : ℕ → Ω → J) (T : ℕ → ℕ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ ι) :
    AssEigenGrowth α b P j T θ_hat ↔
      ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ᵐ ω ∂P,
        c • (1 : Matrix ι ι ℝ) ≤ (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) (θ_hat (T r) ω) := by
  simp only [assEigenGrowth_iff]
  refine ⟨fun ⟨c, hc, r₀, hr⟩ ↦ ⟨c, hc, r₀, fun r hr0 ↦ (hr r hr0).mono fun ω hω ↦ ?_⟩,
    fun ⟨c, hc, r₀, hr⟩ ↦ ⟨c, hc, r₀, fun r hr0 ↦ (hr r hr0).mono fun ω hω ↦ ?_⟩⟩
  · exact (smul_one_le_iff_le_eigenvalues₀_last _ c).mpr hω
  · exact (smul_one_le_iff_le_eigenvalues₀_last _ c).mp hω

/-- Under item-type reuse (R1), `AssEigenGrowth` implies `AssDimension` (Assumption 4). -/
theorem assDimension_of_assEigenGrowth {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (τ : J → Fin M)
    (α₀ : Fin M → EuclideanSpace ℝ ι) {α : J → EuclideanSpace ℝ ι} (hα : α = α₀ ∘ τ)
    (b : J → ℝ) (j : ℕ → Ω → J) (T : ℕ → ℕ) (θ_hat : ℕ → Ω → EuclideanSpace ℝ ι)
    (hEigen : AssEigenGrowth α b P j T θ_hat) :
    AssDimension α₀ := by
  rw [assDimension_iff]
  obtain ⟨c, hc, r₀, hr⟩ := (assEigenGrowth_iff_smul_one_le α b P j T θ_hat).mp hEigen
  obtain ⟨ω, hω⟩ := (hr r₀ le_rfl).exists
  have hpd : ((T r₀ : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r₀) (θ_hat (T r₀) ω)).PosDef :=
    posDef_of_smul_one_le hc hω
  have hT_ne : (T r₀ : ℝ) ≠ 0 := by
    intro h0
    have hzero : (T r₀ : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r₀) (θ_hat (T r₀) ω) = 0 := by
      simp [h0]
    rw [hzero] at hpd
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hlt := hpd.diag_pos (i := i₀)
    simp at hlt
  have hpd_unscaled : (m2plCumInfo α b (j · ω) (T r₀) (θ_hat (T r₀) ω)).PosDef := by
    have ht_pos : 0 < (T r₀ : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) hT_ne.symm
    simpa [smul_smul, hT_ne] using hpd.smul ht_pos
  have hspan := (m2plCumInfo_posDef_iff_span α b (j · ω) (T r₀) (θ_hat (T r₀) ω)).mp hpd_unscaled
  refine top_unique ?_
  rw [← hspan]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, _, rfl⟩
  rw [hα]
  exact ⟨τ a, rfl⟩

end EigenHelpers

/-! ### 2. Modified Regularity Conditions (B.1, B.5, B.10--B.15), M2PL ULLN, and Lemma B.6 -/

section ModifiedConditions

section CondDefs

variable {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)

/-- Regular Bernoulli response measure `m2plResponseMeasure α b j θ` on `Bool` with success
probability `m2plProb α b j θ`. -/
def m2plResponseMeasure (j : J) (θ : EuclideanSpace ℝ ι) : Measure Bool :=
  bernoulliMeasure true false
    ⟨m2plProb α b j θ, (m2plProb_pos α b j θ).le, (m2plProb_lt_one α b j θ).le⟩

theorem m2plResponseMeasure_def (j : J) (θ : EuclideanSpace ℝ ι) :
    m2plResponseMeasure α b j θ = bernoulliMeasure true false
      ⟨m2plProb α b j θ, (m2plProb_pos α b j θ).le, (m2plProb_lt_one α b j θ).le⟩ := rfl

instance instIsProbabilityMeasure_m2plResponseMeasure (j : J) (θ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (m2plResponseMeasure α b j θ) := by
  rw [m2plResponseMeasure_def]; infer_instance

@[simp]
theorem integral_m2plResponseMeasure (j : J) (θ : EuclideanSpace ℝ ι) (f : Bool → ℝ) :
    ∫ y : Bool, f y ∂(m2plResponseMeasure α b j θ) =
      m2plProb α b j θ * f true + (1 - m2plProb α b j θ) * f false := by
  rw [m2plResponseMeasure_def, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]

/-- Regular conditional average log-likelihood
`M(θ; \bar{π}_t) = t⁻¹ ∑_{s=1}^t E_{Y ~ f_{θ_star, j_s}}[log f_{θ, j_s}(Y)]`. -/
def m2plCondExpAvgLogLik (θ_star : EuclideanSpace ℝ ι) (seq : ℕ → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
    ∫ y : Bool, m2plLogLik α b (seq s) θ y ∂(m2plResponseMeasure α b (seq s) θ_star)

theorem m2plCondExpAvgLogLik_def (θ_star : EuclideanSpace ℝ ι) (seq : ℕ → J) (t : ℕ)
    (θ : EuclideanSpace ℝ ι) :
    m2plCondExpAvgLogLik α b θ_star seq t θ =
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
        ∫ y : Bool, m2plLogLik α b (seq s) θ y ∂(m2plResponseMeasure α b (seq s) θ_star) := rfl

theorem m2plCondExpAvgLogLik_sub_eq_avg_m2plKL (θ_star : EuclideanSpace ℝ ι) (seq : ℕ → J)
    (t : ℕ) (θ : EuclideanSpace ℝ ι) :
    m2plCondExpAvgLogLik α b θ_star seq t θ_star - m2plCondExpAvgLogLik α b θ_star seq t θ =
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t, m2plKL α b (seq s) θ_star θ := by
  simp only [m2plCondExpAvgLogLik_def, ← mul_sub, ← Finset.sum_sub_distrib,
    integral_m2plResponseMeasure]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [m2plKL_eq_expectation_sub]
  ring

omit α in
/-- Reparametrized M2PL Bernoulli density `h_{ξ, j}(y)` as a function of the linear predictor
`ξ = ⟪α j, θ⟫_ℝ`. -/
def m2plReparamDensity (j : J) (ξ : ℝ) (y : Bool) : ℝ :=
  if y then Real.sigmoid (ξ - b j) else 1 - Real.sigmoid (ξ - b j)

omit α in
theorem m2plReparamDensity_def (j : J) (ξ : ℝ) (y : Bool) :
    m2plReparamDensity b j ξ y =
      if y then Real.sigmoid (ξ - b j) else 1 - Real.sigmoid (ξ - b j) := rfl

omit α in
@[simp, grind =]
theorem m2plReparamDensity_true (j : J) (ξ : ℝ) :
    m2plReparamDensity b j ξ true = Real.sigmoid (ξ - b j) := rfl

omit α in
@[simp, grind =]
theorem m2plReparamDensity_false (j : J) (ξ : ℝ) :
    m2plReparamDensity b j ξ false = 1 - Real.sigmoid (ξ - b j) := rfl

omit α in
theorem m2plReparamDensity_pos (j : J) (ξ : ℝ) (y : Bool) :
    0 < m2plReparamDensity b j ξ y := by
  cases y <;> simp [Real.sigmoid_pos, sub_pos, Real.sigmoid_lt_one]

theorem m2plDensity_eq_m2plReparamDensity (j : J) (θ : EuclideanSpace ℝ ι) (y : Bool) :
    m2plDensity α b j θ y = m2plReparamDensity b j ⟪α j, θ⟫_ℝ y := by
  cases y <;> simp [m2plProb_def]

end CondDefs

section CondPredicates

open scoped Gradient Matrix.Norms.L2Operator

/-- Condition B.5 (`\label{c:c5}` / `\label{lemma:lemma1}`) for `weightedAOptCriterion δ`. -/
def M2PLCondB5 (d_I d_N : ℕ) [NeZero d_I] (δ : ℝ) : Prop :=
  ConvexOn ℝ {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ | S.PosDef}
      (weightedAOptCriterion δ) ∧
  ContinuousOn (fderiv ℝ (fun X : selfAdjoint
      (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
      weightedAOptCriterion δ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ)))
    {X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) |
      (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef} ∧
  ContinuousOn (fderiv ℝ (fderiv ℝ (fun X : selfAdjoint
      (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ↦
      weightedAOptCriterion δ (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ))))
    {X : selfAdjoint (Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) |
      (X : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ).PosDef} ∧
  MonotoneOn (weightedAOptCriterion δ)
    {S : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ | S.PosDef} ∧
  TauCeti.conditionNumber (weightSqDiag d_I d_N δ) ≤ δ⁻¹ ∧
  (∀ (f : ℕ → Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) (hpd : ∀ n, (f n).PosDef),
    Tendsto (fun n ↦ (hpd n).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) atTop atTop →
    Tendsto (fun n ↦ weightedAOptCriterion δ (f n)) atTop atTop)

theorem m2plCondB5_satisfied (d_I d_N : ℕ) [NeZero d_I] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    M2PLCondB5 d_I d_N δ :=
  ⟨weightedAOpt_convexOn_posDef δ, continuousOn_fderiv_weightedAOpt δ,
    continuousOn_fderiv_fderiv_weightedAOpt δ, weightedAOpt_monotoneOn_posDef hδ0.le,
    conditionNumber_weightSqDiag_le d_I d_N hδ0 hδ1,
    fun _ hpd hlim ↦ tendsto_weightedAOpt_atTop_of_tendsto_eigenvalues₀ hδ0 hδ1 hpd hlim⟩

/-- Condition B.10 (`\label{c:c2'}`, Modified Assumption 2): parameter-independent support,
existence of score and Hessian, uniform Lipschitz bounds on gradient and Hessian over `Θ`, and
uniform expectation bounds under `f_{θ_star, j}`. -/
def M2PLModCondB10 {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (θ_star : EuclideanSpace ℝ ι) : Prop :=
  (∀ j θ₁ θ₂, {y : Bool | 0 < m2plDensity α b j θ₁ y} =
      {y : Bool | 0 < m2plDensity α b j θ₂ y}) ∧
  (∀ j θ (y : Bool), 0 < m2plDensity α b j θ y →
    DifferentiableAt ℝ (fun v ↦ m2plLogLik α b j v y) θ ∧
    DifferentiableAt ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j w y) v) θ) ∧
  (∃ C_Ψ1 C_Ψ2 : ℝ, 0 ≤ C_Ψ1 ∧ 0 ≤ C_Ψ2 ∧
    (∀ j, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y : Bool,
      ‖∇ (fun v ↦ m2plLogLik α b j v y) θ₁ - ∇ (fun v ↦ m2plLogLik α b j v y) θ₂‖ ≤
        C_Ψ1 * ‖θ₁ - θ₂‖) ∧
    (∀ j, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y : Bool,
      ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j w y) v) θ₁ -
        fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j w y) v) θ₂‖ ≤
        C_Ψ2 * ‖θ₁ - θ₂‖)) ∧
  (∃ B₁ B₂ : ℝ,
    (∀ j, ∀ θ ∈ Θ, ∫ y : Bool, ‖∇ (fun v ↦ m2plLogLik α b j v y) θ‖ ^ 2 ∂
      (m2plResponseMeasure α b j θ_star) ≤ B₁) ∧
    (∀ j, ∀ θ ∈ Θ, ∫ y : Bool, ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j w y) v) θ‖ ∂
      (m2plResponseMeasure α b j θ_star) ≤ B₂))

/-- Condition B.11 (`\label{c:c3'}`, Modified Assumption 3): Fisher information score-covariance
and negative-Hessian identities, `C¹` smoothness of `I_j(θ)` via `toEuclideanCLM`, and uniform
minimum-eigenvalue lower bound `c₀ > 0` for `(T r)⁻¹ • Λ_{T r}(θ)` over `θ ∈ Θ`. -/
def M2PLModCondB11 {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (Θ : Set (EuclideanSpace ℝ ι))
    (P : Measure Ω) (j : ℕ → Ω → J) (T : ℕ → ℕ) : Prop :=
  (∀ j_val θ r c, m2plItemInfo α b j_val θ r c =
    ∫ y : Bool, (∇ (fun v ↦ m2plLogLik α b j_val v y) θ) r *
      (∇ (fun v ↦ m2plLogLik α b j_val v y) θ) c ∂(m2plResponseMeasure α b j_val θ)) ∧
  (∀ j_val θ, Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plItemInfo α b j_val θ) =
    -∫ y : Bool, fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j_val w y) v) θ ∂
      (m2plResponseMeasure α b j_val θ)) ∧
  (∀ j_val, ContDiff ℝ 1 (fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plItemInfo α b j_val θ))) ∧
  (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ᵐ ω ∂P, ∀ θ ∈ Θ,
    c₀ ≤ ((m2plCumInfo_isHermitian α b (j · ω) (T r) θ).smul
      (star_trivial (T r : ℝ)⁻¹)).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)

/-- Condition B.12 (`\label{c:c4'}`, Modified Assumption 4): uniform martingale law of large
numbers `sup_{θ ∈ Θ} |ℓ_{T r}(θ) - M(θ; \bar{π}_{T r})| → 0` almost surely. -/
def M2PLModCondB12 {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) (Θ : Set (EuclideanSpace ℝ ι))
    (θ_star : EuclideanSpace ℝ ι) (P : Measure Ω)
    (j : ℕ → Ω → J) (Y : ℕ → Ω → Bool) (T : ℕ → ℕ) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun r ↦ sSup (Set.range fun θ : Θ ↦
    |m2plAvgLogLik α b (j · ω) (Y · ω) (T r) θ.1 -
      m2plCondExpAvgLogLik α b θ_star (j · ω) (T r) θ.1|)) atTop (𝓝 0)

/-- Condition B.13 (`\label{c:c6a'}`, Modified Assumption 6A): single-index reparametrization
`f_{θ, j} = h_{⟪α j, θ⟫, j}` with strictly positive scalar Fisher information along `Θ`. -/
def M2PLModCondB13 {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∃ h : J → ℝ → Bool → ℝ,
    (∀ j ξ y, h j ξ y = m2plReparamDensity b j ξ y) ∧
    (∀ j θ y, m2plDensity α b j θ y = h j ⟪α j, θ⟫_ℝ y) ∧
    (∀ j, ∀ θ ∈ Θ,
      0 < ∫ y : Bool, (deriv (fun x ↦ Real.log (h j x y)) ⟪α j, θ⟫_ℝ) ^ 2 ∂
        (m2plResponseMeasure α b j θ) ∧
      ∫ y : Bool, (deriv (fun x ↦ Real.log (h j x y)) ⟪α j, θ⟫_ℝ) ^ 2 ∂
        (m2plResponseMeasure α b j θ) =
      -∫ y : Bool, deriv (deriv (fun x ↦ Real.log (h j x y))) ⟪α j, θ⟫_ℝ ∂
        (m2plResponseMeasure α b j θ))

/-- Condition B.14 (`\label{c:c7a'}`, Modified Assumption 7A): uniform quadratic KL lower bound
`D_KL(f_{θ_star, j} ‖ f_{θ, j}) ≥ C_ξ (⟪α j, θ_star⟫ - ⟪α j, θ⟫)²` over `j` and `θ ∈ Θ`. -/
def M2PLModCondB14 {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (θ_star : EuclideanSpace ℝ ι) : Prop :=
  ∃ C_ξ : ℝ, 0 < C_ξ ∧ ∀ j, ∀ θ ∈ Θ,
    C_ξ * (⟪α j, θ_star⟫_ℝ - ⟪α j, θ⟫_ℝ) ^ 2 ≤ m2plKL α b j θ_star θ

/-- Condition B.15 (`\label{c:c7b'}`, Modified Assumption 7B): uniform Fisher-quadratic lower bound
on average KL divergence over any `T r`-element subset `A ⊆ J`. -/
def M2PLModCondB15 {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (θ_star : EuclideanSpace ℝ ι) (T : ℕ → ℕ) : Prop :=
  ∃ C_tilde_KL : ℝ, 0 < C_tilde_KL ∧ ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : Finset J, A.card = T r →
    ∀ θ ∈ Θ, C_tilde_KL * ((T r : ℝ)⁻¹ * ∑ a ∈ A,
      (θ - θ_star).ofLp ⬝ᵥ (m2plItemInfo α b a θ_star *ᵥ (θ - θ_star).ofLp)) ≤
      (T r : ℝ)⁻¹ * ∑ a ∈ A, m2plKL α b a θ_star θ

end CondPredicates

/-- **M2PL Uniform Martingale Law of Large Numbers**: under `AssCompact`, `AssUniformBounds`, and
an adaptive M2PL Bernoulli process, `sup_{θ ∈ Θ} |ℓ_{T r}(θ) - M(θ; \bar{π}_{T r})| → 0`
almost surely for any sequence `T r → ∞`. -/
theorem m2pl_ae_tendsto_sSup_avgLogLik_sub_condExp_zero
    {Ω J ι : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ ι} {b : J → ℝ} {Θ : Set (EuclideanSpace ℝ ι)}
    {θ_star : EuclideanSpace ℝ ι} {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop)
    (hΘ_comp : IsCompact Θ) (hUnif : AssUniformBounds α b) :
    M2PLModCondB12 α b Θ θ_star P j Y T := by
  classical
  let e : Encodable J := Encodable.ofCountable J
  obtain ⟨C_α, _, hCα_nn, _, hα_bdd, hb_bdd⟩ := hUnif
  obtain ⟨C_ℓ, hCℓ_pos, hℓ_bdd⟩ := m2plLogLik_abs_le_of_compact α b hΘ_comp hα_bdd hb_bdd
  let Y' : ℕ → Ω → ℝ := fun s ω ↦ if Y s ω then (1 : ℝ) else 0
  let j' : ℕ → Ω → ℕ := fun s ω ↦ e.encode (j s ω)
  let p_code : ℕ → unitInterval := fun a ↦
    match e.decode a with
    | some ja => ⟨m2plProb α b ja θ_star, (m2plProb_pos α b ja θ_star).le,
        (m2plProb_lt_one α b ja θ_star).le⟩
    | none => 0
  let μ : ℕ → Measure ℝ := fun a ↦ bernoulliMeasure (1 : ℝ) 0 (p_code a)
  let h_fn : ℕ → EuclideanSpace ℝ ι → ℝ → ℝ := fun a θ y ↦
    match e.decode a with
    | some ja => if y = 1 then m2plLogLik α b ja θ true else m2plLogLik α b ja θ false
    | none => 0
  have hY'_sm : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (Y' s) := fun s hs ↦ by
    let _ : MeasurableSpace Ω := ℱ s
    exact (measurable_const.ite ((hproc s hs).2.1 (measurableSet_singleton true))
      measurable_const).stronglyMeasurable
  have hj'_meas : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (j' s) := fun s hs ↦
    (measurable_of_countable e.encode).comp (hproc s hs).1
  have h_law : ∀ s, 1 ≤ s → ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ y, |f y| ≤ B) →
      P[fun ω ↦ f (Y' s ω) | ℱ (s - 1)] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(μ (j' s ω)) := by
    intro s hs f _ _
    let g : J → Bool → ℝ := fun _ b_val ↦ f (if b_val then (1 : ℝ) else 0)
    have hce := condExp_adaptive_binary hproc hs (g := g)
      (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _)
    refine hce.trans (ae_of_all _ fun ω ↦ ?_)
    have hdec : e.decode (j' s ω) = some (j s ω) := e.encodek (j s ω)
    simp only [μ, p_code, j', hdec, integral_bernoulliMeasure, smul_eq_mul, g]
    simp
  have hh_meas : ∀ a, ∀ θ ∈ Θ, Measurable (h_fn a θ) := fun a _ _ ↦ by
    dsimp only [h_fn]
    cases e.decode a with
    | none => exact measurable_const
    | some _ => exact measurable_const.ite (measurableSet_singleton (1 : ℝ)) measurable_const
  have hh_cont : ∀ a y, ContinuousOn (fun θ ↦ h_fn a θ y) Θ := fun a y ↦ by
    dsimp only [h_fn]
    cases e.decode a with
    | none => exact continuousOn_const
    | some ja =>
      split_ifs
      · exact (continuous_m2plLogLik α b ja true).continuousOn
      · exact (continuous_m2plLogLik α b ja false).continuousOn
  have hF_bdd : ∀ a, ∀ θ ∈ Θ, ∀ y, |h_fn a θ y| ≤ C_ℓ := fun a θ hθ y ↦ by
    dsimp only [h_fn]
    cases e.decode a with
    | none => rw [abs_zero]; exact hCℓ_pos.le
    | some ja =>
      split_ifs
      · exact hℓ_bdd ja θ hθ true
      · exact hℓ_bdd ja θ hθ false
  have hF_mom : ∀ a, ∫ _ : ℝ, |C_ℓ| ^ (2 + (1 : ℝ)) ∂(μ a) ≤ C_ℓ ^ 3 + 1 := fun a ↦ by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul, abs_of_pos hCℓ_pos]
    norm_num
  have hΨ_lip : ∀ a, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y, |h_fn a θ₁ y - h_fn a θ₂ y| ≤ C_α * dist θ₁ θ₂ :=
    fun a θ₁ _ θ₂ _ y ↦ by
      dsimp only [h_fn]
      cases e.decode a with
      | none => simp [mul_nonneg hCα_nn dist_nonneg]
      | some ja =>
        rw [dist_eq_norm]
        split_ifs
        · exact (abs_m2plLogLik_sub_le α b ja θ₁ θ₂ true).trans
            (mul_le_mul_of_nonneg_right (hα_bdd ja) (norm_nonneg _))
        · exact (abs_m2plLogLik_sub_le α b ja θ₁ θ₂ false).trans
            (mul_le_mul_of_nonneg_right (hα_bdd ja) (norm_nonneg _))
  have hΨ_mom : ∀ a, ∫ _ : ℝ, |C_α| ∂(μ a) ≤ C_α := fun a ↦ by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul, abs_of_nonneg hCα_nn]
  have hulln := ae_tendsto_sSup_avg_sub_condExp_zero_of_compact (η := 1) (C_F := C_ℓ ^ 3 + 1)
    (C_Ψ := C_α) zero_lt_one (by positivity) hCα_nn hΘ_comp hY'_sm hj'_meas
    (fun _ ↦ inferInstance) h_law hh_meas hh_cont hF_bdd (fun _ ↦ integrable_const _) hF_mom
    hΨ_lip (fun _ ↦ integrable_const _) hΨ_mom
  refine hulln.mono fun ω hω ↦ (hω.comp hT_top).congr fun r ↦ ?_
  dsimp only [Function.comp_def]
  congr 2
  ext θ
  have hsum_eq :
      ∑ s ∈ Finset.Icc 1 (T r), (h_fn (j' s ω) θ.1 (Y' s ω) -
        ∫ y, h_fn (j' s ω) θ.1 y ∂(μ (j' s ω))) =
      m2plTotalLogLik α b (j · ω) (Y · ω) (T r) θ.1 -
        ∑ s ∈ Finset.Icc 1 (T r),
          ∫ y : Bool, m2plLogLik α b (j s ω) θ.1 y ∂(m2plResponseMeasure α b (j s ω) θ_star) := by
    rw [m2plTotalLogLik_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hdec : e.decode (j' s ω) = some (j s ω) := e.encodek (j s ω)
    have hlhs : h_fn (j' s ω) θ.1 (Y' s ω) = m2plLogLik α b (j s ω) θ.1 (Y s ω) := by
      dsimp only [h_fn, j', Y']; rw [hdec]; cases Y s ω <;> simp
    have hrhs : ∫ y, h_fn (j' s ω) θ.1 y ∂(μ (j' s ω)) =
        ∫ y : Bool, m2plLogLik α b (j s ω) θ.1 y ∂(m2plResponseMeasure α b (j s ω) θ_star) := by
      have hfn_eq : h_fn (j' s ω) θ.1 = fun y : ℝ ↦
          if y = 1 then m2plLogLik α b (j s ω) θ.1 true else m2plLogLik α b (j s ω) θ.1 false := by
        ext y; simp only [h_fn, j', hdec]
      have hp_eq : (p_code (j' s ω) : ℝ) = m2plProb α b (j s ω) θ_star := by
        simp [p_code, j', hdec]
      rw [hfn_eq, show μ (j' s ω) = bernoulliMeasure (1 : ℝ) 0 (p_code (j' s ω)) from rfl,
        integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul, hp_eq, integral_m2plResponseMeasure]
      simp
    rw [hlhs, hrhs]
  rw [hsum_eq, mul_sub, ← m2plAvgLogLik_def, ← m2plCondExpAvgLogLik_def]

private lemma hasDerivAt_log_m2plReparamDensity {J : Type*} (b : J → ℝ) (j : J) (ξ : ℝ)
    (y : Bool) :
    HasDerivAt (fun x ↦ Real.log (m2plReparamDensity b j x y))
      ((if y then (1 : ℝ) else 0) - Real.sigmoid (ξ - b j)) ξ := by
  have h1pe : ∀ x : ℝ, 0 < 1 + Real.exp (x - b j) := fun x ↦ by positivity
  have hlog_eq : ∀ x : ℝ, Real.log (m2plReparamDensity b j x y) =
      (if y then (1 : ℝ) else 0) * (x - b j) - Real.log (1 + Real.exp (x - b j)) := fun x ↦ by
    cases y
    · simp only [m2plReparamDensity_false, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_sub]
      rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, Real.log_inv]
    · simp only [m2plReparamDensity_true, ↓reduceIte, one_mul]
      have hsig : Real.sigmoid (x - b j) = Real.exp (x - b j) / (1 + Real.exp (x - b j)) := by
        rw [Real.sigmoid_def, Real.exp_neg]; field_simp; ring
      rw [hsig, Real.log_div (Real.exp_ne_zero _) (h1pe x).ne', Real.log_exp]
  rw [funext hlog_eq]
  have haff : HasDerivAt (fun x : ℝ ↦ x - b j) 1 ξ := (hasDerivAt_id ξ).sub_const (b j)
  have h1 : HasDerivAt (fun x : ℝ ↦ (if y then (1 : ℝ) else 0) * (x - b j))
      (if y then (1 : ℝ) else 0) ξ := by
    simpa only [mul_one] using haff.const_mul (if y then (1 : ℝ) else 0)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp (x - b j)))
      (Real.sigmoid (ξ - b j)) ξ := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_one_add_exp (ξ - b j)).comp ξ haff
  exact h1.sub h2

private lemma hasDerivAt_deriv_log_m2plReparamDensity {J : Type*} (b : J → ℝ) (j : J)
    (ξ : ℝ) (y : Bool) :
    HasDerivAt (deriv (fun x ↦ Real.log (m2plReparamDensity b j x y)))
      (-(Real.sigmoid (ξ - b j) * (1 - Real.sigmoid (ξ - b j)))) ξ := by
  have heq : deriv (fun x ↦ Real.log (m2plReparamDensity b j x y)) =
      fun x ↦ (if y then (1 : ℝ) else 0) - Real.sigmoid (x - b j) :=
    funext fun x ↦ (hasDerivAt_log_m2plReparamDensity b j x y).deriv
  rw [heq]
  have haff : HasDerivAt (fun x : ℝ ↦ x - b j) 1 ξ := (hasDerivAt_id ξ).sub_const (b j)
  simpa only [Function.comp_def, mul_one] using
    ((Real.hasDerivAt_sigmoid (ξ - b j)).comp ξ haff).const_sub _

section L2OpHelpers

open scoped Matrix.Norms.L2Operator Gradient

private lemma norm_fderiv_grad_m2plLogLik_sub_le {J ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) {C_Ψ2 : ℝ} (j_val : J)
    (θ₁ θ₂ : EuclideanSpace ℝ ι) (y : Bool)
    (hinfo : ‖m2plItemInfo α b j_val θ₁ - m2plItemInfo α b j_val θ₂‖ ≤ C_Ψ2 * ‖θ₁ - θ₂‖) :
    ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j_val w y) v) θ₁ -
      fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j_val w y) v) θ₂‖ ≤ C_Ψ2 * ‖θ₁ - θ₂‖ := by
  rw [(m2plLogLik_hasFDerivAt_grad α b j_val θ₁ y).fderiv,
    (m2plLogLik_hasFDerivAt_grad α b j_val θ₂ y).fderiv, neg_sub_neg, ← map_sub,
    Matrix.l2_opNorm_toEuclideanCLM]
  simpa only [norm_sub_rev] using hinfo

private lemma norm_fderiv_grad_m2plLogLik_le {J ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : J → EuclideanSpace ℝ ι) (b : J → ℝ) {C_op : ℝ} (j_val : J)
    (θ : EuclideanSpace ℝ ι) (y : Bool) (hinfo : ‖m2plItemInfo α b j_val θ‖ ≤ C_op) :
    ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j_val w y) v) θ‖ ≤ C_op := by
  rw [(m2plLogLik_hasFDerivAt_grad α b j_val θ y).fderiv, norm_neg,
    Matrix.l2_opNorm_toEuclideanCLM]
  exact hinfo

end L2OpHelpers

open scoped Gradient in
/-- **Lemma B.6 (`\label{lemma:lemma6}`)**: under `AssCompact`, `AssEigenGrowth`,
`AssUniformBounds`, and `T r → ∞`, Conditions B.1, B.5, and B.10--B.15 all hold for the M2PL
model. -/
theorem lemma6_r2_conditions_satisfied
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hUnif : AssUniformBounds α b)
    (hθ_hat_mem : ∀ r ω, θ_hat (T r) ω ∈ Θ) :
    AssCompact Θ θ_star ∧
    M2PLCondB5 d_I d_N δ ∧
    M2PLModCondB10 α b Θ θ_star ∧
    M2PLModCondB11 α b Θ P j T ∧
    M2PLModCondB12 α b Θ θ_star P j Y T ∧
    M2PLModCondB13 α b Θ ∧
    M2PLModCondB14 α b Θ θ_star ∧
    M2PLModCondB15 α b Θ θ_star T := by
  have ⟨hΘ_ne, hΘ_comp, hΘ_conv, hθ_int⟩ := hCompact
  have ⟨C_α, C_b, _, _, hα_bdd, hb_bdd⟩ := hUnif
  obtain ⟨_, hgrad_bdd, _, ⟨C_Ψ1, hCΨ1, hgrad_lip⟩, ⟨C_Ψ2, hCΨ2, hinfo_lip⟩,
    m₁, m₂, hm₁_pos, hm₁₂, _, hm_bounds, ⟨C_op, _, hinfo_bdd⟩, _⟩ :=
    exists_m2pl_uniform_bounds α b hΘ_ne hΘ_comp hα_bdd hb_bdd
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos hm₁₂
  refine ⟨hCompact, m2plCondB5_satisfied d_I d_N hδ0 hδ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun j_val θ₁ θ₂ ↦ ?_, fun j_val θ y _ ↦ ?_,
      ⟨C_Ψ1, C_Ψ2, hCΨ1.le, hCΨ2.le, fun j_val θ₁ _ θ₂ _ y ↦ hgrad_lip j_val θ₁ θ₂ y,
        fun j_val θ₁ _ θ₂ _ y ↦
          norm_fderiv_grad_m2plLogLik_sub_le α b j_val θ₁ θ₂ y (hinfo_lip j_val θ₁ θ₂).1⟩,
      ⟨C_α ^ 2, C_op, fun j_val θ _ ↦ ?_, fun j_val θ hθ ↦ ?_⟩⟩
    · ext y; simp [m2plDensity_pos]
    · exact ⟨(m2plLogLik_hasGradientAt α b j_val θ y).differentiableAt,
        (m2plLogLik_hasFDerivAt_grad α b j_val θ y).differentiableAt⟩
    · have hpt : ∀ y : Bool, ‖∇ (fun v ↦ m2plLogLik α b j_val v y) θ‖ ^ 2 ≤ C_α ^ 2 := fun y ↦
        pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd j_val θ y) 2
      rw [integral_m2plResponseMeasure]
      nlinarith [m2plProb_nonneg α b j_val θ_star, m2plProb_lt_one α b j_val θ_star,
        hpt true, hpt false]
    · have hpt : ∀ y : Bool,
          ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j_val w y) v) θ‖ ≤ C_op := fun y ↦
        norm_fderiv_grad_m2plLogLik_le α b j_val θ y (hinfo_bdd j_val θ hθ)
      rw [integral_m2plResponseMeasure]
      calc m2plProb α b j_val θ_star *
              ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j_val w true) v) θ‖ +
            (1 - m2plProb α b j_val θ_star) *
              ‖fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j_val w false) v) θ‖
          ≤ m2plProb α b j_val θ_star * C_op + (1 - m2plProb α b j_val θ_star) * C_op :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hpt true) (m2plProb_nonneg α b j_val θ_star))
              (mul_le_mul_of_nonneg_left (hpt false)
                (sub_nonneg.mpr (m2plProb_lt_one α b j_val θ_star).le))
        _ = C_op := by ring
  · refine ⟨fun j_val θ r c ↦ ?_, fun j_val θ ↦ ?_, fun j_val ↦ ?_, ?_⟩
    · rw [integral_m2plResponseMeasure, m2plItemInfo_apply, m2plScalarFisher_def]
      simp only [m2plLogLik_gradient, PiLp.smul_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
      ring
    · have hfn : (fun y : Bool ↦ fderiv ℝ (fun v ↦ ∇ (fun w ↦ m2plLogLik α b j_val w y) v) θ) =
          fun _ ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plItemInfo α b j_val θ)) :=
        funext fun y ↦ (m2plLogLik_hasFDerivAt_grad α b j_val θ y).fderiv
      rw [hfn, integral_const, probReal_univ, one_smul, neg_neg]
    · have hfn : (fun θ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (m2plItemInfo α b j_val θ)) =
          fun θ ↦ (Real.sigmoid (⟪α j_val, θ⟫_ℝ - b j_val) *
            (1 - Real.sigmoid (⟪α j_val, θ⟫_ℝ - b j_val))) •
            Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec (α j_val).ofLp (α j_val).ofLp) := by
        ext θ v i
        simp [m2plItemInfo_def, m2plScalarFisher_def, m2plProb_def]
      rw [hfn]
      have hlin : ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) ↦
          ⟪α j_val, θ⟫_ℝ - b j_val) := ((innerSL ℝ (α j_val)).contDiff).sub contDiff_const
      have hsig : ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) ↦
          Real.sigmoid (⟪α j_val, θ⟫_ℝ - b j_val)) :=
        (contDiff_sigmoid.of_le le_top).comp hlin
      exact (hsig.mul (contDiff_const.sub hsig)).smul contDiff_const
    · obtain ⟨c, hc_pos, r₀, hr⟩ := hEigen
      refine ⟨(m₁ / m₂) * c, by positivity, r₀, fun r hr0 ↦ ?_⟩
      filter_upwards [hr r hr0] with ω hω θ hθ
      have hray : ∀ v : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N),
          (m₁ / m₂) * c * ‖v‖ ^ 2 ≤
            ⟪v, ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ).toEuclideanLin v⟫_ℝ :=
        m2plCumInfo_rayleigh_lower_of_minEigenvalue α b (j · ω) (T r) hω hm₁_pos hm₂_pos
          (fun a ↦ (hm_bounds a (θ_hat (T r) ω) (hθ_hat_mem r ω)).2)
          (fun a ↦ (hm_bounds a θ hθ).1)
          (fun a ↦ (hm_bounds a (θ_hat (T r) ω) (hθ_hat_mem r ω)).1)
          (fun a ↦ (hm_bounds a θ hθ).2)
      have hB := (m2plCumInfo_isHermitian α b (j · ω) (T r) θ).smul (star_trivial (T r : ℝ)⁻¹)
      have hle1 : ((m₁ / m₂) * c) • (1 : Matrix (Fin d_I ⊕ Fin d_N) (Fin d_I ⊕ Fin d_N) ℝ) ≤
          (T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ := by
        rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hB.sub (Matrix.PosDef.one.isHermitian.smul (star_trivial _)), fun w ↦ ?_⟩
        set v : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N) := WithLp.toLp 2 w
        have hinner : star w ⬝ᵥ ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ -
            ((m₁ / m₂) * c) • (1 : Matrix _ _ ℝ)) *ᵥ w =
            ⟪v, ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ).toEuclideanLin v⟫_ℝ -
              (m₁ / m₂) * c * ‖v‖ ^ 2 := by
          rw [← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
          simp [v, star_trivial, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
        rw [hinner, sub_nonneg]
        exact hray v
      exact (smul_one_le_iff_le_eigenvalues₀_last hB ((m₁ / m₂) * c)).mp hle1
  · exact m2pl_ae_tendsto_sSup_avgLogLik_sub_condExp_zero hproc hT_top hΘ_comp hUnif
  · refine ⟨m2plReparamDensity b, fun _ _ _ ↦ rfl, m2plDensity_eq_m2plReparamDensity α b,
      fun j_val θ _ ↦ ?_⟩
    have hd1 : ∀ y : Bool, deriv (fun x ↦ Real.log (m2plReparamDensity b j_val x y))
        ⟪α j_val, θ⟫_ℝ = (if y then (1 : ℝ) else 0) - m2plProb α b j_val θ := fun y ↦ by
      simpa only [m2plProb_def] using
        (hasDerivAt_log_m2plReparamDensity b j_val ⟪α j_val, θ⟫_ℝ y).deriv
    have hd2 : ∀ y : Bool, deriv (deriv (fun x ↦ Real.log (m2plReparamDensity b j_val x y)))
        ⟪α j_val, θ⟫_ℝ = -m2plScalarFisher α b j_val θ := fun y ↦ by
      simpa only [m2plScalarFisher_def, m2plProb_def] using
        (hasDerivAt_deriv_log_m2plReparamDensity b j_val ⟪α j_val, θ⟫_ℝ y).deriv
    rw [integral_m2plResponseMeasure, integral_m2plResponseMeasure]
    simp only [hd1, hd2, ↓reduceIte, Bool.false_eq_true]
    have hcalc : m2plProb α b j_val θ * (1 - m2plProb α b j_val θ) ^ 2 +
        (1 - m2plProb α b j_val θ) * (0 - m2plProb α b j_val θ) ^ 2 =
        m2plScalarFisher α b j_val θ := by rw [m2plScalarFisher_def]; ring
    have hcalc2 : -(m2plProb α b j_val θ * -m2plScalarFisher α b j_val θ +
        (1 - m2plProb α b j_val θ) * -m2plScalarFisher α b j_val θ) =
        m2plScalarFisher α b j_val θ := by ring
    exact ⟨hcalc ▸ m2plScalarFisher_pos α b j_val θ, hcalc.trans hcalc2.symm⟩
  · refine ⟨m₁ / 2, half_pos hm₁_pos, fun j_val θ hθ ↦ ?_⟩
    have hsq : (⟪α j_val, θ_star⟫_ℝ - ⟪α j_val, θ⟫_ℝ) ^ 2 = ⟪α j_val, θ - θ_star⟫_ℝ ^ 2 := by
      rw [inner_sub_right]; ring
    rw [hsq]
    exact m2plKL_ge_half_mul_sq α b j_val hΘ_conv (interior_subset hθ_int) hθ
      fun θ' hθ' ↦ (hm_bounds j_val θ' hθ').1
  · refine ⟨m₁ / (2 * m₂), by positivity, 0, fun r _ A _ θ hθ ↦ ?_⟩
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ m2plKL_ge_quadratic α b a hΘ_conv (interior_subset hθ_int) hθ
      hm₂_pos fun θ' hθ' ↦ hm_bounds a θ' hθ'

end ModifiedConditions

/-! ### 3. Theorem 4.2, Part 1: Consistency and R1/R2 Specializations -/

section Consistency

private lemma bddAbove_abs_avgLogLik_sub_condExp
    {J ι : Type*} [Fintype ι] (α : J → EuclideanSpace ℝ ι) (b : J → ℝ)
    (Θ : Set (EuclideanSpace ℝ ι)) (hΘ_comp : IsCompact Θ) (θ_star : EuclideanSpace ℝ ι)
    (seq : ℕ → J) (resp : ℕ → Bool) (t : ℕ) :
    BddAbove (Set.range fun θ : Θ ↦
      |m2plAvgLogLik α b seq resp t θ.1 - m2plCondExpAvgLogLik α b θ_star seq t θ.1|) := by
  rcases Θ.eq_empty_or_nonempty with rfl | _
  · simp
  · have hce_cont : Continuous (m2plCondExpAvgLogLik α b θ_star seq t) := by
      have heq : m2plCondExpAvgLogLik α b θ_star seq t = fun θ ↦ (t : ℝ)⁻¹ *
          ∑ s ∈ Finset.Icc 1 t, (m2plProb α b (seq s) θ_star * m2plLogLik α b (seq s) θ true +
            (1 - m2plProb α b (seq s) θ_star) * m2plLogLik α b (seq s) θ false) := by
        ext θ; simp [m2plCondExpAvgLogLik_def]
      rw [heq]
      refine continuous_const.mul (continuous_finsetSum _ fun s _ ↦ ?_)
      exact (continuous_const.mul (continuous_m2plLogLik α b (seq s) true)).add
        (continuous_const.mul (continuous_m2plLogLik α b (seq s) false))
    have hcont : Continuous (fun θ : EuclideanSpace ℝ ι ↦
        |m2plAvgLogLik α b seq resp t θ - m2plCondExpAvgLogLik α b θ_star seq t θ|) :=
      ((continuous_m2plAvgLogLik α b seq resp t).sub hce_cont).abs
    obtain ⟨M, hM⟩ := (hΘ_comp.image hcont).isBounded.exists_norm_le
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨θ, hθ⟩, rfl⟩
    simpa [Real.norm_eq_abs] using hM _ ⟨θ, hθ, rfl⟩

/-- **Theorem 4.2, Part 1 (Consistency)**: under `AssCompact`, `AssEigenGrowth`, and
`AssUniformBounds` (without requiring `AssInfoStabilization`), `θ_hat (T r) → θ_star` almost
surely. -/
theorem m2plMLE_tendsto_ae_of_eigenGrowth
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hUnif : AssUniformBounds α b)
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star) := by
  have ⟨_, hΘ_comp, hΘ_conv, hθ_int⟩ := hCompact
  have ⟨_, _, _, _, hα_bdd, hb_bdd⟩ := hUnif
  obtain ⟨m₁, m₂, hm₁_pos, hm₁₂, _, hm_bounds⟩ :=
    exists_m2plScalarFisher_bounds_of_compact α b hΘ_comp hα_bdd hb_bdd
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos hm₁₂
  obtain ⟨c, hc_pos, r₀, hr⟩ := hEigen
  have hall_eig : ∀ᵐ ω ∂P, ∀ r ≥ r₀,
      c ≤ ((m2plCumInfo_isHermitian α b (j · ω) (T r) (θ_hat (T r) ω)).smul
        (star_trivial (T r : ℝ)⁻¹)).eigenvalues₀
          ⟨Fintype.card (Fin d_I ⊕ Fin d_N) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    ae_all_iff.mpr fun r ↦ by
      by_cases hr0 : r₀ ≤ r
      · exact (hr r hr0).mono fun ω hω _ ↦ hω
      · exact ae_of_all _ fun _ h ↦ (hr0 h).elim
  have hulln := m2pl_ae_tendsto_sSup_avgLogLik_sub_condExp_zero hproc hT_top hΘ_comp hUnif
  filter_upwards [hulln, hall_eig] with ω hω_ulln hω_eig
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c_kl : ℝ := (m₁ / (2 * m₂)) * ((m₁ / m₂) * c)
  have hckl_pos : 0 < c_kl := by positivity
  set η : ℝ := c_kl * ε ^ 2
  have hη_pos : 0 < η := mul_pos hckl_pos (sq_pos_of_pos hε)
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp
    (hω_ulln.eventually (gt_mem_nhds (by positivity : 0 < η / 3)))
  refine eventually_atTop.mpr ⟨max r₀ r₁, fun r hr_max ↦ ?_⟩
  have hr0 : r₀ ≤ r := (le_max_left _ _).trans hr_max
  have hr1 : r₁ ≤ r := (le_max_right _ _).trans hr_max
  have hθ_star_mem : θ_star ∈ Θ := interior_subset hθ_int
  have hθ_hat_mem : θ_hat (T r) ω ∈ Θ := (hθ_hat_mle r ω).1
  have hbdd := bddAbove_abs_avgLogLik_sub_condExp α b Θ hΘ_comp θ_star (j · ω) (Y · ω) (T r)
  have hsSup_lt : sSup (Set.range fun θ : Θ ↦
      |m2plAvgLogLik α b (j · ω) (Y · ω) (T r) θ.1 -
        m2plCondExpAvgLogLik α b θ_star (j · ω) (T r) θ.1|) < η / 3 :=
    hr₁ r hr1
  have hdiff_star : |m2plAvgLogLik α b (j · ω) (Y · ω) (T r) θ_star -
      m2plCondExpAvgLogLik α b θ_star (j · ω) (T r) θ_star| < η / 3 :=
    (le_csSup hbdd ⟨⟨θ_star, hθ_star_mem⟩, rfl⟩).trans_lt hsSup_lt
  have hdiff_hat : |m2plAvgLogLik α b (j · ω) (Y · ω) (T r) (θ_hat (T r) ω) -
      m2plCondExpAvgLogLik α b θ_star (j · ω) (T r) (θ_hat (T r) ω)| < η / 3 :=
    (le_csSup hbdd ⟨⟨θ_hat (T r) ω, hθ_hat_mem⟩, rfl⟩).trans_lt hsSup_lt
  have hmle_avg : m2plAvgLogLik α b (j · ω) (Y · ω) (T r) θ_star ≤
      m2plAvgLogLik α b (j · ω) (Y · ω) (T r) (θ_hat (T r) ω) :=
    (isMaxOn_m2plAvgLogLik_iff α b Θ (j · ω) (Y · ω) (hT_pos r) (θ_hat (T r) ω)).mpr
      (hθ_hat_mle r ω).2 hθ_star_mem
  have hkl_lt : m2plCondExpAvgLogLik α b θ_star (j · ω) (T r) θ_star -
      m2plCondExpAvgLogLik α b θ_star (j · ω) (T r) (θ_hat (T r) ω) < η := by
    linarith [(abs_lt.mp hdiff_star).1, (abs_lt.mp hdiff_hat).2]
  have hkl_ge : c_kl * ‖θ_hat (T r) ω - θ_star‖ ^ 2 ≤
      m2plCondExpAvgLogLik α b θ_star (j · ω) (T r) θ_star -
      m2plCondExpAvgLogLik α b θ_star (j · ω) (T r) (θ_hat (T r) ω) := by
    rw [m2plCondExpAvgLogLik_sub_eq_avg_m2plKL]
    have hsum_kl : (m₁ / (2 * m₂)) * ⟪θ_hat (T r) ω - θ_star,
        ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star).toEuclideanLin
          (θ_hat (T r) ω - θ_star)⟫_ℝ ≤
        (T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r), m2plKL α b (j s ω) θ_star (θ_hat (T r) ω) := by
      have hquad_eq : ⟪θ_hat (T r) ω - θ_star,
          ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star).toEuclideanLin
            (θ_hat (T r) ω - θ_star)⟫_ℝ =
          (T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r),
            (θ_hat (T r) ω - θ_star).ofLp ⬝ᵥ
              (m2plItemInfo α b (j s ω) θ_star *ᵥ (θ_hat (T r) ω - θ_star).ofLp) := by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, m2plCumInfo_def,
          Matrix.sum_mulVec, dotProduct_sum]
      rw [hquad_eq, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ ↦ m2plKL_ge_quadratic α b (j s ω) hΘ_conv hθ_star_mem
        hθ_hat_mem hm₂_pos fun θ' hθ' ↦ hm_bounds (j s ω) θ' hθ'
    have hray := m2plCumInfo_rayleigh_lower_of_minEigenvalue α b (j · ω) (T r) (hω_eig r hr0)
      hm₁_pos hm₂_pos (fun a ↦ (hm_bounds a (θ_hat (T r) ω) hθ_hat_mem).2)
      (fun a ↦ (hm_bounds a θ_star hθ_star_mem).1)
      (fun a ↦ (hm_bounds a (θ_hat (T r) ω) hθ_hat_mem).1)
      (fun a ↦ (hm_bounds a θ_star hθ_star_mem).2) (θ_hat (T r) ω - θ_star)
    calc c_kl * ‖θ_hat (T r) ω - θ_star‖ ^ 2
        = (m₁ / (2 * m₂)) * ((m₁ / m₂) * c * ‖θ_hat (T r) ω - θ_star‖ ^ 2) := by
          dsimp only [c_kl]; ring
      _ ≤ (m₁ / (2 * m₂)) * ⟪θ_hat (T r) ω - θ_star,
            ((T r : ℝ)⁻¹ • m2plCumInfo α b (j · ω) (T r) θ_star).toEuclideanLin
              (θ_hat (T r) ω - θ_star)⟫_ℝ :=
          mul_le_mul_of_nonneg_left hray (by positivity)
      _ ≤ (T r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (T r), m2plKL α b (j s ω) θ_star (θ_hat (T r) ω) :=
          hsum_kl
  have hsq_lt : ‖θ_hat (T r) ω - θ_star‖ ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_left (hkl_ge.trans_lt hkl_lt) hckl_pos.le
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- **R1 Feasibility Specialization of Consistency (Theorem 4.2(1))**: under `AssR1` with `M`
item types (`α = α₀ ∘ τ`, `b = b₀ ∘ τ`), `AssUniformBounds` is deduced automatically and test-length
feasibility `T r ≤ J_size r / M` holds alongside almost-sure consistency. -/
theorem m2plMLE_consistency_r1
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N M : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    (τ : J → Fin M) (α₀ : Fin M → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)) (b₀ : Fin M → ℝ)
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    (hα : α = α₀ ∘ τ) (hb : b = b₀ ∘ τ)
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hR1 : AssR1 M J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    (∀ r, T r ≤ J_size r / M) ∧ (∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) :=
  ⟨fun r ↦ hR1.testLength_le_div r,
    m2plMLE_tendsto_ae_of_eigenGrowth hproc hT_top hT_pos hCompact hEigen
      (assUniformBounds_of_finiteTypes τ α₀ b₀ hα hb) hθ_hat_mle⟩

/-- **R2 Feasibility Specialization of Consistency (Theorem 4.2(1))**: under `AssR2`, test-length
feasibility `T r ≤ J_size r` holds alongside almost-sure consistency. -/
theorem m2plMLE_consistency_r2
    {Ω J : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {d_I d_N : ℕ} [NeZero d_I]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {α : J → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)} {b : J → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N))}
    {θ_star : EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    {j : ℕ → Ω → J} {Y : ℕ → Ω → Bool} {J_size T : ℕ → ℕ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d_I ⊕ Fin d_N)}
    (hR2 : AssR2 J_size T)
    (hproc : IsAdaptiveBernoulliProcess (fun a ↦ m2plProb α b a θ_star) ℱ P j Y)
    (hT_top : Tendsto T atTop atTop) (hT_pos : ∀ r, 1 ≤ T r)
    (hCompact : AssCompact Θ θ_star)
    (hEigen : AssEigenGrowth α b P j T θ_hat)
    (hUnif : AssUniformBounds α b)
    (hθ_hat_mle : ∀ r ω, IsM2PLMaxLik α b Θ (j · ω) (Y · ω) (T r) (θ_hat (T r) ω)) :
    (∀ r, T r ≤ J_size r) ∧ (∀ᵐ ω ∂P, Tendsto (fun r ↦ θ_hat (T r) ω) atTop (𝓝 θ_star)) :=
  ⟨fun r ↦ hR2.testLength_le_poolSize r,
    m2plMLE_tendsto_ae_of_eigenGrowth hproc hT_top hT_pos hCompact hEigen hUnif hθ_hat_mle⟩

end Consistency

end Papers.arxiv_2608_00201
