module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.VolumeLP
public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Papers.arxiv_2608_20121.RationalSystems

/-!
# Lifted Rational Moment Program and Concrete Witnesses

This module formalizes (in Lean with standard axioms) the finite-order Lasserre moment relaxation
for lifted rational dynamical systems and concrete algebraic lift witnesses:
- Riesz linear functionals `spaceRieszMap`, `xtRieszMap`, and `xutRieszMap` on spatial,
  space-time, and augmented polynomial rings together with PSD moment/localizing bridges;
- the lifted rational moment program (`IsRationalMomentFeasible`, `rationalMomentSet`,
  `rationalMomentOpt`, `rationalMomentOptEReal`), feasibility bounds, and hierarchy monotonicity
  `rationalMomentOpt_anti`;
- soundness `rationalMeasureOpt_le_rationalMomentOpt` and end-to-end safety bound
  `worstCaseFixedTimeProb_le_rationalMomentOpt`;
- concrete algebraic lifting for planar two-body orbital dynamics (`rationalLift_twoBody`) and a
  feasible 1D non-vacuity witness (`rationalSystem_nonvacuity_witness`).

## Main declarations

- `Papers.arxiv_2608_20121.spaceRieszMap`, `Papers.arxiv_2608_20121.xtRieszMap`,
  `Papers.arxiv_2608_20121.xutRieszMap`: measure-induced Riesz functionals.
- `Papers.arxiv_2608_20121.IsRationalMomentFeasible`,
  `Papers.arxiv_2608_20121.rationalMomentOpt`,
  `Papers.arxiv_2608_20121.rationalMeasureOpt_le_rationalMomentOpt`,
  `Papers.arxiv_2608_20121.worstCaseFixedTimeProb_le_rationalMomentOpt`:
  lifted rational moment program and soundness.
- `Papers.arxiv_2608_20121.rationalLift_twoBody`,
  `Papers.arxiv_2608_20121.rationalSystem_nonvacuity_witness`:
  planar two-body algebraic lift and concrete feasible 1D witness.

## Source correspondence

- `sn-article.tex`: `\label{sec:appendix_C}`, and `\label{ex:3}` (planar two-body dynamics
  `\label{eq:ode}`).

## Formalization Notes

- In `sn-article.tex`, the weak Liouville operator is written with `\pi_\#^{x,t}`
  inside `\mathcal{L}^\dagger_\zeta`; see `Papers.arxiv_2608_20121.RationalSystems` for the
  repaired formulation.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 4. Lifted Rational Moment Program and Soundness -/

/-- Riesz functional on `MvPolynomial (Fin n) ℝ` induced by a finite spatial measure `μ` supported
on a compact set `S`. -/
def spaceRieszMap {n : ℕ} {S : Set (StateSpace n)} (μ : Measure (StateSpace n))
    (hμ : SupportedOn S μ) (hS : IsCompact S) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, evalSpace p x ∂μ
  map_add' p q := by
    have hp := hμ.integrable_of_continuousOn hS (continuous_evalSpace p).continuousOn
    have hq := hμ.integrable_of_continuousOn hS (continuous_evalSpace q).continuousOn
    simpa only [evalSpace_add] using integral_add hp hq
  map_smul' c p := by
    have hp := hμ.integrable_of_continuousOn hS (continuous_evalSpace p).continuousOn
    simpa only [evalSpace_smul, smul_eq_mul, RingHom.id_apply] using integral_const_mul c _

/-- Evaluation formula for `spaceRieszMap`. -/
@[simp, grind =]
theorem spaceRieszMap_apply {n : ℕ} {S : Set (StateSpace n)} (μ : Measure (StateSpace n))
    (hμ : SupportedOn S μ) (hS : IsCompact S) (p : MvPolynomial (Fin n) ℝ) :
    spaceRieszMap μ hμ hS p = ∫ x, evalSpace p x ∂μ := rfl

/-- Riesz functional on `MvPolynomial (Fin (n + 1)) ℝ` induced by a finite space-time measure `μ`
supported on a compact set `S`. -/
def xtRieszMap {n : ℕ} {S : Set (ℝ × StateSpace n)} (μ : Measure (ℝ × StateSpace n))
    (hμ : SupportedOn S μ) (hS : IsCompact S) : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ z, evalXT p z ∂μ
  map_add' p q := by
    have hp := hμ.integrable_of_continuousOn hS (continuous_evalXT p).continuousOn
    have hq := hμ.integrable_of_continuousOn hS (continuous_evalXT q).continuousOn
    simpa only [evalXT_add] using integral_add hp hq
  map_smul' c p := by
    have hp := hμ.integrable_of_continuousOn hS (continuous_evalXT p).continuousOn
    simpa only [evalXT_smul, smul_eq_mul, RingHom.id_apply] using integral_const_mul c _

/-- Evaluation formula for `xtRieszMap`. -/
@[simp, grind =]
theorem xtRieszMap_apply {n : ℕ} {S : Set (ℝ × StateSpace n)} (μ : Measure (ℝ × StateSpace n))
    (hμ : SupportedOn S μ) (hS : IsCompact S) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    xtRieszMap μ hμ hS p = ∫ z, evalXT p z ∂μ := rfl

/-- Riesz functional on `MvPolynomial (Fin (n + 2)) ℝ` induced by a finite augmented measure `μ`
supported on a compact set `S`. -/
def xutRieszMap {n : ℕ} {S : Set (ℝ × StateSpace n × ℝ)}
    (μ : Measure (ℝ × StateSpace n × ℝ)) (hμ : SupportedOn S μ) (hS : IsCompact S) :
    MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ w, evalXUT p w ∂μ
  map_add' p q := by
    have hp := hμ.integrable_of_continuousOn hS (continuous_evalXUT p).continuousOn
    have hq := hμ.integrable_of_continuousOn hS (continuous_evalXUT q).continuousOn
    simpa only [evalXUT_add] using integral_add hp hq
  map_smul' c p := by
    have hp := hμ.integrable_of_continuousOn hS (continuous_evalXUT p).continuousOn
    simpa only [evalXUT_smul, smul_eq_mul, RingHom.id_apply] using integral_const_mul c _

/-- Evaluation formula for `xutRieszMap`. -/
@[simp, grind =]
theorem xutRieszMap_apply {n : ℕ} {S : Set (ℝ × StateSpace n × ℝ)}
    (μ : Measure (ℝ × StateSpace n × ℝ)) (hμ : SupportedOn S μ) (hS : IsCompact S)
    (p : MvPolynomial (Fin (n + 2)) ℝ) :
    xutRieszMap μ hμ hS p = ∫ w, evalXUT p w ∂μ := rfl

/-- Moment-matrix PSD follows from `MvPolynomial.IsMomentPSD`. -/
theorem posSemidef_momentMatrix_of_isMomentPSD {σ : Type*} [Finite σ] {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : MvPolynomial.IsMomentPSD d L) :
    (Optimization.SumOfSquares.momentMatrix d L).PosSemidef := by
  cases nonempty_fintype σ
  rw [Optimization.SumOfSquares.posSemidef_momentMatrix_iff]
  rintro p ⟨k, h, hdeg, rfl⟩
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ ↦ hL (h j) (hdeg j)

/-- Localizing-matrix PSD at reduced order `d - polyHalfDegree g` follows from
`MvPolynomial.IsLocalizingPSD d g L`. -/
theorem posSemidef_localizingMatrix_of_isLocalizingPSD {σ : Type*} [Finite σ] {d : ℕ}
    {g : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hg : Optimization.SumOfSquares.polyHalfDegree g ≤ d)
    (hL : MvPolynomial.IsLocalizingPSD d g L) :
    (Optimization.SumOfSquares.localizingMatrix
      (d - Optimization.SumOfSquares.polyHalfDegree g) g L).PosSemidef := by
  cases nonempty_fintype σ
  rw [Optimization.SumOfSquares.posSemidef_localizingMatrix_iff]
  rintro p ⟨k, h, hdeg, rfl⟩
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hdegj : 2 * (h j).totalDegree + g.totalDegree ≤ 2 * d := by
    have hj := hdeg j
    have hg2 := Optimization.SumOfSquares.totalDegree_le_two_mul_polyHalfDegree g
    omega
  simpa only [mul_comm g (h j ^ 2)] using hL (h j) hdegj

/-- Order-`d` feasibility predicate for the lifted rational moment program
(`eq:moment-program-rational`). Enforces initial normalization/moments, lifted weak Liouville
equalities, manifold support equalities `L_occ (φ * r) = 0`, moment PSD conditions,
terminal-auxiliary domination `L_T ∘ liftSpacePoly - L_a`, and semialgebraic localizing PSD
conditions for `T`, `X`, `U`, `X₀`, and `K`. -/
def IsRationalMomentFeasible {n : ℕ} {ιT ιX ιU ιX₀ ιK : Type*} (d : ℕ)
    (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
    (U_gens : ιU → MvPolynomial (Fin 1) ℝ) (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ)
    (K_gens : ιK → MvPolynomial (Fin n) ℝ)
    (ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ) (φ : MvPolynomial (Fin (n + 2)) ℝ)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    Prop :=
  L₀ 1 = 1 ∧
    (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
    (∀ v : MvPolynomial (Fin (n + 1)) ℝ,
      v.totalDegree ≤ 2 * d → (liftedLiePoly ζPoly v).totalDegree ≤ 2 * d →
      L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (liftedLiePoly ζPoly v) = 0) ∧
    (∀ r : MvPolynomial (Fin (n + 2)) ℝ,
      r.totalDegree + φ.totalDegree ≤ 2 * d → L_occ (φ * r) = 0) ∧
    MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
    MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
    MvPolynomial.IsMomentPSD d (L_T.comp (liftSpacePoly n).toLinearMap - L_a) ∧
    (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
    (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_gens j) L_a) ∧
    (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
    (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftXTPoly n (liftTimePoly n (T_gens j))) L_occ) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftXTPoly n (liftSpacePoly n (X_gens j))) L_occ) ∧
    (∀ j : ιU, MvPolynomial.IsLocalizingPSD d (liftAuxPoly n (U_gens j)) L_occ) ∧
    (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (X_gens j)
      (L_T.comp (liftSpacePoly n).toLinearMap - L_a))

section RationalMomentDefs

variable {n : ℕ} {ιT ιX ιU ιX₀ ιK : Type*} (d : ℕ)
  (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
  (U_gens : ιU → MvPolynomial (Fin 1) ℝ) (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ)
  (K_gens : ιK → MvPolynomial (Fin n) ℝ)
  (ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ) (φ : MvPolynomial (Fin (n + 2)) ℝ)
  (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)

/-- Defining equality for `IsRationalMomentFeasible`. -/
theorem isRationalMomentFeasible_def
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b L₀ L_occ L_T L_a =
      (L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
        (∀ v : MvPolynomial (Fin (n + 1)) ℝ, v.totalDegree ≤ 2 * d →
          (liftedLiePoly ζPoly v).totalDegree ≤ 2 * d →
          L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (liftedLiePoly ζPoly v) = 0) ∧
        (∀ r : MvPolynomial (Fin (n + 2)) ℝ,
          r.totalDegree + φ.totalDegree ≤ 2 * d → L_occ (φ * r) = 0) ∧
        MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
        MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
        MvPolynomial.IsMomentPSD d (L_T.comp (liftSpacePoly n).toLinearMap - L_a) ∧
        (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
        (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_gens j) L_a) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
        (∀ j : ιT,
          MvPolynomial.IsLocalizingPSD d (liftXTPoly n (liftTimePoly n (T_gens j))) L_occ) ∧
        (∀ j : ιX,
          MvPolynomial.IsLocalizingPSD d (liftXTPoly n (liftSpacePoly n (X_gens j))) L_occ) ∧
        (∀ j : ιU, MvPolynomial.IsLocalizingPSD d (liftAuxPoly n (U_gens j)) L_occ) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (X_gens j)
          (L_T.comp (liftSpacePoly n).toLinearMap - L_a))) := rfl

/-- Characterization of `IsRationalMomentFeasible`. -/
@[simp, grind =]
theorem isRationalMomentFeasible_iff
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b L₀ L_occ L_T L_a ↔
      L₀ 1 = 1 ∧ (∀ α ∈ A, L₀ (MvPolynomial.monomial α 1) = b α) ∧
        (∀ v : MvPolynomial (Fin (n + 1)) ℝ, v.totalDegree ≤ 2 * d →
          (liftedLiePoly ζPoly v).totalDegree ≤ 2 * d →
          L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (liftedLiePoly ζPoly v) = 0) ∧
        (∀ r : MvPolynomial (Fin (n + 2)) ℝ,
          r.totalDegree + φ.totalDegree ≤ 2 * d → L_occ (φ * r) = 0) ∧
        MvPolynomial.IsMomentPSD d L₀ ∧ MvPolynomial.IsMomentPSD d L_occ ∧
        MvPolynomial.IsMomentPSD d L_T ∧ MvPolynomial.IsMomentPSD d L_a ∧
        MvPolynomial.IsMomentPSD d (L_T.comp (liftSpacePoly n).toLinearMap - L_a) ∧
        (∀ j : ιX₀, MvPolynomial.IsLocalizingPSD d (X₀_gens j) L₀) ∧
        (∀ j : ιK, MvPolynomial.IsLocalizingPSD d (K_gens j) L_a) ∧
        (∀ j : ιT, MvPolynomial.IsLocalizingPSD d (liftTimePoly n (T_gens j)) L_T) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (liftSpacePoly n (X_gens j)) L_T) ∧
        (∀ j : ιT,
          MvPolynomial.IsLocalizingPSD d (liftXTPoly n (liftTimePoly n (T_gens j))) L_occ) ∧
        (∀ j : ιX,
          MvPolynomial.IsLocalizingPSD d (liftXTPoly n (liftSpacePoly n (X_gens j))) L_occ) ∧
        (∀ j : ιU, MvPolynomial.IsLocalizingPSD d (liftAuxPoly n (U_gens j)) L_occ) ∧
        (∀ j : ιX, MvPolynomial.IsLocalizingPSD d (X_gens j)
          (L_T.comp (liftSpacePoly n).toLinearMap - L_a)) := Iff.rfl

/-- Achievable objective values `L_a 1` of the order-`d` lifted rational moment program. -/
def rationalMomentSet : Set ℝ :=
  {p | ∃ L₀ L_occ L_T L_a,
    IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b
      L₀ L_occ L_T L_a ∧ p = L_a 1}

/-- Defining equality for `rationalMomentSet`. -/
theorem rationalMomentSet_def :
    rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b =
      {p | ∃ L₀ L_occ L_T L_a,
        IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b
          L₀ L_occ L_T L_a ∧ p = L_a 1} := rfl

/-- Membership characterization for `rationalMomentSet`. -/
@[simp, grind =]
theorem mem_rationalMomentSet_iff {p : ℝ} :
    p ∈ rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b ↔
      ∃ L₀ L_occ L_T L_a,
        IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b
          L₀ L_occ L_T L_a ∧ p = L_a 1 := Iff.rfl

/-- Real-valued supremum of the order-`d` lifted rational moment program. -/
def rationalMomentOpt : ℝ :=
  sSup (rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b)

/-- Defining equality for `rationalMomentOpt`. -/
theorem rationalMomentOpt_def :
    rationalMomentOpt d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b =
      sSup (rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b) := rfl

/-- `EReal`-valued supremum of the order-`d` lifted rational moment program (`⊥` if infeasible). -/
def rationalMomentOptEReal : EReal :=
  sSup ((fun p : ℝ ↦ (p : EReal)) ''
    rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b)

/-- Defining equality for `rationalMomentOptEReal`. -/
theorem rationalMomentOptEReal_def :
    rationalMomentOptEReal d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b =
      sSup ((fun p : ℝ ↦ (p : EReal)) ''
        rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b) := rfl

end RationalMomentDefs

section RationalMomentBounds

variable {n : ℕ} {ιT ιX ιU ιX₀ ιK : Type*}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {U_gens : ιU → MvPolynomial (Fin 1) ℝ} {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ}
  {K_gens : ιK → MvPolynomial (Fin n) ℝ}
  {ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ} {φ : MvPolynomial (Fin (n + 2)) ℝ}
  {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}

/-- Every feasible tuple for the lifted rational moment program satisfies `L_T 1 = 1`. -/
theorem IsRationalMomentFeasible.map_terminal_one {d : ℕ}
    {L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {L_occ : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ}
    {L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ} {L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (h : IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b
      L₀ L_occ L_T L_a) : L_T 1 = 1 := by
  have hlie1 : liftedLiePoly ζPoly (1 : MvPolynomial (Fin (n + 1)) ℝ) = 0 := by
    simp [liftedLiePoly_def, polyPartialTime_def, polyPartialSpace_def]
  have hliouv := h.2.2.1 1 (by simp) (by simp [hlie1])
  simp only [map_one, hlie1, map_zero, sub_zero, h.1, sub_eq_zero] at hliouv
  exact hliouv

/-- Every feasible tuple for the lifted rational moment program satisfies `0 ≤ L_a 1`. -/
theorem IsRationalMomentFeasible.map_aux_nonneg {d : ℕ}
    {L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {L_occ : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ}
    {L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ} {L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (h : IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b
      L₀ L_occ L_T L_a) : 0 ≤ L_a 1 := by
  simpa using h.2.2.2.2.2.2.2.1 1 (by simp)

/-- Every feasible tuple for the lifted rational moment program satisfies `L_a 1 ≤ 1`. -/
theorem IsRationalMomentFeasible.map_aux_le_one {d : ℕ}
    {L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {L_occ : MvPolynomial (Fin (n + 2)) ℝ →ₗ[ℝ] ℝ}
    {L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ} {L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (h : IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b
      L₀ L_occ L_T L_a) : L_a 1 ≤ 1 := by
  have hdom := h.2.2.2.2.2.2.2.2.1 1 (by simp)
  simp only [one_pow, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_one, h.map_terminal_one, sub_nonneg] at hdom
  exact hdom

end RationalMomentBounds

section RationalMomentProps

variable {n : ℕ} {ιT ιX ιU ιX₀ ιK : Type*} (d : ℕ)
  (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
  (U_gens : ιU → MvPolynomial (Fin 1) ℝ) (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ)
  (K_gens : ιK → MvPolynomial (Fin n) ℝ)
  (ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ) (φ : MvPolynomial (Fin (n + 2)) ℝ)
  (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ)

/-- Every feasible objective value of `rationalMomentSet` lies in `[0, 1]`. -/
theorem rationalMomentSet_subset_Icc :
    rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b ⊆ Icc 0 1 := by
  rintro p ⟨L₀, L_occ, L_T, L_a, hfeas, rfl⟩
  exact ⟨hfeas.map_aux_nonneg, hfeas.map_aux_le_one⟩

/-- `rationalMomentSet` is bounded above by `1`. -/
theorem rationalMomentSet_bddAbove :
    BddAbove (rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b) :=
  ⟨1, fun _ hp ↦
    (rationalMomentSet_subset_Icc d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b hp).2⟩

/-- The real-valued optimum of the rational moment program is nonnegative. -/
theorem rationalMomentOpt_nonneg :
    0 ≤ rationalMomentOpt d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b :=
  Real.sSup_nonneg fun _ hp ↦
    (rationalMomentSet_subset_Icc d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b hp).1

/-- The real-valued optimum of the rational moment program is at most `1`. -/
theorem rationalMomentOpt_le_one :
    rationalMomentOpt d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b ≤ 1 :=
  Real.sSup_le
    (fun _ hp ↦
      (rationalMomentSet_subset_Icc d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b hp).2)
    zero_le_one

/-- The `EReal`-valued optimum of the rational moment program is at most `1`. -/
theorem rationalMomentOptEReal_le_one :
    rationalMomentOptEReal d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b ≤ 1 := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact EReal.coe_le_coe_iff.mpr
    (rationalMomentSet_subset_Icc d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b hp).2

end RationalMomentProps

/-- Monotonicity of the rational moment hierarchy: `d₁ ≤ d₂` shrinks the feasible set, so
`rationalMomentOpt d₂ ≤ rationalMomentOpt d₁`. -/
theorem rationalMomentOpt_anti {n : ℕ} {ιT ιX ιU ιX₀ ιK : Type*} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
    (U_gens : ιU → MvPolynomial (Fin 1) ℝ) (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ)
    (K_gens : ιK → MvPolynomial (Fin n) ℝ)
    (ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ) (φ : MvPolynomial (Fin (n + 2)) ℝ)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    rationalMomentOpt d₂ T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b ≤
      rationalMomentOpt d₁ T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b := by
  refine Real.sSup_le (fun p hp ↦ ?_)
    (rationalMomentOpt_nonneg d₁ T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b)
  rcases hp with ⟨L₀, L_occ, L_T, L_a, h, rfl⟩
  refine le_csSup (rationalMomentSet_bddAbove d₁ T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b)
    ⟨L₀, L_occ, L_T, L_a, ⟨h.1, h.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, rfl⟩
  · exact fun v hv1 hv2 ↦ h.2.2.1 v (hv1.trans (by omega)) (hv2.trans (by omega))
  · exact fun r hr ↦ h.2.2.2.1 r (hr.trans (by omega))
  · exact fun q hq ↦ h.2.2.2.2.1 q (hq.trans hd)
  · exact fun q hq ↦ h.2.2.2.2.2.1 q (hq.trans hd)
  · exact fun q hq ↦ h.2.2.2.2.2.2.1 q (hq.trans hd)
  · exact fun q hq ↦ h.2.2.2.2.2.2.2.1 q (hq.trans hd)
  · exact fun q hq ↦ h.2.2.2.2.2.2.2.2.1 q (hq.trans hd)
  · exact fun j q hq ↦ h.2.2.2.2.2.2.2.2.2.1 j q (hq.trans (by omega))
  · exact fun j q hq ↦ h.2.2.2.2.2.2.2.2.2.2.1 j q (hq.trans (by omega))
  · exact fun j q hq ↦ h.2.2.2.2.2.2.2.2.2.2.2.1 j q (hq.trans (by omega))
  · exact fun j q hq ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.1 j q (hq.trans (by omega))
  · exact fun j q hq ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j q (hq.trans (by omega))
  · exact fun j q hq ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j q (hq.trans (by omega))
  · exact fun j q hq ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j q (hq.trans (by omega))
  · exact fun j q hq ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j q (hq.trans (by omega))

section RationalMomentSoundness

variable {n : ℕ} {ιT ιX ιU ιX₀ ιK : Type*} (d : ℕ)
  {T : ℝ} {X X₀ K : Set (StateSpace n)} {U : Set ℝ}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {U_gens : ιU → MvPolynomial (Fin 1) ℝ} {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ}
  {K_gens : ιK → MvPolynomial (Fin n) ℝ}
  {ζPoly : Fin n → MvPolynomial (Fin (n + 2)) ℝ}
  {ζ : ℝ × StateSpace n × ℝ → StateSpace n}
  {φ : MvPolynomial (Fin (n + 2)) ℝ}

/-- Every measure tuple feasible for `IsRationalMeasureFeasible` induces Riesz functionals
`(L₀, L_occ, L_T, L_a)` feasible for `IsRationalMomentFeasible` with `L_a 1 = μ_a.real Set.univ`. -/
theorem feasible_rationalMoment_of_measure
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K) (hU : IsCompact U)
    (hT_gens : ∀ j t, t ∈ Icc 0 T → 0 ≤ MvPolynomial.eval (fun _ ↦ t) (T_gens j))
    (hX_gens : ∀ j x, x ∈ X → 0 ≤ evalSpace (X_gens j) x)
    (hU_gens : ∀ j u, u ∈ U → 0 ≤ MvPolynomial.eval (fun _ ↦ u) (U_gens j))
    (hX₀_gens : ∀ j x, x ∈ X₀ → 0 ≤ evalSpace (X₀_gens j) x)
    (hK_gens : ∀ j x, x ∈ K → 0 ≤ evalSpace (K_gens j) x)
    (hζ_poly : ∀ z ∈ manifoldLocus T X U φ, ∀ i : Fin n, ζ z i = evalXUT (ζPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b : (Fin n →₀ ℕ) → ℝ}
    {μ₀ : Measure (StateSpace n)} {μ : Measure (ℝ × StateSpace n × ℝ)}
    {μ_T : Measure (ℝ × StateSpace n)} {μ_a : Measure (StateSpace n)}
    (hfeas : IsRationalMeasureFeasible T X X₀ K ζ φ U A b μ₀ μ μ_T μ_a) :
    IsRationalMomentFeasible d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b
      (spaceRieszMap μ₀ hfeas.1.1 hX₀)
      (xutRieszMap μ hfeas.2.1 (isCompact_manifoldLocus T hX hU φ))
      (xtRieszMap μ_T hfeas.2.2.1 (isCompact_Icc.prod hX))
      (spaceRieszMap μ_a hfeas.2.2.2.1 hK) ∧
      (spaceRieszMap μ_a hfeas.2.2.2.1 hK) 1 = μ_a.real Set.univ := by
  let L₀ := spaceRieszMap μ₀ hfeas.1.1 hX₀
  let L_occ := xutRieszMap μ hfeas.2.1 (isCompact_manifoldLocus T hX hU φ)
  let L_T := xtRieszMap μ_T hfeas.2.2.1 (isCompact_Icc.prod hX)
  let L_a := spaceRieszMap μ_a hfeas.2.2.2.1 hK
  have hproj_supp : SupportedOn X (projX μ_T) :=
    supportedOn_projX hfeas.2.2.1 hX.isClosed.measurableSet
  obtain ⟨μ_z, hμz_supp, hμz_eq⟩ :=
    (measure_le_iff_exists_add_supportedOn hproj_supp).mp hfeas.2.2.2.2.2
  have hdom_eq : ∀ p : MvPolynomial (Fin n) ℝ,
      (L_T.comp (liftSpacePoly n).toLinearMap - L_a) p = ∫ x, evalSpace p x ∂μ_z := by
    intro p
    have hproj_int : L_T (liftSpacePoly n p) = ∫ x, evalSpace p x ∂(projX μ_T) := by
      simp only [L_T, xtRieszMap_apply]
      rw [integral_projX hfeas.2.2.1 hX (continuous_evalSpace p).continuousOn]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hfeas.2.2.1.2] with ⟨t, x⟩ _
      simp only [evalXT_liftSpacePoly]
    have ha_int : Integrable (evalSpace p) μ_a :=
      hfeas.2.2.2.1.integrable_of_continuousOn hK (continuous_evalSpace p).continuousOn
    have hz_int : Integrable (evalSpace p) μ_z :=
      hμz_supp.integrable_of_continuousOn hX (continuous_evalSpace p).continuousOn
    have hsum_int : ∫ x, evalSpace p x ∂(projX μ_T) =
        ∫ x, evalSpace p x ∂μ_a + ∫ x, evalSpace p x ∂μ_z := by
      rw [← hμz_eq]
      exact integral_add_measure ha_int hz_int
    change L_T (liftSpacePoly n p) - L_a p = _
    rw [hproj_int, hsum_int]
    simp [L_a]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change ∫ x, evalSpace (1 : MvPolynomial (Fin n) ℝ) x ∂μ₀ = 1
    have : IsFiniteMeasure μ₀ := hfeas.1.1.1
    simpa [Measure.real_def] using hfeas.1.measureReal_univ
  · intro α hα
    have heq : (fun x : StateSpace n ↦ evalSpace (MvPolynomial.monomial α 1) x) =
        spaceMonomial α := by
      ext x
      rw [evalSpace_apply, spaceMonomial_eq_mvPolynomial_eval]
    change ∫ x, evalSpace (MvPolynomial.monomial α 1) x ∂μ₀ = b α
    rw [heq]
    exact hfeas.1.2.2 α hα
  · intro v _ _
    have hliouv := hfeas.2.2.2.2.1 (evalXT v) ((contDiff_evalXT v).of_le (by simp))
    have h0 : ∫ x, evalXT v (0, x) ∂μ₀ = L₀ (evalTimeZeroPoly n v) := by
      simp only [L₀, spaceRieszMap_apply, evalSpace_evalTimeZeroPoly]
    have hocc : ∫ w, lieDerivLifted ζ (evalXT v) w ∂μ = L_occ (liftedLiePoly ζPoly v) := by
      simp only [L_occ, xutRieszMap_apply]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hfeas.2.1.2] with w hw
      exact lieDerivLifted_evalXT_eq ζPoly v (hζ_poly w hw)
    change L_T v - L₀ (evalTimeZeroPoly n v) - L_occ (liftedLiePoly ζPoly v) = 0
    rw [← h0, ← hocc]
    simp only [L_T, xtRieszMap_apply]
    linarith
  · intro r _
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_iff.mpr hfeas.2.1.2] with w hw
    simp [hw.2.2.2]
  · exact fun q _ ↦ integral_nonneg fun x ↦ by simp [sq_nonneg]
  · exact fun q _ ↦ integral_nonneg fun w ↦ by simp [sq_nonneg]
  · exact fun q _ ↦ integral_nonneg fun z ↦ by simp [sq_nonneg]
  · exact fun q _ ↦ integral_nonneg fun x ↦ by simp [sq_nonneg]
  · intro q _
    rw [hdom_eq]
    exact integral_nonneg fun x ↦ by simp [sq_nonneg]
  · intro j q _
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hfeas.1.1.2] with x hx
    simpa using mul_nonneg (sq_nonneg _) (hX₀_gens j x hx)
  · intro j q _
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hfeas.2.2.2.1.2] with x hx
    simpa using mul_nonneg (sq_nonneg _) (hK_gens j x hx)
  · intro j q _
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hfeas.2.2.1.2] with ⟨t, x⟩ hz
    simpa using mul_nonneg (sq_nonneg _) (hT_gens j t hz.1)
  · intro j q _
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hfeas.2.2.1.2] with ⟨t, x⟩ hz
    simpa using mul_nonneg (sq_nonneg _) (hX_gens j x hz.2)
  · intro j q _
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hfeas.2.1.2] with ⟨t, x, u⟩ hw
    simpa using mul_nonneg (sq_nonneg _) (hT_gens j t hw.1)
  · intro j q _
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hfeas.2.1.2] with ⟨t, x, u⟩ hw
    simpa using mul_nonneg (sq_nonneg _) (hX_gens j x hw.2.1)
  · intro j q _
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hfeas.2.1.2] with ⟨t, x, u⟩ hw
    simpa using mul_nonneg (sq_nonneg _) (hU_gens j u hw.2.2.1)
  · intro j q _
    rw [hdom_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hμz_supp.2] with x hx
    simpa using mul_nonneg (sq_nonneg _) (hX_gens j x hx)
  · simp [spaceRieszMap_apply]

/-- Every achievable value of `rationalMeasureSet` lies in `rationalMomentSet d`. -/
theorem rationalMeasureSet_subset_rationalMomentSet
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K) (hU : IsCompact U)
    (hT_gens : ∀ j t, t ∈ Icc 0 T → 0 ≤ MvPolynomial.eval (fun _ ↦ t) (T_gens j))
    (hX_gens : ∀ j x, x ∈ X → 0 ≤ evalSpace (X_gens j) x)
    (hU_gens : ∀ j u, u ∈ U → 0 ≤ MvPolynomial.eval (fun _ ↦ u) (U_gens j))
    (hX₀_gens : ∀ j x, x ∈ X₀ → 0 ≤ evalSpace (X₀_gens j) x)
    (hK_gens : ∀ j x, x ∈ K → 0 ≤ evalSpace (K_gens j) x)
    (hζ_poly : ∀ z ∈ manifoldLocus T X U φ, ∀ i : Fin n, ζ z i = evalXUT (ζPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    rationalMeasureSet T X X₀ K ζ φ U A b ⊆
      rationalMomentSet d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b := by
  rintro p ⟨μ₀, μ, μ_T, μ_a, hfeas, rfl⟩
  obtain ⟨hmom, hobj⟩ := feasible_rationalMoment_of_measure d hX hX₀ hK hU
    hT_gens hX_gens hU_gens hX₀_gens hK_gens hζ_poly hfeas
  exact ⟨_, _, _, _, hmom, hobj.symm⟩

/-- **Soundness of the lifted rational moment relaxation**: `rationalMeasureOpt ≤ rationalMomentOpt`
for every relaxation order `d : ℕ`. -/
theorem rationalMeasureOpt_le_rationalMomentOpt
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K) (hU : IsCompact U)
    (hT_gens : ∀ j t, t ∈ Icc 0 T → 0 ≤ MvPolynomial.eval (fun _ ↦ t) (T_gens j))
    (hX_gens : ∀ j x, x ∈ X → 0 ≤ evalSpace (X_gens j) x)
    (hU_gens : ∀ j u, u ∈ U → 0 ≤ MvPolynomial.eval (fun _ ↦ u) (U_gens j))
    (hX₀_gens : ∀ j x, x ∈ X₀ → 0 ≤ evalSpace (X₀_gens j) x)
    (hK_gens : ∀ j x, x ∈ K → 0 ≤ evalSpace (K_gens j) x)
    (hζ_poly : ∀ z ∈ manifoldLocus T X U φ, ∀ i : Fin n, ζ z i = evalXUT (ζPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    rationalMeasureOpt T X X₀ K ζ φ U A b ≤
      rationalMomentOpt d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b := by
  refine Real.sSup_le (fun p hp ↦ ?_)
    (rationalMomentOpt_nonneg d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b)
  exact le_csSup (rationalMomentSet_bddAbove d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b)
    (rationalMeasureSet_subset_rationalMomentSet d hX hX₀ hK hU
      hT_gens hX_gens hU_gens hX₀_gens hK_gens hζ_poly A b hp)

/-- `EReal`-valued soundness of the lifted rational moment relaxation. -/
theorem rationalMeasureOptEReal_le_rationalMomentOptEReal
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K) (hU : IsCompact U)
    (hT_gens : ∀ j t, t ∈ Icc 0 T → 0 ≤ MvPolynomial.eval (fun _ ↦ t) (T_gens j))
    (hX_gens : ∀ j x, x ∈ X → 0 ≤ evalSpace (X_gens j) x)
    (hU_gens : ∀ j u, u ∈ U → 0 ≤ MvPolynomial.eval (fun _ ↦ u) (U_gens j))
    (hX₀_gens : ∀ j x, x ∈ X₀ → 0 ≤ evalSpace (X₀_gens j) x)
    (hK_gens : ∀ j x, x ∈ K → 0 ≤ evalSpace (K_gens j) x)
    (hζ_poly : ∀ z ∈ manifoldLocus T X U φ, ∀ i : Fin n, ζ z i = evalXUT (ζPoly i) z)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    rationalMeasureOptEReal T X X₀ K ζ φ U A b ≤
      rationalMomentOptEReal d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b := by
  refine sSup_le ?_
  rintro _ ⟨p, hp, rfl⟩
  exact le_sSup ⟨p, rationalMeasureSet_subset_rationalMomentSet d hX hX₀ hK hU
    hT_gens hX_gens hU_gens hX₀_gens hK_gens hζ_poly A b hp, rfl⟩

/-- End-to-end upper bound: every order-`d` lifted rational moment relaxation bounds the worst-case
fixed-time unsafe probability of Problem 1 from above. -/
theorem worstCaseFixedTimeProb_le_rationalMomentOpt (hT : 0 ≤ T)
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hK : IsCompact K) (hU : IsCompact U)
    (hT_gens : ∀ j t, t ∈ Icc 0 T → 0 ≤ MvPolynomial.eval (fun _ ↦ t) (T_gens j))
    (hX_gens : ∀ j x, x ∈ X → 0 ≤ evalSpace (X_gens j) x)
    (hU_gens : ∀ j u, u ∈ U → 0 ≤ MvPolynomial.eval (fun _ ↦ u) (U_gens j))
    (hX₀_gens : ∀ j x, x ∈ X₀ → 0 ≤ evalSpace (X₀_gens j) x)
    (hK_gens : ∀ j x, x ∈ K → 0 ≤ evalSpace (K_gens j) x)
    (hζ_poly : ∀ z ∈ manifoldLocus T X U φ, ∀ i : Fin n, ζ z i = evalXUT (ζPoly i) z)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hinv : IsInvariantOn T X X₀ f) {liftU : ℝ × StateSpace n → ℝ}
    (hζ_cont : ContinuousOn ζ (manifoldLocus T X U φ))
    (hlift : IsRationalLift T X U f ζ φ liftU)
    (A : Finset (Fin n →₀ ℕ)) (b : (Fin n →₀ ℕ) → ℝ) :
    worstCaseFixedTimeProb T X X₀ K f A b ≤
      rationalMomentOpt d T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b :=
  (worstCaseFixedTimeProb_le_rationalMeasureOpt hT hX hU.isClosed hf hinv
    hK.isClosed.measurableSet hζ_cont hlift A b).trans
    (rationalMeasureOpt_le_rationalMomentOpt d hX hX₀ hK hU
      hT_gens hX_gens hU_gens hX₀_gens hK_gens hζ_poly A b)

end RationalMomentSoundness

/-! ### 5. Non-Vacuity and Concrete Algebraic Rational Lift Witnesses -/

/-- Planar two-body orbital dynamics (`n = 4`, state `(r_x, r_y, v_x, v_y)`) with gravitational
parameter `ϖ` admit an algebraic lifting on any state set `X` bounded away from the origin
`r_x^2 + r_y^2 ≥ c > 0`, using `u = (r_x^2 + r_y^2)^(-3/2)` and algebraic manifold polynomial
`φ(x, u, t) = (r_x^2 + r_y^2)^3 * u^2 - 1`. -/
theorem rationalLift_twoBody (ϖ c T : ℝ) (hc : 0 < c)
    (X : Set (StateSpace 4)) (hXc : ∀ x ∈ X, c ≤ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) :
    let r2 : StateSpace 4 → ℝ := fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
    let f : ℝ → StateSpace 4 → StateSpace 4 := fun _ x ↦
      WithLp.toLp 2 ![x.ofLp 2, x.ofLp 3,
        -ϖ * (Real.sqrt (r2 x) ^ 3)⁻¹ * x.ofLp 0,
        -ϖ * (Real.sqrt (r2 x) ^ 3)⁻¹ * x.ofLp 1]
    let xr0 : MvPolynomial (Fin 6) ℝ := MvPolynomial.X (Fin.castSucc (Fin.castSucc 0))
    let xr1 : MvPolynomial (Fin 6) ℝ := MvPolynomial.X (Fin.castSucc (Fin.castSucc 1))
    let xv0 : MvPolynomial (Fin 6) ℝ := MvPolynomial.X (Fin.castSucc (Fin.castSucc 2))
    let xv1 : MvPolynomial (Fin 6) ℝ := MvPolynomial.X (Fin.castSucc (Fin.castSucc 3))
    let xu : MvPolynomial (Fin 6) ℝ := MvPolynomial.X (Fin.castSucc (Fin.last 4))
    let φ : MvPolynomial (Fin 6) ℝ := (xr0 ^ 2 + xr1 ^ 2) ^ 3 * xu ^ 2 - 1
    let ζPoly : Fin 4 → MvPolynomial (Fin 6) ℝ :=
      ![xv0, xv1, MvPolynomial.C (-ϖ) * xu * xr0, MvPolynomial.C (-ϖ) * xu * xr1]
    let ζ : ℝ × StateSpace 4 × ℝ → StateSpace 4 := fun z ↦
      WithLp.toLp 2 fun i ↦ evalXUT (ζPoly i) z
    let liftU : ℝ × StateSpace 4 → ℝ := fun z ↦ (Real.sqrt (r2 z.2) ^ 3)⁻¹
    let U : Set ℝ := Icc 0 ((Real.sqrt c ^ 3)⁻¹)
    IsCompact U ∧ IsRationalLift T X U f ζ φ liftU := by
  intro r2 f xr0 xr1 xv0 xv1 xu φ ζPoly ζ liftU U
  refine ⟨isCompact_Icc, ?_, ?_, fun z hz ↦ ⟨?_, ?_⟩⟩
  · have hr2_cont : Continuous r2 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.pow 2)
    have hcont : ContinuousOn (fun z : ℝ × StateSpace 4 ↦ Real.sqrt (r2 z.2) ^ 3)
        (Icc 0 T ×ˢ X) :=
      ((hr2_cont.comp continuous_snd).sqrt.pow 3).continuousOn
    refine hcont.inv₀ fun z hz ↦ pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr ?_)
    exact lt_of_lt_of_le hc (hXc z.2 hz.2)
  · intro z hz
    have hcz : c ≤ r2 z.2 := hXc z.2 hz.2
    have hpow_pos : 0 < Real.sqrt c ^ 3 := pow_pos (Real.sqrt_pos.mpr hc) 3
    have hsqrt_le : Real.sqrt c ≤ Real.sqrt (r2 z.2) := Real.sqrt_le_sqrt hcz
    have hpow_le : Real.sqrt c ^ 3 ≤ Real.sqrt (r2 z.2) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
    exact ⟨inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) 3), inv_anti₀ hpow_pos hpow_le⟩
  · have hcz : c ≤ r2 z.2 := hXc z.2 hz.2
    have hr2_pos : 0 < r2 z.2 := lt_of_lt_of_le hc hcz
    have hpow_ne : Real.sqrt (r2 z.2) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr hr2_pos)
    have hsq : (r2 z.2) ^ 3 = (Real.sqrt (r2 z.2) ^ 3) ^ 2 := by
      calc (r2 z.2) ^ 3 = (Real.sqrt (r2 z.2) ^ 2) ^ 3 := by rw [Real.sq_sqrt hr2_pos.le]
        _ = (Real.sqrt (r2 z.2) ^ 3) ^ 2 := by ring
    simp only [φ, xr0, xr1, xu, evalXUT_sub, evalXUT_mul, evalXUT_pow, evalXUT_add,
      evalXUT_X_state, evalXUT_X_aux, evalXUT_one, liftU]
    change (r2 z.2) ^ 3 * ((Real.sqrt (r2 z.2) ^ 3)⁻¹) ^ 2 - 1 = 0
    rw [hsq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hpow_ne), sub_self]
  · have hr0 : evalXUT xr0 (z.1, z.2, liftU z) = z.2.ofLp 0 :=
      evalXUT_X_state 0 z.1 z.2 (liftU z)
    have hr1 : evalXUT xr1 (z.1, z.2, liftU z) = z.2.ofLp 1 :=
      evalXUT_X_state 1 z.1 z.2 (liftU z)
    have hv0 : evalXUT xv0 (z.1, z.2, liftU z) = z.2.ofLp 2 :=
      evalXUT_X_state 2 z.1 z.2 (liftU z)
    have hv1 : evalXUT xv1 (z.1, z.2, liftU z) = z.2.ofLp 3 :=
      evalXUT_X_state 3 z.1 z.2 (liftU z)
    have hu : evalXUT xu (z.1, z.2, liftU z) = liftU z := evalXUT_X_aux z.1 z.2 (liftU z)
    ext i
    fin_cases i <;>
      simp [ζ, ζPoly, f, hr0, hr1, hv0, hv1, hu, liftU, mul_assoc]

/-- Non-vacuity witness for both the repaired rational measure program and the lifted rational
moment program on the 1D rational system `ẋ = x / (1 + x^2)` over `[0, 1]` with `X = [-1, 1]`,
`X₀ = {0}`, `K = [-1, 1]`, `U = [0, 1]`, `φ(x, u, t) = (1 + x^2) u - 1`, and relaxation order
`d = 2`. -/
theorem rationalSystem_nonvacuity_witness :
    let T : ℝ := 1
    let X : Set (StateSpace 1) := {x | x.ofLp 0 ^ 2 ≤ 1}
    let X₀ : Set (StateSpace 1) := {0}
    let K : Set (StateSpace 1) := X
    let U : Set ℝ := Icc 0 1
    let x0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (Fin.castSucc (Fin.castSucc 0))
    let u0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (Fin.castSucc (Fin.last 1))
    let φ : MvPolynomial (Fin 3) ℝ := (1 + x0 ^ 2) * u0 - 1
    let ζPoly : Fin 1 → MvPolynomial (Fin 3) ℝ := fun _ ↦ u0 * x0
    let ζ : ℝ × StateSpace 1 × ℝ → StateSpace 1 := fun z ↦
      WithLp.toLp 2 fun i ↦ evalXUT (ζPoly i) z
    let f : ℝ → StateSpace 1 → StateSpace 1 := fun _ x ↦
      (1 + x.ofLp 0 ^ 2)⁻¹ • x
    let liftU : ℝ × StateSpace 1 → ℝ := fun z ↦ (1 + z.2.ofLp 0 ^ 2)⁻¹
    let A : Finset (Fin 1 →₀ ℕ) := {Finsupp.single 0 1}
    let b : (Fin 1 →₀ ℕ) → ℝ := fun _ ↦ 0
    let T_gens : Fin 2 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.X 0, 1 - MvPolynomial.X 0]
    let X_gens : Fin 1 → MvPolynomial (Fin 1) ℝ := ![1 - MvPolynomial.X 0 ^ 2]
    let U_gens : Fin 2 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.X 0, 1 - MvPolynomial.X 0]
    let X₀_gens : Fin 1 → MvPolynomial (Fin 1) ℝ := ![-(MvPolynomial.X 0 ^ 2)]
    let K_gens : Fin 1 → MvPolynomial (Fin 1) ℝ := ![1 - MvPolynomial.X 0 ^ 2]
    IsRationalLift T X U f ζ φ liftU ∧
      (1 : ℝ) ∈ rationalMeasureSet T X X₀ K ζ φ U A b ∧
      (1 : ℝ) ∈ rationalMomentSet 2 T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b ∧
      rationalMeasureOpt T X X₀ K ζ φ U A b = 1 ∧
      rationalMomentOpt 2 T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b = 1 := by
  intro T X X₀ K U x0 u0 φ ζPoly ζ f liftU A b T_gens X_gens U_gens X₀_gens K_gens
  have hX_eq : X = (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) '' Icc (-1) 1 := by
    ext x
    simp only [X, Set.mem_ofPred_eq, mem_image, sq_le_one_iff_abs_le_one, abs_le]
    refine ⟨fun hx ↦ ⟨x.ofLp 0, hx, ?_⟩, ?_⟩
    · ext i
      fin_cases i
      rfl
    · rintro ⟨r, hr, rfl⟩
      exact hr
  have hX_cpt : IsCompact X := by
    rw [hX_eq]
    have hcont : Continuous (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    exact isCompact_Icc.image hcont
  have hU_cpt : IsCompact U := isCompact_Icc
  have hlift : IsRationalLift T X U f ζ φ liftU := by
    refine ⟨?_, ?_, fun z _ ↦ ⟨?_, ?_⟩⟩
    · refine ((continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        continuous_snd |>.pow 2)).continuousOn).inv₀ fun z _ ↦
        (by positivity : (0 : ℝ) < 1 + z.2.ofLp 0 ^ 2).ne'
    · intro z _
      have h1 : 1 ≤ 1 + z.2.ofLp 0 ^ 2 := by nlinarith [sq_nonneg (z.2.ofLp 0)]
      exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ h1⟩
    · simp only [φ, x0, u0, evalXUT_sub, evalXUT_mul, evalXUT_add, evalXUT_one, evalXUT_pow,
        evalXUT_X_state, evalXUT_X_aux, liftU]
      rw [mul_inv_cancel₀ (by positivity), sub_self]
    · have hx0 : evalXUT x0 (z.1, z.2, liftU z) = z.2.ofLp 0 :=
        evalXUT_X_state 0 z.1 z.2 (liftU z)
      have hu0 : evalXUT u0 (z.1, z.2, liftU z) = liftU z := evalXUT_X_aux z.1 z.2 (liftU z)
      ext i
      fin_cases i
      simp [ζ, ζPoly, f, hx0, hu0, liftU]
  have hf_sm : IsSmoothOn (Icc 0 T ×ˢ X) f := by
    have hp_cd : ContDiff ℝ ∞ (fun z : ℝ × StateSpace 1 ↦ z.2) := contDiff_snd
    let proj0 : StateSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hq_cd : ContDiff ℝ ∞ (fun z : ℝ × StateSpace 1 ↦ 1 + z.2.ofLp 0 ^ 2) :=
      (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × StateSpace 1 ↦ (1 : ℝ)).add
        ((proj0.contDiff.comp contDiff_snd).pow 2)
    exact isSmoothOn_inv_smul ⟨Set.univ, isOpen_univ, subset_univ _, hp_cd.contDiffOn⟩
      ⟨Set.univ, isOpen_univ, subset_univ _, hq_cd.contDiffOn⟩
      (fun z _ ↦ (by positivity : (0 : ℝ) < 1 + z.2.ofLp 0 ^ 2).ne')
  have hinv : IsInvariantOn T X X₀ f := by
    rintro x₀ hx₀
    rw [mem_singleton_iff] at hx₀
    subst hx₀
    refine ⟨fun _ ↦ 0, continuousOn_const, rfl, fun _ _ ↦ by simp [X], fun t _ ↦ ?_⟩
    simpa [f] using hasDerivWithinAt_const t (0 : StateSpace 1) (s := Icc 0 T)
  have hζ_cont : Continuous ζ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_evalXUT (ζPoly i))
  have hμ₀ : IsFeasibleInitMeasure X₀ A b (Measure.dirac 0) := by
    refine ⟨supportedOn_dirac (mem_singleton 0), by simp, fun α hα ↦ ?_⟩
    rw [Finset.mem_singleton] at hα
    subst hα
    simp [b, spaceMonomial_apply]
  obtain ⟨hfeas_meas, hobj_meas⟩ := feasible_rational_of_fixedTime zero_le_one hX_cpt
    hU_cpt.isClosed hf_sm hinv hX_cpt.isClosed.measurableSet hζ_cont.continuousOn hlift
    hμ₀ ⟨zero_le_one, le_rfl⟩
  have h0_traj : trajectory T X f 0 1 = 0 := by
    have hγ : IsTrajectoryOn T X f 0 (fun _ ↦ 0) :=
      ⟨continuousOn_const, rfl, fun _ _ ↦ by simp [X],
        fun t _ ↦ by simpa [f] using hasDerivWithinAt_const t (0 : StateSpace 1) (s := Icc 0 T)⟩
    exact trajectory_eq_of_isTrajectoryOn zero_le_one hX_cpt hf_sm hγ ⟨zero_le_one, le_rfl⟩
  have hmem_meas : (1 : ℝ) ∈ rationalMeasureSet T X X₀ K ζ φ U A b := by
    refine ⟨_, _, _, _, hfeas_meas, ?_⟩
    have hmeas_set : MeasurableSet {x₀ : StateSpace 1 | trajectory T X f x₀ 1 ∈ K} :=
      hX_cpt.isClosed.measurableSet.preimage
        (continuous_trajectory_at zero_le_one hX_cpt hf_sm ⟨zero_le_one, le_rfl⟩).measurable
    rw [hobj_meas, Measure.real_def, Measure.dirac_apply' _ hmeas_set]
    have h0K : (0 : StateSpace 1) ∈ {x₀ : StateSpace 1 | trajectory T X f x₀ 1 ∈ K} := by
      change trajectory T X f 0 1 ∈ K
      rw [h0_traj]
      simp [K, X]
    simp [h0K]
  have hT_gens : ∀ j t, t ∈ Icc 0 T → 0 ≤ MvPolynomial.eval (fun _ ↦ t) (T_gens j) := by
    intro j t ht
    fin_cases j
    · simpa [T_gens] using ht.1
    · simpa [T_gens, T] using sub_nonneg.mpr ht.2
  have hX_gens : ∀ j x, x ∈ X → 0 ≤ evalSpace (X_gens j) x := by
    intro j x hx
    fin_cases j
    have hsq : x.ofLp 0 ^ 2 ≤ 1 := hx
    simp only [X_gens, Matrix.cons_val_fin_one, evalSpace_sub, evalSpace_one,
      evalSpace_pow, evalSpace_X]
    linarith
  have hU_gens : ∀ j u, u ∈ U → 0 ≤ MvPolynomial.eval (fun _ ↦ u) (U_gens j) := by
    intro j u hu
    fin_cases j
    · simpa [U_gens] using hu.1
    · simpa [U_gens] using sub_nonneg.mpr hu.2
  have hX₀_gens : ∀ j x, x ∈ X₀ → 0 ≤ evalSpace (X₀_gens j) x := by
    intro j x hx
    fin_cases j
    rw [mem_singleton_iff] at hx
    subst hx
    simp [X₀_gens]
  have hK_gens : ∀ j x, x ∈ K → 0 ≤ evalSpace (K_gens j) x := hX_gens
  have hζ_poly : ∀ z ∈ manifoldLocus T X U φ, ∀ i : Fin 1, ζ z i = evalXUT (ζPoly i) z := by
    intro z _ i
    simp [ζ]
  have hmem_mom : (1 : ℝ) ∈
      rationalMomentSet 2 T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b :=
    rationalMeasureSet_subset_rationalMomentSet 2 hX_cpt isCompact_singleton hX_cpt hU_cpt
      hT_gens hX_gens hU_gens hX₀_gens hK_gens hζ_poly A b hmem_meas
  have hopt_meas : rationalMeasureOpt T X X₀ K ζ φ U A b = 1 :=
    le_antisymm (rationalMeasureOpt_le_one T X X₀ K ζ φ U A b)
      (le_csSup (rationalMeasureSet_bddAbove T X X₀ K ζ φ U A b) hmem_meas)
  have hopt_mom :
      rationalMomentOpt 2 T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b = 1 :=
    le_antisymm
      (rationalMomentOpt_le_one 2 T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b)
      (le_csSup
        (rationalMomentSet_bddAbove 2 T_gens X_gens U_gens X₀_gens K_gens ζPoly φ A b)
        hmem_mom)
  exact ⟨hlift, hmem_meas, hmem_mom, hopt_meas, hopt_mom⟩

end

end Papers.arxiv_2608_20121
