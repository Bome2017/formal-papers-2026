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

public import Papers.arxiv_2608_20121.Ambiguity
public import Papers.arxiv_2608_20121.MomentSOS

import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite-Dimensional Moment–SOS Relaxations under Box Moment Ambiguity

Formalization (in Lean with standard axioms) of the finite-dimensional Moment and Putinar SOS
relaxations under box moment ambiguity (`\label{sec:ambiguity}`, display `(36)` /
`\label{eq:additional_cons}`) of `sn-article.tex`:
- finite-dimensional ambiguity moment program (`IsAmbiguityMomentFeasible`,
  `ambiguityMomentOpt`), relaxation-order antitonicity (`ambiguityMomentOpt_anti`), soundness
  (`ambiguityMeasureOpt_le_ambiguityMomentOpt`,
  `ambiguityWorstCaseHittingProb_le_ambiguityMomentOpt`), and box monotonicity
  (`ambiguityMomentOpt_mono_box`);
- finite-dimensional ambiguity SOS (`ambiguitySOSOpt`), spatial-multiplier SOS
  (`ambiguitySpatialSOSOpt`), and epigraph SOS (`IsAmbiguitySOSEpigraphFeasible`,
  `ambiguitySOSEpigraphOpt`) programs, exact epigraph equivalence
  (`ambiguitySOSOpt_eq_ambiguitySOSEpigraphOpt`), relaxation-order antitonicity
  (`ambiguitySOSOpt_anti`, `ambiguitySOSEpigraphOpt_anti`), box monotonicity
  (`ambiguitySOSOpt_mono_box`, `ambiguitySOSEpigraphOpt_mono_box`), weak Moment–SOS duality
  (`ambiguityMoment_le_ambiguitySpatialSOS`, `ambiguityMomentOpt_le_ambiguitySpatialSOSOpt`),
  and the display `(36a)` finite-dimensional counterexample
  (`ambiguitySOSEpigraphPaper_counterexample`);
- Putinar and Lasserre asymptotic convergence under box moment ambiguity
  (`tendsto_ambiguitySOSOpt`, `tendsto_ambiguitySOSEpigraphOpt`,
  `tendsto_ambiguitySpatialSOSOpt`, `tendsto_ambiguityMomentOpt`, and their
  `*_worstCaseHittingProb` versions).

## Main declarations

- `Papers.arxiv_2608_20121.IsAmbiguityMomentFeasible`,
  `Papers.arxiv_2608_20121.ambiguityMomentOpt`,
  `Papers.arxiv_2608_20121.ambiguityMomentOpt_anti`,
  `Papers.arxiv_2608_20121.ambiguityMomentOpt_mono_box`,
  `Papers.arxiv_2608_20121.ambiguityMeasureOpt_le_ambiguityMomentOpt`,
  `Papers.arxiv_2608_20121.ambiguityWorstCaseHittingProb_le_ambiguityMomentOpt`.
- `Papers.arxiv_2608_20121.ambiguitySOSOpt`,
  `Papers.arxiv_2608_20121.ambiguitySpatialSOSOpt`,
  `Papers.arxiv_2608_20121.IsAmbiguitySOSEpigraphFeasible`,
  `Papers.arxiv_2608_20121.ambiguitySOSEpigraphOpt`,
  `Papers.arxiv_2608_20121.ambiguitySOSOpt_eq_ambiguitySOSEpigraphOpt`,
  `Papers.arxiv_2608_20121.ambiguitySOSOpt_anti`,
  `Papers.arxiv_2608_20121.ambiguitySOSEpigraphOpt_anti`,
  `Papers.arxiv_2608_20121.ambiguityMoment_le_ambiguitySpatialSOS`,
  `Papers.arxiv_2608_20121.ambiguitySOSEpigraphPaper_counterexample`.
- `Papers.arxiv_2608_20121.tendsto_ambiguitySOSOpt`,
  `Papers.arxiv_2608_20121.tendsto_ambiguitySOSEpigraphOpt`,
  `Papers.arxiv_2608_20121.tendsto_ambiguitySpatialSOSOpt`,
  `Papers.arxiv_2608_20121.tendsto_ambiguityMomentOpt`,
  `Papers.arxiv_2608_20121.tendsto_ambiguityMomentOpt_worstCaseHittingProb`,
  `Papers.arxiv_2608_20121.tendsto_ambiguitySOSOpt_worstCaseHittingProb`,
  `Papers.arxiv_2608_20121.tendsto_ambiguitySOSEpigraphOpt_worstCaseHittingProb`.

## Source correspondence

- `sn-article.tex`: `\label{sec:ambiguity}`, display `(36)`, `\label{ex:1}` Case 2, and
  `\label{ex:3}` Case 2.

## Formalization Notes

- Display `(36a)` omits the `1 / 2` factor on `(b_hi α - b_lo α) t_α`. Theorem
  `ambiguitySOSEpigraphPaper_counterexample` lifts the separation
  `ambiguityEpigraphPaperOpt_gt_ambiguityWorstCaseHittingProb` from `Ambiguity.lean` to the
  finite-dimensional SOS epigraph constraints `(36b)`–`(36c)`, while `ambiguitySOSEpigraphOpt`
  retains the exact `1 / 2` factor (`ambiguityEpigraphObj`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_20121

noncomputable section

/-! ### 1. Finite-Dimensional Moment Program under Box Ambiguity -/

section AmbiguityMomentDefs

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} (d : ℕ)
  (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
  (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ) (K_gens : ιK → MvPolynomial (Fin n) ℝ)
  (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
  (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ)

/-- Order-`d` feasibility for the ambiguity moment program with decision moments
`b ∈ [b_lo, b_hi]` on `A`. -/
def IsAmbiguityMomentFeasible
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∃ b, (∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α) ∧
    IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b L₀ L_occ L_T L_a
/-- Defining equality for `IsAmbiguityMomentFeasible`. -/
theorem isAmbiguityMomentFeasible_def
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsAmbiguityMomentFeasible d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
        L₀ L_occ L_T L_a =
      (∃ b, (∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α) ∧
        IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b
          L₀ L_occ L_T L_a) := by rfl
/-- Characterization of `IsAmbiguityMomentFeasible`. -/
@[simp, grind =]
theorem isAmbiguityMomentFeasible_iff
    (L₀ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (L_occ : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ)
    (L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ) (L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsAmbiguityMomentFeasible d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
        L₀ L_occ L_T L_a ↔
      ∃ b, (∀ α ∈ A, b_lo α ≤ b α ∧ b α ≤ b_hi α) ∧
        IsMomentProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A b
          L₀ L_occ L_T L_a := by rfl

/-- Achievable objective values `L_a 1` of the order-`d` ambiguity moment program. -/
def ambiguityMomentSet : Set ℝ :=
  {p | ∃ L₀ L_occ L_T L_a,
    IsAmbiguityMomentFeasible d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
      L₀ L_occ L_T L_a ∧ p = L_a 1}
/-- Defining equality for `ambiguityMomentSet`. -/
theorem ambiguityMomentSet_def :
    ambiguityMomentSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      {p | ∃ L₀ L_occ L_T L_a,
        IsAmbiguityMomentFeasible d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
          L₀ L_occ L_T L_a ∧ p = L_a 1} := by rfl
/-- Membership characterization for `ambiguityMomentSet`. -/
@[simp, grind =]
theorem mem_ambiguityMomentSet_iff {p : ℝ} :
    p ∈ ambiguityMomentSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ↔
      ∃ L₀ L_occ L_T L_a,
        IsAmbiguityMomentFeasible d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
          L₀ L_occ L_T L_a ∧ p = L_a 1 := by rfl

/-- Real-valued optimum of the order-`d` moment program under box moment ambiguity. -/
def ambiguityMomentOpt : ℝ :=
  sSup (ambiguityMomentSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
/-- Defining equality for `ambiguityMomentOpt`. -/
theorem ambiguityMomentOpt_def :
    ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      sSup (ambiguityMomentSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) := by rfl

/-- Every achievable objective value of `ambiguityMomentSet` lies in `[0, 1]`. -/
theorem ambiguityMomentSet_subset_Icc :
    ambiguityMomentSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ⊆ Icc 0 1 := by
  rintro p ⟨_, _, _, _, ⟨_, _, hmom⟩, rfl⟩; exact hmom.aux_mem_Icc.2

/-- `ambiguityMomentSet` is bounded above by `1`. -/
theorem ambiguityMomentSet_bddAbove :
    BddAbove (ambiguityMomentSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) :=
  ⟨1, fun _ hp ↦ (ambiguityMomentSet_subset_Icc d T_gens X_gens X₀_gens K_gens
    fPoly A b_lo b_hi hp).2⟩

/-- `ambiguityMomentOpt` is nonnegative. -/
theorem ambiguityMomentOpt_nonneg :
    0 ≤ ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi :=
  Real.sSup_nonneg fun _ hp ↦ (ambiguityMomentSet_subset_Icc d T_gens X_gens X₀_gens K_gens
    fPoly A b_lo b_hi hp).1

/-- `ambiguityMomentOpt` is at most `1`. -/
theorem ambiguityMomentOpt_le_one :
    ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤ 1 :=
  Real.sSup_le (fun _ hp ↦ (ambiguityMomentSet_subset_Icc d T_gens X_gens X₀_gens K_gens
    fPoly A b_lo b_hi hp).2) zero_le_one

/-- Monotonicity of `ambiguityMomentOpt` under box expansion `[b_lo, b_hi] ⊆ [b_lo', b_hi']`. -/
theorem ambiguityMomentOpt_mono_box {b_lo' b_hi' : (Fin n →₀ ℕ) → ℝ}
    (hbox : ∀ α ∈ A, b_lo' α ≤ b_lo α ∧ b_hi α ≤ b_hi' α) :
    ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo' b_hi' := by
  rw [ambiguityMomentOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (ambiguityMomentOpt_nonneg d T_gens X_gens X₀_gens K_gens fPoly A b_lo' b_hi')
  obtain ⟨L₀, L_occ, L_T, L_a, ⟨b, hb, hmom⟩, rfl⟩ :=
    (mem_ambiguityMomentSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hp
  exact le_csSup (ambiguityMomentSet_bddAbove d T_gens X_gens X₀_gens K_gens fPoly A b_lo' b_hi')
    ((mem_ambiguityMomentSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo' b_hi').mpr
      ⟨L₀, L_occ, L_T, L_a, ⟨b, fun α hα ↦ ⟨(hbox α hα).1.trans (hb α hα).1,
        (hb α hα).2.trans (hbox α hα).2⟩, hmom⟩, rfl⟩)

/-- Monotonicity of the ambiguity moment hierarchy: `d₁ ≤ d₂` shrinks the feasible set, so
`ambiguityMomentOpt d₂ ≤ ambiguityMomentOpt d₁`. -/
theorem ambiguityMomentOpt_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    ambiguityMomentOpt d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguityMomentOpt d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  have hM : ∀ {k : ℕ} {L : MvPolynomial (Fin k) ℝ →ₗ[ℝ] ℝ},
      MvPolynomial.IsMomentPSD d₂ L → MvPolynomial.IsMomentPSD d₁ L := fun h ↦
    MvPolynomial.isMomentPSD_iff.mpr fun q hq ↦ MvPolynomial.isMomentPSD_iff.mp h q (hq.trans hd)
  have hL : ∀ {k : ℕ} {g : MvPolynomial (Fin k) ℝ} {L : MvPolynomial (Fin k) ℝ →ₗ[ℝ] ℝ},
      MvPolynomial.IsLocalizingPSD d₂ g L → MvPolynomial.IsLocalizingPSD d₁ g L := fun h ↦
    MvPolynomial.isLocalizingPSD_iff.mpr fun q hq ↦
      MvPolynomial.isLocalizingPSD_iff.mp h q (hq.trans (by omega))
  rw [ambiguityMomentOpt_def, ambiguityMomentOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (by
    rw [← ambiguityMomentOpt_def]
    exact ambiguityMomentOpt_nonneg d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
  obtain ⟨L₀, L_occ, L_T, L_a, h, rfl⟩ :=
    (mem_ambiguityMomentSet_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hp
  obtain ⟨b, hb, hmom⟩ :=
    (isAmbiguityMomentFeasible_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
      L₀ L_occ L_T L_a).mp h
  rcases (isMomentProgramFeasible_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b
    L₀ L_occ L_T L_a).mp hmom with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact le_csSup
    (ambiguityMomentSet_bddAbove d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
    ((mem_ambiguityMomentSet_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mpr
      ⟨L₀, L_occ, L_T, L_a,
        (isAmbiguityMomentFeasible_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
          L₀ L_occ L_T L_a).mpr
          ⟨b, hb, (isMomentProgramFeasible_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b
            L₀ L_occ L_T L_a).mpr
            ⟨h1, h2, fun v hv1 hv2 ↦ h3 v (hv1.trans (by omega)) (hv2.trans (by omega)),
              hM h4, hM h5, hM h6, hM h7, hM h8, fun j ↦ hL (h9 j), fun j ↦ hL (h10 j),
              fun j ↦ hL (h11 j), fun j ↦ hL (h12 j), fun j ↦ hL (h13 j), fun j ↦ hL (h14 j),
              fun j ↦ hL (h15 j)⟩⟩, rfl⟩)

/-- Relaxation soundness: `ambiguityMeasureOpt ≤ ambiguityMomentOpt d`. -/
theorem ambiguityMeasureOpt_le_ambiguityMomentOpt
    {T : ℝ} {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    (hK : IsCompact K) (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX_sub : X ⊆ semialgebraicSetSpace X_gens) (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hK_sub : K ⊆ semialgebraicSetSpace K_gens) {f : ℝ → StateSpace n → StateSpace n}
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z) :
    ambiguityMeasureOpt T X X₀ K f A b_lo b_hi ≤
      ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  rw [ambiguityMeasureOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_)
    (ambiguityMomentOpt_nonneg d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
  obtain ⟨μ₀, μ, μ_T, μ_a, hmeas, rfl⟩ := mem_ambiguityMeasureSet_iff.mp hp
  obtain ⟨b, hb, hfeas⟩ := (isAmbiguityMeasureFeasible_iff T X X₀ K f A b_lo b_hi
    μ₀ μ μ_T μ_a).mp hmeas
  obtain ⟨L₀, L_occ, L_T, L_a, hmom, hobj⟩ := feasible_moment_of_measure d hX hX₀ hK
    hTX hX_sub hX₀_sub hK_sub hf_poly hfeas
  exact le_csSup (ambiguityMomentSet_bddAbove d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
    ((mem_ambiguityMomentSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mpr
      ⟨L₀, L_occ, L_T, L_a, ⟨b, hb, hmom⟩, hobj.symm⟩)

/-- Upper bound on `ambiguityWorstCaseHittingProb` by `ambiguityMomentOpt d`. -/
theorem ambiguityWorstCaseHittingProb_le_ambiguityMomentOpt
    {T : ℝ} (hT : 0 ≤ T) {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀)
    (hK : IsCompact K) (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX_sub : X ⊆ semialgebraicSetSpace X_gens) (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens)
    (hK_sub : K ⊆ semialgebraicSetSpace K_gens) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z) :
    ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi ≤
      ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi :=
  (ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt hT hX hX₀ hK.isClosed hf hinv
    A b_lo b_hi).le.trans
    (ambiguityMeasureOpt_le_ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
      hX hX₀ hK hTX hX_sub hX₀_sub hK_sub hf_poly)

end AmbiguityMomentDefs

/-! ### 2. Finite-Dimensional SOS and Epigraph SOS Programs under Box Ambiguity -/

section AmbiguitySOSDefs

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*}
  [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK] (d : ℕ)
  (T_gens : ιT → MvPolynomial (Fin 1) ℝ) (X_gens : ιX → MvPolynomial (Fin n) ℝ)
  (X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ) (K_gens : ιK → MvPolynomial (Fin n) ℝ)
  (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
  (A : Finset (Fin n →₀ ℕ)) (b_lo b_hi : (Fin n →₀ ℕ) → ℝ)

/-- Achievable objective values `ambiguityFunctionalObj` over order-`d` SOS certificates. -/
def ambiguitySOSSet : Set ℝ :=
  {c | ∃ ω γ ν, IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧
    c = ambiguityFunctionalObj A b_lo b_hi γ ν}
/-- Defining equality for `ambiguitySOSSet`. -/
theorem ambiguitySOSSet_def :
    ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      {c | ∃ ω γ ν, IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧
        c = ambiguityFunctionalObj A b_lo b_hi γ ν} := by rfl
/-- Membership characterization for `ambiguitySOSSet`. -/
@[simp, grind =]
theorem mem_ambiguitySOSSet_iff {c : ℝ} :
    c ∈ ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ↔
      ∃ ω γ ν, IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧
        c = ambiguityFunctionalObj A b_lo b_hi γ ν := by rfl

/-- Real-valued infimum of the order-`d` `|γ|` ambiguity SOS program. -/
def ambiguitySOSOpt : ℝ :=
  sInf (ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
/-- Defining equality for `ambiguitySOSOpt`. -/
theorem ambiguitySOSOpt_def :
    ambiguitySOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      sInf (ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) := by rfl

/-- Achievable objective values `ambiguityFunctionalObj` over order-`d` spatial-multiplier SOS
certificates (`IsSpatialSOSProgramFeasible`). -/
def ambiguitySpatialSOSSet : Set ℝ :=
  {c | ∃ ω g γ ν, IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω g γ ν ∧
    c = ambiguityFunctionalObj A b_lo b_hi γ ν}
/-- Defining equality for `ambiguitySpatialSOSSet`. -/
theorem ambiguitySpatialSOSSet_def :
    ambiguitySpatialSOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      {c | ∃ ω g γ ν, IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A
        ω g γ ν ∧ c = ambiguityFunctionalObj A b_lo b_hi γ ν} := by rfl
/-- Membership characterization for `ambiguitySpatialSOSSet`. -/
@[simp, grind =]
theorem mem_ambiguitySpatialSOSSet_iff {c : ℝ} :
    c ∈ ambiguitySpatialSOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ↔
      ∃ ω g γ ν, IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A
        ω g γ ν ∧ c = ambiguityFunctionalObj A b_lo b_hi γ ν := by rfl

/-- Real-valued infimum of the order-`d` spatial-multiplier ambiguity SOS program. -/
def ambiguitySpatialSOSOpt : ℝ :=
  sInf (ambiguitySpatialSOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
/-- Defining equality for `ambiguitySpatialSOSOpt`. -/
theorem ambiguitySpatialSOSOpt_def :
    ambiguitySpatialSOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      sInf (ambiguitySpatialSOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) := by rfl

/-- Feasibility for the order-`d` SOS epigraph program `(36b)`–`(36c)`. -/
def IsAmbiguitySOSEpigraphFeasible
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) : Prop :=
  IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧
    ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α
/-- Defining equality for `IsAmbiguitySOSEpigraphFeasible`. -/
theorem isAmbiguitySOSEpigraphFeasible_def
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsAmbiguitySOSEpigraphFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ t ν =
      (IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧
        ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α) := by rfl
/-- Characterization of `IsAmbiguitySOSEpigraphFeasible`. -/
@[simp, grind =]
theorem isAmbiguitySOSEpigraphFeasible_iff
    (ω : MvPolynomial (Fin (n + 1)) ℝ) (γ t : (Fin n →₀ ℕ) → ℝ) (ν : ℝ) :
    IsAmbiguitySOSEpigraphFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ t ν ↔
      IsSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ ν ∧
        ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α := by rfl

/-- Achievable objective values in the order-`d` SOS epigraph program (exact `1/2` factor). -/
def ambiguitySOSEpigraphSet : Set ℝ :=
  {c | ∃ ω γ t ν, IsAmbiguitySOSEpigraphFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ t ν ∧
    c = ambiguityEpigraphObj A b_lo b_hi γ t ν}
/-- Defining equality for `ambiguitySOSEpigraphSet`. -/
theorem ambiguitySOSEpigraphSet_def :
    ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      {c | ∃ ω γ t ν,
        IsAmbiguitySOSEpigraphFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ t ν ∧
          c = ambiguityEpigraphObj A b_lo b_hi γ t ν} := by rfl
/-- Membership characterization for `ambiguitySOSEpigraphSet`. -/
@[simp, grind =]
theorem mem_ambiguitySOSEpigraphSet_iff {c : ℝ} :
    c ∈ ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ↔
      ∃ ω γ t ν, IsAmbiguitySOSEpigraphFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω γ t ν ∧
        c = ambiguityEpigraphObj A b_lo b_hi γ t ν := by rfl

/-- Real-valued infimum of the order-`d` epigraph ambiguity SOS program `(36)`. -/
def ambiguitySOSEpigraphOpt : ℝ :=
  sInf (ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
/-- Defining equality for `ambiguitySOSEpigraphOpt`. -/
theorem ambiguitySOSEpigraphOpt_def :
    ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      sInf (ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) := by rfl

/-- Constant-`1` certificate showing `1 ∈ ambiguitySOSSet d`. -/
theorem one_mem_ambiguitySOSSet :
    (1 : ℝ) ∈ ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  refine ⟨1, 0, -1, (isSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A
    1 0 (-1)).mpr ⟨?_, ?_, ?_, ?_⟩, by simp⟩
  · simpa using MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens K_gens)
  · exact MvPolynomial.memTruncatedQuadraticModule_one (2 * d) (xtGenerators T_gens X_gens)
  · rw [show polyLieDeriv fPoly (1 : MvPolynomial (Fin (n + 1)) ℝ) = 0 by
        simp [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def], neg_zero]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens X_gens)
  · rw [show -evalTimeZeroPoly n (1 : MvPolynomial (Fin (n + 1)) ℝ) - MvPolynomial.C (-1) -
        ∑ α ∈ A, MvPolynomial.C ((0 : (Fin n →₀ ℕ) → ℝ) α) * MvPolynomial.monomial α 1 = 0 by
          simp]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) X₀_gens

/-- Constant-`1` certificate showing `1 ∈ ambiguitySpatialSOSSet d`. -/
theorem one_mem_ambiguitySpatialSOSSet :
    (1 : ℝ) ∈ ambiguitySpatialSOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  refine ⟨1, 1, 0, -1, (isSpatialSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A
    1 1 0 (-1)).mpr ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩, by simp⟩
  · simpa using MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) K_gens
  · exact MvPolynomial.memTruncatedQuadraticModule_one (2 * d) X_gens
  · simpa using MvPolynomial.memTruncatedQuadraticModule_zero (2 * d)
      (xtGenerators T_gens X_gens)
  · rw [show polyLieDeriv fPoly (1 : MvPolynomial (Fin (n + 1)) ℝ) = 0 by
        simp [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def], neg_zero]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) (xtGenerators T_gens X_gens)
  · rw [show -evalTimeZeroPoly n (1 : MvPolynomial (Fin (n + 1)) ℝ) - MvPolynomial.C (-1) -
        ∑ α ∈ A, MvPolynomial.C ((0 : (Fin n →₀ ℕ) → ℝ) α) * MvPolynomial.monomial α 1 =
          0 by simp]
    exact MvPolynomial.memTruncatedQuadraticModule_zero (2 * d) X₀_gens

/-- `ambiguitySOSSet` is contained in `ambiguitySOSEpigraphSet` (taking `t = |γ|`). -/
theorem ambiguitySOSSet_subset_ambiguitySOSEpigraphSet :
    ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ⊆
      ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  rintro c ⟨ω, γ, ν, hsos, rfl⟩
  exact ⟨ω, γ, fun α ↦ |γ α|, ν, ⟨hsos, fun α _ ↦ ⟨le_abs_self _, neg_le_abs _⟩⟩,
    (ambiguityEpigraphObj_abs A b_lo b_hi γ ν).symm⟩

/-- Both `ambiguitySOSSet` and `ambiguitySOSEpigraphSet` are nonempty (`1` belongs to both). -/
theorem ambiguitySOSSet_nonempty :
    (ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).Nonempty :=
  ⟨1, one_mem_ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi⟩

/-- `ambiguitySOSEpigraphSet` is always nonempty. -/
theorem ambiguitySOSEpigraphSet_nonempty :
    (ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).Nonempty :=
  (ambiguitySOSSet_nonempty d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mono
    (ambiguitySOSSet_subset_ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens
      fPoly A b_lo b_hi)

/-- `ambiguitySpatialSOSSet` is always nonempty. -/
theorem ambiguitySpatialSOSSet_nonempty :
    (ambiguitySpatialSOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).Nonempty :=
  ⟨1, one_mem_ambiguitySpatialSOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi⟩

/-- Exact equivalence of the finite-dimensional `|γ|` SOS program and the epigraph SOS program
`(36)` whenever `b_lo ≤ b_hi` on `A`. -/
theorem ambiguitySOSOpt_eq_ambiguitySOSEpigraphOpt
    (hb : ∀ α ∈ A, b_lo α ≤ b_hi α) :
    ambiguitySOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi =
      ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  rw [ambiguitySOSOpt_def, ambiguitySOSEpigraphOpt_def]
  have hsub := ambiguitySOSSet_subset_ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens
    fPoly A b_lo b_hi
  have hbdd_iff : BddBelow (ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) ↔
      BddBelow (ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) := by
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩, fun h ↦ h.mono hsub⟩
    rintro c ⟨ω, γ, t, ν, ⟨hsos, ht⟩, rfl⟩
    exact (hm ⟨ω, γ, ν, hsos, rfl⟩).trans
      (ambiguityFunctionalObj_le_ambiguityEpigraphObj hb ht ν)
  by_cases hbdd : BddBelow (ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
  · refine le_antisymm ?_ (csInf_le_csInf (hbdd_iff.mp hbdd)
      (ambiguitySOSSet_nonempty d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) hsub)
    refine le_csInf
      (ambiguitySOSEpigraphSet_nonempty d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) ?_
    rintro c ⟨ω, γ, t, ν, ⟨hsos, ht⟩, rfl⟩
    exact (csInf_le hbdd ⟨ω, γ, ν, hsos, rfl⟩).trans
      (ambiguityFunctionalObj_le_ambiguityEpigraphObj hb ht ν)
  · have hbdd' : ¬BddBelow
        (ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) :=
      fun h ↦ hbdd (hbdd_iff.mpr h)
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hbdd']

/-- Pointwise box monotonicity for `ambiguityEpigraphObj`. -/
theorem ambiguityEpigraphObj_mono_box {b_lo' b_hi' : (Fin n →₀ ℕ) → ℝ}
    (hbox : ∀ α ∈ A, b_lo' α ≤ b_lo α ∧ b_hi α ≤ b_hi' α)
    {γ t : (Fin n →₀ ℕ) → ℝ} (ht : ∀ α ∈ A, γ α ≤ t α ∧ -γ α ≤ t α) (ν : ℝ) :
    ambiguityEpigraphObj A b_lo b_hi γ t ν ≤ ambiguityEpigraphObj A b_lo' b_hi' γ t ν := by
  have h1 : (∑ α ∈ A, (b_hi' α - b_lo' α) / 2 * t α - ∑ α ∈ A, (b_hi α - b_lo α) / 2 * t α) -
      (∑ α ∈ A, (b_hi' α + b_lo' α) / 2 * γ α - ∑ α ∈ A, (b_hi α + b_lo α) / 2 * γ α) =
      ∑ α ∈ A, ((b_hi' α - b_hi α) / 2 * (t α - γ α) +
        (b_lo α - b_lo' α) / 2 * (t α + γ α)) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnn : 0 ≤ ∑ α ∈ A, ((b_hi' α - b_hi α) / 2 * (t α - γ α) +
      (b_lo α - b_lo' α) / 2 * (t α + γ α)) := Finset.sum_nonneg fun α hα ↦
    add_nonneg (mul_nonneg (by linarith [(hbox α hα).2]) (by linarith [(ht α hα).1]))
      (mul_nonneg (by linarith [(hbox α hα).1]) (by linarith [(ht α hα).2]))
  rw [ambiguityEpigraphObj_apply, ambiguityEpigraphObj_apply, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  linarith [h1, hnn]

/-- Weak Moment–SOS duality under box moment ambiguity. -/
theorem ambiguityMoment_le_ambiguitySpatialSOS
    {L₀ L_a : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {L_occ L_T : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] ℝ}
    (hmom : IsAmbiguityMomentFeasible d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
      L₀ L_occ L_T L_a)
    {ω : MvPolynomial (Fin (n + 1)) ℝ} {g : MvPolynomial (Fin n) ℝ}
    {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hsos : IsSpatialSOSProgramFeasible d T_gens X_gens X₀_gens K_gens fPoly A ω g γ ν) :
    L_a 1 ≤ ambiguityFunctionalObj A b_lo b_hi γ ν := by
  obtain ⟨b, hb, hmom_b⟩ := hmom
  exact (momentProgram_le_spatialSOSProgram hmom_b hsos).trans
    (functionalObj_le_ambiguityFunctionalObj hb γ ν)

/-- Weak Moment–SOS duality for optimal values under box moment ambiguity. -/
theorem ambiguityMomentOpt_le_ambiguitySpatialSOSOpt
    (hne : (ambiguityMomentSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).Nonempty) :
    ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguitySpatialSOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  rw [ambiguitySpatialSOSOpt_def]
  refine le_csInf
    (ambiguitySpatialSOSSet_nonempty d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
    fun c hc ↦ ?_
  obtain ⟨ω, g, γ, ν, hsos, rfl⟩ :=
    (mem_ambiguitySpatialSOSSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hc
  obtain ⟨_, hp₀⟩ := hne
  obtain ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, rfl⟩ :=
    (mem_ambiguityMomentSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hp₀
  rw [ambiguityMomentOpt_def]
  refine Real.sSup_le (fun p hp ↦ ?_) (by
    obtain ⟨b₀, _, hb₀⟩ := (isAmbiguityMomentFeasible_iff d T_gens X_gens X₀_gens K_gens
      fPoly A b_lo b_hi L₀₀ L_occ₀ L_T₀ L_a₀).mp hmom₀
    exact hb₀.aux_mem_Icc.2.1.trans
      (ambiguityMoment_le_ambiguitySpatialSOS d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
        hmom₀ hsos))
  obtain ⟨L₀, L_occ, L_T, L_a, hmom, rfl⟩ :=
    (mem_ambiguityMomentSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hp
  exact ambiguityMoment_le_ambiguitySpatialSOS d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
    hmom hsos

/-- Literal display `(36a)` (`ambiguityEpigraphObjPaper`) on the finite-dimensional SOS epigraph
feasible set `IsAmbiguitySOSEpigraphFeasible` still exceeds `5 / 6 > 2 / 3` on the
counterexample of `ambiguityEpigraphPaperOpt_gt_ambiguityWorstCaseHittingProb`. -/
theorem ambiguitySOSEpigraphPaper_counterexample :
    let X : Set (StateSpace 1) := {x | x 0 ∈ Icc (-1 : ℝ) 1}
    let K : Set (StateSpace 1) := {x | x 0 ∈ Icc (1 / 2 : ℝ) 1}
    let T_gens : Fin 2 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.X 0, -MvPolynomial.X 0]
    let X_gens : Fin 2 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.X 0 + 1, 1 - MvPolynomial.X 0]
    let K_gens : Fin 2 → MvPolynomial (Fin 1) ℝ :=
      ![MvPolynomial.X 0 - MvPolynomial.C (1 / 2), 1 - MvPolynomial.X 0]
    let fPoly : Fin 1 → MvPolynomial (Fin 2) ℝ := 0
    let α₀ : Fin 1 →₀ ℕ := Finsupp.single 0 1
    let A : Finset (Fin 1 →₀ ℕ) := {α₀}
    let b_lo : (Fin 1 →₀ ℕ) → ℝ := fun _ ↦ -1 / 2
    let b_hi : (Fin 1 →₀ ℕ) → ℝ := fun _ ↦ 0
    ambiguityWorstCaseHittingProb 0 X X K 0 A b_lo b_hi ≤ 2 / 3 ∧
      ∀ (d : ℕ) (ω : MvPolynomial (Fin 2) ℝ) γ t ν,
        IsAmbiguitySOSEpigraphFeasible d T_gens X_gens X_gens K_gens fPoly A ω γ t ν →
        5 / 6 ≤ ambiguityEpigraphObjPaper A b_lo b_hi γ t ν := by
  intro X K T_gens X_gens K_gens fPoly α₀ A b_lo b_hi
  have hbase := ambiguityEpigraphPaperOpt_gt_ambiguityWorstCaseHittingProb
  refine ⟨hbase.1, fun d ω γ t ν ⟨hsos, ht⟩ ↦ hbase.2 (evalXT ω) γ t ν
    ((isAmbiguityEpigraphFeasible_iff 0 X X K 0 A (evalXT ω) γ t ν).mpr ⟨?_, ht⟩)⟩
  refine feasible_functional_of_sos (T := 0) (X := X) (X₀ := X) (K := K) (f := 0)
    (fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ mem_semialgebraicSetXT_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> simp [T_gens, ht.1, ht.2],
       fun j ↦ by fin_cases j <;> simp [K_gens, evalSpace_apply] <;> linarith [hx.1, hx.2]⟩)
    (fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ mem_semialgebraicSetXT_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> simp [T_gens, ht.1, ht.2],
       fun j ↦ by fin_cases j <;> simp [X_gens, evalSpace_apply] <;> linarith [hx.1, hx.2]⟩)
    (fun x hx ↦ mem_semialgebraicSetSpace_iff.mpr fun j ↦ by
      fin_cases j <;> simp [X_gens, evalSpace_apply] <;> linarith [hx.1, hx.2])
    (fun _ _ _ ↦ by simp [fPoly]) hsos

end AmbiguitySOSDefs

private lemma b_lo_le_b_hi_of_nonempty {n : ℕ} {T : ℝ} {X X₀ K : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    ∀ α ∈ A, b_lo α ≤ b_hi α := by
  obtain ⟨_, hp₀⟩ := hne
  obtain ⟨μ₀₀, μ₀_occ, μ₀_T, μ₀_a, hmeas₀, _⟩ := mem_ambiguityMeasureSet_iff.mp hp₀
  obtain ⟨b₀, hb₀, _⟩ := (isAmbiguityMeasureFeasible_iff T X X₀ K f A b_lo b_hi
    μ₀₀ μ₀_occ μ₀_T μ₀_a).mp hmeas₀
  exact fun α hα ↦ (hb₀ α hα).1.trans (hb₀ α hα).2

section AmbiguitySOSSoundnessAndMono

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*}
  [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK]

/-- Soundness of the order-`d` ambiguity SOS program against `ambiguityFunctionalOpt`. -/
theorem ambiguityFunctionalOpt_le_ambiguitySOSOpt (d : ℕ) {T : ℝ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    (hTK : Icc 0 T ×ˢ K ⊆ semialgebraicSetXT T_gens K_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi ≤
      ambiguitySOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  obtain ⟨_, hp₀⟩ := id hne
  obtain ⟨μ₀₀, μ₀_occ, μ₀_T, μ₀_a, hmeas₀, _⟩ := mem_ambiguityMeasureSet_iff.mp hp₀
  have hbdd : BddBelow (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi) :=
    ⟨μ₀_a.real Set.univ, fun _ hc ↦
      let ⟨_, _, _, hfunc, hceq⟩ := mem_ambiguityFunctionalSet_iff.mp hc
      hceq ▸ ambiguityMeasure_le_ambiguityFunctional hX hX₀X hf hmeas₀ hfunc⟩
  rw [ambiguityFunctionalOpt_def, ambiguitySOSOpt_def]
  refine csInf_le_csInf hbdd
    (ambiguitySOSSet_nonempty d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) ?_
  rintro c hc
  obtain ⟨ω, γ, ν, hsos, rfl⟩ :=
    (mem_ambiguitySOSSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hc
  exact mem_ambiguityFunctionalSet_iff.mpr
    ⟨evalXT ω, γ, ν, feasible_functional_of_sos hTK hTX hX₀_sub hf_poly hsos, rfl⟩

/-- Upper bound on `ambiguityWorstCaseHittingProb` by `ambiguitySOSEpigraphOpt d`
(display `(36)`). -/
theorem ambiguityWorstCaseHittingProb_le_ambiguitySOSEpigraphOpt (d : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {X X₀ K : Set (StateSpace n)} (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X)
    (hK : IsCompact K) (hKX : K ⊆ X)
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    (hTK : Icc 0 T ×ˢ K ⊆ semialgebraicSetXT T_gens K_gens)
    (hTX : Icc 0 T ×ˢ X ⊆ semialgebraicSetXT T_gens X_gens)
    (hX₀_sub : X₀ ⊆ semialgebraicSetSpace X₀_gens) {f : ℝ → StateSpace n → StateSpace n}
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi ≤
      ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  have hb := b_lo_le_b_hi_of_nonempty hne
  have h1 := ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt hT hX hX₀ hK.isClosed hf hinv
    A b_lo b_hi
  have h2 := ambiguityMeasureOpt_eq_ambiguityFunctionalOpt hT hX hX₀ hX₀X hK hKX hf hne
  have h3 := ambiguityFunctionalOpt_le_ambiguitySOSOpt d hX hX₀X hTK hTX hX₀_sub hf hf_poly hne
  rw [ambiguitySOSOpt_eq_ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
    hb] at h3
  exact h1.le.trans (h2.le.trans h3)

/-- Monotonicity of `ambiguitySOSOpt` under box expansion `[b_lo, b_hi] ⊆ [b_lo', b_hi']`. -/
theorem ambiguitySOSOpt_mono_box (d : ℕ)
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi b_lo' b_hi' : (Fin n →₀ ℕ) → ℝ}
    (hbox : ∀ α ∈ A, b_lo' α ≤ b_lo α ∧ b_hi α ≤ b_hi' α)
    (hbdd : BddBelow (ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)) :
    ambiguitySOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguitySOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo' b_hi' := by
  rw [ambiguitySOSOpt_def, ambiguitySOSOpt_def]
  refine le_csInf
    (ambiguitySOSSet_nonempty d T_gens X_gens X₀_gens K_gens fPoly A b_lo' b_hi') ?_
  rintro c ⟨ω, γ, ν, hsos, rfl⟩
  exact (csInf_le hbdd ⟨ω, γ, ν, hsos, rfl⟩).trans (ambiguityFunctionalObj_mono_box hbox γ ν)

/-- Monotonicity of `ambiguitySOSEpigraphOpt` under box expansion when bounded below. -/
theorem ambiguitySOSEpigraphOpt_mono_box (d : ℕ)
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi b_lo' b_hi' : (Fin n →₀ ℕ) → ℝ}
    (hbox : ∀ α ∈ A, b_lo' α ≤ b_lo α ∧ b_hi α ≤ b_hi' α)
    (hbdd : BddBelow (ambiguitySOSEpigraphSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)) :
    ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo' b_hi' := by
  rw [ambiguitySOSEpigraphOpt_def, ambiguitySOSEpigraphOpt_def]
  refine le_csInf
    (ambiguitySOSEpigraphSet_nonempty d T_gens X_gens X₀_gens K_gens fPoly A b_lo' b_hi') ?_
  rintro c ⟨ω, γ, t, ν, ⟨hsos, ht⟩, rfl⟩
  exact (csInf_le hbdd ⟨ω, γ, t, ν, ⟨hsos, ht⟩, rfl⟩).trans
    (ambiguityEpigraphObj_mono_box A b_lo b_hi hbox ht ν)

/-- Monotonicity of `ambiguitySOSOpt` with respect to the relaxation order when bounded below at
order `d₂`. -/
theorem ambiguitySOSOpt_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}
    (hbdd : BddBelow (ambiguitySOSSet d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)) :
    ambiguitySOSOpt d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguitySOSOpt d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  rw [ambiguitySOSOpt_def, ambiguitySOSOpt_def]
  exact csInf_le_csInf hbdd
    (ambiguitySOSSet_nonempty d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
    fun _ hc ↦
      let ⟨ω, γ, ν, hfeas, hceq⟩ :=
        (mem_ambiguitySOSSet_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hc
      (mem_ambiguitySOSSet_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mpr
        ⟨ω, γ, ν, hfeas.mono hd, hceq⟩

/-- Monotonicity of `ambiguitySOSEpigraphOpt` with respect to the relaxation order when bounded
below at order `d₂`. -/
theorem ambiguitySOSEpigraphOpt_anti {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {A : Finset (Fin n →₀ ℕ)}
    {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}
    (hbdd : BddBelow
      (ambiguitySOSEpigraphSet d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)) :
    ambiguitySOSEpigraphOpt d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguitySOSEpigraphOpt d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
  rw [ambiguitySOSEpigraphOpt_def, ambiguitySOSEpigraphOpt_def]
  exact csInf_le_csInf hbdd
    (ambiguitySOSEpigraphSet_nonempty d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
    fun _ hc ↦
      let ⟨ω, γ, t, ν, hfeas, hceq⟩ :=
        (mem_ambiguitySOSEpigraphSet_iff d₁ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hc
      let ⟨hsos, ht⟩ := (isAmbiguitySOSEpigraphFeasible_iff d₁ T_gens X_gens X₀_gens K_gens
        fPoly A ω γ t ν).mp hfeas
      (mem_ambiguitySOSEpigraphSet_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mpr
        ⟨ω, γ, t, ν, (isAmbiguitySOSEpigraphFeasible_iff d₂ T_gens X_gens X₀_gens K_gens fPoly A
          ω γ t ν).mpr ⟨hsos.mono hd, ht⟩, hceq⟩

end AmbiguitySOSSoundnessAndMono

/-! ### 3. Asymptotic Putinar Convergence under Box Moment Ambiguity -/

section AmbiguityConvergence

private lemma polyLieDeriv_add_amb {n : ℕ} (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    (p q : MvPolynomial (Fin (n + 1)) ℝ) :
    polyLieDeriv fPoly (p + q) = polyLieDeriv fPoly p + polyLieDeriv fPoly q := by
  simp only [polyLieDeriv_def, polyPartialTime_def, polyPartialSpace_def, map_add, add_mul,
    Finset.sum_add_distrib]; ring

private lemma polyLieDeriv_timeSlack_amb {n : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (δ c : ℝ) :
    polyLieDeriv fPoly
      (MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n))) =
      MvPolynomial.C (-δ) := by
  rw [polyLieDeriv_def, polyPartialTime_def]
  have hs : (∑ i : Fin n, polyPartialSpace i
      (MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n))) * fPoly i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [polyPartialSpace_def, MvPolynomial.pderiv_mul]
      simp [MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last i).symm]
  rw [show MvPolynomial.pderiv (Fin.last n)
    (MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n))) = MvPolynomial.C (-δ)
    by simp, hs, add_zero]

private lemma mem_xt_of_basic_amb {n : ℕ} {ιT ιS : Type*} {T : ℝ} {S : Set (StateSpace n)}
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {S_gens : ιS → MvPolynomial (Fin n) ℝ}
    (hTS_eq : Icc 0 T ×ˢ S = semialgebraicSetXT T_gens S_gens) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens S_gens))) :
    let z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    (toJointCLE n z).ofLp = y ∧ z ∈ Icc 0 T ×ˢ S := by
  have hy_eq : (toJointCLE n ((toJointCLE n).symm (WithLp.toLp 2 y))).ofLp = y := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hy_eq, by
    rw [hTS_eq, semialgebraicSetXT_eq_basicClosedSet, mem_preimage, hy_eq]; exact hy⟩

private lemma pos_lie_slack_amb {n : ℕ} {ιT ιX : Type*} {T : ℝ} {X : Set (StateSpace n)}
    {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    {ω : ℝ × StateSpace n → ℝ} (hω_cd : ContDiff ℝ 1 ω)
    (hω_lie : ∀ z ∈ Icc 0 T ×ˢ X, lieDeriv f ω z.1 z.2 ≤ 0)
    {ptilde : MvPolynomial (Fin (n + 1)) ℝ} {δ c : ℝ}
    (hptilde : ∀ z ∈ Icc 0 T ×ˢ X,
      |fderiv ℝ (evalXT ptilde - ω) z (1, polyVectorField fPoly z.1 z.2)| < δ) :
    ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens X_gens)),
      0 < MvPolynomial.eval y (-polyLieDeriv fPoly
        (ptilde + MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n)))) := by
  intro y hy; obtain ⟨hy_eq, hzX⟩ := mem_xt_of_basic_amb hTX_eq hy
  set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
  have hlie_diff : evalXT (polyLieDeriv fPoly ptilde) z - lieDeriv f ω z.1 z.2 =
      fderiv ℝ (evalXT ptilde - ω) z (1, polyVectorField fPoly z.1 z.2) := by
    rw [fderiv_sub (((contDiff_evalXT ptilde).differentiable (by simp)) z)
        (hω_cd.differentiable one_ne_zero z), sub_apply,
      ← lieDeriv_def (polyVectorField fPoly) (evalXT ptilde) z.1 z.2,
      lieDeriv_evalXT_eq fPoly ptilde (fun i ↦ polyVectorField_apply fPoly z.1 z.2 i),
      lieDeriv_def f ω z.1 z.2,
      show f z.1 z.2 = polyVectorField fPoly z.1 z.2 from by
        ext i; rw [polyVectorField_apply]; exact hf_poly z hzX i]
  have hap : evalXT (polyLieDeriv fPoly ptilde) z - lieDeriv f ω z.1 z.2 < δ := by
    rw [hlie_diff]; exact (abs_lt.mp (hptilde z hzX)).2
  have hle0 := hω_lie z hzX
  rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_neg, polyLieDeriv_add_amb, evalXT_add,
    polyLieDeriv_timeSlack_amb, evalXT_C]; linarith

private lemma pos_init_slack_amb {n : ℕ} {ιX₀ : Type*} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} (hX₀X : X₀ ⊆ X)
    {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    {A : Finset (Fin n →₀ ℕ)} {ω : ℝ × StateSpace n → ℝ} {γ : (Fin n →₀ ℕ) → ℝ} {ν : ℝ}
    (hω_init : ∀ x ∈ X₀, 0 ≤ -ω (0, x) - ν - ∑ α ∈ A, γ α * spaceMonomial α x)
    {ptilde : MvPolynomial (Fin (n + 1)) ℝ} {δ c ν' : ℝ} (hν' : ν' = ν - δ * (c + 1))
    (hptilde : ∀ z ∈ Icc 0 T ×ˢ X, |evalXT ptilde z - ω z| < δ) :
    ∀ y ∈ MvPolynomial.basicClosedSet (Set.range X₀_gens),
      0 < MvPolynomial.eval y
        (-evalTimeZeroPoly n
            (ptilde + MvPolynomial.C δ * (MvPolynomial.C c - MvPolynomial.X (Fin.last n))) -
          MvPolynomial.C ν' - ∑ α ∈ A, MvPolynomial.C (γ α) * MvPolynomial.monomial α 1) := by
  intro y hy; let x : StateSpace n := WithLp.toLp 2 y
  have hx₀ : x ∈ X₀ := by
    rw [hX₀_eq, semialgebraicSetSpace_eq_basicClosedSet, mem_preimage]; exact hy
  have hap := (abs_lt.mp (hptilde (0, x) ⟨⟨le_rfl, hT⟩, hX₀X hx₀⟩)).2
  have hinit0 := hω_init x hx₀
  rw [show y = x.ofLp from rfl, ← evalSpace_apply, evalSpace_sub, evalSpace_sub, evalSpace_neg,
    evalSpace_evalTimeZeroPoly, evalSpace_C, evalSpace_sum]
  simp only [evalSpace_mul, evalSpace_C, evalXT_add, evalXT_mul, evalXT_sub, evalXT_C,
    evalXT_X_last, sub_zero]
  rw [Finset.sum_congr rfl fun α _ ↦ by rw [evalSpace_apply, spaceMonomial_eq_mvPolynomial_eval],
    hν']; linarith

private lemma approx_poly_cont_space {n : ℕ} {X : Set (StateSpace n)}
    (hX : IsCompact X) {φ : StateSpace n → ℝ} (hφ : Continuous φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : MvPolynomial (Fin n) ℝ, ∀ x ∈ X, |evalSpace q x - φ x| < δ := by
  let e : StateSpace n ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  let alg : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Fin n → ℝ, ℝ) :=
    MvPolynomial.aeval fun i : Fin n ↦ ⟨fun y : Fin n → ℝ ↦ y i, continuous_apply i⟩
  have halg (q : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) : alg q y = MvPolynomial.eval y q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp [alg]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [alg, map_mul, hp]
  have hsep : alg.range.SeparatesPoints := fun y₁ y₂ hy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, y₁ i ≠ y₂ i := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    exact ⟨alg (MvPolynomial.X i), ⟨alg (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩,
      by simpa [halg] using hi⟩
  obtain ⟨_, ⟨q, rfl⟩, hap⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨φ ∘ e.symm, hφ.comp e.symm.continuous⟩ (hX.image e.continuous) hδ
  exact ⟨q, fun x hx ↦ by
    simpa [Real.norm_eq_abs, show alg q (e x) = evalSpace q x from by rw [halg]; rfl,
      e.symm_apply_apply x] using hap (e x) (mem_image_of_mem e hx)⟩

private lemma init_subset_of_invariant_amb {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {X X₀ : Set (StateSpace n)} {f : ℝ → StateSpace n → StateSpace n}
    (hinv : IsInvariantOn T X X₀ f) : X₀ ⊆ X := fun x₀ hx₀ ↦ by
  obtain ⟨γ, hγ⟩ := (isInvariantOn_iff T X X₀ f).mp hinv x₀ hx₀
  obtain ⟨_, h0, hmem, _⟩ := (isTrajectoryOn_iff T X f x₀ γ).mp hγ
  exact h0 ▸ hmem 0 ⟨le_rfl, hT⟩

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} [Fintype ιT] [Fintype ιX] [Fintype ιX₀] [Fintype ιK]
  {T : ℝ} {X X₀ K : Set (StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
  {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}

/-- **Asymptotic convergence of the Putinar SOS hierarchy under box moment ambiguity**:
`ambiguitySOSOpt d ↓ ambiguityFunctionalOpt` as `d → ∞`. -/
theorem tendsto_ambiguitySOSOpt (hT : 0 ≤ T) (hX : IsCompact X) (hX₀X : X₀ ⊆ X) (hKX : K ⊆ X)
    (hTK_eq : Icc 0 T ×ˢ K = semialgebraicSetXT T_gens K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchTK : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens K_gens))).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    Tendsto (fun d : ℕ ↦ ambiguitySOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
      atTop (𝓝 (ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, hp₀⟩ := id hne
  obtain ⟨μ₀₀, μ₀_occ, μ₀_T, μ₀_a, hmeas₀, _⟩ := mem_ambiguityMeasureSet_iff.mp hp₀
  have hbdd_func : BddBelow (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi) :=
    ⟨μ₀_a.real Set.univ, fun _ hc ↦
      let ⟨_, _, _, hfunc, hceq⟩ := mem_ambiguityFunctionalSet_iff.mp hc
      hceq ▸ ambiguityMeasure_le_ambiguityFunctional hX hX₀X hf hmeas₀ hfunc⟩
  obtain ⟨c₀, hc₀, hc₀_lt⟩ := exists_lt_of_csInf_lt
    (ambiguityFunctionalSet_nonempty T X X₀ K f A b_lo b_hi)
    (show sInf (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi) <
      ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi + ε / 2 by
        rw [← ambiguityFunctionalOpt_def]; linarith)
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := (mem_ambiguityFunctionalSet_iff).mp hc₀
  obtain ⟨hω_cd, hω_K, hω_X, hω_lie, hω_init⟩ :=
    (isFunctionalProgramFeasible_iff T X X₀ K f A ω γ ν).mp hfunc
  let δ : ℝ := ε / (4 * (T + 3)); have hTpos : 0 < T + 3 := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ptilde, hptilde⟩ := exists_poly_approx_c1_lieDeriv isOpen_univ (isCompact_Icc.prod hX)
    (subset_univ _) hω_cd.contDiffOn
    (isSmoothOn_polyVectorField fPoly (Icc 0 T ×ˢ X)).continuousOn hδ
  let slack := MvPolynomial.C δ * (MvPolynomial.C (T + 2) - MvPolynomial.X (Fin.last n))
  let p := ptilde + slack; let ν' := ν - δ * (T + 3)
  have heval_slack : ∀ z : ℝ × StateSpace n, evalXT slack z = δ * (T + 2 - z.1) := by
    rintro ⟨t, x⟩; simp [slack]
  have hpos_TK : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens K_gens)),
      0 < MvPolynomial.eval y (p - 1) := fun y hy ↦ by
    obtain ⟨hy_eq, hzK⟩ := mem_xt_of_basic_amb hTK_eq hy
    set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    have hap := (abs_lt.mp (hptilde z ⟨hzK.1, hKX hzK.2⟩).1).1; have hge1 := hω_K z hzK
    have hsl : 2 * δ ≤ evalXT slack z := by rw [heval_slack]; nlinarith [hzK.1.2]
    rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_sub, evalXT_add, evalXT_one]; linarith
  have hpos_TX : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens X_gens)),
      0 < MvPolynomial.eval y p := fun y hy ↦ by
    obtain ⟨hy_eq, hzX⟩ := mem_xt_of_basic_amb hTX_eq hy
    set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    have hap := (abs_lt.mp (hptilde z hzX).1).1; have hge0 := hω_X z hzX
    have hsl : 2 * δ ≤ evalXT slack z := by rw [heval_slack]; nlinarith [hzX.1.2]
    rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_add]; linarith
  obtain ⟨k₁, hk₁⟩ :=
    MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTK hpos_TK
  obtain ⟨k₂, hk₂⟩ :=
    MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTX hpos_TX
  obtain ⟨k₃, hk₃⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTX
    (pos_lie_slack_amb hTX_eq hf_poly hω_cd hω_lie (c := T + 2) fun z hz ↦ (hptilde z hz).2.2)
  obtain ⟨k₄, hk₄⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchX₀
    (pos_init_slack_amb hT hX₀X hX₀_eq hω_init (c := T + 2) (ν' := ν') (by dsimp [ν']; ring)
      fun z hz ↦ (hptilde z hz).1)
  let N : ℕ := max (max k₁ k₂) (max k₃ k₄) + 1
  refine ⟨N, fun d hd ↦ ?_⟩
  have hlow := ambiguityFunctionalOpt_le_ambiguitySOSOpt d hX hX₀X hTK_eq.le hTX_eq.le
    hX₀_eq.le hf hf_poly hne
  have hbdd_sos : BddBelow (ambiguitySOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) :=
    hbdd_func.mono fun _ hc' ↦
      let ⟨ω', γ', ν'', hsos', hceq'⟩ :=
        (mem_ambiguitySOSSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hc'
      mem_ambiguityFunctionalSet_iff.mpr
        ⟨evalXT ω', γ', ν'', feasible_functional_of_sos hTK_eq.le hTX_eq.le hX₀_eq.le
          hf_poly hsos', hceq'⟩
  have hNle : max (max k₁ k₂) (max k₃ k₄) ≤ 2 * d := by dsimp [N] at hd; omega
  have h12 := (le_max_left _ _).trans hNle; have h34 := (le_max_right _ _).trans hNle
  have hup : ambiguitySOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguityFunctionalObj A b_lo b_hi γ ν' := by
    rw [ambiguitySOSOpt_def]
    exact csInf_le hbdd_sos
      ((mem_ambiguitySOSSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mpr
        ⟨p, γ, ν', (isSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A p γ ν').mpr
          ⟨hk₁.mono ((le_max_left _ _).trans h12), hk₂.mono ((le_max_right _ _).trans h12),
            hk₃.mono ((le_max_left _ _).trans h34), hk₄.mono ((le_max_right _ _).trans h34)⟩,
          rfl⟩)
  have hobj_lt : ambiguityFunctionalObj A b_lo b_hi γ ν' <
      ambiguityFunctionalObj A b_lo b_hi γ ν + ε / 2 := by
    simp only [ambiguityFunctionalObj_apply]
    have : δ * (T + 3) = ε / 4 := by dsimp [δ]; field_simp
    dsimp [ν']; linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- Asymptotic convergence of `ambiguitySOSOpt d` to `ambiguityWorstCaseHittingProb` under
forward invariance and Archimedean semialgebraic descriptions. -/
theorem tendsto_ambiguitySOSOpt_worstCaseHittingProb (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hK : IsCompact K) (hKX : K ⊆ X)
    (hTK_eq : Icc 0 T ×ˢ K = semialgebraicSetXT T_gens K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchTK : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens K_gens))).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    Tendsto (fun d : ℕ ↦ ambiguitySOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
      atTop (𝓝 (ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi)) := by
  have hX₀X := init_subset_of_invariant_amb hT hinv
  have heq : ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi =
      ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi :=
    (ambiguityMeasureOpt_eq_ambiguityFunctionalOpt hT hX hX₀ hX₀X hK hKX hf hne).symm.trans
      (ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt hT hX hX₀ hK.isClosed hf hinv A b_lo
        b_hi).symm
  exact heq ▸ tendsto_ambiguitySOSOpt hT hX hX₀X hKX hTK_eq hTX_eq hX₀_eq hArchTK hArchTX hArchX₀
    hf hf_poly hne

/-- **Asymptotic convergence of the epigraph SOS hierarchy `(36)` under box moment ambiguity**. -/
theorem tendsto_ambiguitySOSEpigraphOpt (hT : 0 ≤ T) (hX : IsCompact X) (hX₀X : X₀ ⊆ X)
    (hKX : K ⊆ X) (hTK_eq : Icc 0 T ×ˢ K = semialgebraicSetXT T_gens K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchTK : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens K_gens))).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    Tendsto (fun d : ℕ ↦ ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
      atTop (𝓝 (ambiguityEpigraphOpt T X X₀ K f A b_lo b_hi)) := by
  have hb := b_lo_le_b_hi_of_nonempty hne
  have h1 := tendsto_ambiguitySOSOpt hT hX hX₀X hKX hTK_eq hTX_eq hX₀_eq hArchTK hArchTX hArchX₀
    hf hf_poly hne
  rw [ambiguityFunctionalOpt_eq_ambiguityEpigraphOpt T X X₀ K f A hb] at h1
  refine h1.congr fun d ↦
    ambiguitySOSOpt_eq_ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi hb

/-- Asymptotic convergence of `ambiguitySOSEpigraphOpt d` to `ambiguityWorstCaseHittingProb`
under forward invariance and Archimedean semialgebraic descriptions. -/
theorem tendsto_ambiguitySOSEpigraphOpt_worstCaseHittingProb (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hK : IsCompact K) (hKX : K ⊆ X)
    (hTK_eq : Icc 0 T ×ˢ K = semialgebraicSetXT T_gens K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchTK : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens K_gens))).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    Tendsto
      (fun d : ℕ ↦ ambiguitySOSEpigraphOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
      atTop (𝓝 (ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi)) := by
  have hX₀X := init_subset_of_invariant_amb hT hinv
  have hb := b_lo_le_b_hi_of_nonempty hne
  have heq : ambiguityEpigraphOpt T X X₀ K f A b_lo b_hi =
      ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi :=
    (ambiguityFunctionalOpt_eq_ambiguityEpigraphOpt T X X₀ K f A hb).symm.trans
      ((ambiguityMeasureOpt_eq_ambiguityFunctionalOpt hT hX hX₀ hX₀X hK hKX hf hne).symm.trans
        (ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt hT hX hX₀ hK.isClosed hf hinv A b_lo
          b_hi).symm)
  exact heq ▸ tendsto_ambiguitySOSEpigraphOpt hT hX hX₀X hKX hTK_eq hTX_eq hX₀_eq hArchTK hArchTX
    hArchX₀ hf hf_poly hne

/-- **Asymptotic convergence of `ambiguitySpatialSOSOpt d` to `ambiguityFunctionalOpt`**. -/
theorem tendsto_ambiguitySpatialSOSOpt (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K) (hKX : K ⊆ X)
    (hX_eq : X = semialgebraicSetSpace X_gens) (hK_eq : K = semialgebraicSetSpace K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchX :
      (AddSubmonoid.quadraticModuleClosure (Set.range X_gens)).IsArchimedeanQuadraticModule)
    (hArchK :
      (AddSubmonoid.quadraticModuleClosure (Set.range K_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ : (AddSubmonoid.quadraticModuleClosure
      (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    Tendsto (fun d : ℕ ↦ ambiguitySpatialSOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
      atTop (𝓝 (ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi)) := by
  have heq_opt := ambiguityMeasureOpt_eq_ambiguityFunctionalOpt hT hX hX₀ hX₀X hK hKX hf hne
  obtain ⟨_, hp₀⟩ := id hne
  obtain ⟨μ₀₀, μ₀_occ, μ₀_T, μ₀_a, hmeas₀, _⟩ := mem_ambiguityMeasureSet_iff.mp hp₀
  obtain ⟨b₀, hb₀, hfeas₀⟩ := (isAmbiguityMeasureFeasible_iff T X X₀ K f A b_lo b_hi
    μ₀₀ μ₀_occ μ₀_T μ₀_a).mp hmeas₀
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨c₀, hc₀, hc₀_lt⟩ := exists_lt_of_csInf_lt
    (ambiguityFunctionalSet_nonempty T X X₀ K f A b_lo b_hi)
    (show sInf (ambiguityFunctionalSet T X X₀ K f A b_lo b_hi) <
      ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi + ε / 2 by
        rw [← ambiguityFunctionalOpt_def]; linarith)
  obtain ⟨ω, γ, ν, hfunc, rfl⟩ := (mem_ambiguityFunctionalSet_iff).mp hc₀
  obtain ⟨hω_cd, hω_K, hω_X, hω_lie, hω_init⟩ :=
    (isFunctionalProgramFeasible_iff T X X₀ K f A ω γ ν).mp hfunc
  let δ : ℝ := ε / (4 * (T + 6)); have hTpos : 0 < T + 6 := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  let gCont : StateSpace n → ℝ := fun x ↦ sInf ((fun t : ℝ ↦ ω (t, x)) '' Icc 0 T)
  have hg_cont : Continuous gCont :=
    isCompact_Icc.continuous_sInf (hω_cd.continuous.comp (continuous_snd.prodMk continuous_fst))
  have hIcc_ne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  have hg_bdd : ∀ x : StateSpace n, BddBelow ((fun t : ℝ ↦ ω (t, x)) '' Icc 0 T) := fun x ↦
    (isCompact_Icc.image (hω_cd.continuous.comp (continuous_id.prodMk continuous_const))).bddBelow
  obtain ⟨gtilde, hgtilde⟩ := approx_poly_cont_space hX hg_cont hδ
  let gPoly : MvPolynomial (Fin n) ℝ := gtilde + MvPolynomial.C (2 * δ)
  obtain ⟨ptilde, hptilde⟩ := exists_poly_approx_c1_lieDeriv isOpen_univ (isCompact_Icc.prod hX)
    (subset_univ _) hω_cd.contDiffOn
    (isSmoothOn_polyVectorField fPoly (Icc 0 T ×ˢ X)).continuousOn hδ
  let slack := MvPolynomial.C δ * (MvPolynomial.C (T + 5) - MvPolynomial.X (Fin.last n))
  let p := ptilde + slack; let ν' := ν - δ * (T + 6)
  have heval_slack : ∀ z : ℝ × StateSpace n, evalXT slack z = δ * (T + 5 - z.1) := by
    rintro ⟨t, x⟩; simp [slack]
  have hpos_gK : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range K_gens),
      0 < MvPolynomial.eval y (gPoly - 1) := fun y hy ↦ by
    let x : StateSpace n := WithLp.toLp 2 y
    have hxK : x ∈ K := by
      rw [hK_eq, semialgebraicSetSpace_eq_basicClosedSet, mem_preimage]; exact hy
    have hap := (abs_lt.mp (hgtilde x (hKX hxK))).1
    have hge1 : 1 ≤ gCont x := le_csInf (hIcc_ne.image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact hω_K (t, x) ⟨ht, hxK⟩)
    rw [show y = x.ofLp from rfl, ← evalSpace_apply, evalSpace_sub, evalSpace_add, evalSpace_C,
      evalSpace_one]; linarith
  have hpos_gX : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range X_gens),
      0 < MvPolynomial.eval y gPoly := fun y hy ↦ by
    let x : StateSpace n := WithLp.toLp 2 y
    have hxX : x ∈ X := by
      rw [hX_eq, semialgebraicSetSpace_eq_basicClosedSet, mem_preimage]; exact hy
    have hap := (abs_lt.mp (hgtilde x hxX)).1
    have hge0 : 0 ≤ gCont x := le_csInf (hIcc_ne.image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact hω_X (t, x) ⟨ht, hxX⟩)
    rw [show y = x.ofLp from rfl, ← evalSpace_apply, evalSpace_add, evalSpace_C]; linarith
  have hpos_pg : ∀ y ∈ MvPolynomial.basicClosedSet (Set.range (xtGenerators T_gens X_gens)),
      0 < MvPolynomial.eval y (p - liftSpacePoly n gPoly) := fun y hy ↦ by
    obtain ⟨hy_eq, hzX⟩ := mem_xt_of_basic_amb hTX_eq hy
    set z : ℝ × StateSpace n := (toJointCLE n).symm (WithLp.toLp 2 y)
    have hap_p := (abs_lt.mp (hptilde z hzX).1).1
    have hap_g := (abs_lt.mp (hgtilde z.2 hzX.2)).2
    have hgw : gCont z.2 ≤ ω z := csInf_le (hg_bdd z.2) ⟨z.1, hzX.1, rfl⟩
    have hsl : 5 * δ ≤ evalXT slack z := by rw [heval_slack]; nlinarith [hzX.1.2]
    have hlg : evalXT (liftSpacePoly n gPoly) z = evalSpace gtilde z.2 + 2 * δ := by
      rcases z with ⟨t, x⟩; simp [gPoly]
    rw [← hy_eq, ← evalXT_eq_eval_toJointCLE, evalXT_sub, evalXT_add, hlg]; linarith
  obtain ⟨k₁, hk₁⟩ :=
    MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchK hpos_gK
  obtain ⟨k₂, hk₂⟩ :=
    MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchX hpos_gX
  obtain ⟨k₃, hk₃⟩ :=
    MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTX hpos_pg
  obtain ⟨k₄, hk₄⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchTX
    (pos_lie_slack_amb hTX_eq hf_poly hω_cd hω_lie (c := T + 5) fun z hz ↦ (hptilde z hz).2.2)
  obtain ⟨k₅, hk₅⟩ := MvPolynomial.exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchX₀
    (pos_init_slack_amb hT hX₀X hX₀_eq hω_init (c := T + 5) (ν' := ν') (by dsimp [ν']; ring)
      fun z hz ↦ (hptilde z hz).1)
  let N : ℕ := max p.totalDegree (max (max k₁ k₂) (max k₃ (max k₄ k₅))) + 1
  refine ⟨N, fun d hd ↦ ?_⟩
  obtain ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, _⟩ := feasible_moment_of_measure d hX hX₀ hK
    hTX_eq.le hX_eq.le hX₀_eq.le hK_eq.le hf_poly hfeas₀
  have hmom_amb : IsAmbiguityMomentFeasible d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
      L₀₀ L_occ₀ L_T₀ L_a₀ :=
    (isAmbiguityMomentFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
      L₀₀ L_occ₀ L_T₀ L_a₀).mpr ⟨b₀, hb₀, hmom₀⟩
  have hne_mom : (ambiguityMomentSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).Nonempty :=
    ⟨L_a₀ 1, (mem_ambiguityMomentSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mpr
      ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom_amb, rfl⟩⟩
  have hlow : ambiguityFunctionalOpt T X X₀ K f A b_lo b_hi ≤
      ambiguitySpatialSOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi := by
    rw [← heq_opt]
    exact (ambiguityMeasureOpt_le_ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A
      b_lo b_hi hX hX₀ hK hTX_eq.le hX_eq.le hX₀_eq.le hK_eq.le hf_poly).trans
      (ambiguityMomentOpt_le_ambiguitySpatialSOSOpt d T_gens X_gens X₀_gens K_gens fPoly A
        b_lo b_hi hne_mom)
  have hbdd_sp : BddBelow
      (ambiguitySpatialSOSSet d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi) :=
    ⟨L_a₀ 1, fun _ hc ↦
      let ⟨_, _, _, _, hsos, hceq⟩ :=
        (mem_ambiguitySpatialSOSSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mp hc
      hceq ▸ ambiguityMoment_le_ambiguitySpatialSOS d T_gens X_gens X₀_gens K_gens fPoly A
        b_lo b_hi hmom_amb hsos⟩
  have hMax_le : max p.totalDegree (max (max k₁ k₂) (max k₃ (max k₄ k₅))) ≤ 2 * d := by
    dsimp [N] at hd; omega
  have h12345 := (le_max_right _ _).trans hMax_le
  have h12 := (le_max_left _ _).trans h12345
  have h345 := (le_max_right _ _).trans h12345
  have h45 := (le_max_right _ _).trans h345
  have hup : ambiguitySpatialSOSOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi ≤
      ambiguityFunctionalObj A b_lo b_hi γ ν' := by
    rw [ambiguitySpatialSOSOpt_def]
    exact csInf_le hbdd_sp
      ((mem_ambiguitySpatialSOSSet_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi).mpr
        ⟨p, gPoly, γ, ν',
          (isSpatialSOSProgramFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A
            p gPoly γ ν').mpr
            ⟨(le_max_left _ _).trans hMax_le, hk₁.mono ((le_max_left _ _).trans h12),
              hk₂.mono ((le_max_right _ _).trans h12), hk₃.mono ((le_max_left _ _).trans h345),
              hk₄.mono ((le_max_left _ _).trans h45), hk₅.mono ((le_max_right _ _).trans h45)⟩,
          rfl⟩)
  have hobj_lt : ambiguityFunctionalObj A b_lo b_hi γ ν' <
      ambiguityFunctionalObj A b_lo b_hi γ ν + ε / 2 := by
    simp only [ambiguityFunctionalObj_apply]
    have : δ * (T + 6) = ε / 4 := by dsimp [δ]; field_simp
    dsimp [ν']; linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

end AmbiguityConvergence

section AmbiguityMomentConvergence

variable {n : ℕ} {ιT ιX ιX₀ ιK : Type*} [Finite ιT] [Finite ιX] [Finite ιX₀] [Finite ιK]
  {T : ℝ} {X X₀ K : Set (StateSpace n)}
  {T_gens : ιT → MvPolynomial (Fin 1) ℝ} {X_gens : ιX → MvPolynomial (Fin n) ℝ}
  {X₀_gens : ιX₀ → MvPolynomial (Fin n) ℝ} {K_gens : ιK → MvPolynomial (Fin n) ℝ}
  {f : ℝ → StateSpace n → StateSpace n} {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
  {A : Finset (Fin n →₀ ℕ)} {b_lo b_hi : (Fin n →₀ ℕ) → ℝ}

/-- **Asymptotic convergence of the ambiguity Lasserre moment hierarchy**: under Archimedean
quadratic modules for `X`, `K`, `T × X`, and `X₀`, `ambiguityMomentOpt d` converges monotonically
to `ambiguityMeasureOpt` as `d → ∞`. -/
theorem tendsto_ambiguityMomentOpt (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K) (hKX : K ⊆ X)
    (hX_eq : X = semialgebraicSetSpace X_gens) (hK_eq : K = semialgebraicSetSpace K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchX :
      (AddSubmonoid.quadraticModuleClosure (Set.range X_gens)).IsArchimedeanQuadraticModule)
    (hArchK :
      (AddSubmonoid.quadraticModuleClosure (Set.range K_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ :
      (AddSubmonoid.quadraticModuleClosure (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    Tendsto (fun d : ℕ ↦ ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
      atTop (𝓝 (ambiguityMeasureOpt T X X₀ K f A b_lo b_hi)) := by
  cases nonempty_fintype ιT; cases nonempty_fintype ιX
  cases nonempty_fintype ιX₀; cases nonempty_fintype ιK
  have heq_opt := ambiguityMeasureOpt_eq_ambiguityFunctionalOpt hT hX hX₀ hX₀X hK hKX hf hne
  have htend_sp := tendsto_ambiguitySpatialSOSOpt hT hX hX₀ hX₀X hK hKX
    hX_eq hK_eq hTX_eq hX₀_eq hArchX hArchK hArchTX hArchX₀ hf hf_poly hne
  rw [← heq_opt] at htend_sp
  obtain ⟨_, hp₀⟩ := hne
  obtain ⟨μ₀₀, μ₀_occ, μ₀_T, μ₀_a, hmeas₀, _⟩ := mem_ambiguityMeasureSet_iff.mp hp₀
  obtain ⟨b₀, hb₀, hfeas₀⟩ := (isAmbiguityMeasureFeasible_iff T X X₀ K f A b_lo b_hi
    μ₀₀ μ₀_occ μ₀_T μ₀_a).mp hmeas₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_sp
    (fun d ↦ ambiguityMeasureOpt_le_ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A
      b_lo b_hi hX hX₀ hK hTX_eq.le hX_eq.le hX₀_eq.le hK_eq.le hf_poly) fun d ↦ ?_
  obtain ⟨L₀₀, L_occ₀, L_T₀, L_a₀, hmom₀, _⟩ := feasible_moment_of_measure d hX hX₀ hK
    hTX_eq.le hX_eq.le hX₀_eq.le hK_eq.le hf_poly hfeas₀
  exact ambiguityMomentOpt_le_ambiguitySpatialSOSOpt d T_gens X_gens X₀_gens K_gens fPoly A
    b_lo b_hi ⟨L_a₀ 1, (mem_ambiguityMomentSet_iff d T_gens X_gens X₀_gens K_gens fPoly A
      b_lo b_hi).mpr ⟨L₀₀, L_occ₀, L_T₀, L_a₀,
        (isAmbiguityMomentFeasible_iff d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi
          L₀₀ L_occ₀ L_T₀ L_a₀).mpr ⟨b₀, hb₀, hmom₀⟩, rfl⟩⟩

/-- Asymptotic convergence of `ambiguityMomentOpt d` to `ambiguityWorstCaseHittingProb` under
forward invariance and Archimedean semialgebraic descriptions. -/
theorem tendsto_ambiguityMomentOpt_worstCaseHittingProb (hT : 0 ≤ T) (hX : IsCompact X)
    (hX₀ : IsCompact X₀) (hK : IsCompact K) (hKX : K ⊆ X)
    (hX_eq : X = semialgebraicSetSpace X_gens) (hK_eq : K = semialgebraicSetSpace K_gens)
    (hTX_eq : Icc 0 T ×ˢ X = semialgebraicSetXT T_gens X_gens)
    (hX₀_eq : X₀ = semialgebraicSetSpace X₀_gens)
    (hArchX :
      (AddSubmonoid.quadraticModuleClosure (Set.range X_gens)).IsArchimedeanQuadraticModule)
    (hArchK :
      (AddSubmonoid.quadraticModuleClosure (Set.range K_gens)).IsArchimedeanQuadraticModule)
    (hArchTX : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators T_gens X_gens))).IsArchimedeanQuadraticModule)
    (hArchX₀ :
      (AddSubmonoid.quadraticModuleClosure (Set.range X₀_gens)).IsArchimedeanQuadraticModule)
    (hf : IsSmoothOn (Icc 0 T ×ˢ X) f) (hinv : IsInvariantOn T X X₀ f)
    (hf_poly : ∀ z ∈ Icc 0 T ×ˢ X, ∀ i : Fin n, f z.1 z.2 i = evalXT (fPoly i) z)
    (hne : (ambiguityMeasureSet T X X₀ K f A b_lo b_hi).Nonempty) :
    Tendsto (fun d : ℕ ↦ ambiguityMomentOpt d T_gens X_gens X₀_gens K_gens fPoly A b_lo b_hi)
      atTop (𝓝 (ambiguityWorstCaseHittingProb T X X₀ K f A b_lo b_hi)) :=
  (ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt hT hX hX₀ hK.isClosed hf hinv A b_lo
    b_hi).symm ▸
    tendsto_ambiguityMomentOpt hT hX hX₀ (init_subset_of_invariant_amb hT hinv) hK hKX hX_eq
      hK_eq hTX_eq hX₀_eq hArchX hArchK hArchTX hArchX₀ hf hf_poly hne

end AmbiguityMomentConvergence

end

end Papers.arxiv_2608_20121
