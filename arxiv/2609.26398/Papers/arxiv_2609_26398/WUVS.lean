module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Müller, "Weighted universal
   Value-at-Risk Superadditivity for discrete distributions", arXiv:2609.26398,
   https://arxiv.org/abs/2609.26398. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26398.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Weighted Universal Value-at-Risk Superadditivity, Convex Preservation, and Discrete Obstruction

This module formalizes weighted universal Value-at-Risk superadditivity ($\mathrm{WUVS}$), its
equal-weight specialization ($\mathrm{UVS}$), preservation of $\mathrm{WUVS}$ under componentwise
monotone convex transformations, and the general obstruction to $\mathrm{WUVS}$ for
non-comonotonic discrete random pairs from the main results section of Alfred Müller,
*"Weighted universal Value-at-Risk Superadditivity for discrete distributions"*
(`arXiv:2609.26398`), proved under standard Lean axioms:

1. **Weighted and unweighted universal Value-at-Risk superadditivity**:
   `HasWUVS` and `HasUVS`, specialization to `uniformWeight`, almost-everywhere congruence,
   joint-law invariance under `ProbabilityTheory.IdentDistrib` and pushforward measures, coordinate
   permutation and pair-swap symmetries, low-dimensional and two-coordinate projection properties,
   and the comonotonic positive benchmark `hasWUVS_comonotone_continuous` and `hasWUVS_self_pair`.
2. **Monotone convex preservation of $\mathrm{WUVS}$**:
   unconditional proof of `HasWUVS.comp_monotone_convex` (Chen, Lin, and Wang, 2026) via right-hand
   secant subgradients of monotone convex functions on `ℝ`, together with lower-truncation
   preservation `HasWUVS.pair_max` and positive-affine invariance `hasWUVS_pair_pos_affine_iff`.
3. **Obstruction to $\mathrm{WUVS}$ for discrete random pairs**:
   `not_hasWUVS_of_discrete` and its `n`-component extension `not_hasWUVS_vec_of_discrete`, together
   with non-vacuity and hypothesis-sharpness witnesses on finite probability spaces.

## Main declarations

* `Papers.«arxiv-2609.26398».HasWUVS`,
  `Papers.«arxiv-2609.26398».HasUVS`,
  `Papers.«arxiv-2609.26398».HasWUVS.hasUVS`,
  `Papers.«arxiv-2609.26398».hasUVS_iff_uniformWeight`.
* `Papers.«arxiv-2609.26398».hasWUVS_congr_ae`,
  `Papers.«arxiv-2609.26398».hasWUVS_of_joint_identDistrib`,
  `Papers.«arxiv-2609.26398».hasWUVS_comp_equiv`,
  `Papers.«arxiv-2609.26398».hasWUVS_pair_comm`,
  `Papers.«arxiv-2609.26398».hasWUVS_comonotone_continuous`,
  `Papers.«arxiv-2609.26398».hasWUVS_self_pair`.
* `Papers.«arxiv-2609.26398».HasWUVS.comp_monotone_convex`,
  `Papers.«arxiv-2609.26398».HasWUVS.pair_max`,
  `Papers.«arxiv-2609.26398».hasWUVS_pair_pos_affine_iff`.
* `Papers.«arxiv-2609.26398».not_hasWUVS_of_discrete`,
  `Papers.«arxiv-2609.26398».not_hasWUVS_vec_of_discrete`.

## Source correspondence

* Abstract and Section 2, commentary on comonotonicity (`inf-mean-discrete-arxiv.tex`,
  lines 119–121, 203): `rvValueAtRisk_sum_comonotone_continuous`, `hasWUVS_comonotone_continuous`,
  `hasWUVS_self_pair`, `exists_discrete_pair_hasWUVS`.
* Section 2, equation `\label{wuvs-def}` and UVS discussion (lines 178–184):
  `HasWUVS`, `HasUVS`, `HasWUVS.hasUVS`, `hasUVS_iff_uniformWeight`, and structural invariance
  lemmas.
* Section 2, proof of Theorem 2.1, monotone convex and positive affine preservation citing
  Theorem 1 of Chen, Lin, and Wang (2026) (line 191):
  `HasWUVS.comp_monotone_convex`, `HasWUVS.pair_max`, `hasWUVS_pair_pos_affine_iff`.
* Section 2, Theorem 2.1 (`\label{theorem:wuvs}`, lines 186–201):
  `not_hasWUVS_of_discrete`, `not_hasWUVS_vec_of_discrete`, `exists_discrete_pair_not_hasWUVS`.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_26398

/-! ### 1. Weighted and Unweighted Universal Value-at-Risk Superadditivity -/

section WUVSAndUVSCalculus

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Weighted universal Value-at-Risk superadditivity ($\mathrm{WUVS}$) of an `n`-component
real-valued random vector `X : Fin n → Ω → ℝ` under `P`: for every interior confidence level
`p ∈ (0, 1)` and every convex weight vector `θ ∈ simplex n`, the sum of the componentwise
Value-at-Risks `rvValueAtRisk P p (fun ω ↦ θ i * X i ω)` does not exceed the Value-at-Risk
`rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω)` of the weighted portfolio. -/
def HasWUVS (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ simplex n,
    ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) ≤
      ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω)

/-- Definitional unfolding of `HasWUVS`. -/
theorem hasWUVS_def (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) :
    HasWUVS P X =
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ simplex n,
        ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) ≤
          ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) := by rfl

/-- Logical characterization of `HasWUVS`. -/
@[simp, grind =]
theorem hasWUVS_iff {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} :
    HasWUVS P X ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ simplex n,
        ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) ≤
          ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) := by rfl

/-- Direct elimination of `HasWUVS` at confidence level `p ∈ (0, 1)` and weights `θ ∈ simplex n`. -/
theorem HasWUVS.apply {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (h : HasWUVS P X)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {θ : Fin n → ℝ} (hθ : θ ∈ simplex n) :
    ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) ≤
      ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) :=
  h p hp θ hθ

/-- For almost everywhere measurable components on a probability space, `HasWUVS` is equivalent to
the positively homogeneous form `∑ i, θ i * rvValueAtRisk P p (X i) ≤ rvValueAtRisk P p (∑ θ_i X_i)`
over `p ∈ (0, 1)` and `θ ∈ simplex n`. -/
theorem hasWUVS_iff_weighted_sum {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    HasWUVS P X ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ simplex n,
        ∑ i, θ i * ProbabilityTheory.rvValueAtRisk P p (X i) ≤
          ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) := by
  rw [hasWUVS_iff]
  refine forall₂_congr fun p hp ↦ forall₂_congr fun θ hθ ↦ ?_
  have hsum : ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) =
      ∑ i, θ i * ProbabilityTheory.rvValueAtRisk P p (X i) :=
    Finset.sum_congr rfl fun i _ ↦
      rvValueAtRisk_const_mul_of_nonneg hp (hX i) (coord_nonneg_of_mem_simplex hθ i)
  rw [hsum]

/-- Binary characterization of `HasWUVS P ![X, Y]` parameterized by `ε ∈ [0, 1]` via weights
`(1 - ε, ε)`. -/
theorem hasWUVS_pair_iff {P : Measure Ω} {X Y : Ω → ℝ} :
    HasWUVS P ![X, Y] ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
        ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ (1 - ε) * X ω) +
            ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ε * Y ω) ≤
          ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ (1 - ε) * X ω + ε * Y ω) := by
  rw [hasWUVS_iff]
  refine forall₂_congr fun p hp ↦ ⟨fun h ε hε ↦ ?_, fun h θ hθ ↦ ?_⟩
  · have hpair := h (pairWeight ε) (pairWeight_mem_simplex hε)
    simpa only [Fin.sum_univ_two, pairWeight_zero, pairWeight_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hpair
  · have hθ1 : θ 1 ∈ Set.Icc (0 : ℝ) 1 := (mem_simplex_iff.mp hθ).1 1
    have hsum : θ 0 + θ 1 = 1 := by
      simpa only [Fin.sum_univ_two] using sum_eq_one_of_mem_simplex hθ
    have hθ0 : θ 0 = 1 - θ 1 := by linarith
    simpa only [Fin.sum_univ_two, hθ0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using h (θ 1) hθ1

/-- Unweighted universal Value-at-Risk superadditivity ($\mathrm{UVS}$) of an `n`-component
real-valued random vector `X : Fin n → Ω → ℝ` under `P`: the Value-at-Risk superadditivity
inequality holds for every `p ∈ (0, 1)` and every equal-weight vector `θ ∈ simplex n` satisfying
`∀ i j, θ i = θ j`. -/
def HasUVS (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) : Prop :=
  ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ simplex n, (∀ i j, θ i = θ j) →
    ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) ≤
      ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω)

/-- Definitional unfolding of `HasUVS`. -/
theorem hasUVS_def (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) :
    HasUVS P X =
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ simplex n, (∀ i j, θ i = θ j) →
        ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) ≤
          ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) := by rfl

/-- Logical characterization of `HasUVS`. -/
@[simp, grind =]
theorem hasUVS_iff {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} :
    HasUVS P X ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ simplex n, (∀ i j, θ i = θ j) →
        ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) ≤
          ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) := by rfl

/-- Weighted universal Value-at-Risk superadditivity implies unweighted universal Value-at-Risk
superadditivity. -/
theorem HasWUVS.hasUVS {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (h : HasWUVS P X) :
    HasUVS P X :=
  fun p hp θ hθ _ ↦ h p hp θ hθ

/-- Any weight vector `θ ∈ simplex n` with equal coordinates coincides with `uniformWeight n`. -/
theorem eq_uniformWeight_of_mem_simplex_of_const {n : ℕ} {θ : Fin n → ℝ}
    (hθ : θ ∈ simplex n) (hconst : ∀ i j, θ i = θ j) : θ = uniformWeight n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun i ↦ i.elim0
  · let i₀ : Fin n := ⟨0, hn⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsum : ∑ i : Fin n, θ i = (n : ℝ) * θ i₀ := by
      calc
        ∑ i : Fin n, θ i = ∑ _i : Fin n, θ i₀ := Finset.sum_congr rfl fun i _ ↦ hconst i i₀
        _ = (n : ℝ) * θ i₀ := by simp
    have hi₀ : θ i₀ = (n : ℝ)⁻¹ := by
      apply mul_left_cancel₀ hn0
      rw [hsum.symm.trans (sum_eq_one_of_mem_simplex hθ), mul_inv_cancel₀ hn0]
    ext i
    rw [hconst i i₀, hi₀, uniformWeight_apply]

/-- For `1 ≤ n`, unweighted universal Value-at-Risk superadditivity `HasUVS P X` is equivalent to
Value-at-Risk superadditivity at the unique equal-weight vector `uniformWeight n`. -/
theorem hasUVS_iff_uniformWeight {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} :
    HasUVS P X ↔
      ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ uniformWeight n i * X i ω) ≤
          ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, uniformWeight n i * X i ω) := by
  rw [hasUVS_iff]
  refine forall₂_congr fun p _ ↦ ⟨fun h ↦ h (uniformWeight n) (uniformWeight_mem_simplex hn)
    fun i j ↦ by simp only [uniformWeight_apply], fun h θ hθ hconst ↦ ?_⟩
  rw [eq_uniformWeight_of_mem_simplex_of_const hθ hconst]
  exact h

/-- Componentwise almost-everywhere congruence of `HasWUVS`. -/
theorem hasWUVS_congr_ae {P : Measure Ω} {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hXY : ∀ i, X i =ᵐ[P] Y i) : HasWUVS P X ↔ HasWUVS P Y := by
  have hall : ∀ᵐ ω ∂P, ∀ i, X i ω = Y i ω := ae_all_iff.mpr hXY
  simp only [hasWUVS_iff]
  refine forall₂_congr fun p _ ↦ forall₂_congr fun θ _ ↦ ?_
  have hlhs : ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) =
      ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * Y i ω) :=
    Finset.sum_congr rfl fun i _ ↦
      rvValueAtRisk_congr_ae ((hXY i).mono fun ω hω ↦ by dsimp only; rw [hω])
  have hrhs : ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) =
      ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * Y i ω) :=
    rvValueAtRisk_congr_ae (hall.mono fun ω hω ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hω i])
  rw [hlhs, hrhs]

/-- Directional almost-everywhere transfer of `HasWUVS`. -/
theorem HasWUVS.congr_ae {P : Measure Ω} {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (h : HasWUVS P X) (hXY : ∀ i, X i =ᵐ[P] Y i) : HasWUVS P Y :=
  (hasWUVS_congr_ae hXY).mp h

/-- Componentwise almost-everywhere congruence of `HasUVS`. -/
theorem hasUVS_congr_ae {P : Measure Ω} {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hXY : ∀ i, X i =ᵐ[P] Y i) : HasUVS P X ↔ HasUVS P Y := by
  have hall : ∀ᵐ ω ∂P, ∀ i, X i ω = Y i ω := ae_all_iff.mpr hXY
  simp only [hasUVS_iff]
  refine forall₂_congr fun p _ ↦ forall₂_congr fun θ _ ↦ imp_congr_right fun _ ↦ ?_
  have hlhs : ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) =
      ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * Y i ω) :=
    Finset.sum_congr rfl fun i _ ↦
      rvValueAtRisk_congr_ae ((hXY i).mono fun ω hω ↦ by dsimp only; rw [hω])
  have hrhs : ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) =
      ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * Y i ω) :=
    rvValueAtRisk_congr_ae (hall.mono fun ω hω ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hω i])
  rw [hlhs, hrhs]

/-- Directional almost-everywhere transfer of `HasUVS`. -/
theorem HasUVS.congr_ae {P : Measure Ω} {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (h : HasUVS P X) (hXY : ∀ i, X i =ᵐ[P] Y i) : HasUVS P Y :=
  (hasUVS_congr_ae hXY).mp h

private theorem measurable_coord_mul {n : ℕ} (θ : Fin n → ℝ) (i : Fin n) :
    Measurable (fun v : Fin n → ℝ ↦ θ i * v i) :=
  (continuous_const_mul (θ i)).measurable.comp (measurable_pi_apply i)

private theorem measurable_weighted_sum {n : ℕ} (θ : Fin n → ℝ) :
    Measurable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, θ i * v i) :=
  Finset.univ.measurable_sum fun i _ ↦ measurable_coord_mul θ i

/-- Joint-law invariance of `HasWUVS`: random vectors with identical joint distribution under `P`
and `Q` have equivalent `HasWUVS` properties. -/
theorem hasWUVS_of_joint_identDistrib {P : Measure Ω} {Q : Measure Ω'} {n : ℕ}
    {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib (fun ω i ↦ X i ω) (fun ω' i ↦ Y i ω') P Q) :
    HasWUVS P X ↔ HasWUVS Q Y := by
  simp only [hasWUVS_iff]
  refine forall₂_congr fun p _ ↦ forall₂_congr fun θ _ ↦ ?_
  have hlhs : ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) =
      ∑ i, ProbabilityTheory.rvValueAtRisk Q p (fun ω' ↦ θ i * Y i ω') :=
    Finset.sum_congr rfl fun i _ ↦
      rvValueAtRisk_of_identDistrib (hXY.comp (measurable_coord_mul θ i))
  have hrhs : ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) =
      ProbabilityTheory.rvValueAtRisk Q p (fun ω' ↦ ∑ i, θ i * Y i ω') :=
    rvValueAtRisk_of_identDistrib (hXY.comp (measurable_weighted_sum θ))
  rw [hlhs, hrhs]

/-- Directional transfer of `HasWUVS` along joint `ProbabilityTheory.IdentDistrib`. -/
theorem HasWUVS.of_joint_identDistrib {P : Measure Ω} {Q : Measure Ω'} {n : ℕ}
    {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib (fun ω i ↦ X i ω) (fun ω' i ↦ Y i ω') P Q)
    (h : HasWUVS P X) : HasWUVS Q Y :=
  (hasWUVS_of_joint_identDistrib hXY).mp h

/-- Pushforward characterization of `HasWUVS` on the joint distribution `P.map (fun ω i ↦ X i ω)`
over `Fin n → ℝ`. -/
theorem hasWUVS_map_iff {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) :
    HasWUVS P X ↔ HasWUVS (P.map (fun ω i ↦ X i ω)) (fun i v ↦ v i) :=
  hasWUVS_of_joint_identDistrib
    ⟨AEMeasurable.of_eval hX, aemeasurable_id, Measure.map_id.symm⟩

/-- Joint-law invariance of `HasUVS`: random vectors with identical joint distribution under `P`
and `Q` have equivalent `HasUVS` properties. -/
theorem hasUVS_of_joint_identDistrib {P : Measure Ω} {Q : Measure Ω'} {n : ℕ}
    {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib (fun ω i ↦ X i ω) (fun ω' i ↦ Y i ω') P Q) :
    HasUVS P X ↔ HasUVS Q Y := by
  simp only [hasUVS_iff]
  refine forall₂_congr fun p _ ↦ forall₂_congr fun θ _ ↦ imp_congr_right fun _ ↦ ?_
  have hlhs : ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * X i ω) =
      ∑ i, ProbabilityTheory.rvValueAtRisk Q p (fun ω' ↦ θ i * Y i ω') :=
    Finset.sum_congr rfl fun i _ ↦
      rvValueAtRisk_of_identDistrib (hXY.comp (measurable_coord_mul θ i))
  have hrhs : ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * X i ω) =
      ProbabilityTheory.rvValueAtRisk Q p (fun ω' ↦ ∑ i, θ i * Y i ω') :=
    rvValueAtRisk_of_identDistrib (hXY.comp (measurable_weighted_sum θ))
  rw [hlhs, hrhs]

/-- Directional transfer of `HasUVS` along joint `ProbabilityTheory.IdentDistrib`. -/
theorem HasUVS.of_joint_identDistrib {P : Measure Ω} {Q : Measure Ω'} {n : ℕ}
    {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hXY : ProbabilityTheory.IdentDistrib (fun ω i ↦ X i ω) (fun ω' i ↦ Y i ω') P Q)
    (h : HasUVS P X) : HasUVS Q Y :=
  (hasUVS_of_joint_identDistrib hXY).mp h

/-- Pushforward characterization of `HasUVS` on the joint distribution `P.map (fun ω i ↦ X i ω)`
over `Fin n → ℝ`. -/
theorem hasUVS_map_iff {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) :
    HasUVS P X ↔ HasUVS (P.map (fun ω i ↦ X i ω)) (fun i v ↦ v i) :=
  hasUVS_of_joint_identDistrib
    ⟨AEMeasurable.of_eval hX, aemeasurable_id, Measure.map_id.symm⟩

private theorem mem_simplex_comp_equiv {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ simplex n)
    (e : Fin n ≃ Fin n) : θ ∘ e ∈ simplex n := by
  rw [mem_simplex_iff] at hθ ⊢
  exact ⟨fun i ↦ hθ.1 (e i), (e.sum_comp θ).trans hθ.2⟩

/-- Coordinate-permutation invariance of `HasWUVS` under any bijection `e : Fin n ≃ Fin n`. -/
theorem hasWUVS_comp_equiv {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (e : Fin n ≃ Fin n) :
    HasWUVS P (X ∘ e) ↔ HasWUVS P X := by
  have hdir : ∀ {Y : Fin n → Ω → ℝ} (σ : Fin n ≃ Fin n), HasWUVS P Y → HasWUVS P (Y ∘ σ) := by
    intro Y σ hY p hp θ hθ
    have hθ' : θ ∘ σ.symm ∈ simplex n := mem_simplex_comp_equiv hθ σ.symm
    have hineq := hY p hp (θ ∘ σ.symm) hθ'
    have hlhs : ∑ j, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ (θ ∘ σ.symm) j * Y j ω) =
        ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * Y (σ i) ω) := by
      rw [← σ.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Function.comp_apply]
    have hrhs : (fun ω ↦ ∑ j, (θ ∘ σ.symm) j * Y j ω) =
        fun ω ↦ ∑ i, θ i * Y (σ i) ω := by
      ext ω
      rw [← σ.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Function.comp_apply]
    rwa [hlhs, hrhs] at hineq
  refine ⟨fun h ↦ ?_, hdir e⟩
  have heq : (X ∘ e) ∘ e.symm = X := by ext i ω; simp
  exact heq ▸ hdir e.symm h

/-- Coordinate-permutation invariance of `HasUVS` under any bijection `e : Fin n ≃ Fin n`. -/
theorem hasUVS_comp_equiv {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (e : Fin n ≃ Fin n) :
    HasUVS P (X ∘ e) ↔ HasUVS P X := by
  have hdir : ∀ {Y : Fin n → Ω → ℝ} (σ : Fin n ≃ Fin n), HasUVS P Y → HasUVS P (Y ∘ σ) := by
    intro Y σ hY p hp θ hθ hconst
    have hθ' : θ ∘ σ.symm ∈ simplex n := mem_simplex_comp_equiv hθ σ.symm
    have hineq := hY p hp (θ ∘ σ.symm) hθ' fun i j ↦ hconst (σ.symm i) (σ.symm j)
    have hlhs : ∑ j, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ (θ ∘ σ.symm) j * Y j ω) =
        ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * Y (σ i) ω) := by
      rw [← σ.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Function.comp_apply]
    have hrhs : (fun ω ↦ ∑ j, (θ ∘ σ.symm) j * Y j ω) =
        fun ω ↦ ∑ i, θ i * Y (σ i) ω := by
      ext ω
      rw [← σ.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Function.comp_apply]
    rwa [hlhs, hrhs] at hineq
  refine ⟨fun h ↦ ?_, hdir e⟩
  have heq : (X ∘ e) ∘ e.symm = X := by ext i ω; simp
  exact heq ▸ hdir e.symm h

/-- Symmetry of `HasWUVS` for two-component random vectors `(X, Y)` and `(Y, X)`. -/
theorem hasWUVS_pair_comm {P : Measure Ω} {X Y : Ω → ℝ} :
    HasWUVS P ![X, Y] ↔ HasWUVS P ![Y, X] := by
  have hswap : (![Y, X] : Fin 2 → Ω → ℝ) ∘ Equiv.swap 0 1 = ![X, Y] := by
    ext i ω; fin_cases i <;> rfl
  rw [← hswap, hasWUVS_comp_equiv]

/-- Symmetry of `HasUVS` for two-component random vectors `(X, Y)` and `(Y, X)`. -/
theorem hasUVS_pair_comm {P : Measure Ω} {X Y : Ω → ℝ} :
    HasUVS P ![X, Y] ↔ HasUVS P ![Y, X] := by
  have hswap : (![Y, X] : Fin 2 → Ω → ℝ) ∘ Equiv.swap 0 1 = ![X, Y] := by
    ext i ω; fin_cases i <;> rfl
  rw [← hswap, hasUVS_comp_equiv]

/-- Vacuous satisfaction of `HasWUVS` in dimension `0`, where `simplex 0` is empty. -/
theorem hasWUVS_fin_zero (P : Measure Ω) (X : Fin 0 → Ω → ℝ) : HasWUVS P X := by
  rw [hasWUVS_iff]
  intro _ _ _ hθ
  simp [simplex_zero_eq_empty] at hθ

/-- Every single-component random vector `X : Fin 1 → Ω → ℝ` satisfies `HasWUVS`. -/
theorem hasWUVS_fin_one (P : Measure Ω) (X : Fin 1 → Ω → ℝ) : HasWUVS P X := by
  rw [hasWUVS_iff]
  intro p _ θ hθ
  rw [simplex_one_eq_singleton, Set.mem_singleton_iff] at hθ
  subst hθ
  simp

/-- Vacuous satisfaction of `HasUVS` in dimension `0`. -/
theorem hasUVS_fin_zero (P : Measure Ω) (X : Fin 0 → Ω → ℝ) : HasUVS P X :=
  (hasWUVS_fin_zero P X).hasUVS

/-- Every single-component random vector `X : Fin 1 → Ω → ℝ` satisfies `HasUVS`. -/
theorem hasUVS_fin_one (P : Measure Ω) (X : Fin 1 → Ω → ℝ) : HasUVS P X :=
  (hasWUVS_fin_one P X).hasUVS

/-- Restricting an `n`-component random vector with `HasWUVS` to any pair of distinct coordinates
`i ≠ j` preserves `HasWUVS`. -/
theorem HasWUVS.pair_of_ne {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : Fin n → Ω → ℝ} (h : HasWUVS P X) {i j : Fin n} (hij : i ≠ j) :
    HasWUVS P ![X i, X j] := by
  classical
  rw [hasWUVS_iff]
  intro p hp w hw
  let θ : Fin n → ℝ := fun k ↦ if k = i then w 0 else if k = j then w 1 else 0
  have hsum_θ : ∀ g : Fin n → ℝ,
      (∀ k, k ≠ i → k ≠ j → g k = 0) → ∑ k : Fin n, g k = g i + g j := fun g hg ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))), Finset.sum_pair hij]
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hg k hk.1 hk.2
  have hθ : θ ∈ simplex n := by
    rw [mem_simplex_iff_nonneg_and_sum]
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp only [θ]
      split_ifs
      · exact coord_nonneg_of_mem_simplex hw 0
      · exact coord_nonneg_of_mem_simplex hw 1
      · exact le_rfl
    · rw [hsum_θ θ fun k hki hkj ↦ by simp [θ, hki, hkj]]
      have hθi : θ i = w 0 := by simp [θ]
      have hθj : θ j = w 1 := by simp [θ, hij.symm]
      rw [hθi, hθj, ← Fin.sum_univ_two]
      exact sum_eq_one_of_mem_simplex hw
  have hineq := h p hp θ hθ
  have hlhs : ∑ k : Fin n, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ k * X k ω) =
      ∑ r : Fin 2, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ w r * ![X i, X j] r ω) := by
    rw [hsum_θ _ fun k hki hkj ↦ ?_, Fin.sum_univ_two]
    · have hi_eq : (fun ω ↦ θ i * X i ω) = fun ω ↦ w 0 * X i ω := by simp [θ]
      have hj_eq : (fun ω ↦ θ j * X j ω) = fun ω ↦ w 1 * X j ω := by simp [θ, hij.symm]
      simp [hi_eq, hj_eq]
    · have hk0 : (fun ω ↦ θ k * X k ω) = fun _ ↦ 0 := by ext ω; simp [θ, hki, hkj]
      rw [hk0, rvValueAtRisk_const hp 0]
  have hrhs : (fun ω ↦ ∑ k : Fin n, θ k * X k ω) =
      fun ω ↦ ∑ r : Fin 2, w r * ![X i, X j] r ω := by
    ext ω
    rw [hsum_θ (fun k ↦ θ k * X k ω) fun k hki hkj ↦ by simp [θ, hki, hkj], Fin.sum_univ_two]
    simp [θ, hij.symm]
  rwa [hlhs, hrhs] at hineq

/-- Exact Value-at-Risk additivity for comonotonic continuous transformations of a common almost
everywhere measurable factor `Z : Ω → ℝ` across all `p ∈ (0, 1)` and `θ ∈ simplex n`. -/
theorem rvValueAtRisk_sum_comonotone_continuous {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {g : Fin n → ℝ → ℝ}
    (hg_mono : ∀ i, Monotone (g i)) (hg_cont : ∀ i, Continuous (g i))
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {θ : Fin n → ℝ} (hθ : θ ∈ simplex n) :
    ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * g i (Z ω)) =
      ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * g i (Z ω)) := by
  have hG_mono : Monotone (fun z : ℝ ↦ ∑ i, θ i * g i z) := fun x y hxy ↦
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hg_mono i hxy) (coord_nonneg_of_mem_simplex hθ i)
  have hG_cont : Continuous (fun z : ℝ ↦ ∑ i, θ i * g i z) := by fun_prop
  rw [rvValueAtRisk_comp_monotone_continuous hp hZ hG_mono hG_cont]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hGi_mono : Monotone (fun z : ℝ ↦ θ i * g i z) :=
    fun x y hxy ↦ mul_le_mul_of_nonneg_left (hg_mono i hxy) (coord_nonneg_of_mem_simplex hθ i)
  have hGi_cont : Continuous (fun z : ℝ ↦ θ i * g i z) :=
    (continuous_const_mul (θ i)).comp (hg_cont i)
  exact (rvValueAtRisk_comp_monotone_continuous hp hZ hGi_mono hGi_cont).symm

/-- Comonotonic positive benchmark: any tuple `(g_1(Z), …, g_n(Z))` of monotone continuous
transformations of a single almost everywhere measurable random variable `Z` satisfies `HasWUVS`
with equality. -/
theorem hasWUVS_comonotone_continuous {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {g : Fin n → ℝ → ℝ}
    (hg_mono : ∀ i, Monotone (g i)) (hg_cont : ∀ i, Continuous (g i)) :
    HasWUVS P (fun i ω ↦ g i (Z ω)) := by
  rw [hasWUVS_iff]
  intro p hp θ hθ
  exact (rvValueAtRisk_sum_comonotone_continuous hZ hg_mono hg_cont hp hθ).ge

/-- Replicating any almost everywhere measurable random variable `X` across `Fin n` yields a
comonotonic vector satisfying `HasWUVS`, even when `X` is discrete. -/
theorem hasWUVS_replicate {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) {X : Ω → ℝ}
    (hX : AEMeasurable X P) : HasWUVS P (fun (_ : Fin n) ↦ X) :=
  hasWUVS_comonotone_continuous hX (fun _ ↦ monotone_id) (fun _ ↦ continuous_id)

/-- Every comonotonic identical pair `(X, X)` of an almost everywhere measurable random variable `X`
satisfies `HasWUVS`, including when `X` is discrete. -/
theorem hasWUVS_self_pair {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) : HasWUVS P ![X, X] := by
  have heq : (![X, X] : Fin 2 → Ω → ℝ) = fun _ ↦ X := by ext i ω; fin_cases i <;> rfl
  rw [heq]
  exact hasWUVS_replicate 2 hX

end WUVSAndUVSCalculus

/-! ### 2. Monotone Convex Preservation of Weighted Universal VaR Superadditivity -/

section MonotoneConvexPreservation

private theorem continuous_of_convexOn_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)

private theorem exists_nonneg_subgradient_of_monotone_convex {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f) (q : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, f q + c * (x - q) ≤ f x := by
  let S : Set ℝ := (fun y : ℝ ↦ (f y - f q) / (y - q)) '' Set.Ioi q
  have hS_ne : S.Nonempty := ⟨(f (q + 1) - f q) / ((q + 1) - q), q + 1, by simp, rfl⟩
  have hS_nonneg : ∀ s ∈ S, 0 ≤ s := by
    rintro _ ⟨y, hy : q < y, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (hf_mono hy.le)) (sub_nonneg.mpr hy.le)
  have hS_bdd : BddBelow S := ⟨0, hS_nonneg⟩
  refine ⟨sInf S, le_csInf hS_ne hS_nonneg, fun x ↦ ?_⟩
  rcases lt_trichotomy x q with hxq | rfl | hqx
  · have hsec : (f x - f q) / (x - q) ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨y, hy : q < y, rfl⟩
      exact hf_conv.secant_mono (Set.mem_univ q) (Set.mem_univ x) (Set.mem_univ y)
        hxq.ne hy.ne' (hxq.trans hy).le
    have hsec' : (f q - f x) / (q - x) ≤ sInf S := by
      convert hsec using 1
      rw [← neg_div_neg_eq]
      ring_nf
    have hmul : f q - f x ≤ sInf S * (q - x) := (div_le_iff₀ (sub_pos.mpr hxq)).mp hsec'
    linarith
  · simp
  · have hmem : (f x - f q) / (x - q) ∈ S := ⟨x, hqx, rfl⟩
    have hmul : sInf S * (x - q) ≤ f x - f q :=
      (le_div_iff₀ (sub_pos.mpr hqx)).mp (csInf_le hS_bdd hmem)
    linarith

private theorem aemeasurable_sum_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (w : Fin n → ℝ) :
    AEMeasurable (fun ω ↦ ∑ i, w i * X i ω) P := by
  have heq : (fun ω ↦ ∑ i, w i * X i ω) = ∑ i, fun ω ↦ w i * X i ω := by ext ω; simp
  rw [heq]
  exact Finset.univ.aemeasurable_sum fun i _ ↦ (hX i).const_mul (w i)

/-- Preservation of `HasWUVS` under componentwise monotone convex transformations on `ℝ`: if
`X : Fin n → Ω → ℝ` has `P`-almost everywhere measurable components and satisfies `HasWUVS P X`,
and each `f i : ℝ → ℝ` is monotone and convex on `Set.univ`, then `fun i ω ↦ f i (X i ω)` also
satisfies `HasWUVS`. -/
theorem HasWUVS.comp_monotone_convex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (hWUVS : HasWUVS P X)
    {f : Fin n → ℝ → ℝ} (hf_mono : ∀ i, Monotone (f i))
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    HasWUVS P (fun i ω ↦ f i (X i ω)) := by
  classical
  have hf_cont : ∀ i, Continuous (f i) := fun i ↦ continuous_of_convexOn_univ (hf_conv i)
  have hfX : ∀ i, AEMeasurable (fun ω ↦ f i (X i ω)) P :=
    fun i ↦ (hf_cont i).measurable.comp_aemeasurable (hX i)
  rw [hasWUVS_iff]
  intro p hp θ hθ
  let q : Fin n → ℝ := fun i ↦ ProbabilityTheory.rvValueAtRisk P p (X i)
  have hlhs : ∑ i, ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ θ i * f i (X i ω)) =
      ∑ i, θ i * f i (q i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rvValueAtRisk_const_mul_of_nonneg hp (hfX i) (coord_nonneg_of_mem_simplex hθ i),
      rvValueAtRisk_comp_monotone_continuous hp (hX i) (hf_mono i) (hf_cont i)]
  rw [hlhs]
  have hsub := fun i ↦ exists_nonneg_subgradient_of_monotone_convex (hf_mono i) (hf_conv i) (q i)
  let c : Fin n → ℝ := fun i ↦ (hsub i).choose
  have hc_nonneg : ∀ i, 0 ≤ c i := fun i ↦ (hsub i).choose_spec.1
  have hc_le : ∀ i x, f i (q i) + c i * (x - q i) ≤ f i x := fun i ↦ (hsub i).choose_spec.2
  let S : ℝ := ∑ i, θ i * c i
  let A : ℝ := ∑ i, θ i * f i (q i) - ∑ i, θ i * c i * q i
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (coord_nonneg_of_mem_simplex hθ i) (hc_nonneg i)
  have hpt : ∀ ω, A + ∑ i, (θ i * c i) * X i ω ≤ ∑ i, θ i * f i (X i ω) := fun ω ↦ by
    have hid : A + ∑ i, (θ i * c i) * X i ω =
        ∑ i, θ i * (f i (q i) + c i * (X i ω - q i)) := by
      simp only [A, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hid]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hc_le i (X i ω)) (coord_nonneg_of_mem_simplex hθ i)
  have hrhs_meas : AEMeasurable (fun ω ↦ ∑ i, θ i * f i (X i ω)) P :=
    aemeasurable_sum_mul hfX θ
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · have htc_zero : ∀ i, θ i * c i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (coord_nonneg_of_mem_simplex hθ j) (hc_nonneg j)).mp hS0.symm i
        (Finset.mem_univ i)
    have hconst_le : ∀ ω, ∑ i, θ i * f i (q i) ≤ ∑ i, θ i * f i (X i ω) := fun ω ↦ by
      have hA : A = ∑ i, θ i * f i (q i) := by
        simp [A, htc_zero]
      have hzero : (∑ i, (θ i * c i) * X i ω) = 0 := by simp [htc_zero]
      linarith [hpt ω]
    calc
      ∑ i, θ i * f i (q i) =
          ProbabilityTheory.rvValueAtRisk P p (fun _ ↦ ∑ i, θ i * f i (q i)) :=
        (rvValueAtRisk_const hp _).symm
      _ ≤ ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * f i (X i ω)) :=
        rvValueAtRisk_mono_ae hp aemeasurable_const hrhs_meas (Eventually.of_forall hconst_le)
  · let α : Fin n → ℝ := fun i ↦ (θ i * c i) / S
    have hα : α ∈ simplex n := by
      rw [mem_simplex_iff_nonneg_and_sum]
      refine ⟨fun i ↦ div_nonneg
        (mul_nonneg (coord_nonneg_of_mem_simplex hθ i) (hc_nonneg i)) hS_pos.le, ?_⟩
      dsimp only [α]
      rw [← Finset.sum_div, div_self hS_pos.ne']
    let Z : Ω → ℝ := fun ω ↦ ∑ i, α i * X i ω
    have hZ_meas : AEMeasurable Z P := aemeasurable_sum_mul hX α
    have hSZ_le : ∀ ω, S * Z ω + A ≤ ∑ i, θ i * f i (X i ω) := fun ω ↦ by
      have hSZ : S * Z ω = ∑ i, (θ i * c i) * X i ω := by
        dsimp only [Z, α]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hS_pos.ne']
      linarith [hpt ω]
    have hVaR_Z : ∑ i, α i * q i ≤ ProbabilityTheory.rvValueAtRisk P p Z :=
      (hasWUVS_iff_weighted_sum hX).mp hWUVS p hp α hα
    have hlin_eq : S * (∑ i, α i * q i) + A = ∑ i, θ i * f i (q i) := by
      have hSq : S * (∑ i, α i * q i) = ∑ i, θ i * c i * q i := by
        dsimp only [α]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp [hS_pos.ne']
      dsimp only [A]
      linarith
    calc
      ∑ i, θ i * f i (q i) = S * (∑ i, α i * q i) + A := hlin_eq.symm
      _ ≤ S * ProbabilityTheory.rvValueAtRisk P p Z + A :=
        add_le_add_left (mul_le_mul_of_nonneg_left hVaR_Z hS_pos.le) A
      _ = ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ S * Z ω + A) := by
        rw [rvValueAtRisk_add_const hp (hZ_meas.const_mul S) A,
          rvValueAtRisk_const_mul_of_nonneg hp hZ_meas hS_pos.le]
      _ ≤ ProbabilityTheory.rvValueAtRisk P p (fun ω ↦ ∑ i, θ i * f i (X i ω)) :=
        rvValueAtRisk_mono_ae hp ((hZ_meas.const_mul S).add_const A) hrhs_meas
          (Eventually.of_forall hSZ_le)

private theorem convexOn_univ_max_const (c : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max x c) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, max_le_iff]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left (le_max_left x c) hu)
    (mul_le_mul_of_nonneg_left (le_max_left y c) hv), ?_⟩
  calc
    c = u * c + v * c := by linear_combination -c * huv
    _ ≤ u * max x c + v * max y c :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_right x c) hu)
        (mul_le_mul_of_nonneg_left (le_max_right y c) hv)

private theorem convexOn_univ_affine (a b : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ a * x + b) := by
  refine ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination -b * huv)

/-- Componentwise lower truncation `ω ↦ max (X i ω) (c i)` preserves `HasWUVS`. -/
theorem HasWUVS.max_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (hWUVS : HasWUVS P X) (c : Fin n → ℝ) :
    HasWUVS P (fun i ω ↦ max (X i ω) (c i)) :=
  hWUVS.comp_monotone_convex hX (fun i _ _ h ↦ max_le_max_right (c i) h)
    (fun i ↦ convexOn_univ_max_const (c i))

/-- Lower truncation of a random pair `(X, Y)` to `(max X a, max Y b)` preserves `HasWUVS`. -/
theorem HasWUVS.pair_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {a b : ℝ}
    (hWUVS : HasWUVS P ![X, Y]) :
    HasWUVS P ![fun ω ↦ max (X ω) a, fun ω ↦ max (Y ω) b] := by
  have hmeas : ∀ k : Fin 2, AEMeasurable (![X, Y] k) P := Fin.forall_fin_two.mpr ⟨hX, hY⟩
  have hmax := hWUVS.max_const hmeas ![a, b]
  have heq : (fun k ω ↦ max (![X, Y] k ω) (![a, b] k)) =
      ![fun ω ↦ max (X ω) a, fun ω ↦ max (Y ω) b] := by
    ext k ω; fin_cases k <;> rfl
  rwa [heq] at hmax

/-- Componentwise nondecreasing affine transformations `ω ↦ a i * X i ω + b i` (`0 ≤ a i`)
preserve `HasWUVS`. -/
theorem HasWUVS.comp_nonneg_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) (hWUVS : HasWUVS P X)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (b : Fin n → ℝ) :
    HasWUVS P (fun i ω ↦ a i * X i ω + b i) :=
  hWUVS.comp_monotone_convex hX
    (fun i _ _ h ↦ add_le_add_left (mul_le_mul_of_nonneg_left h (ha i)) (b i))
    (fun i ↦ convexOn_univ_affine (a i) (b i))

/-- Invariance of `HasWUVS` under strictly increasing componentwise affine transformations
`ω ↦ a i * X i ω + b i` (`0 < a i`). -/
theorem hasWUVS_pos_affine_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {b : Fin n → ℝ} :
    HasWUVS P (fun i ω ↦ a i * X i ω + b i) ↔ HasWUVS P X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_nonneg_affine hX (fun i ↦ (ha i).le) b⟩
  have hX' : ∀ i, AEMeasurable (fun ω ↦ a i * X i ω + b i) P :=
    fun i ↦ ((hX i).const_mul (a i)).add_const (b i)
  have hinv := h.comp_nonneg_affine hX' (fun i ↦ (inv_pos.mpr (ha i)).le)
    (fun i ↦ -(a i)⁻¹ * b i)
  have heq : (fun i ω ↦ (a i)⁻¹ * (a i * X i ω + b i) + -(a i)⁻¹ * b i) = X := by
    ext i ω
    have hai : a i ≠ 0 := (ha i).ne'
    field_simp [hai]
    ring
  rwa [heq] at hinv

/-- Invariance of `HasWUVS` for a random pair `(X, Y)` under strictly increasing affine
transformations `(a₁ * X + b₁, a₂ * Y + b₂)` with `0 < a₁` and `0 < a₂`. -/
theorem hasWUVS_pair_pos_affine_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {b₁ b₂ : ℝ} :
    HasWUVS P ![fun ω ↦ a₁ * X ω + b₁, fun ω ↦ a₂ * Y ω + b₂] ↔ HasWUVS P ![X, Y] := by
  have hmeas : ∀ k : Fin 2, AEMeasurable (![X, Y] k) P := Fin.forall_fin_two.mpr ⟨hX, hY⟩
  have ha : ∀ k : Fin 2, 0 < (![a₁, a₂] : Fin 2 → ℝ) k := Fin.forall_fin_two.mpr ⟨ha₁, ha₂⟩
  have heq : (fun k ω ↦ (![a₁, a₂] k) * (![X, Y] k ω) + (![b₁, b₂] k)) =
      ![fun ω ↦ a₁ * X ω + b₁, fun ω ↦ a₂ * Y ω + b₂] := by
    ext k ω; fin_cases k <;> rfl
  rw [← heq]
  exact hasWUVS_pos_affine_iff hmeas ha

end MonotoneConvexPreservation

/-! ### 3. Obstruction to WUVS for Non-Comonotonic Discrete Pairs -/

section DiscreteObstruction

private theorem one_le_rvValueAtRisk_of_zero_or_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Measurable U)
    (hsupp : ∀ᵐ ω ∂P, U ω = 0 ∨ 1 ≤ U ω) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hp0 : P.real {ω | U ω = 0} < p) :
    1 ≤ ProbabilityTheory.rvValueAtRisk P p U := by
  by_contra! hlt
  have hle : p ≤ P.real {ω | U ω ≤ ProbabilityTheory.rvValueAtRisk P p U} :=
    le_sublevelCdf_rvValueAtRisk hU.aemeasurable hp.2
  have hae : ∀ᵐ ω ∂P, U ω ≤ ProbabilityTheory.rvValueAtRisk P p U → U ω = 0 :=
    hsupp.mono fun ω hω hUq ↦ hω.resolve_right (by linarith)
  have hsub : P.real {ω | U ω ≤ ProbabilityTheory.rvValueAtRisk P p U} ≤
      P.real {ω | U ω = 0} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae)
  linarith

private theorem not_hasWUVS_of_normalized_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU_meas : Measurable U) (hV_meas : Measurable V)
    (hU_supp : ∀ᵐ ω ∂P, U ω = 0 ∨ 1 ≤ U ω)
    (hV_supp : ∀ᵐ ω ∂P, V ω = 0 ∨ 1 ≤ V ω)
    (hVU0 : P.real {ω | V ω = 0} ≤ P.real {ω | U ω = 0})
    (h10 : 0 < P.real {ω | U ω = 1 ∧ V ω = 0}) :
    ¬ HasWUVS P ![U, V] := by
  intro hWUVS
  let A₀ : Set Ω := {ω | U ω = 0}
  let E₁₀ : Set Ω := {ω | U ω = 1 ∧ V ω = 0}
  have hE₁₀_meas : MeasurableSet E₁₀ :=
    (hU_meas (measurableSet_singleton 1)).inter (hV_meas (measurableSet_singleton 0))
  have hdisj₀ : Disjoint A₀ E₁₀ :=
    Set.disjoint_left.mpr fun ω (h₁ : U ω = 0) (h₂ : U ω = 1 ∧ V ω = 0) ↦ by linarith [h₁, h₂.1]
  have hsum_le_one : P.real A₀ + P.real E₁₀ ≤ 1 := by
    rw [← measureReal_union hdisj₀ hE₁₀_meas]
    exact measureReal_le_one
  let p : ℝ := P.real A₀ + P.real E₁₀ / 2
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := by
    have hA₀_nn : 0 ≤ P.real A₀ := measureReal_nonneg
    exact ⟨by dsimp only [p]; linarith, by dsimp only [p]; linarith⟩
  have hVaRU : 1 ≤ ProbabilityTheory.rvValueAtRisk P p U :=
    one_le_rvValueAtRisk_of_zero_or_one_le hU_meas hU_supp hp (by dsimp only [p, A₀]; linarith)
  have hVaRV : 1 ≤ ProbabilityTheory.rvValueAtRisk P p V :=
    one_le_rvValueAtRisk_of_zero_or_one_le hV_meas hV_supp hp (by dsimp only [p, A₀] at *; linarith)
  let C : ℕ → Set Ω := fun n ↦ {ω | U ω = 0 ∧ V ω ≤ (n + 2 : ℝ) - 1 / 2}
  have hC_mono : Monotone C := fun m n hmn ω hω ↦ by
    have hmn_real : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨hω.1, by linarith [hω.2]⟩
  have hC_iUnion : (⋃ n : ℕ, C n) = A₀ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, C, A₀]
    refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun h1 ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (V ω)
    exact ⟨n, h1, by linarith⟩
  have htendsto_meas : Tendsto (fun n ↦ P (C n)) atTop (𝓝 (P A₀)) := by
    simpa only [Function.comp_def, hC_iUnion] using tendsto_measure_iUnion_atTop (μ := P) hC_mono
  have htendsto_real : Tendsto (fun n ↦ P.real (C n)) atTop (𝓝 (P.real A₀)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P A₀)).tendsto.comp htendsto_meas
  have hev : ∀ᶠ n in atTop, P.real A₀ - P.real E₁₀ / 2 < P.real (C n) :=
    htendsto_real.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  let ε : ℝ := 1 / (n + 2 : ℝ)
  have hn2_pos : 0 < (n + 2 : ℝ) := by positivity
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [ε]
    rw [div_lt_one hn2_pos]
    linarith
  have hdisjC : Disjoint (C n) E₁₀ := hdisj₀.mono_left fun ω hω ↦ hω.1
  let W : Ω → ℝ := fun ω ↦ (1 - ε) * U ω + ε * V ω
  have hW_meas : Measurable W := (hU_meas.const_mul (1 - ε)).add (hV_meas.const_mul ε)
  have hsubW : C n ∪ E₁₀ ⊆ {ω | W ω ≤ 1 - ε / 2} := by
    rintro ω (⟨hU0, hVle⟩ | ⟨hU1, hV0⟩)
    · change (1 - ε) * U ω + ε * V ω ≤ 1 - ε / 2
      rw [hU0]
      have hmul : ε * V ω ≤ ε * ((n + 2 : ℝ) - 1 / 2) :=
        mul_le_mul_of_nonneg_left hVle hε0.le
      have hε_eq : ε * ((n + 2 : ℝ) - 1 / 2) = 1 - ε / 2 := by
        dsimp only [ε]
        field_simp [hn2_pos.ne']
      linarith
    · change (1 - ε) * U ω + ε * V ω ≤ 1 - ε / 2
      rw [hU1, hV0]
      linarith
  have hp_lt_W : p < P.real {ω | W ω ≤ 1 - ε / 2} := by
    calc
      p < P.real (C n) + P.real E₁₀ := by dsimp only [p]; linarith
      _ = P.real (C n ∪ E₁₀) := (measureReal_union hdisjC hE₁₀_meas).symm
      _ ≤ P.real {ω | W ω ≤ 1 - ε / 2} := measureReal_mono hsubW
  have hVaR_W : ProbabilityTheory.rvValueAtRisk P p W ≤ 1 - ε / 2 :=
    (rvValueAtRisk_le_iff hW_meas.aemeasurable hp.1 hp.2).mpr hp_lt_W.le
  have hpair := hasWUVS_pair_iff.mp hWUVS p hp ε ⟨hε0.le, hε1.le⟩
  rw [rvValueAtRisk_const_mul_of_nonneg hp hU_meas.aemeasurable (sub_nonneg.mpr hε1.le),
    rvValueAtRisk_const_mul_of_nonneg hp hV_meas.aemeasurable hε0.le] at hpair
  have hlow : 1 ≤ (1 - ε) * ProbabilityTheory.rvValueAtRisk P p U +
      ε * ProbabilityTheory.rvValueAtRisk P p V := by
    have h1 : 1 - ε ≤ (1 - ε) * ProbabilityTheory.rvValueAtRisk P p U :=
      le_mul_of_one_le_right (sub_nonneg.mpr hε1.le) hVaRU
    have h2 : ε ≤ ε * ProbabilityTheory.rvValueAtRisk P p V :=
      le_mul_of_one_le_right hε0.le hVaRV
    linarith
  linarith

private theorem not_hasWUVS_of_normalized {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hU_supp : ∀ᵐ ω ∂P, U ω = 0 ∨ 1 ≤ U ω)
    (hV_supp : ∀ᵐ ω ∂P, V ω = 0 ∨ 1 ≤ V ω)
    (hVU0 : P.real {ω | V ω = 0} ≤ P.real {ω | U ω = 0})
    (h10 : 0 < P.real {ω | U ω = 1 ∧ V ω = 0}) :
    ¬ HasWUVS P ![U, V] := by
  let U₀ : Ω → ℝ := hU.mk U
  let V₀ : Ω → ℝ := hV.mk V
  have hU_ae : U =ᵐ[P] U₀ := hU.ae_eq_mk
  have hV_ae : V =ᵐ[P] V₀ := hV.ae_eq_mk
  have hU₀_supp : ∀ᵐ ω ∂P, U₀ ω = 0 ∨ 1 ≤ U₀ ω := by
    filter_upwards [hU_ae, hU_supp] with ω hω hsupp
    rwa [← hω]
  have hV₀_supp : ∀ᵐ ω ∂P, V₀ ω = 0 ∨ 1 ≤ V₀ ω := by
    filter_upwards [hV_ae, hV_supp] with ω hω hsupp
    rwa [← hω]
  have hU0_eq : P.real {ω | U₀ ω = 0} = P.real {ω | U ω = 0} :=
    measureReal_congr (hU_ae.symm.mono fun ω hω ↦ by simp [hω])
  have hV0_eq : P.real {ω | V₀ ω = 0} = P.real {ω | V ω = 0} :=
    measureReal_congr (hV_ae.symm.mono fun ω hω ↦ by simp [hω])
  have h10_eq : P.real {ω | U₀ ω = 1 ∧ V₀ ω = 0} = P.real {ω | U ω = 1 ∧ V ω = 0} :=
    measureReal_congr ((hU_ae.symm.and hV_ae.symm).mono fun ω ⟨hωU, hωV⟩ ↦ by simp [hωU, hωV])
  have hnot₀ : ¬ HasWUVS P ![U₀, V₀] :=
    not_hasWUVS_of_normalized_measurable hU.measurable_mk hV.measurable_mk
      hU₀_supp hV₀_supp (by linarith) (by linarith)
  have hcongr : HasWUVS P ![U, V] ↔ HasWUVS P ![U₀, V₀] :=
    hasWUVS_congr_ae (Fin.forall_fin_two.mpr ⟨hU_ae, hV_ae⟩)
  exact fun h ↦ hnot₀ (hcongr.mp h)

private theorem ae_normalized_zero_or_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {x₀ x₁ : ℝ} (hlt : x₀ < x₁)
    (hgap : ∀ᵐ ω ∂P, X ω < x₁ ↔ X ω ≤ x₀) :
    ∀ᵐ ω ∂P,
      (max (X ω) x₀ - x₀) / (x₁ - x₀) = 0 ∨ 1 ≤ (max (X ω) x₀ - x₀) / (x₁ - x₀) := by
  have hpos : 0 < x₁ - x₀ := sub_pos.mpr hlt
  filter_upwards [hgap] with ω hω
  rcases lt_or_ge (X ω) x₁ with hX_lt | hX_ge
  · exact Or.inl (by simp [max_eq_right (hω.mp hX_lt)])
  · refine Or.inr ?_
    rw [max_eq_left (hlt.le.trans hX_ge), le_div_iff₀ hpos]
    linarith

/-- Obstruction to weighted universal Value-at-Risk superadditivity for discrete random pairs: if
`X` and `Y` admit discrete enumerations `(I, x)` and `(J, y)` with adjacent indices `i, i + 1 ∈ I`
and `j, j + 1 ∈ J` satisfying `P(X = x_{i+1}, Y = y_j) > 0` and `P(X = x_i, Y = y_{j+1}) > 0`,
then the pair `(X, Y)` does not satisfy `HasWUVS`. -/
theorem not_hasWUVS_of_discrete
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {I J : Set ℤ} {x y : ℤ → ℝ}
    (hX : IsDiscreteEnumeration P X I x) (hY : IsDiscreteEnumeration P Y J y)
    {i j : ℤ} (hi : i ∈ I) (hi1 : i + 1 ∈ I) (hj : j ∈ J) (hj1 : j + 1 ∈ J)
    (h1 : 0 < P.real {ω | X ω = x (i + 1) ∧ Y ω = y j})
    (h2 : 0 < P.real {ω | X ω = x i ∧ Y ω = y (j + 1)}) :
    ¬ HasWUVS P ![X, Y] := by
  intro hWUVS
  have hx_lt : x i < x (i + 1) := hX.strictMonoOn hi hi1 (lt_add_one i)
  have hy_lt : y j < y (j + 1) := hY.strictMonoOn hj hj1 (lt_add_one j)
  have hx_pos : 0 < x (i + 1) - x i := sub_pos.mpr hx_lt
  have hy_pos : 0 < y (j + 1) - y j := sub_pos.mpr hy_lt
  let U : Ω → ℝ := fun ω ↦ (max (X ω) (x i) - x i) / (x (i + 1) - x i)
  let V : Ω → ℝ := fun ω ↦ (max (Y ω) (y j) - y j) / (y (j + 1) - y j)
  have hX_max : AEMeasurable (fun ω ↦ max (X ω) (x i)) P :=
    hX.aemeasurable.max aemeasurable_const
  have hY_max : AEMeasurable (fun ω ↦ max (Y ω) (y j)) P :=
    hY.aemeasurable.max aemeasurable_const
  have hU_meas : AEMeasurable U P := (hX_max.sub_const (x i)).div_const (x (i + 1) - x i)
  have hV_meas : AEMeasurable V P := (hY_max.sub_const (y j)).div_const (y (j + 1) - y j)
  have hWUVS_max : HasWUVS P ![fun ω ↦ max (X ω) (x i), fun ω ↦ max (Y ω) (y j)] :=
    hWUVS.pair_max hX.aemeasurable hY.aemeasurable
  have hU_aff : (fun ω ↦ (x (i + 1) - x i)⁻¹ * max (X ω) (x i) + -(x (i + 1) - x i)⁻¹ * x i) =
      U := by
    ext ω; dsimp only [U]; rw [div_eq_inv_mul]; ring
  have hV_aff : (fun ω ↦ (y (j + 1) - y j)⁻¹ * max (Y ω) (y j) + -(y (j + 1) - y j)⁻¹ * y j) =
      V := by
    ext ω; dsimp only [V]; rw [div_eq_inv_mul]; ring
  have hWUVS_UV : HasWUVS P ![U, V] := by
    rw [← hU_aff, ← hV_aff]
    exact (hasWUVS_pair_pos_affine_iff hX_max hY_max
      (inv_pos.mpr hx_pos) (inv_pos.mpr hy_pos)).mpr hWUVS_max
  have hU_supp : ∀ᵐ ω ∂P, U ω = 0 ∨ 1 ≤ U ω :=
    ae_normalized_zero_or_one_le hx_lt (hX.ae_lt_succ_iff_le hi hi1)
  have hV_supp : ∀ᵐ ω ∂P, V ω = 0 ∨ 1 ≤ V ω :=
    ae_normalized_zero_or_one_le hy_lt (hY.ae_lt_succ_iff_le hj hj1)
  have h10_pos : 0 < P.real {ω | U ω = 1 ∧ V ω = 0} := by
    have hsub : {ω | X ω = x (i + 1) ∧ Y ω = y j} ⊆ {ω | U ω = 1 ∧ V ω = 0} := by
      rintro ω ⟨hX1, hY0⟩
      refine ⟨?_, ?_⟩
      · dsimp only [U]
        rw [hX1, max_eq_left hx_lt.le, div_self hx_pos.ne']
      · dsimp only [V]
        simp [hY0]
    exact h1.trans_le (measureReal_mono hsub)
  have h01_pos : 0 < P.real {ω | V ω = 1 ∧ U ω = 0} := by
    have hsub : {ω | X ω = x i ∧ Y ω = y (j + 1)} ⊆ {ω | V ω = 1 ∧ U ω = 0} := by
      rintro ω ⟨hX0, hY1⟩
      refine ⟨?_, ?_⟩
      · dsimp only [V]
        rw [hY1, max_eq_left hy_lt.le, div_self hy_pos.ne']
      · dsimp only [U]
        simp [hX0]
    exact h2.trans_le (measureReal_mono hsub)
  rcases le_total (P.real {ω | V ω = 0}) (P.real {ω | U ω = 0}) with hVU | hUV
  · exact not_hasWUVS_of_normalized hU_meas hV_meas hU_supp hV_supp hVU h10_pos hWUVS_UV
  · exact not_hasWUVS_of_normalized hV_meas hU_meas hV_supp hU_supp hUV h01_pos
      (hasWUVS_pair_comm.mp hWUVS_UV)

/-- Extension of `not_hasWUVS_of_discrete` to an `n`-component random vector `X : Fin n → Ω → ℝ`:
if two distinct coordinates `k ≠ l` admit discrete enumerations with off-diagonal adjacent-atom
positivity, then `X` does not satisfy `HasWUVS`. -/
theorem not_hasWUVS_vec_of_discrete
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} {k l : Fin n} (hkl : k ≠ l)
    {I J : Set ℤ} {x y : ℤ → ℝ}
    (hXk : IsDiscreteEnumeration P (X k) I x) (hXl : IsDiscreteEnumeration P (X l) J y)
    {i j : ℤ} (hi : i ∈ I) (hi1 : i + 1 ∈ I) (hj : j ∈ J) (hj1 : j + 1 ∈ J)
    (h1 : 0 < P.real {ω | X k ω = x (i + 1) ∧ X l ω = y j})
    (h2 : 0 < P.real {ω | X k ω = x i ∧ X l ω = y (j + 1)}) :
    ¬ HasWUVS P X :=
  fun hWUVS ↦ not_hasWUVS_of_discrete hXk hXl hi hi1 hj hj1 h1 h2 (hWUVS.pair_of_ne hkl)

/-- Joint intended-domain non-vacuity witness for `not_hasWUVS_of_discrete`: on `Fin 2` equipped
with a symmetric Bernoulli probability measure, the anti-comonotonic discrete pair `(X, 1 - X)`
satisfies every hypothesis of `not_hasWUVS_of_discrete` and therefore fails `HasWUVS`. -/
theorem exists_discrete_pair_not_hasWUVS :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P) (X Y : Fin 2 → ℝ)
      (I : Set ℤ) (x : ℤ → ℝ),
      IsDiscreteEnumeration P X I x ∧ IsDiscreteEnumeration P Y I x ∧
        (0 : ℤ) ∈ I ∧ (1 : ℤ) ∈ I ∧
        0 < P.real {ω | X ω = x 1 ∧ Y ω = x 0} ∧
        0 < P.real {ω | X ω = x 0 ∧ Y ω = x 1} ∧
        ¬ HasWUVS P ![X, Y] := by
  let hp := ProbabilityTheory.isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)
  let P : Measure (Fin 2) := hp.toPMF.toMeasure
  let X : Fin 2 → ℝ := fun ω ↦ (ω : ℕ)
  let Y : Fin 2 → ℝ := fun ω ↦ 1 - (ω : ℕ)
  let I : Set ℤ := {0, 1}
  let x : ℤ → ℝ := fun i ↦ (i : ℝ)
  have hP0 : P.real {0} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
      hp.toReal_toPMF_apply, ProbabilityTheory.binaryPrior_zero]
  have hP1 : P.real {1} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1),
      hp.toReal_toPMF_apply, ProbabilityTheory.binaryPrior_one]
    norm_num
  have hfin : (Finset.univ : Finset I) = {⟨0, by simp [I]⟩, ⟨1, by simp [I]⟩} := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact hk
  have henum : ∀ Z : Fin 2 → ℝ, P.real {ω | Z ω = 0} = 1 / 2 → P.real {ω | Z ω = 1} = 1 / 2 →
      IsDiscreteEnumeration P Z I x := fun Z hZ0 hZ1 ↦ by
    refine isDiscreteEnumeration_iff.mpr
      ⟨Measurable.of_discrete.aemeasurable, (Int.cast_strictMono (R := ℝ)).strictMonoOn I, ?_, ?_⟩
    · rintro i (rfl | rfl) <;> simp [x, hZ0, hZ1]
    · rw [tsum_fintype, hfin, Finset.sum_pair (by decide)]
      simp [x, hZ0, hZ1]
      norm_num
  have hX0 : {ω : Fin 2 | X ω = 0} = {0} := by ext ω; fin_cases ω <;> simp [X]
  have hX1 : {ω : Fin 2 | X ω = 1} = {1} := by ext ω; fin_cases ω <;> simp [X]
  have hY0 : {ω : Fin 2 | Y ω = 0} = {1} := by ext ω; fin_cases ω <;> simp [Y]
  have hY1 : {ω : Fin 2 | Y ω = 1} = {0} := by ext ω; fin_cases ω <;> simp [Y]
  have henumX : IsDiscreteEnumeration P X I x := henum X (hX0 ▸ hP0) (hX1 ▸ hP1)
  have henumY : IsDiscreteEnumeration P Y I x := henum Y (hY0 ▸ hP1) (hY1 ▸ hP0)
  have h10 : 0 < P.real {ω | X ω = x 1 ∧ Y ω = x 0} := by
    have hset : {ω : Fin 2 | X ω = x 1 ∧ Y ω = x 0} = {1} := by
      ext ω; fin_cases ω <;> simp [X, Y, x]
    rw [hset, hP1]; norm_num
  have h01 : 0 < P.real {ω | X ω = x 0 ∧ Y ω = x 1} := by
    have hset : {ω : Fin 2 | X ω = x 0 ∧ Y ω = x 1} = {0} := by
      ext ω; fin_cases ω <;> simp [X, Y, x]
    rw [hset, hP0]; norm_num
  have hi0 : (0 : ℤ) ∈ I := by simp [I]
  have hi1 : (0 : ℤ) + 1 ∈ I := by simp [I]
  exact ⟨P, inferInstance, X, Y, I, x, henumX, henumY, hi0, by simp [I], h10, h01,
    not_hasWUVS_of_discrete henumX henumY hi0 hi1 hi0 hi1 h10 h01⟩

/-- Hypothesis-sharpness witness for `not_hasWUVS_of_discrete`: there exists a non-degenerate
discrete random variable `X` on `Fin 2` whose comonotonic pair `(X, X)` satisfies
`HasWUVS P ![X, X]` because the off-diagonal atom-positivity condition fails. -/
theorem exists_discrete_pair_hasWUVS :
    ∃ (P : Measure (Fin 2)) (_ : IsProbabilityMeasure P) (X : Fin 2 → ℝ),
      IsDiscreteRV P X ∧ IsNonDegenerate P X ∧ HasWUVS P ![X, X] := by
  obtain ⟨P, hP, X, hd, hnd⟩ := exists_isDiscreteRV_and_isNonDegenerate
  exact ⟨P, hP, X, hd, hnd, hasWUVS_self_pair hd.aemeasurable⟩

end DiscreteObstruction

end Papers.arxiv_2609_26398
