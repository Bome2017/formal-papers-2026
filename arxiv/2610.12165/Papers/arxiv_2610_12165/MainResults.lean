module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.Solutions
public import Papers.arxiv_2610_12165.Defs
public import Papers.arxiv_2610_12165.Existence
public import Papers.arxiv_2610_12165.FiniteSlope
public import Papers.arxiv_2610_12165.InfiniteSlope
public import Papers.arxiv_2610_12165.Nonexistence

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2610_12165.Preliminaries
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Main Theorems and Intended-Domain Witnesses (Section 1.2, Theorems A–B, Corollary C)

This module assembles the headline theorems of Xin Nie, *(In)finiteness of slopes for
Monge-Ampère equations at flat boundary pieces* (`arXiv:2610.12165`), directly from the section
proofs in `InfiniteSlope`, `Nonexistence`, `FiniteSlope`, and `Existence`:

* **Theorem A**: combined infinite-slope and
  non-existence results at any `d`-dimensional flat boundary piece
  `F ⊆ ∂Ω` (`theorem_A`), together with the `α = 0` specialization of Remark 1.1
  (`\label{rk_alpha0}`, `theorem_A_alpha_zero`).
* **Theorem B**: combined finite-slope and singular
  Dirichlet existence/uniqueness results under an exterior affine convex
  cone with `d`-dimensional ridge `L` (`theorem_B`, with measurability required only on `Ω`).
* **Corollary C**: sharp existence and finite-slope thresholds for
  `det D²u ≍ dist(·, L)^α` (`corollary_C_part1`) and `det D²u ≍ (-u)^α`
  (`corollary_C_part2`, `corollary_C`), plus the polytope-face characterization answering the
  motivating Question of Section 1.1 (`polytope_face_hasFiniteSlopeOn_iff`).
* **Intended-domain joint-satisfiability witnesses**: explicit non-degenerate instantiation on
  the 3D unit cube `Ω = (0, 1)³ ⊆ ℝ³` along its 1D edge `F = [0, 1] × {0} × {0}` (`n = 3`,
  `d = 1`), constructing actual Alexandrov Dirichlet solutions witnessing Theorem A(1) at the
  critical exponent `α = -1`, Theorem A(2) at `α = -4`, and Theorem B / Corollary C(1)–(2) at
  `α = 0`.

## Main declarations

* `MongeAmpereAsymp`
* `theorem_A`, `theorem_A_alpha_zero`
* `theorem_B_part2_restrict`, `theorem_B`
* `corollary_C_part1`, `corollary_C_part2`, `corollary_C`
* `polytope_face_hasFiniteSlopeOn_iff`
* `unitCube3`, `edgeLine3`, `edgePiece3`, `wedgeCone3`
* `witness_unitCube3_theoremA_part1_critical`, `witness_unitCube3_theoremA_part2_critical`,
  `witness_unitCube3_corollaryC_finiteSlope_and_negU`
-/

public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2610_12165

/-! ### 1. Two-Sided Aleksandrov Monge–Ampère Comparison (`det D²u ≍ f`) -/

section MongeAmpereAsympDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two-sided Aleksandrov Monge–Ampère comparison `det D²u ≍ f` in `Ω`: there exist positive
constants `c, C > 0` such that `c · f dV ≤ MA_u ≤ C · f dV` on `Ω`. -/
def MongeAmpereAsymp (Ω : Set E) [DecidablePred (· ∈ Ω)] (u f : E → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0,
    (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (c * f x)) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ∧
    TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (C * f x))

lemma mongeAmpereAsymp_def (Ω : Set E) [DecidablePred (· ∈ Ω)] (u f : E → ℝ) :
    MongeAmpereAsymp Ω u f =
      (∃ c > 0, ∃ C > 0,
        (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (c * f x)) ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ∧
        TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
          (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (C * f x))) := by
  rw [MongeAmpereAsymp]

@[simp]
lemma mongeAmpereAsymp_iff {Ω : Set E} [DecidablePred (· ∈ Ω)] {u f : E → ℝ} :
    MongeAmpereAsymp Ω u f ↔
      ∃ c > 0, ∃ C > 0,
        (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (c * f x)) ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ∧
        TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
          (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (C * f x)) := by
  rw [MongeAmpereAsymp]

/-- An exact Aleksandrov Dirichlet solution to `det D²u = f` in an open set `Ω` satisfies
`MongeAmpereAsymp Ω u f` with constants `c = C = 1`. -/
theorem mongeAmpereAsymp_of_isAlexandrovDirichletSolution
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) {φ u f : E → ℝ}
    (hsol : TauCeti.IsAlexandrovDirichletSolution Ω
      ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (f x))) φ u) :
    MongeAmpereAsymp Ω u f := by
  have hMA := (TauCeti.isAlexandrovDirichletSolution_iff.1 hsol).2.2.2
  rw [restrict_withDensity hΩo.measurableSet, Measure.restrict_restrict_of_subset Subset.rfl] at hMA
  refine mongeAmpereAsymp_iff.2 ⟨1, zero_lt_one, 1, zero_lt_one, ?_, ?_⟩
  · simpa [one_mul] using hMA.ge
  · simpa [one_mul] using hMA.le

end MongeAmpereAsympDef

/-! ### 2. Headline Statements: Theorem A, Theorem B, and Corollary C -/

section HeadlineTheorems

/-- **Theorem A.** On any bounded convex domain `Ω ⊆ ℝⁿ` with a `d`-dimensional
flat boundary piece `F ⊆ ∂Ω` (`0 ≤ d < n`) and affine hull `L = Aff(F)`:
1. If `α ≤ 2d - n` and `u ∈ C(closure Ω)` is convex, vanishes on `F`, and
   satisfies any of `det D²u ≥ M dist(·, L)^α`, `det D²u ≥ M dist(·, ∂Ω)^α`, or (`u < 0` and
   `det D²u ≥ M (-u)^α`) in `Ω` with `M > 0`, then `u` has infinite slope at `F`.
2. If `α ≤ 2d - 2n` and `M > 0`, there is no convex `u ∈ C(closure Ω)`
   satisfying `det D²u ≥ M dist(·, L)^α` in `Ω`. -/
theorem theorem_A {n d : ℕ} (hd : d < n)
    {Ω F : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hF : IsFlatBoundaryPiece Ω F L d) :
    (∀ {α M : ℝ}, α ≤ 2 * (d : ℝ) - (n : ℝ) → 0 < M →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) →
        Set.EqOn u 0 F →
        (((volume.restrict Ω).withDensity
            (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α)) ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)) ∨
        ((volume.restrict Ω).withDensity
            (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (frontier Ω) ^ α)) ≤
          TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)) ∨
        ((∀ x ∈ Ω, u x < 0) ∧
          (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α)) ≤
            TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤))) →
        (∀ x₀ ∈ relInterior F L, HasInfiniteSlope Ω u x₀) ∧ ¬ HasFiniteSlopeOn Ω F u) ∧
    (∀ {α M : ℝ}, α ≤ 2 * (d : ℝ) - 2 * (n : ℝ) → 0 < M →
      ¬ ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
        (volume.restrict Ω).withDensity
          (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α)) ≤
        TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)) :=
  ⟨fun {_ _} hα hM {_} hu_conv hu_cont huF hMA ↦
      theorem_A_part1 hd hΩ hF hα hM hu_conv hu_cont huF hMA,
   fun {_ _} hα hM ↦ theorem_A_part2 hd hΩ hF hα hM⟩

/-- **Remark 1.1 (`\label{rk_alpha0}`, case `α = 0`).** If `n ≤ 2d` (i.e. `d ≥ n / 2`) and
`u ∈ C(closure Ω)` is convex on `Ω`, vanishes on a `d`-dimensional flat boundary piece `F ⊆ ∂Ω`,
and satisfies `det D²u ≥ M` in `Ω` (`M > 0`), then `u` has infinite slope at `F`. -/
theorem theorem_A_alpha_zero {n d : ℕ} (hd : d < n) (hd_half : n ≤ 2 * d)
    {Ω F : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hF : IsFlatBoundaryPiece Ω F L d)
    {M : ℝ} (hM : 0 < M) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω)) (huF : Set.EqOn u 0 F)
    (hMA : (volume.restrict Ω).withDensity (fun _ ↦ ENNReal.ofReal M) ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)) :
    (∀ x₀ ∈ relInterior F L, HasInfiniteSlope Ω u x₀) ∧ ¬ HasFiniteSlopeOn Ω F u := by
  have hα : (0 : ℝ) ≤ 2 * (d : ℝ) - (n : ℝ) := by
    have : (n : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hd_half
    linarith
  exact theorem_A_part1 hd hΩ hF hα hM hu_conv hu_cont huF (Or.inl (by simpa using hMA))

/-- **Theorem B(2) with domain-only measurability.**
Alias for `theorem_B_part2` (which requires measurability of `g` only on `Ω` via
`Measurable (Ω.domRestrict g)`, matching the source statement for `g : Ω → ℝ≥0`). -/
theorem theorem_B_part2_restrict {n d : ℕ} (hd : d < n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    {α M : ℝ} (hα : 2 * (d : ℝ) - 2 * (n : ℝ) < α) (hM : 0 < M)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable (Ω.domRestrict g))
    (hg_nonneg : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_le : ∀ x ∈ Ω, g x ≤ M * Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ α) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      TauCeti.IsAlexandrovDirichletSolution Ω
        ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))) 0 u ∧
      ∀ u', TauCeti.IsAlexandrovDirichletSolution Ω
          ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))) 0 u' →
        Set.EqOn u' u (closure Ω) :=
  theorem_B_part2 hd hΩ hΓ hΩΓ hα hM hg_meas hg_nonneg hg_le

/-- **Theorem B.** Let `Ω ⊆ ℝⁿ` be a bounded convex domain contained in an affine
convex cone `Γ` whose `d`-dimensional ridge `L` (`0 ≤ d < n`) contains `x₀ ∈ ∂Ω`:
1. If `α > 2d - n`, `M > 0`, and `u ∈ C(closure Ω)` is convex, vanishes on
   `∂Ω`, and satisfies either `det D²u ≤ M dist(·, L)^α` or (`u < 0` and `det D²u ≤ M (-u)^α`) in
   `Ω`, then `u` has finite slope at `x₀`.
2. If `α > 2d - 2n`, `M > 0`, and `g : Ω → ℝ≥0` is measurable with
   `0 ≤ g(x) ≤ M dist(x, L)^α` on `Ω`, then the Dirichlet problem `det D²u = g` in `Ω`,
   `u|_{∂Ω} = 0` admits a unique Aleksandrov Dirichlet solution `u ∈ C(closure Ω)`. -/
theorem theorem_B {n d : ℕ} (hd : d < n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀Ω : x₀ ∈ frontier Ω) (hx₀L : x₀ ∈ L) :
    (∀ {α M : ℝ}, 2 * (d : ℝ) - (n : ℝ) < α → 0 < M →
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) →
        Set.EqOn u 0 (frontier Ω) →
        (TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
            (volume.restrict Ω).withDensity
              (fun x ↦ ENNReal.ofReal (M * Metric.infDist x (L : Set _) ^ α)) ∨
          ((∀ x ∈ Ω, u x < 0) ∧
            TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
              (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (M * (-u x) ^ α)))) →
        HasFiniteSlope Ω u x₀) ∧
    (∀ {α M : ℝ}, 2 * (d : ℝ) - 2 * (n : ℝ) < α → 0 < M →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, Measurable (Ω.domRestrict g) →
        (∀ x ∈ Ω, 0 ≤ g x) →
        (∀ x ∈ Ω, g x ≤ M * Metric.infDist x (L : Set _) ^ α) →
        ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
          TauCeti.IsAlexandrovDirichletSolution Ω
            ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))) 0 u ∧
          ∀ u', TauCeti.IsAlexandrovDirichletSolution Ω
              ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))) 0 u' →
            Set.EqOn u' u (closure Ω)) :=
  ⟨fun {_ _} hα hM {_} hu huc hu0 hMA ↦
      theorem_B_part1 hd hΩ hΓ hΩΓ hx₀Ω hx₀L hα hM hu huc hu0 hMA,
   fun {_ _} hα hM {_} hg_meas hg_nn hg_le ↦
      theorem_B_part2_restrict hd hΩ hΓ hΩΓ hα hM hg_meas hg_nn hg_le⟩

/-- **Corollary C(1) (`\label{cor_C}` part (1)).** Under the combined hypotheses of Theorems A and
B (`Ω ⊆ Γ`, `L` the `d`-dimensional ridge of `Γ`, `F = ∂Ω ∩ L` a `d`-dimensional flat boundary
piece):
* There exists a convex `u ∈ C(closure Ω)` with `u|_{∂Ω} = 0` and `det D²u ≍ dist(·, L)^α` in `Ω`
  if and only if `α > 2d - 2n`.
* Any such `u` has finite slope on `F` if and only if `α > 2d - n`. -/
theorem corollary_C_part1 {n d : ℕ} (hd : d < n)
    {Ω F Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    (hF : IsFlatBoundaryPiece Ω F L d) (α : ℝ) :
    ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧ Set.EqOn u 0 (frontier Ω) ∧
        MongeAmpereAsymp Ω u (fun x ↦ Metric.infDist x (L : Set _) ^ α)) ↔
      2 * (d : ℝ) - 2 * (n : ℝ) < α) ∧
    (∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → Set.EqOn u 0 (frontier Ω) →
      MongeAmpereAsymp Ω u (fun x ↦ Metric.infDist x (L : Set _) ^ α) →
      (HasFiniteSlopeOn Ω F u ↔ 2 * (d : ℝ) - (n : ℝ) < α)) := by
  obtain ⟨hΩdom, _⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, _⟩ := isConvexDomain_iff.1 hΩdom
  obtain ⟨_, _, hFeq, ⟨x₀, hx₀rel⟩⟩ := isFlatBoundaryPiece_iff.1 hF
  have hx₀F : x₀ ∈ F := relInterior_subset F L hx₀rel
  have hx₀fr : x₀ ∈ frontier Ω := (hFeq ▸ hx₀F).1
  have hx₀L : x₀ ∈ L := (hFeq ▸ hx₀F).2
  constructor
  · constructor
    · rintro ⟨u, hu_conv, hu_cont, _, hMA⟩
      obtain ⟨c, hc, _, _, hMA_lo, _⟩ := mongeAmpereAsymp_iff.1 hMA
      by_contra hle
      push Not at hle
      exact theorem_A_part2 hd hΩ hF hle hc ⟨u, hu_conv, hu_cont, hMA_lo⟩
    · intro hα
      have hg_meas : Measurable (Ω.domRestrict fun x : EuclideanSpace ℝ (Fin n) ↦
          Metric.infDist x (L : Set _) ^ α) :=
        (measurable_infDist.pow_const α).comp measurable_subtype_coe
      obtain ⟨u, hsol, _⟩ := theorem_B_part2 hd hΩ hΓ hΩΓ hα zero_lt_one hg_meas
        (fun _ _ ↦ Real.rpow_nonneg Metric.infDist_nonneg α)
        (fun _ _ ↦ by rw [one_mul])
      obtain ⟨hu_cl, hu_cont, hu0, _⟩ := TauCeti.isAlexandrovDirichletSolution_iff.1 hsol
      exact ⟨u, hu_cl.subset subset_closure hΩc, hu_cont, hu0,
        mongeAmpereAsymp_of_isAlexandrovDirichletSolution hΩo hsol⟩
  · intro u hu_conv hu_cont hu0 hMA
    obtain ⟨c, hc, C, hC, hMA_lo, hMA_hi⟩ := mongeAmpereAsymp_iff.1 hMA
    have huF : Set.EqOn u 0 F := hu0.mono (hFeq ▸ Set.inter_subset_left)
    constructor
    · intro hfin
      by_contra hle
      push Not at hle
      exact (theorem_A_part1 hd hΩ hF hle hc hu_conv hu_cont huF (Or.inl hMA_lo)).2 hfin
    · intro hα
      have hslope_x₀ : HasFiniteSlope Ω u x₀ :=
        theorem_B_part1 hd hΩ hΓ hΩΓ hx₀fr hx₀L hα hC hu_conv hu_cont hu0 (Or.inl hMA_hi)
      exact (hasFiniteSlopeOn_iff_exists_relInterior hF hu_cont huF).1 ⟨x₀, hx₀rel, hslope_x₀⟩

/-- **Corollary C(2) (`\label{cor_C}` part `\label{item_corC2}`).** Under the combined hypotheses of
Theorems A and B, if `u ∈ C(closure Ω)` is a nonzero convex function vanishing on `∂Ω` and
satisfying `det D²u ≍ (-u)^α` in `Ω`, then `u` has finite slope on `F` if and only if
`α > 2d - n` (equivalently `d < (n + α) / 2`). -/
theorem corollary_C_part2 {n d : ℕ} (hd : d < n)
    {Ω F Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    (hF : IsFlatBoundaryPiece Ω F L d) {α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_conv : ConvexOn ℝ Ω u)
    (hu_cont : ContinuousOn u (closure Ω)) (hu0 : Set.EqOn u 0 (frontier Ω))
    (hu_ne : ∃ y ∈ Ω, u y ≠ 0)
    (hMA : MongeAmpereAsymp Ω u (fun x ↦ (-u x) ^ α)) :
    HasFiniteSlopeOn Ω F u ↔ 2 * (d : ℝ) - (n : ℝ) < α := by
  have hn : 0 < n := Nat.zero_lt_of_lt hd
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h; simp at this⟩⟩
  have hu_neg : ∀ x ∈ Ω, u x < 0 :=
    neg_of_convexOn_eqOn_zero_frontier_of_ne_zero hΩ hu_conv hu_cont hu0 hu_ne
  obtain ⟨_, _, hFeq, ⟨x₀, hx₀rel⟩⟩ := isFlatBoundaryPiece_iff.1 hF
  have hx₀F : x₀ ∈ F := relInterior_subset F L hx₀rel
  have hx₀fr : x₀ ∈ frontier Ω := (hFeq ▸ hx₀F).1
  have hx₀L : x₀ ∈ L := (hFeq ▸ hx₀F).2
  obtain ⟨c, hc, C, hC, hMA_lo, hMA_hi⟩ := mongeAmpereAsymp_iff.1 hMA
  have huF : Set.EqOn u 0 F := hu0.mono (hFeq ▸ Set.inter_subset_left)
  constructor
  · intro hfin
    by_contra hle
    push Not at hle
    exact (theorem_A_part1 hd hΩ hF hle hc hu_conv hu_cont huF
      (Or.inr (Or.inr ⟨hu_neg, hMA_lo⟩))).2 hfin
  · intro hα
    have hslope_x₀ : HasFiniteSlope Ω u x₀ :=
      theorem_B_part1 hd hΩ hΓ hΩΓ hx₀fr hx₀L hα hC hu_conv hu_cont hu0
        (Or.inr ⟨hu_neg, hMA_hi⟩)
    exact (hasFiniteSlopeOn_iff_exists_relInterior hF hu_cont huF).1 ⟨x₀, hx₀rel, hslope_x₀⟩

/-- **Corollary C (`\label{cor_C}`, combined).** -/
theorem corollary_C {n d : ℕ} (hd : d < n)
    {Ω F Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    (hF : IsFlatBoundaryPiece Ω F L d) :
    (∀ α : ℝ,
      ((∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧ Set.EqOn u 0 (frontier Ω) ∧
          MongeAmpereAsymp Ω u (fun x ↦ Metric.infDist x (L : Set _) ^ α)) ↔
        2 * (d : ℝ) - 2 * (n : ℝ) < α) ∧
      (∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → Set.EqOn u 0 (frontier Ω) →
        MongeAmpereAsymp Ω u (fun x ↦ Metric.infDist x (L : Set _) ^ α) →
        (HasFiniteSlopeOn Ω F u ↔ 2 * (d : ℝ) - (n : ℝ) < α))) ∧
    (∀ (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → Set.EqOn u 0 (frontier Ω) →
      (∃ y ∈ Ω, u y ≠ 0) → MongeAmpereAsymp Ω u (fun x ↦ (-u x) ^ α) →
      (HasFiniteSlopeOn Ω F u ↔ 2 * (d : ℝ) - (n : ℝ) < α)) :=
  ⟨fun α ↦ corollary_C_part1 hd hΩ hΓ hΩΓ hF α,
   fun _ _ hu_conv hu_cont hu0 hu_ne hMA ↦
     corollary_C_part2 hd hΩ hΓ hΩΓ hF hu_conv hu_cont hu0 hu_ne hMA⟩

/-- **Motivating Question & Answer on bounded convex polytopes (Section 1.1).** Let
`P = ⋂ i, {x | c i < ⟪ν i, x⟫_ℝ}` be a bounded open convex polytope in `ℝⁿ`, and let
`F = ∂P ∩ L` be a `d`-dimensional face (`0 ≤ d < n`) cut out by a finite subset `J` of active facet
hyperplanes (`(L : Set _) = ⋂ i ∈ J, {x | ⟪ν i, x⟫_ℝ = c i}`). Then any nonzero convex
`u ∈ C(closure P)` vanishing on `∂P` with `det D²u ≍ (-u)^α` in `P` has finite slope on `F` if and
only if `d < (n + α) / 2`. -/
theorem polytope_face_hasFiniteSlopeOn_iff {n d : ℕ} (hd : d < n)
    {ι : Type*} {ν : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    {P F : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ P)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {J : Finset ι}
    (hP_eq : P = ⋂ i : ι, {x : EuclideanSpace ℝ (Fin n) | c i < ⟪ν i, x⟫_ℝ})
    (hP : IsBoundedConvexDomain P)
    (hF : IsFlatBoundaryPiece P F L d)
    (hL_eq : (L : Set (EuclideanSpace ℝ (Fin n))) = ⋂ i ∈ J, {x | ⟪ν i, x⟫_ℝ = c i})
    {α : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ P u) (hu_cont : ContinuousOn u (closure P))
    (hu0 : Set.EqOn u 0 (frontier P)) (hu_ne : ∃ y ∈ P, u y ≠ 0)
    (hMA : MongeAmpereAsymp P u (fun x ↦ (-u x) ^ α)) :
    HasFiniteSlopeOn P F u ↔ (d : ℝ) < ((n : ℝ) + α) / 2 := by
  let Γ : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i ∈ J, {x | c i ≤ ⟪ν i, x⟫_ℝ}
  have hPΓ : P ⊆ Γ := fun x hx ↦ by
    rw [hP_eq, Set.mem_iInter] at hx
    simp only [Γ, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i _
    exact (hx i).le
  obtain ⟨hPdom, _⟩ := isBoundedConvexDomain_iff.1 hP
  obtain ⟨hPo, _, hPne⟩ := isConvexDomain_iff.1 hPdom
  obtain ⟨hLne, hdim, _, _⟩ := isFlatBoundaryPiece_iff.1 hF
  obtain ⟨x₀, hx₀L⟩ := hLne
  have hx₀_eq : ∀ i ∈ J, ⟪ν i, x₀⟫_ℝ = c i := by
    have hx₀' : x₀ ∈ (L : Set (EuclideanSpace ℝ (Fin n))) := hx₀L
    rw [hL_eq] at hx₀'
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hx₀'
  have hshift_eq : (-x₀) +ᵥ Γ = ⋂ i ∈ J, {v : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪ν i, v⟫_ℝ} := by
    ext v
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, Γ, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine forall₂_congr fun i hi ↦ ?_
    rw [inner_add_right, hx₀_eq i hi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hcone : IsConvexCone ((-x₀) +ᵥ Γ) := by
    rw [isConvexCone_iff, hshift_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine isClosed_biInter fun i _ ↦ ?_
      exact isClosed_Ici.preimage (innerSL ℝ (ν i)).continuous
    · refine convex_iInter fun i ↦ convex_iInter fun _ ↦ fun v hv w hw a b ha hb _ ↦ ?_
      simp only [Set.mem_ofPred_eq] at hv hw ⊢
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_nonneg (mul_nonneg ha hv) (mul_nonneg hb hw)
    · obtain ⟨p, hp⟩ := hPne
      refine ⟨(-x₀) +ᵥ p, ?_⟩
      have hopen : IsOpen ((-x₀) +ᵥ P) := hPo.vadd (-x₀)
      have hsub : (-x₀) +ᵥ P ⊆ ⋂ i ∈ J, {v | 0 ≤ ⟪ν i, v⟫_ℝ} := by
        rw [← hshift_eq]; exact Set.vadd_set_mono hPΓ
      exact interior_maximal hsub hopen ⟨p, hp, rfl⟩
    · intro v hv t ht
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hv ⊢
      intro i hi
      rw [real_inner_smul_right]
      exact mul_nonneg ht.le (hv i hi)
  have hridge : coneRidge ((-x₀) +ᵥ Γ) = (L.direction : Set (EuclideanSpace ℝ (Fin n))) := by
    ext v
    rw [mem_coneRidge_iff, hshift_eq, SetLike.mem_coe,
      ← AffineSubspace.vadd_mem_iff_mem_direction _ hx₀L, vadd_eq_add]
    change (v ∈ ⋂ i ∈ J, {w | 0 ≤ ⟪ν i, w⟫_ℝ} ∧ -v ∈ ⋂ i ∈ J, {w | 0 ≤ ⟪ν i, w⟫_ℝ}) ↔
      v + x₀ ∈ (L : Set (EuclideanSpace ℝ (Fin n)))
    rw [hL_eq]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, inner_neg_right, inner_add_right]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      have h0 : ⟪ν i, v⟫_ℝ = 0 := le_antisymm (by linarith [h2 i hi]) (h1 i hi)
      rw [h0, zero_add, hx₀_eq i hi]
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · linarith [h i hi, hx₀_eq i hi]
      · linarith [h i hi, hx₀_eq i hi]
  have hΓ : IsAffineConvexCone Γ L d :=
    isAffineConvexCone_iff.2 ⟨⟨x₀, hx₀L⟩, hdim, x₀, hx₀L, hcone, hridge⟩
  rw [corollary_C_part2 hd hP hΓ hPΓ hF hu_conv hu_cont hu0 hu_ne hMA]
  constructor <;> intro h <;> linarith

end HeadlineTheorems

/-! ### 3. Intended-Domain Joint-Satisfiability Witnesses on `(0, 1)³` (`n = 3, d = 1`) -/

section IntendedDomainWitnesses

/-- The open unit cube `Ω = (0, 1)³ ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def unitCube3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1}

lemma unitCube3_def :
    unitCube3 = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  rw [unitCube3]

@[simp]
lemma mem_unitCube3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitCube3 ↔ ∀ i : Fin 3, 0 < x i ∧ x i < 1 := by
  rw [unitCube3_def]; rfl

/-- Membership in `unitCube3` is decidable (via `mem_unitCube3_iff`). -/
scoped instance instDecidablePredMemUnitCube3 : DecidablePred (· ∈ unitCube3) :=
  fun _ ↦ decidable_of_iff _ mem_unitCube3_iff.symm

open scoped Papers.arxiv_2610_12165

/-- The `1`-dimensional affine coordinate axis `L = ℝ · e₀ ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def edgeLine3 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' 0 (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0, 0]})

lemma edgeLine3_def :
    edgeLine3 =
      AffineSubspace.mk' 0 (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0, 0]}) := by
  rw [edgeLine3]

@[simp]
lemma mem_edgeLine3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ edgeLine3 ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [edgeLine3_def, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [h1]
    · simp [h2]

/-- The `1`-dimensional flat boundary edge `F = ∂(0, 1)³ ∩ L = [0, 1] × {0} × {0}`. -/
def edgePiece3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  frontier unitCube3 ∩ (edgeLine3 : Set (EuclideanSpace ℝ (Fin 3)))

lemma edgePiece3_def :
    edgePiece3 = frontier unitCube3 ∩ (edgeLine3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [edgePiece3]

/-- The exterior wedge cone `Γ = {x ∈ ℝ³ | x₁ ≥ 0 ∧ x₂ ≥ 0}` with `1`-dimensional ridge
`edgeLine3`. -/
def wedgeCone3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 1 ∧ 0 ≤ x 2}

lemma wedgeCone3_def :
    wedgeCone3 = {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 1 ∧ 0 ≤ x 2} := by
  rw [wedgeCone3]

@[simp]
lemma mem_wedgeCone3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ wedgeCone3 ↔ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  rw [wedgeCone3_def]; rfl

/-- `unitCube3 = (0, 1)³` is a bounded convex domain in `ℝ³`. -/
theorem isBoundedConvexDomain_unitCube3 : IsBoundedConvexDomain unitCube3 := by
  have hΩ_eq : unitCube3 =
      ⋂ i : Fin 3, (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [mem_unitCube3_iff]
  refine isBoundedConvexDomain_iff.2 ⟨isConvexDomain_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hΩ_eq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  · rw [hΩ_eq]
    exact convex_iInter fun i ↦
      (convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj i).toLinearMap
  · refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2], mem_unitCube3_iff.2 fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt 3, fun x hx ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hterm : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ 1 := fun i ↦ by
      have hxi := mem_unitCube3_iff.1 hx i
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [hxi.1, hxi.2]
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by norm_num)

/-- `unitCube3` is contained in the exterior wedge cone `wedgeCone3`. -/
theorem unitCube3_subset_wedgeCone3 : unitCube3 ⊆ wedgeCone3 := fun _ hx ↦
  mem_wedgeCone3_iff.2 ⟨(mem_unitCube3_iff.1 hx 1).1.le, (mem_unitCube3_iff.1 hx 2).1.le⟩

/-- `wedgeCone3` is an affine convex cone in `ℝ³` with `1`-dimensional ridge `edgeLine3`. -/
theorem isAffineConvexCone_wedgeCone3 : IsAffineConvexCone wedgeCone3 edgeLine3 1 := by
  have h0L : (0 : EuclideanSpace ℝ (Fin 3)) ∈ edgeLine3 := by simp
  have he0_ne : (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
    norm_num at this
  have hdim : Module.finrank ℝ edgeLine3.direction = 1 := by
    rw [edgeLine3_def, AffineSubspace.direction_mk']
    exact finrank_span_singleton he0_ne
  have hcone : IsConvexCone wedgeCone3 := by
    rw [isConvexCone_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hEq : wedgeCone3 =
          ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ⁻¹' Set.Ici 0) ∩
            ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ⁻¹' Set.Ici 0) := by
        ext x; simp [mem_wedgeCone3_iff]
      rw [hEq]
      exact (isClosed_Ici.preimage (EuclideanSpace.proj 1).continuous).inter
        (isClosed_Ici.preimage (EuclideanSpace.proj 2).continuous)
    · intro x hx y hy a b ha hb _
      obtain ⟨hx1, hx2⟩ := mem_wedgeCone3_iff.1 hx
      obtain ⟨hy1, hy2⟩ := mem_wedgeCone3_iff.1 hy
      refine mem_wedgeCone3_iff.2 ⟨?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
    · obtain ⟨hΩo, _, hΩne⟩ :=
        isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 isBoundedConvexDomain_unitCube3).1
      obtain ⟨p, hp⟩ := hΩne
      exact ⟨p, interior_maximal unitCube3_subset_wedgeCone3 hΩo hp⟩
    · intro x hx t ht
      obtain ⟨hx1, hx2⟩ := mem_wedgeCone3_iff.1 hx
      refine mem_wedgeCone3_iff.2 ⟨?_, ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]; positivity
      · simp only [PiLp.smul_apply, smul_eq_mul]; positivity
  have hridge : coneRidge wedgeCone3 = (edgeLine3.direction : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x
    rw [mem_coneRidge_iff, mem_wedgeCone3_iff, mem_wedgeCone3_iff, SetLike.mem_coe,
      ← AffineSubspace.vadd_mem_iff_mem_direction _ h0L, vadd_eq_add, add_zero, mem_edgeLine3_iff]
    simp only [PiLp.neg_apply, Left.nonneg_neg_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨le_antisymm h3 h1, le_antisymm h4 h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1.ge, h2.ge⟩, ⟨h1.le, h2.le⟩⟩⟩
  refine isAffineConvexCone_iff.2 ⟨⟨0, h0L⟩, hdim, 0, h0L, ?_, ?_⟩
  · rw [neg_zero, zero_vadd]; exact hcone
  · rw [neg_zero, zero_vadd]; exact hridge

private lemma mem_closure_unitCube3_of_Icc {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1) : x ∈ closure unitCube3 := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
  let seq : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
    (1 - (1 : ℝ) / ((k : ℝ) + 2)) • x + ((1 : ℝ) / ((k : ℝ) + 2)) • c
  have ht_pos : ∀ k : ℕ, 0 < (1 : ℝ) / ((k : ℝ) + 2) := fun k ↦ by positivity
  have ht_lt1 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) < 1 := fun k ↦ by
    rw [div_lt_one (by positivity)]; linarith
  have hmem : ∀ k : ℕ, seq k ∈ unitCube3 := fun k ↦ mem_unitCube3_iff.2 fun i ↦ by
    have hci : c i = 1 / 2 := by fin_cases i <;> rfl
    have hxi := hx i
    have ht0 := ht_pos k
    have ht1 := ht_lt1 k
    change 0 < (1 - 1 / ((k : ℝ) + 2)) * x i + 1 / ((k : ℝ) + 2) * c i ∧
      (1 - 1 / ((k : ℝ) + 2)) * x i + 1 / ((k : ℝ) + 2) * c i < 1
    rw [hci]
    constructor <;> nlinarith
  have htend_t : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto seq atTop (𝓝 x) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_t).smul_const x
    have h2 := htend_t.smul_const c
    simpa [seq] using h1.add h2
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- `edgePiece3 = [0, 1] × {0} × {0}` is a `1`-dimensional flat boundary piece of `unitCube3`. -/
theorem isFlatBoundaryPiece_edgePiece3 : IsFlatBoundaryPiece unitCube3 edgePiece3 edgeLine3 1 := by
  have h0L : (0 : EuclideanSpace ℝ (Fin 3)) ∈ edgeLine3 := by simp
  have hdim : Module.finrank ℝ edgeLine3.direction = 1 :=
    (isAffineConvexCone_iff.1 isAffineConvexCone_wedgeCone3).2.1
  have hΩo : IsOpen unitCube3 :=
    (isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 isBoundedConvexDomain_unitCube3).1).1
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 0]
  have hp₀L : p₀ ∈ edgeLine3 := mem_edgeLine3_iff.2 ⟨rfl, rfl⟩
  have hp₀_fr : p₀ ∈ frontier unitCube3 := by
    rw [hΩo.frontier_eq]
    refine ⟨mem_closure_unitCube3_of_Icc fun i ↦ by fin_cases i <;> norm_num [p₀], fun hmem ↦ ?_⟩
    have h1 := (mem_unitCube3_iff.1 hmem 1).1
    simp [p₀] at h1
  have hp₀_rel : p₀ ∈ relInterior edgePiece3 edgeLine3 := by
    refine mem_relInterior_iff.2 ⟨⟨hp₀_fr, hp₀L⟩, hp₀L, 1 / 4, by norm_num, fun y ⟨hyB, hyL⟩ ↦ ?_⟩
    obtain ⟨hy1, hy2⟩ := mem_edgeLine3_iff.1 hyL
    have hdist0 : |y 0 - 1 / 2| < 1 / 4 := by
      have hle : ‖y 0 - p₀ 0‖ ≤ ‖y - p₀‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - p₀) 0
      rw [Metric.mem_ball, dist_eq_norm] at hyB
      have hp0 : p₀ 0 = 1 / 2 := rfl
      rw [hp0, Real.norm_eq_abs] at hle
      exact hle.trans_lt hyB
    have hy0_Icc : 0 ≤ y 0 ∧ y 0 ≤ 1 := by
      rw [abs_lt] at hdist0; constructor <;> linarith
    refine ⟨?_, hyL⟩
    rw [hΩo.frontier_eq]
    refine ⟨mem_closure_unitCube3_of_Icc fun i ↦ ?_, fun hmem ↦ ?_⟩
    · fin_cases i
      · exact hy0_Icc
      · simp [hy1]
      · simp [hy2]
    · have h1 := (mem_unitCube3_iff.1 hmem 1).1
      linarith
  exact isFlatBoundaryPiece_iff.2 ⟨⟨0, h0L⟩, hdim, edgePiece3_def, ⟨p₀, hp₀_rel⟩⟩

/-- **Intended-domain joint-satisfiability witness for Theorem A(1) at the critical threshold
`α = 2d - n = -1` (`n = 3, d = 1`).** On `unitCube3 = (0, 1)³` with edge `edgePiece3`, there
exists an actual Aleksandrov Dirichlet solution `u ∈ C(closure unitCube3)` to
`det D²u = dist(·, edgeLine3)^(-1)`, `u|_{∂unitCube3} = 0`, satisfying all hypotheses of
`theorem_A_part1` jointly and having infinite slope on `edgePiece3`. -/
theorem witness_unitCube3_theoremA_part1_critical :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      TauCeti.IsAlexandrovDirichletSolution unitCube3
        ((volume.restrict unitCube3).withDensity
          (fun x ↦ ENNReal.ofReal (Metric.infDist x (edgeLine3 : Set _) ^ (-1 : ℝ)))) 0 u ∧
      (∀ x₀ ∈ relInterior edgePiece3 edgeLine3, HasInfiniteSlope unitCube3 u x₀) ∧
      ¬ HasFiniteSlopeOn unitCube3 edgePiece3 u := by
  have hΩ := isBoundedConvexDomain_unitCube3
  have hΓ := isAffineConvexCone_wedgeCone3
  have hF := isFlatBoundaryPiece_edgePiece3
  have hΩo : IsOpen unitCube3 := (isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 hΩ).1).1
  have hΩc : Convex ℝ unitCube3 := (isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 hΩ).1).2.1
  have hα_ex : 2 * ((1 : ℕ) : ℝ) - 2 * ((3 : ℕ) : ℝ) < (-1 : ℝ) := by norm_num
  have hα_inf : (-1 : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) := by norm_num
  have hg_meas : Measurable (unitCube3.domRestrict fun x : EuclideanSpace ℝ (Fin 3) ↦
      Metric.infDist x (edgeLine3 : Set _) ^ (-1 : ℝ)) :=
    (measurable_infDist.pow_const (-1 : ℝ)).comp measurable_subtype_coe
  obtain ⟨u, hsol, _⟩ := theorem_B_part2 (n := 3) (d := 1) (by decide) hΩ hΓ
    unitCube3_subset_wedgeCone3 hα_ex zero_lt_one hg_meas
    (fun _ _ ↦ Real.rpow_nonneg Metric.infDist_nonneg (-1 : ℝ))
    (fun _ _ ↦ by rw [one_mul])
  obtain ⟨hu_cl, hu_cont, hu0, hMA⟩ := TauCeti.isAlexandrovDirichletSolution_iff.1 hsol
  rw [restrict_withDensity hΩo.measurableSet, Measure.restrict_restrict_of_subset Subset.rfl] at hMA
  have huF : Set.EqOn u 0 edgePiece3 := hu0.mono (edgePiece3_def ▸ Set.inter_subset_left)
  have hinf := theorem_A_part1 (n := 3) (d := 1) (by decide) hΩ hF hα_inf zero_lt_one
    (hu_cl.subset subset_closure hΩc) hu_cont huF (Or.inl (by simpa [one_mul] using hMA.ge))
  exact ⟨u, hsol, hinf.1, hinf.2⟩

/-- **Intended-domain joint-satisfiability witness for Theorem A(2) at the critical threshold
`α = 2d - 2n = -4` (`n = 3, d = 1`).** -/
theorem witness_unitCube3_theoremA_part2_critical :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      ConvexOn ℝ unitCube3 u ∧ ContinuousOn u (closure unitCube3) ∧
      (volume.restrict unitCube3).withDensity
        (fun x ↦ ENNReal.ofReal (Metric.infDist x (edgeLine3 : Set _) ^ (-4 : ℝ))) ≤
      TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ unitCube3 then (u x : EReal) else ⊤) := by
  simpa [one_mul] using theorem_A_part2 (n := 3) (d := 1) (by decide)
    isBoundedConvexDomain_unitCube3 isFlatBoundaryPiece_edgePiece3
    (α := -4) (M := 1) (by norm_num) zero_lt_one

/-- **Intended-domain joint-satisfiability witness for Theorem B(1)–(2) and Corollary C(1)–(2)
at `α = 0 > 2d - n = -1` (`n = 3, d = 1`).** On `unitCube3 = (0, 1)³`, the unique Aleksandrov
Dirichlet solution `u` to `det D²u = 1`, `u|_{∂unitCube3} = 0` is strictly negative on `unitCube3`,
satisfies both `MongeAmpereAsymp unitCube3 u (fun _ ↦ 1)` and
`MongeAmpereAsymp unitCube3 u (fun x ↦ (-u x) ^ (0 : ℝ))`, and has finite slope on `edgePiece3`. -/
theorem witness_unitCube3_corollaryC_finiteSlope_and_negU :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      TauCeti.IsAlexandrovDirichletSolution unitCube3 (volume.restrict unitCube3) 0 u ∧
      (∀ x ∈ unitCube3, u x < 0) ∧
      MongeAmpereAsymp unitCube3 u (fun x ↦ Metric.infDist x (edgeLine3 : Set _) ^ (0 : ℝ)) ∧
      MongeAmpereAsymp unitCube3 u (fun x ↦ (-u x) ^ (0 : ℝ)) ∧
      HasFiniteSlopeOn unitCube3 edgePiece3 u := by
  have hΩ := isBoundedConvexDomain_unitCube3
  have hΓ := isAffineConvexCone_wedgeCone3
  have hF := isFlatBoundaryPiece_edgePiece3
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 hΩ).1
  have hα_ex : 2 * ((1 : ℕ) : ℝ) - 2 * ((3 : ℕ) : ℝ) < (0 : ℝ) := by norm_num
  have hα_fin : 2 * ((1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) < (0 : ℝ) := by norm_num
  obtain ⟨u, hsol_w, _⟩ := theorem_B_part2 (n := 3) (d := 1) (by decide) hΩ hΓ
    unitCube3_subset_wedgeCone3 hα_ex zero_lt_one measurable_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ by simp)
  have hwith : (volume.restrict unitCube3).withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) =
      volume.restrict unitCube3 := by simp
  have hsol : TauCeti.IsAlexandrovDirichletSolution unitCube3 (volume.restrict unitCube3) 0 u := by
    simpa [hwith] using hsol_w
  obtain ⟨hu_cl, hu_cont, hu0, hMA⟩ := TauCeti.isAlexandrovDirichletSolution_iff.1 hsol
  have hu_conv : ConvexOn ℝ unitCube3 u := hu_cl.subset subset_closure hΩc
  have hu_ne : ∃ y ∈ unitCube3, u y ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hMA0 : TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (fun x ↦ if x ∈ unitCube3 then (u x : EReal) else ⊤) = 0 := by
      rw [show (fun x ↦ if x ∈ unitCube3 then (u x : EReal) else ⊤) =
          fun x ↦ if x ∈ unitCube3 then ((0 : ℝ) : EReal) else ⊤ from
        funext fun x ↦ by split_ifs with hx <;> [simp [hzero x hx]; rfl],
        TauCeti.mongeAmpereMeasure_ite_const volume 0]
    rw [hMA0, Measure.restrict_restrict_of_subset Subset.rfl] at hMA
    have hvol := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 3)) ↦ μ unitCube3) hMA.symm
    rw [Measure.restrict_apply hΩo.measurableSet, Set.inter_self] at hvol
    exact (hΩo.measure_pos volume hΩne).ne' hvol
  have hu_neg : ∀ x ∈ unitCube3, u x < 0 :=
    neg_of_convexOn_eqOn_zero_frontier_of_ne_zero hΩ hu_conv hu_cont hu0 hu_ne
  have hMA_asymp_dist :
      MongeAmpereAsymp unitCube3 u (fun x ↦ Metric.infDist x (edgeLine3 : Set _) ^ (0 : ℝ)) := by
    simpa only [Real.rpow_zero] using
      mongeAmpereAsymp_of_isAlexandrovDirichletSolution hΩo hsol_w
  have hMA_asymp_negU : MongeAmpereAsymp unitCube3 u (fun x ↦ (-u x) ^ (0 : ℝ)) := by
    simpa only [Real.rpow_zero] using
      mongeAmpereAsymp_of_isAlexandrovDirichletSolution hΩo hsol_w
  have hfin : HasFiniteSlopeOn unitCube3 edgePiece3 u :=
    (corollary_C_part2 (n := 3) (d := 1) (by decide) hΩ hΓ unitCube3_subset_wedgeCone3 hF
      hu_conv hu_cont hu0 hu_ne hMA_asymp_negU).2 hα_fin
  exact ⟨u, hsol, hu_neg, hMA_asymp_dist, hMA_asymp_negU, hfin⟩

end IntendedDomainWitnesses

end Papers.arxiv_2610_12165
end
