module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.ContinuousTuring
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SchemeAnalysis
public import Papers.arxiv_2606_23211.SplittingSchemes
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Papers.arxiv_2606_23211.BenchmarkThresholds
import Papers.arxiv_2606_23211.HomogeneousThresholds
import Papers.arxiv_2606_23211.JuryAsymptotics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.NhdsWithin
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# `IE-S` Parameter-Plane Algebraic Diagnostics and Region Maps

Parameter-only algebraic diagnostics for the `IE-S` splitting family (`arXiv:2606.23211`,
Section `\ref{subsec:IE_algebraic_diagnostics}`), together with the Example 1 motivating IMEX
spectral-radius witness and small-`h_t` asymptotic
recovery of the continuous Turing region:

* Mode-independent `IE-S` instability criterion `\eqref{eq:IE_alg_criterion_72}` (`ieAlgCriterion`),
  algebraic parameter-plane region `\eqref{eq:D_alg_IE_maps_section7}` (`gmIEAlgTuringRegion`),
  five-colour classification (Table `\ref{tab:colour_convention}`), Tables
  `\ref{tab:IE_algebraic_example1}`–`\ref{tab:IE_algebraic_example2}`, and small-`h_t` asymptotic
  recovery of the continuous Turing region.

## Main declarations

* `ieAlgCriterion`, `ieAlgCriterion_iff_hasDiscreteTuringInstability`.
* `gmModel`, `gmContTuringRegion`, `gmIEAlgTuringRegion`,
  `mem_gmIEAlgTuringRegion_iff_discreteTuring`.
* `RegionColour`, `classifyRegionColour`, `gmIERegionColour`.
* `tab_IE_algebraic_example1`, `tab_IE_algebraic_example2`,
  `exampleOne_imex_spectral_radius_witness`.
* `eventually_isStableOnMode_reactionJacobian`,
  `ieAlgCriterion_eventually_of_hasContinuousTuring`,
  `not_ieAlgCriterion_eventually_of_turingCoeff_lt`,
  `gmIERegionColour_eventually_green`, `gmIERegionColour_eventually_grey`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{subsec:motivating_imex_spurious}` (`\max_\mu \rho(\mu) \approx 1.04 > 1`) and
  `\label{subsec:IE_algebraic_diagnostics}` (`\eqref{eq:IE_alg_criterion_72}`,
  `\eqref{eq:D_alg_IE_maps_section7}`, Table `\ref{tab:colour_convention}`,
  Tables `\ref{tab:IE_algebraic_example1}`–`\ref{tab:IE_algebraic_example2}`,
  `\label{subsubsec:IE_region_maps}`–`\label{subsubsec:IE_region_maps_htdependence}`).

## Formalization Notes

None for the `IE-S` algebraic criteria and Tables
`\ref{tab:IE_algebraic_example1}`–`\ref{tab:IE_algebraic_example2}` (see `BenchmarkThresholds` and
`README.md#formalization-notes` for the Example 1 `EV` homogeneous threshold table entry).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix
open scoped ENNReal NNReal Topology

/-! ### 1. `IE-S` Algebraic Diagnostics, Parameter-Plane Maps & Tables `7.2` -/

/-- Mode-independent algebraic criterion `\eqref{eq:IE_alg_criterion_72}` for `IE-S` Turing
instability: positive time step with kinetic stability, nondegenerate implicit reaction
denominators, homogeneous-mode stability, and `B_{σ_i} < 0 ∧ Δ_{σ_i} > 0` for `i = 1` (`σ = -1`)
or `i = 2` (`σ = +1`). -/
def ieAlgCriterion (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : Prop :=
  (0 < h_t ∧ IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
      (s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0) ∧
      (s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) ∧
      IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) ∧
    ((iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧
        0 < iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) ∨
      (iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧
        0 < iePolyDelta s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ))

/-- Definitional unfolding of `ieAlgCriterion`. -/
theorem ieAlgCriterion_def (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    ieAlgCriterion s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      ((0 < h_t ∧ IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
          (s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0) ∧
          (s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) ∧
          IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) ∧
        ((iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧
            0 < iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) ∨
          (iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧
            0 < iePolyDelta s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ))) := rfl

@[simp, grind =] theorem ieAlgCriterion_iff {s : ReactionScheme} {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} :
    ieAlgCriterion s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      (0 < h_t ∧ IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
          (s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0) ∧
          (s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) ∧
          IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)) ∧
        ((iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧
            0 < iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) ∨
          (iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧
            0 < iePolyDelta s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ)) := Iff.rfl

/-- Equivalence between `ieAlgCriterion` and `HasDiscreteTuringInstability` for any `IE-S`
scheme under kinetic stability and implicit-step nondegeneracy (`h_t > 0`, `Dᵤ, Dᵥ > 0`). -/
theorem ieAlgCriterion_iff_hasDiscreteTuringInstability (s : ReactionScheme)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hh : 0 < h_t) (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ)
    (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hsf : s.reactionClass = .se → 1 - h_t * fᵤ ≠ 0)
    (hsg : s.reactionClass = .ase → 1 - h_t * gᵥ ≠ 0) :
    ieAlgCriterion s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ↔
      HasDiscreteTuringInstability (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) := by
  rw [ieAlgCriterion_iff, hasDiscreteTuringInstability_ie_iff s hh hDu hDv]
  constructor
  · rintro ⟨⟨_, _, _, _, hstab⟩, hquad⟩; exact ⟨hstab, hquad⟩
  · rintro ⟨hstab, hquad⟩; exact ⟨⟨hh, hkin, hsf, hsg, hstab⟩, hquad⟩

/-- Gierer–Meinhardt model constructor parametrized by `(a, b) ∈ ℝ × ℝ` with fixed
`(Dᵤ, Dᵥ, γ, c)`. -/
def gmModel (Dᵤ Dᵥ γ c : ℝ) (ab : ℝ × ℝ) : GiererMeinhardt := ⟨Dᵤ, Dᵥ, γ, ab.1, ab.2, c⟩

theorem gmModel_def (Dᵤ Dᵥ γ c : ℝ) (ab : ℝ × ℝ) :
    gmModel Dᵤ Dᵥ γ c ab = ⟨Dᵤ, Dᵥ, γ, ab.1, ab.2, c⟩ := rfl

/-- Continuous Turing region `\mathcal C` in the `(a, b)` Gierer–Meinhardt parameter plane. -/
def gmContTuringRegion (Dᵤ Dᵥ γ c : ℝ) : Set (ℝ × ℝ) :=
  {ab | let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab);
    HasContinuousTuring Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)}

/-- Definitional unfolding of `gmContTuringRegion`. -/
theorem gmContTuringRegion_def (Dᵤ Dᵥ γ c : ℝ) :
    gmContTuringRegion Dᵤ Dᵥ γ c =
      {ab | let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab);
        HasContinuousTuring Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)} := rfl

@[simp, grind =] theorem mem_gmContTuringRegion_iff {Dᵤ Dᵥ γ c : ℝ} {ab : ℝ × ℝ} :
    ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c ↔
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      HasContinuousTuring Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) := Iff.rfl

/-- Algebraic fully discrete Turing region `\mathcal D_{alg}^{IE-S}(h_t)`
(`\eqref{eq:D_alg_IE_maps_section7}`) in the `(a, b)` parameter plane. -/
def gmIEAlgTuringRegion (s : ReactionScheme) (Dᵤ Dᵥ γ c h_t : ℝ) : Set (ℝ × ℝ) :=
  {ab | let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab);
    ieAlgCriterion s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)}

/-- Definitional unfolding of `gmIEAlgTuringRegion`. -/
theorem gmIEAlgTuringRegion_def (s : ReactionScheme) (Dᵤ Dᵥ γ c h_t : ℝ) :
    gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t =
      {ab | let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab);
        ieAlgCriterion s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1)} := rfl

@[simp, grind =] theorem mem_gmIEAlgTuringRegion_iff {s : ReactionScheme} {Dᵤ Dᵥ γ c h_t : ℝ}
    {ab : ℝ × ℝ} :
    ab ∈ gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t ↔
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      ieAlgCriterion s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0) (J 1 1) := Iff.rfl

/-- Parameter-plane characterization of `gmIEAlgTuringRegion` as genuine discrete Turing
instability when `0 < h_t`, `0 < Dᵤ`, `0 < Dᵥ`, kinetic stability, and implicit-pole
nondegeneracy hold. -/
theorem mem_gmIEAlgTuringRegion_iff_discreteTuring (s : ReactionScheme) {Dᵤ Dᵥ γ c h_t : ℝ}
    (hh : 0 < h_t) (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (ab : ℝ × ℝ)
    (hkin : let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1))
    (hsf : let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0)
    (hsg : let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0) :
    ab ∈ gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t ↔
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      HasDiscreteTuringInstability (modalAmpMatrix .ie s h_t Dᵤ Dᵥ (J 0 0) (J 0 1) (J 1 0)
        (J 1 1)) :=
  ieAlgCriterion_iff_hasDiscreteTuringInstability s hh hDu hDv hkin hsf hsg

/-- Five-colour classification from Table `\ref{tab:colour_convention}`. -/
inductive RegionColour : Type
  | green : RegionColour
  | orange : RegionColour
  | blue : RegionColour
  | grey : RegionColour
  | white : RegionColour
  deriving DecidableEq, Repr

/-- Parameter-plane region colour assignment matching Table `\ref{tab:colour_convention}`. -/
def classifyRegionColour (admissible contTuring discTuring : Prop) : RegionColour :=
  by classical exact
    if ¬ admissible then .white
    else if contTuring ∧ discTuring then .green
    else if ¬ contTuring ∧ discTuring then .orange
    else if contTuring ∧ ¬ discTuring then .blue
    else .grey

/-- Definitional unfolding of `classifyRegionColour`. -/
theorem classifyRegionColour_def (admissible contTuring discTuring : Prop) :
    classifyRegionColour admissible contTuring discTuring =
      by classical exact
        if ¬ admissible then .white
        else if contTuring ∧ discTuring then .green
        else if ¬ contTuring ∧ discTuring then .orange
        else if contTuring ∧ ¬ discTuring then .blue
        else .grey := rfl

theorem classifyRegionColour_eq_white_iff (adm cont disc : Prop) :
    classifyRegionColour adm cont disc = .white ↔ ¬ adm := by
  classical rw [classifyRegionColour_def]; split_ifs <;> simp_all

theorem classifyRegionColour_eq_green_iff (adm cont disc : Prop) :
    classifyRegionColour adm cont disc = .green ↔ adm ∧ cont ∧ disc := by
  classical rw [classifyRegionColour_def]; split_ifs <;> simp_all

theorem classifyRegionColour_eq_orange_iff (adm cont disc : Prop) :
    classifyRegionColour adm cont disc = .orange ↔ adm ∧ ¬ cont ∧ disc := by
  classical rw [classifyRegionColour_def]; split_ifs <;> simp_all

theorem classifyRegionColour_eq_blue_iff (adm cont disc : Prop) :
    classifyRegionColour adm cont disc = .blue ↔ adm ∧ cont ∧ ¬ disc := by
  classical rw [classifyRegionColour_def]; split_ifs <;> simp_all

theorem classifyRegionColour_eq_grey_iff (adm cont disc : Prop) :
    classifyRegionColour adm cont disc = .grey ↔ adm ∧ ¬ cont ∧ ¬ disc := by
  classical rw [classifyRegionColour_def]; split_ifs <;> simp_all

/-- Region-map colour assigned to `(a, b)` for `IE-S` at fixed `(Dᵤ, Dᵥ, γ, c, h_t)`. -/
def gmIERegionColour (s : ReactionScheme) (Dᵤ Dᵥ γ c h_t : ℝ) (ab : ℝ × ℝ) : RegionColour :=
  let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
  classifyRegionColour
    (0 < h_t ∧ IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      (s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0) ∧
      (s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0) ∧
      IsStableOnMode (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)))
    (ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c)
    (ab ∈ gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t)

/-- Definitional unfolding of `gmIERegionColour`. -/
theorem gmIERegionColour_def (s : ReactionScheme) (Dᵤ Dᵥ γ c h_t : ℝ) (ab : ℝ × ℝ) :
    gmIERegionColour s Dᵤ Dᵥ γ c h_t ab =
      let J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
      classifyRegionColour
        (0 < h_t ∧ IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
          (s.reactionClass = .se → 1 - h_t * J 0 0 ≠ 0) ∧
          (s.reactionClass = .ase → 1 - h_t * J 1 1 ≠ 0) ∧
          IsStableOnMode (reactionJacobian s h_t (J 0 0) (J 0 1) (J 1 0) (J 1 1)))
        (ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c)
        (ab ∈ gmIEAlgTuringRegion s Dᵤ Dᵥ γ c h_t) := rfl

/-- Table `\ref{tab:IE_algebraic_example1}` verification at `h_t = 0.67` for Example 1: `IE-EE`
exhibits a spurious `J₂`-driven instability (`.orange`, disappearing at `h_t = 0.1`), `IE-SE/PE`
correctly preserves non-Turing stability (`.grey`), and `ASE/APE`/`EV` are homogeneously
inadmissible (`.white`). -/
theorem tab_IE_algebraic_example1 :
    let p := exampleOneGM
    let J := gmReactionJacobian p
    let fᵤ := J 0 0; let fᵥ := J 0 1; let gᵤ := J 1 0; let gᵥ := J 1 1
    let h_t : ℝ := 67 / 100
    let ab : ℝ × ℝ := (p.a, p.b)
    (|iePolyB .ee (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 19214 / 1000| < 1 / 1000 ∧
      |iePolyDelta .ee (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 311141 / 1000| < 1 / 1000 ∧
      |iePolyB .ee 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - (-1794 / 1000)| < 1 / 1000 ∧
      |iePolyDelta .ee 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 1682 / 1000| < 1 / 1000 ∧
      ieAlgCriterion .ee h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ ∧
      HasDiscreteTuringInstability (modalAmpMatrix .ie .ee h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ) ∧
      gmIERegionColour .ee p.Du p.Dv p.gamma p.c h_t ab = .orange) ∧
    (|iePolyB .se (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 6358 / 1000| < 1 / 1000 ∧
      |iePolyDelta .se (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 22865 / 1000| < 1 / 1000 ∧
      |iePolyB .se 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 11062 / 1000| < 1 / 1000 ∧
      |iePolyDelta .se 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 96902 / 1000| < 1 / 1000 ∧
      ¬ ieAlgCriterion .se h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ ∧
      ¬ HasDiscreteTuringInstability (modalAmpMatrix .ie .se h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ HasDiscreteTuringInstability (modalAmpMatrix .ie .pe h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ) ∧
      gmIERegionColour .se p.Du p.Dv p.gamma p.c h_t ab = .grey ∧
      gmIERegionColour .pe p.Du p.Dv p.gamma p.c h_t ab = .grey) ∧
    (gmIERegionColour .ee p.Du p.Dv p.gamma p.c (1 / 10) ab = .grey ∧
      gmIERegionColour .ase p.Du p.Dv p.gamma p.c h_t ab = .white ∧
      gmIERegionColour .evse p.Du p.Dv p.gamma p.c h_t ab = .white) := by
  dsimp only
  have hmod : gmModel exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma exampleOneGM.c
      (exampleOneGM.a, exampleOneGM.b) = exampleOneGM := rfl
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  have hkin : IsKineticStable (gmReactionJacobian exampleOneGM 0 0)
      (gmReactionJacobian exampleOneGM 0 1) (gmReactionJacobian exampleOneGM 1 0)
      (gmReactionJacobian exampleOneGM 1 1) :=
    exampleOne_continuous_turing_stable_witness.1
  have hncont : ¬ HasContinuousTuring exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) :=
    exampleOne_continuous_turing_stable_witness.2.2.2.2.1
  have hstab := tab_hom_thresholds_exampleOne.2.2.2.2.2
  have h_ee_b1 : |iePolyB .ee (-1) (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) -
      19214 / 1000| < 1 / 1000 := by
    rw [iePolyB_ee_neg, h00, h11, exampleOneGM_Du, exampleOneGM_Dv]; norm_num
  have h_ee_d1 : |iePolyDelta .ee (-1) (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) -
      311141 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_ee_neg, h00, h01, h10, h11, exampleOneGM_Du, exampleOneGM_Dv]; norm_num
  have h_ee_b2 : |iePolyB .ee 1 (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) -
      (-1794 / 1000)| < 1 / 1000 := by
    rw [iePolyB_ee_pos, h00, h11, exampleOneGM_Du, exampleOneGM_Dv]; norm_num
  have h_ee_d2 : |iePolyDelta .ee 1 (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) -
      1682 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_ee_pos, h00, h01, h10, h11, exampleOneGM_Du, exampleOneGM_Dv]; norm_num
  have h_ee_alg : ieAlgCriterion .ee (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) := by
    refine ⟨⟨by norm_num, hkin, by simp, by simp, hstab.1⟩, Or.inr ⟨?_, ?_⟩⟩
    · rw [abs_lt] at h_ee_b2; linarith
    · rw [abs_lt] at h_ee_d2; linarith
  have h_ee_disc : HasDiscreteTuringInstability (modalAmpMatrix .ie .ee (67 / 100)
      exampleOneGM.Du exampleOneGM.Dv (gmReactionJacobian exampleOneGM 0 0)
      (gmReactionJacobian exampleOneGM 0 1) (gmReactionJacobian exampleOneGM 1 0)
      (gmReactionJacobian exampleOneGM 1 1)) :=
    (ieAlgCriterion_iff_hasDiscreteTuringInstability .ee (by norm_num) (by simp)
      (by simp) hkin (by simp) (by simp)).mp h_ee_alg
  have h_ee_col : gmIERegionColour .ee exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma
      exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .orange := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_orange_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    exact ⟨⟨by norm_num, hkin, by simp, by simp, hstab.1⟩, hncont, h_ee_alg⟩
  have h_se_b1 : |iePolyB .se (-1) (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) -
      6358 / 1000| < 1 / 1000 := by
    rw [iePolyB_se_neg .se (Or.inl rfl) (by rw [h00]; norm_num), h00, h01, h10, h11,
      exampleOneGM_Du, exampleOneGM_Dv]
    norm_num
  have h_se_d1 : |iePolyDelta .se (-1) (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) -
      22865 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_se_neg .se (Or.inl rfl) (by rw [h00]; norm_num), h00, h01, h10, h11,
      exampleOneGM_Du, exampleOneGM_Dv]
    norm_num
  have h_se_b2 : |iePolyB .se 1 (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) -
      11062 / 1000| < 1 / 1000 := by
    rw [iePolyB_se_pos .se (Or.inl rfl) (by rw [h00]; norm_num), h00, h01, h10, h11,
      exampleOneGM_Du, exampleOneGM_Dv]
    norm_num
  have h_se_d2 : |iePolyDelta .se 1 (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) -
      96902 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_se_pos .se (Or.inl rfl) (by rw [h00]; norm_num), h00, h01, h10, h11,
      exampleOneGM_Du, exampleOneGM_Dv]
    norm_num
  have h_se_nalg : ¬ ieAlgCriterion .se (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) := by
    rw [ieAlgCriterion_iff]
    rintro ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · rw [abs_lt] at h_se_b1; linarith
    · rw [abs_lt] at h_se_b2; linarith
  have h_se_ndisc : ¬ HasDiscreteTuringInstability (modalAmpMatrix .ie .se (67 / 100)
      exampleOneGM.Du exampleOneGM.Dv (gmReactionJacobian exampleOneGM 0 0)
      (gmReactionJacobian exampleOneGM 0 1) (gmReactionJacobian exampleOneGM 1 0)
      (gmReactionJacobian exampleOneGM 1 1)) := by
    rw [← ieAlgCriterion_iff_hasDiscreteTuringInstability .se (by norm_num) (by simp) (by simp)
      hkin (fun _ ↦ by rw [h00]; norm_num) (by simp)]
    exact h_se_nalg
  have h_pe_nalg : ¬ ieAlgCriterion .pe (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) := by
    rw [ieAlgCriterion_iff, iePolyB_def, iePolyB_def, iePolyDelta_def, iePolyDelta_def,
      iePolyB_def, iePolyB_def, iePolyC_def, iePolyC_def, reactionJacobian_pe_eq]
    exact h_se_nalg
  have h_pe_ndisc : ¬ HasDiscreteTuringInstability (modalAmpMatrix .ie .pe (67 / 100)
      exampleOneGM.Du exampleOneGM.Dv (gmReactionJacobian exampleOneGM 0 0)
      (gmReactionJacobian exampleOneGM 0 1) (gmReactionJacobian exampleOneGM 1 0)
      (gmReactionJacobian exampleOneGM 1 1)) := by
    rw [← ieAlgCriterion_iff_hasDiscreteTuringInstability .pe (by norm_num) (by simp) (by simp)
      hkin (fun _ ↦ by rw [h00]; norm_num) (by simp)]
    exact h_pe_nalg
  have h_se_col : gmIERegionColour .se exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma
      exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .grey := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_grey_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    exact ⟨⟨by norm_num, hkin, fun _ ↦ by rw [h00]; norm_num, by simp, hstab.2.1⟩, hncont,
      h_se_nalg⟩
  have h_pe_col : gmIERegionColour .pe exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma
      exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .grey := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_grey_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    exact ⟨⟨by norm_num, hkin, fun _ ↦ by rw [h00]; norm_num, by simp, hstab.2.2.1⟩, hncont,
      h_pe_nalg⟩
  have h_ee_small_stab : IsStableOnMode (reactionJacobian .ee (1 / 10)
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1)) := by
    rw [homThresholdEE_iff hkin (by norm_num)]
    have hbd := tab_hom_thresholds_exampleOne.1
    rw [abs_lt] at hbd; linarith
  have h_ee_small_nalg : ¬ ieAlgCriterion .ee (1 / 10) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) := by
    rw [ieAlgCriterion_iff, iePolyB_ee_neg, iePolyB_ee_pos, h00, h11, exampleOneGM_Du,
      exampleOneGM_Dv]
    rintro ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · norm_num at h1
    · norm_num at h2
  have h_ee_small_col : gmIERegionColour .ee exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma
      exampleOneGM.c (1 / 10) (exampleOneGM.a, exampleOneGM.b) = .grey := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_grey_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    exact ⟨⟨by norm_num, hkin, by simp, by simp, h_ee_small_stab⟩, hncont, h_ee_small_nalg⟩
  have h_ase_w : gmIERegionColour .ase exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma
      exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .white := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_white_iff, hmod]
    exact fun h ↦ hstab.2.2.2.1 h.2.2.2.2
  have h_evse_w : gmIERegionColour .evse exampleOneGM.Du exampleOneGM.Dv exampleOneGM.gamma
      exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .white := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_white_iff, hmod]
    exact fun h ↦ hstab.2.2.2.2.2.1 h.2.2.2.2
  exact ⟨⟨h_ee_b1, h_ee_d1, h_ee_b2, h_ee_d2, h_ee_alg, h_ee_disc, h_ee_col⟩,
    ⟨h_se_b1, h_se_d1, h_se_b2, h_se_d2, h_se_nalg, h_se_ndisc, h_pe_ndisc, h_se_col, h_pe_col⟩,
    ⟨h_ee_small_col, h_ase_w, h_evse_w⟩⟩

/-- Table `\ref{tab:IE_algebraic_example2}` verification at `h_t = 1/20` for Example 2 across all
five `IE-S` classes: `IE-EE`, `IE-SE/PE`, and `IE-EVSE/EVPE` detect the continuous Turing
instability via `J₁` (`.green`), whereas `IE-ASE/APE` and `IE-EVASE/EVAPE` fail the violation
criterion and spuriously stabilize the continuous Turing regime (`.blue`). -/
theorem tab_IE_algebraic_example2 :
    let p := exampleTwoGM
    let J := gmReactionJacobian p
    let fᵤ := J 0 0; let fᵥ := J 0 1; let gᵤ := J 1 0; let gᵥ := J 1 1
    let h_t : ℝ := 1 / 20
    let ab : ℝ × ℝ := (p.a, p.b)
    (|iePolyB .ee (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - (-945 / 1000)| < 1 / 1000 ∧
      |iePolyDelta .ee (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 694 / 1000| < 1 / 1000 ∧
      |iePolyB .ee 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 17045 / 1000| < 1 / 1000 ∧
      |iePolyDelta .ee 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 285155 / 1000| < 1 / 1000 ∧
      gmIERegionColour .ee p.Du p.Dv p.gamma p.c h_t ab = .green) ∧
    (|iePolyB .se (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - (-1069 / 1000)| < 1 / 1000 ∧
      |iePolyDelta .se (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 915 / 1000| < 1 / 1000 ∧
      |iePolyB .se 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 17169 / 1000| < 1 / 1000 ∧
      |iePolyDelta .se 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 289971 / 1000| < 1 / 1000 ∧
      gmIERegionColour .se p.Du p.Dv p.gamma p.c h_t ab = .green) ∧
    (|iePolyB .evse (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - (-936 / 1000)| < 1 / 1000 ∧
      |iePolyDelta .evse (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 676 / 1000| < 1 / 1000 ∧
      |iePolyB .evse 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 17036 / 1000| < 1 / 1000 ∧
      |iePolyDelta .evse 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 285433 / 1000| < 1 / 1000 ∧
      gmIERegionColour .evse p.Du p.Dv p.gamma p.c h_t ab = .green) ∧
    (|iePolyB .ase (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 36 / 1000| < 1 / 1000 ∧
      |iePolyDelta .ase (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - (-132 / 1000)| < 1 / 1000 ∧
      |iePolyB .ase 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 16064 / 1000| < 1 / 1000 ∧
      |iePolyDelta .ase 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 252579 / 1000| < 1 / 1000 ∧
      gmIERegionColour .ase p.Du p.Dv p.gamma p.c h_t ab = .blue ∧
      ¬ HasDiscreteTuringInstability (modalAmpMatrix .ie .ase h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ)) ∧
    (|iePolyB .evase (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 540 / 1000| < 1 / 1000 ∧
      |iePolyDelta .evase (-1) h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 91 / 1000| < 1 / 1000 ∧
      |iePolyB .evase 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 15560 / 1000| < 1 / 1000 ∧
      |iePolyDelta .evase 1 h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ - 237325 / 1000| < 1 / 1000 ∧
      gmIERegionColour .evase p.Du p.Dv p.gamma p.c h_t ab = .blue ∧
      ¬ HasDiscreteTuringInstability (modalAmpMatrix .ie .evase h_t p.Du p.Dv fᵤ fᵥ gᵤ gᵥ)) := by
  dsimp only
  have hmod : gmModel exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma exampleTwoGM.c
      (exampleTwoGM.a, exampleTwoGM.b) = exampleTwoGM := rfl
  obtain ⟨h00, h01, h10, h11⟩ := exampleTwoGM_jacobian_entries
  have hkin : IsKineticStable (gmReactionJacobian exampleTwoGM 0 0)
      (gmReactionJacobian exampleTwoGM 0 1) (gmReactionJacobian exampleTwoGM 1 0)
      (gmReactionJacobian exampleTwoGM 1 1) :=
    exampleTwo_continuous_turing_unstable_witness.1
  have hcont : HasContinuousTuring exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) :=
    exampleTwo_continuous_turing_unstable_witness.2.2.1
  have hstab := tab_hom_thresholds_exampleTwo.2.2.2.2
  have hsf : 1 - (1 / 20 : ℝ) * gmReactionJacobian exampleTwoGM 0 0 ≠ 0 := by rw [h00]; norm_num
  have hsg : 1 - (1 / 20 : ℝ) * gmReactionJacobian exampleTwoGM 1 1 ≠ 0 := by rw [h11]; norm_num
  have hee1 : |iePolyB .ee (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      (-945 / 1000)| < 1 / 1000 := by
    rw [iePolyB_ee_neg, h00, h11, exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hee2 : |iePolyDelta .ee (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      694 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_ee_neg, h00, h01, h10, h11, exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hee3 : |iePolyB .ee 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      17045 / 1000| < 1 / 1000 := by
    rw [iePolyB_ee_pos, h00, h11, exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hee4 : |iePolyDelta .ee 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      285155 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_ee_pos, h00, h01, h10, h11, exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hee_col : gmIERegionColour .ee exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma
      exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .green := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_green_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    rw [abs_lt] at hee1 hee2
    exact ⟨⟨by norm_num, hkin, by simp, by simp, hstab .ee⟩, hcont,
      ⟨⟨by norm_num, hkin, by simp, by simp, hstab .ee⟩, Or.inl ⟨by linarith, by linarith⟩⟩⟩
  have hse1 : |iePolyB .se (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      (-1069 / 1000)| < 1 / 1000 := by
    rw [iePolyB_se_neg .se (Or.inl rfl) hsf, h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hse2 : |iePolyDelta .se (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      915 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_se_neg .se (Or.inl rfl) hsf, h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hse3 : |iePolyB .se 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      17169 / 1000| < 1 / 1000 := by
    rw [iePolyB_se_pos .se (Or.inl rfl) hsf, h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hse4 : |iePolyDelta .se 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      289971 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_se_pos .se (Or.inl rfl) hsf, h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hse_col : gmIERegionColour .se exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma
      exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .green := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_green_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    rw [abs_lt] at hse1 hse2
    exact ⟨⟨by norm_num, hkin, fun _ ↦ hsf, by simp, hstab .se⟩, hcont,
      ⟨⟨by norm_num, hkin, fun _ ↦ hsf, by simp, hstab .se⟩, Or.inl ⟨by linarith, by linarith⟩⟩⟩
  have hevse1 : |iePolyB .evse (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      (-936 / 1000)| < 1 / 1000 := by
    rw [iePolyB_evse_neg .evse (Or.inl rfl), h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hevse2 : |iePolyDelta .evse (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      676 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_evse_neg .evse (Or.inl rfl), h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hevse3 : |iePolyB .evse 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      17036 / 1000| < 1 / 1000 := by
    rw [iePolyB_evse_pos .evse (Or.inl rfl), h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hevse4 : |iePolyDelta .evse 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      285433 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_evse_pos .evse (Or.inl rfl), h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hevse_col : gmIERegionColour .evse exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma
      exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .green := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_green_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    rw [abs_lt] at hevse1 hevse2
    exact ⟨⟨by norm_num, hkin, by simp, by simp, hstab .evse⟩, hcont,
      ⟨⟨by norm_num, hkin, by simp, by simp, hstab .evse⟩, Or.inl ⟨by linarith, by linarith⟩⟩⟩
  have hase1 : |iePolyB .ase (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      36 / 1000| < 1 / 1000 := by
    rw [iePolyB_ase_neg .ase (Or.inl rfl) hsg, h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hase2 : |iePolyDelta .ase (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      (-132 / 1000)| < 1 / 1000 := by
    rw [iePolyDelta_ase_neg .ase (Or.inl rfl) hsg, h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hase3 : |iePolyB .ase 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      16064 / 1000| < 1 / 1000 := by
    rw [iePolyB_ase_pos .ase (Or.inl rfl) hsg, h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hase4 : |iePolyDelta .ase 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      252579 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_ase_pos .ase (Or.inl rfl) hsg, h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hase_nalg : ¬ ieAlgCriterion .ase (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) := by
    rw [ieAlgCriterion_iff]
    rw [abs_lt] at hase1 hase3
    rintro ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩ <;> linarith
  have hase_ndisc : ¬ HasDiscreteTuringInstability (modalAmpMatrix .ie .ase (1 / 20)
      exampleTwoGM.Du exampleTwoGM.Dv (gmReactionJacobian exampleTwoGM 0 0)
      (gmReactionJacobian exampleTwoGM 0 1) (gmReactionJacobian exampleTwoGM 1 0)
      (gmReactionJacobian exampleTwoGM 1 1)) := by
    rw [← ieAlgCriterion_iff_hasDiscreteTuringInstability .ase (by norm_num) (by simp) (by simp)
      hkin (by simp) (fun _ ↦ hsg)]
    exact hase_nalg
  have hase_col : gmIERegionColour .ase exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma
      exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .blue := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_blue_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    exact ⟨⟨by norm_num, hkin, by simp, fun _ ↦ hsg, hstab .ase⟩, hcont, hase_nalg⟩
  have hevase1 : |iePolyB .evase (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      540 / 1000| < 1 / 1000 := by
    rw [iePolyB_evase_neg .evase (Or.inl rfl), h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hevase2 : |iePolyDelta .evase (-1) (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      91 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_evase_neg .evase (Or.inl rfl), h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hevase3 : |iePolyB .evase 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      15560 / 1000| < 1 / 1000 := by
    rw [iePolyB_evase_pos .evase (Or.inl rfl), h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hevase4 : |iePolyDelta .evase 1 (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) -
      237325 / 1000| < 1 / 1000 := by
    rw [iePolyDelta_evase_pos .evase (Or.inl rfl), h00, h01, h10, h11,
      exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hevase_nalg : ¬ ieAlgCriterion .evase (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) := by
    rw [ieAlgCriterion_iff]
    rw [abs_lt] at hevase1 hevase3
    rintro ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩ <;> linarith
  have hevase_ndisc : ¬ HasDiscreteTuringInstability (modalAmpMatrix .ie .evase (1 / 20)
      exampleTwoGM.Du exampleTwoGM.Dv (gmReactionJacobian exampleTwoGM 0 0)
      (gmReactionJacobian exampleTwoGM 0 1) (gmReactionJacobian exampleTwoGM 1 0)
      (gmReactionJacobian exampleTwoGM 1 1)) := by
    rw [← ieAlgCriterion_iff_hasDiscreteTuringInstability .evase (by norm_num) (by simp)
      (by simp) hkin (by simp) (by simp)]
    exact hevase_nalg
  have hevase_col : gmIERegionColour .evase exampleTwoGM.Du exampleTwoGM.Dv exampleTwoGM.gamma
      exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .blue := by
    rw [gmIERegionColour_def, classifyRegionColour_eq_blue_iff, mem_gmContTuringRegion_iff,
      mem_gmIEAlgTuringRegion_iff, hmod]
    exact ⟨⟨by norm_num, hkin, by simp, by simp, hstab .evase⟩, hcont, hevase_nalg⟩
  exact ⟨⟨hee1, hee2, hee3, hee4, hee_col⟩, ⟨hse1, hse2, hse3, hse4, hse_col⟩,
    ⟨hevse1, hevse2, hevse3, hevse4, hevse_col⟩,
    ⟨hase1, hase2, hase3, hase4, hase_col, hase_ndisc⟩,
    ⟨hevase1, hevase2, hevase3, hevase4, hevase_col, hevase_ndisc⟩⟩

/-! ### 2. Example 1 IMEX Spectral Radius Witness -/

private lemma realSpectralRadius_le_of_smul_inv_isSchurStable {G : Matrix (Fin 2) (Fin 2) ℝ}
    {c : ℝ} (hc : 0 < c) (hsch : (c⁻¹ • G).IsSchurStable) : G.realSpectralRadius ≤ c := by
  have hev := Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one.mp hsch
  have hle : spectralRadius ℂ (G.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ) ≤
      ENNReal.ofReal c := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    have hmap : (G.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ) =
        G.map (algebraMap ℝ ℂ) := rfl
    rw [hmap, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
    obtain ⟨v, hv, hmv⟩ := hz
    have hsmul : ((c⁻¹ • G).map (algebraMap ℝ ℂ)) *ᵥ v = (((c⁻¹ : ℝ) : ℂ) * z) • v := by
      have hm : ((c⁻¹ • G).map (algebraMap ℝ ℂ)) =
          ((c⁻¹ : ℝ) : ℂ) • G.map (algebraMap ℝ ℂ) := by
        ext i j; simp
      rw [hm, Matrix.smul_mulVec, hmv, smul_smul]
    have hnorm : ‖((c⁻¹ : ℝ) : ℂ) * z‖ < 1 := hev _ v hv hsmul
    have hnorm' : ‖z‖ ≤ c := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hnorm
      have hmul : c * (c⁻¹ * ‖z‖) < c * 1 := mul_lt_mul_of_pos_left hnorm hc
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, mul_one] at hmul
      exact hmul.le
    calc (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by rw [ofReal_norm, eNorm_eq_nnNorm]
      _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hnorm'
  by_contra hgt
  push Not at hgt
  have hlt : ENNReal.ofReal c < ENNReal.ofReal G.realSpectralRadius :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans hc hgt)).mpr hgt
  rw [Matrix.ofReal_realSpectralRadius_eq] at hlt
  exact not_lt_of_ge hle hlt

private lemma lt_realSpectralRadius_of_smul_inv_juryTwo_neg {G : Matrix (Fin 2) (Fin 2) ℝ}
    {c : ℝ} (hc : 0 < c) (hJ2 : juryTwo (c⁻¹ • G) < 0) : c < G.realSpectralRadius := by
  obtain ⟨r, hr, hroot⟩ := exists_real_lt_neg_one_root_of_juryTwo_neg hJ2
  have hmem1 : (r : ℂ) ∈ spectrum ℂ ((c⁻¹ • G).map (algebraMap ℝ ℂ)) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]; exact hroot
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hmem1
  obtain ⟨v, hv, hmv⟩ := hmem1
  have hmv' : (G.map (algebraMap ℝ ℂ)) *ᵥ v = ((c * r : ℝ) : ℂ) • v := by
    have hm : ((c⁻¹ • G).map (algebraMap ℝ ℂ)) =
        ((c⁻¹ : ℝ) : ℂ) • G.map (algebraMap ℝ ℂ) := by
      ext i j; simp
    rw [hm, Matrix.smul_mulVec] at hmv
    have hcalc : (G.map (algebraMap ℝ ℂ)) *ᵥ v =
        (c : ℂ) • (((c⁻¹ : ℝ) : ℂ) • (G.map (algebraMap ℝ ℂ) *ᵥ v)) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    rw [hcalc, hmv, smul_smul, Complex.ofReal_mul]
  have hmem : ((c * r : ℝ) : ℂ) ∈
      spectrum ℂ (G.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hmv'⟩
  have hle : (‖((c * r : ℝ) : ℂ)‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ (G.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z _ ↦ (‖z‖₊ : ℝ≥0∞)) _ hmem
  have hlt_c : c < ‖((c * r : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc,
      abs_of_neg (by linarith : r < 0)]
    nlinarith
  have hof : ENNReal.ofReal c < ENNReal.ofReal G.realSpectralRadius := by
    rw [Matrix.ofReal_realSpectralRadius_eq]
    calc ENNReal.ofReal c < ENNReal.ofReal ‖((c * r : ℝ) : ℂ)‖ :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_trans hc hlt_c)).mpr hlt_c
      _ = (‖((c * r : ℝ) : ℂ)‖₊ : ℝ≥0∞) := by rw [ofReal_norm, eNorm_eq_nnNorm]
      _ ≤ spectralRadius ℂ (G.map Complex.ofRealHom : Matrix (Fin 2) (Fin 2) ℂ) := hle
  by_contra hle_rad
  push Not at hle_rad
  exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle_rad) hof

/-- Spectral-radius witness for the Example 1 IMEX motivating simulation: at `h_t = 0.67`, the
modal spectral radius at
`μ = 0.131` exceeds `1.038`, stays bounded above by `1.039` across all modes `μ ≥ 0`, and its
supremum lies within `0.002` of `1.04`. -/
theorem exampleOne_imex_spectral_radius_witness :
    let p := exampleOneGM
    let J := gmReactionJacobian p
    let G := modalAmpMatrix .ie .ee (67 / 100) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1)
    1038 / 1000 < (G (131 / 1000)).realSpectralRadius ∧
      (G (131 / 1000)).realSpectralRadius ≤ 1039 / 1000 ∧
      (∀ μ ≥ 0, (G μ).realSpectralRadius ≤ 1039 / 1000) ∧
      |sSup {r : ℝ | ∃ μ ≥ 0, (G μ).realSpectralRadius = r} - 104 / 100| < 2 / 1000 := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  rw [h00, h01, h10, h11, exampleOneGM_Du, exampleOneGM_Dv]
  set G := modalAmpMatrix .ie .ee (67 / 100) 1 12 (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)
  have hG_tr_det : ∀ μ : ℝ,
      (G μ).trace = (1 / (1 + (67 / 100) * 1 * μ)) * (1 + (67 / 100) * (-148 / 43)) +
        (1 / (1 + (67 / 100) * 12 * μ)) * (1 + (67 / 100) * (-3 / 2)) ∧
      (G μ).det = (1 / (1 + (67 / 100) * 1 * μ)) * (1 / (1 + (67 / 100) * 12 * μ)) *
        ((1 + (67 / 100) * (-148 / 43)) * (1 + (67 / 100) * (-3 / 2)) -
          ((67 / 100) * (-72 / 9245)) * ((67 / 100) * (215 / 2))) := by
    intro μ
    constructor
    · dsimp only [G]
      rw [Matrix.trace_fin_two, modalAmpMatrix_apply, modalAmpMatrix_apply]
      simp [diffFactor_ie]
    · dsimp only [G]
      rw [modalAmpMatrix_det, diffFactor_ie, diffFactor_ie, reactionJacobian_ee_det]
      ring
  have hlow : 1038 / 1000 < (G (131 / 1000)).realSpectralRadius := by
    refine lt_realSpectralRadius_of_smul_inv_juryTwo_neg (by norm_num) ?_
    rw [juryTwo_def, Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin, smul_eq_mul]
    obtain ⟨htr, hdet⟩ := hG_tr_det (131 / 1000)
    rw [htr, hdet]
    norm_num
  have hup : ∀ μ ≥ 0, (G μ).realSpectralRadius ≤ 1039 / 1000 := by
    intro μ hμ
    refine realSpectralRadius_le_of_smul_inv_isSchurStable (by norm_num) ?_
    rw [isSchurStable_iff_jury, juryOne_def, juryTwo_def, juryThree_def,
      Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin, smul_eq_mul]
    obtain ⟨htr, hdet⟩ := hG_tr_det μ
    rw [htr, hdet]
    set d1 : ℝ := 1 + (67 / 100) * 1 * μ
    set d2 : ℝ := 1 + (67 / 100) * 12 * μ
    have hd1 : 0 < d1 := by dsimp [d1]; linarith
    have hd2 : 0 < d2 := by dsimp [d2]; linarith
    have hd : 0 < d1 * d2 := mul_pos hd1 hd2
    have hq1 : 0 < 1 - (1039 / 1000 : ℝ)⁻¹ * (1 / d1 * (1 + 67 / 100 * (-148 / 43)) +
        1 / d2 * (1 + 67 / 100 * (-3 / 2))) +
        ((1039 / 1000 : ℝ)⁻¹) ^ 2 * (1 / d1 * (1 / d2) * ((1 + 67 / 100 * (-148 / 43)) *
          (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2)))) := by
      have hid : (1 - (1039 / 1000 : ℝ)⁻¹ * (1 / d1 * (1 + 67 / 100 * (-148 / 43)) +
          1 / d2 * (1 + 67 / 100 * (-3 / 2))) +
          ((1039 / 1000 : ℝ)⁻¹) ^ 2 * (1 / d1 * (1 / d2) * ((1 + 67 / 100 * (-148 / 43)) *
            (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))))) *
          (d1 * d2) =
          d1 * d2 - (1039 / 1000 : ℝ)⁻¹ * (d2 * (1 + 67 / 100 * (-148 / 43)) +
            d1 * (1 + 67 / 100 * (-3 / 2))) +
            ((1039 / 1000 : ℝ)⁻¹) ^ 2 * ((1 + 67 / 100 * (-148 / 43)) *
              (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))) := by
        field_simp [hd1.ne', hd2.ne']
      have hpos_num : 0 < d1 * d2 - (1039 / 1000 : ℝ)⁻¹ * (d2 * (1 + 67 / 100 * (-148 / 43)) +
          d1 * (1 + 67 / 100 * (-3 / 2))) +
          ((1039 / 1000 : ℝ)⁻¹) ^ 2 * ((1 + 67 / 100 * (-148 / 43)) *
            (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))) := by
        dsimp [d1, d2]
        nlinarith [sq_nonneg μ]
      exact pos_of_mul_pos_left (by rw [hid]; exact hpos_num) hd.le
    have hq2 : 0 < 1 + (1039 / 1000 : ℝ)⁻¹ * (1 / d1 * (1 + 67 / 100 * (-148 / 43)) +
        1 / d2 * (1 + 67 / 100 * (-3 / 2))) +
        ((1039 / 1000 : ℝ)⁻¹) ^ 2 * (1 / d1 * (1 / d2) * ((1 + 67 / 100 * (-148 / 43)) *
          (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2)))) := by
      have hid : (1 + (1039 / 1000 : ℝ)⁻¹ * (1 / d1 * (1 + 67 / 100 * (-148 / 43)) +
          1 / d2 * (1 + 67 / 100 * (-3 / 2))) +
          ((1039 / 1000 : ℝ)⁻¹) ^ 2 * (1 / d1 * (1 / d2) * ((1 + 67 / 100 * (-148 / 43)) *
            (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))))) *
          (d1 * d2) =
          d1 * d2 + (1039 / 1000 : ℝ)⁻¹ * (d2 * (1 + 67 / 100 * (-148 / 43)) +
            d1 * (1 + 67 / 100 * (-3 / 2))) +
            ((1039 / 1000 : ℝ)⁻¹) ^ 2 * ((1 + 67 / 100 * (-148 / 43)) *
              (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))) := by
        field_simp [hd1.ne', hd2.ne']
      have hpos_num : 0 < d1 * d2 + (1039 / 1000 : ℝ)⁻¹ * (d2 * (1 + 67 / 100 * (-148 / 43)) +
          d1 * (1 + 67 / 100 * (-3 / 2))) +
          ((1039 / 1000 : ℝ)⁻¹) ^ 2 * ((1 + 67 / 100 * (-148 / 43)) *
            (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))) := by
        dsimp [d1, d2]
        nlinarith [sq_nonneg (μ - 1306 / 10000)]
      exact pos_of_mul_pos_left (by rw [hid]; exact hpos_num) hd.le
    have hq3 : 0 < 1 - ((1039 / 1000 : ℝ)⁻¹) ^ 2 * (1 / d1 * (1 / d2) *
        ((1 + 67 / 100 * (-148 / 43)) * (1 + 67 / 100 * (-3 / 2)) -
          67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2)))) := by
      have hid : (1 - ((1039 / 1000 : ℝ)⁻¹) ^ 2 * (1 / d1 * (1 / d2) *
          ((1 + 67 / 100 * (-148 / 43)) * (1 + 67 / 100 * (-3 / 2)) -
            67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))))) * (d1 * d2) =
          d1 * d2 - ((1039 / 1000 : ℝ)⁻¹) ^ 2 * ((1 + 67 / 100 * (-148 / 43)) *
            (1 + 67 / 100 * (-3 / 2)) - 67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))) := by
        field_simp [hd1.ne', hd2.ne']
      have hpos_num : 0 < d1 * d2 - ((1039 / 1000 : ℝ)⁻¹) ^ 2 *
          ((1 + 67 / 100 * (-148 / 43)) * (1 + 67 / 100 * (-3 / 2)) -
            67 / 100 * (-72 / 9245) * (67 / 100 * (215 / 2))) := by
        dsimp [d1, d2]
        nlinarith [sq_nonneg μ]
      exact pos_of_mul_pos_left (by rw [hid]; exact hpos_num) hd.le
    exact ⟨hq1, hq2, hq3⟩
  set S : Set ℝ := {r : ℝ | ∃ μ ≥ 0, (G μ).realSpectralRadius = r}
  have hne : S.Nonempty := ⟨(G (131 / 1000)).realSpectralRadius, 131 / 1000, by norm_num, rfl⟩
  have hbdd : BddAbove S := ⟨1039 / 1000, by rintro r ⟨μ, hμ, rfl⟩; exact hup μ hμ⟩
  have hsup_ge : 1038 / 1000 < sSup S :=
    lt_of_lt_of_le hlow (le_csSup hbdd ⟨131 / 1000, by norm_num, rfl⟩)
  have hsup_le : sSup S ≤ 1039 / 1000 := csSup_le hne (by rintro r ⟨μ, hμ, rfl⟩; exact hup μ hμ)
  exact ⟨hlow, hup (131 / 1000) (by norm_num), hup, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-! ### 3. Small-`h_t` Asymptotic Recovery of the Continuous Turing Region -/

private lemma eventually_Ioo_nhdsGT {T : ℝ} (hT : 0 < T) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), h_t ∈ Set.Ioo 0 T := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hT] with h hh hpos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos] at hh
  exact ⟨hpos, hh⟩

private lemma eventually_one_sub_mul_ne_zero (a : ℝ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 1 - h_t * a ≠ 0 := by
  have hcont : ContinuousAt (fun h_t : ℝ ↦ 1 - h_t * a) 0 := by fun_prop
  have hev : ∀ᶠ h_t : ℝ in 𝓝 (0 : ℝ), 0 < 1 - h_t * a :=
    hcont.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0 * a))
  exact (hev.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.ne'

/-- Under kinetic stability, the reaction Jacobian `reactionJacobian s h_t ...` is homogeneously
stable for all sufficiently small positive time steps `h_t > 0` across all nine schemes. -/
theorem eventually_isStableOnMode_reactionJacobian (s : ReactionScheme) {fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ) := by
  cases s with
  | ee =>
    filter_upwards [eventually_Ioo_nhdsGT (homThresholdEE_pos hkin.1 hkin.2)] with h_t hh
    exact (homThresholdEE_iff hkin hh.1).mpr hh.2
  | ase =>
    filter_upwards [eventually_Ioo_nhdsGT (homThresholdASE_pos hkin.2),
      eventually_one_sub_mul_ne_zero gᵥ] with h_t hh hsg
    exact (homThresholdASE_iff .ase (Or.inl rfl) hkin hh.1 hsg).mpr hh.2
  | ape =>
    filter_upwards [eventually_Ioo_nhdsGT (homThresholdASE_pos hkin.2),
      eventually_one_sub_mul_ne_zero gᵥ] with h_t hh hsg
    exact (homThresholdASE_iff .ape (Or.inr rfl) hkin hh.1 hsg).mpr hh.2
  | se =>
    filter_upwards [eventually_Ioo_nhdsGT (homThresholdSE_pos hkin.2),
      eventually_one_sub_mul_ne_zero fᵤ] with h_t hh hsf
    exact (homThresholdSE_iff .se (Or.inl rfl) hkin hh.1 hsf).mpr hh.2
  | pe =>
    filter_upwards [eventually_Ioo_nhdsGT (homThresholdSE_pos hkin.2),
      eventually_one_sub_mul_ne_zero fᵤ] with h_t hh hsf
    exact (homThresholdSE_iff .pe (Or.inr rfl) hkin hh.1 hsf).mpr hh.2
  | evse | evpe | evase | evape =>
    have hcont : ContinuousAt
        (fun h_t : ℝ ↦ (fᵤ * gᵥ + fᵥ * gᵤ) * h_t ^ 2 + 2 * (fᵤ + gᵥ) * h_t + 4) 0 := by
      fun_prop
    have hq : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
        0 < (fᵤ * gᵥ + fᵥ * gᵤ) * h_t ^ 2 + 2 * (fᵤ + gᵥ) * h_t + 4 :=
      (hcont.eventually (Ioi_mem_nhds (by norm_num :
        (0 : ℝ) < (fᵤ * gᵥ + fᵥ * gᵤ) * 0 ^ 2 + 2 * (fᵤ + gᵥ) * 0 + 4))).filter_mono
        nhdsWithin_le_nhds
    let T : ℝ := if 0 < fᵤ * gᵥ then -(fᵤ + gᵥ) / (fᵤ * gᵥ) else 1
    have hT : 0 < T := by
      dsimp [T]
      split_ifs with hfg
      · exact div_pos (by linarith [hkin.1]) hfg
      · exact zero_lt_one
    filter_upwards [eventually_Ioo_nhdsGT hT, hq] with h_t hh hq'
    rw [ev_homogeneous_jury_iff_general _ (by simp) hkin hh.1]
    refine ⟨hq', ?_⟩
    by_cases hfg : 0 < fᵤ * gᵥ
    · right; dsimp [T] at hh; simp only [hfg, ↓reduceIte] at hh; exact hh.2
    · exact Or.inl (not_lt.mp hfg)

/-- Whenever `(Dᵤ, Dᵥ > 0)` and the continuous system exhibits Turing instability, every `IE-S`
scheme satisfies `ieAlgCriterion` for all sufficiently small `h_t > 0`. -/
theorem ieAlgCriterion_eventually_of_hasContinuousTuring (s : ReactionScheme)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ)
    (htur : HasContinuousTuring Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), ieAlgCriterion s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  obtain ⟨hkin, μ, hμ, hpoly⟩ := htur
  have hbigO := (Asymptotics.isBigO_iff).mp
    (juryOne_continuous_interpretation .ie s Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ)
  obtain ⟨C, hC⟩ := hbigO
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hC
  have hm_pos : 0 < min δ ((-turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) / (max C 0 + 1)) :=
    lt_min hδpos (div_pos (by linarith) (by linarith [le_max_right C 0]))
  have hJ1 : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
      juryOne (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) < 0 := by
    filter_upwards [eventually_Ioo_nhdsGT hm_pos] with h_t hh
    have hdist : dist h_t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
      exact lt_of_lt_of_le hh.2 (min_le_left _ _)
    have hbd := hδ hdist
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 3)] at hbd
    have hupper := (abs_le.mp hbd).2
    have hlt_poly : C * h_t < -turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ := by
      have hC_le : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
      have hh2 : h_t < (-turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) / (max C 0 + 1) :=
        lt_of_lt_of_le hh.2 (min_le_right _ _)
      have hmul : h_t * (max C 0 + 1) < -turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ :=
        (lt_div_iff₀ (by linarith [le_max_right C 0])).mp hh2
      nlinarith [mul_le_mul_of_nonneg_right hC_le hh.1.le]
    have hsq : 0 < h_t ^ 2 := sq_pos_of_pos hh.1
    have hid : juryOne (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) ≤
        h_t ^ 2 * (turingPoly Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ + C * h_t) := by
      linarith [show C * h_t ^ 3 = h_t ^ 2 * (C * h_t) by ring]
    exact lt_of_le_of_lt hid (mul_neg_of_pos_of_neg hsq (by linarith))
  filter_upwards [eventually_mem_nhdsWithin, eventually_isStableOnMode_reactionJacobian s hkin,
    eventually_one_sub_mul_ne_zero fᵤ, eventually_one_sub_mul_ne_zero gᵥ, hJ1]
    with h_t hh hstab hsf hsg hJ1'
  rw [ieAlgCriterion_iff_hasDiscreteTuringInstability s hh hDu hDv hkin (fun _ ↦ hsf)
    (fun _ ↦ hsg), hasDiscreteTuringInstability_iff_jury, modalAmpMatrix_zero_eq_reactionJacobian]
  exact ⟨(isStableOnMode_iff_jury _).mp hstab, μ, hμ, Or.inl hJ1'⟩

private lemma eventually_iePolyB_pos_one_pos (s : ReactionScheme)
    {Dᵤ Dᵥ : ℝ} (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  let φ : ℝ → ℝ := fun h_t ↦
    Dᵥ * (1 + reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 0 0) +
      Dᵤ * (1 + reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 1 1)
  have hcont : ContinuousAt φ 0 := by
    dsimp only [φ]
    cases s with
    | ee =>
      simp only [reactionJacobian_ee_zero_zero, reactionJacobian_ee_one_one]; fun_prop
    | evse =>
      simp only [reactionJacobian_evse_zero_zero, reactionJacobian_evse_one_one]; fun_prop
    | evpe =>
      simp only [reactionJacobian_evpe_eq, reactionJacobian_evse_zero_zero,
        reactionJacobian_evse_one_one]; fun_prop
    | evase =>
      simp only [reactionJacobian_evase_zero_zero, reactionJacobian_evase_one_one]; fun_prop
    | evape =>
      simp only [reactionJacobian_evape_eq, reactionJacobian_evase_zero_zero,
        reactionJacobian_evase_one_one]; fun_prop
    | ase =>
      simp only [reactionJacobian_ase_zero_zero, reactionJacobian_ase_one_one]
      fun_prop (disch := norm_num)
    | ape =>
      simp only [reactionJacobian_ape_eq, reactionJacobian_ase_zero_zero,
        reactionJacobian_ase_one_one]
      fun_prop (disch := norm_num)
    | se =>
      simp only [reactionJacobian_se_zero_zero, reactionJacobian_se_one_one]
      fun_prop (disch := norm_num)
    | pe =>
      simp only [reactionJacobian_pe_eq, reactionJacobian_se_zero_zero,
        reactionJacobian_se_one_one]
      fun_prop (disch := norm_num)
  have hφ0 : 0 < φ 0 := by
    dsimp [φ]; rw [reactionJacobian_at_zero]; simp; linarith
  have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < φ h_t :=
    (hcont.eventually (Ioi_mem_nhds hφ0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hev] with h_t hh hφ
  have hid : iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ = h_t * φ h_t := by
    rw [iePolyB_def]; dsimp [φ]; ring
  rw [hid]
  exact mul_pos hh hφ

private lemma eventually_iePolyB_neg_one_pos_of_turingCoeff_neg (s : ReactionScheme)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hm : Dᵤ * gᵥ + Dᵥ * fᵤ < 0) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  set m := Dᵤ * gᵥ + Dᵥ * fᵤ
  set δ := fᵤ * gᵥ - fᵥ * gᵤ
  have h_ase : ∀ s' : ReactionScheme, s' = .ase ∨ s' = .ape →
      ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < iePolyB s' (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
    intro s' hs'
    have hcont : ContinuousAt (fun h_t : ℝ ↦ (h_t * Dᵥ * δ - m) / (1 - h_t * gᵥ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < (h_t * Dᵥ * δ - m) / (1 - h_t * gᵥ) :=
      (hcont.eventually (Ioi_mem_nhds (by simp [m]; linarith))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, eventually_one_sub_mul_ne_zero gᵥ, hev]
      with h_t hh hsg hq
    rw [iePolyB_ase_neg s' hs' hsg]
    have hsq : 0 < h_t ^ 2 := sq_pos_of_pos hh
    simpa [div_mul_eq_mul_div, mul_comm (h_t ^ 2)] using mul_pos hsq hq
  have h_se : ∀ s' : ReactionScheme, s' = .se ∨ s' = .pe →
      ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < iePolyB s' (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
    intro s' hs'
    have hcont : ContinuousAt (fun h_t : ℝ ↦ (h_t * Dᵤ * δ - m) / (1 - h_t * fᵤ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < (h_t * Dᵤ * δ - m) / (1 - h_t * fᵤ) :=
      (hcont.eventually (Ioi_mem_nhds (by simp [m]; linarith))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, eventually_one_sub_mul_ne_zero fᵤ, hev]
      with h_t hh hsf hq
    rw [iePolyB_se_neg s' hs' hsf]
    have hsq : 0 < h_t ^ 2 := sq_pos_of_pos hh
    simpa [div_mul_eq_mul_div, mul_comm (h_t ^ 2)] using mul_pos hsq hq
  have h_evse : ∀ s' : ReactionScheme, s' = .evse ∨ s' = .evpe →
      ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < iePolyB s' (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
    intro s' hs'
    have hcont : ContinuousAt (fun h_t : ℝ ↦ -(m + h_t * Dᵤ * fᵥ * gᵤ)) 0 := by fun_prop
    have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < -(m + h_t * Dᵤ * fᵥ * gᵤ) :=
      (hcont.eventually (Ioi_mem_nhds (by simp [m]; linarith))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, hev] with h_t hh hq
    rw [iePolyB_evse_neg s' hs']
    have hsq : 0 < h_t ^ 2 := sq_pos_of_pos hh
    nlinarith
  have h_evase : ∀ s' : ReactionScheme, s' = .evase ∨ s' = .evape →
      ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < iePolyB s' (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
    intro s' hs'
    have hcont : ContinuousAt (fun h_t : ℝ ↦ -(m + h_t * Dᵥ * fᵥ * gᵤ)) 0 := by fun_prop
    have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), 0 < -(m + h_t * Dᵥ * fᵥ * gᵤ) :=
      (hcont.eventually (Ioi_mem_nhds (by simp [m]; linarith))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, hev] with h_t hh hq
    rw [iePolyB_evase_neg s' hs']
    have hsq : 0 < h_t ^ 2 := sq_pos_of_pos hh
    nlinarith
  cases s with
  | ee =>
    filter_upwards [eventually_mem_nhdsWithin] with h_t hh
    rw [iePolyB_ee_neg]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hh)) hm
  | ase => exact h_ase .ase (Or.inl rfl)
  | ape => exact h_ase .ape (Or.inr rfl)
  | se => exact h_se .se (Or.inl rfl)
  | pe => exact h_se .pe (Or.inr rfl)
  | evse => exact h_evse .evse (Or.inl rfl)
  | evpe => exact h_evse .evpe (Or.inr rfl)
  | evase => exact h_evase .evase (Or.inl rfl)
  | evape => exact h_evase .evape (Or.inr rfl)

private lemma eventually_iePolyDelta_neg_one_neg_of_disc_neg (s : ReactionScheme)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hdisc : (Dᵤ * gᵥ + Dᵥ * fᵤ) ^ 2 - 4 * Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ) < 0) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 := by
  set m := Dᵤ * gᵥ + Dᵥ * fᵤ
  set δ := fᵤ * gᵥ - fᵥ * gᵤ
  have h_ase : ∀ s' : ReactionScheme, s' = .ase ∨ s' = .ape →
      ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), iePolyDelta s' (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 := by
    intro s' hs'
    have hcont : ContinuousAt (fun h_t : ℝ ↦
        m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵥ * δ * (Dᵤ * gᵥ - Dᵥ * fᵤ) +
          h_t ^ 2 * Dᵥ ^ 2 * δ ^ 2) 0 := by fun_prop
    have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
        m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵥ * δ * (Dᵤ * gᵥ - Dᵥ * fᵤ) +
          h_t ^ 2 * Dᵥ ^ 2 * δ ^ 2 < 0 :=
      (hcont.eventually (Iio_mem_nhds (by simpa [m, δ] using hdisc))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, eventually_one_sub_mul_ne_zero gᵥ, hev]
      with h_t hh hsg hq
    rw [iePolyDelta_ase_neg s' hs' hsg]
    have hfrac : 0 < h_t ^ 4 / (1 - h_t * gᵥ) ^ 2 :=
      div_pos (pow_pos hh 4) (sq_pos_of_ne_zero hsg)
    exact mul_neg_of_pos_of_neg hfrac hq
  have h_se : ∀ s' : ReactionScheme, s' = .se ∨ s' = .pe →
      ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), iePolyDelta s' (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 := by
    intro s' hs'
    have hcont : ContinuousAt (fun h_t : ℝ ↦
        m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵤ * δ * (Dᵥ * fᵤ - Dᵤ * gᵥ) +
          h_t ^ 2 * Dᵤ ^ 2 * δ ^ 2) 0 := by fun_prop
    have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
        m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵤ * δ * (Dᵥ * fᵤ - Dᵤ * gᵥ) +
          h_t ^ 2 * Dᵤ ^ 2 * δ ^ 2 < 0 :=
      (hcont.eventually (Iio_mem_nhds (by simpa [m, δ] using hdisc))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, eventually_one_sub_mul_ne_zero fᵤ, hev]
      with h_t hh hsf hq
    rw [iePolyDelta_se_neg s' hs' hsf]
    have hfrac : 0 < h_t ^ 4 / (1 - h_t * fᵤ) ^ 2 :=
      div_pos (pow_pos hh 4) (sq_pos_of_ne_zero hsf)
    exact mul_neg_of_pos_of_neg hfrac hq
  have h_evse : ∀ s' : ReactionScheme, s' = .evse ∨ s' = .evpe →
      ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), iePolyDelta s' (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 := by
    intro s' hs'
    have hcont : ContinuousAt (fun h_t : ℝ ↦
        m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵤ * m * fᵥ * gᵤ +
          h_t ^ 2 * Dᵤ ^ 2 * (fᵥ * gᵤ) ^ 2) 0 := by fun_prop
    have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
        m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵤ * m * fᵥ * gᵤ +
          h_t ^ 2 * Dᵤ ^ 2 * (fᵥ * gᵤ) ^ 2 < 0 :=
      (hcont.eventually (Iio_mem_nhds (by simpa [m, δ] using hdisc))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, hev] with h_t hh hq
    rw [iePolyDelta_evse_neg s' hs']
    exact mul_neg_of_pos_of_neg (pow_pos hh 4) hq
  have h_evase : ∀ s' : ReactionScheme, s' = .evase ∨ s' = .evape →
      ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), iePolyDelta s' (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 := by
    intro s' hs'
    have hcont : ContinuousAt (fun h_t : ℝ ↦
        m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵥ * m * fᵥ * gᵤ +
          h_t ^ 2 * Dᵥ ^ 2 * (fᵥ * gᵤ) ^ 2) 0 := by fun_prop
    have hev : ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ),
        m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵥ * m * fᵥ * gᵤ +
          h_t ^ 2 * Dᵥ ^ 2 * (fᵥ * gᵤ) ^ 2 < 0 :=
      (hcont.eventually (Iio_mem_nhds (by simpa [m, δ] using hdisc))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin, hev] with h_t hh hq
    rw [iePolyDelta_evase_neg s' hs']
    exact mul_neg_of_pos_of_neg (pow_pos hh 4) hq
  cases s with
  | ee =>
    filter_upwards [eventually_mem_nhdsWithin] with h_t hh
    rw [iePolyDelta_ee_neg]
    exact mul_neg_of_pos_of_neg (pow_pos hh 4) hdisc
  | ase => exact h_ase .ase (Or.inl rfl)
  | ape => exact h_ase .ape (Or.inr rfl)
  | se => exact h_se .se (Or.inl rfl)
  | pe => exact h_se .pe (Or.inr rfl)
  | evse => exact h_evse .evse (Or.inl rfl)
  | evpe => exact h_evse .evpe (Or.inr rfl)
  | evase => exact h_evase .evase (Or.inl rfl)
  | evape => exact h_evase .evape (Or.inr rfl)

/-- In the strict continuous Turing-stable interior (`Dᵤ gᵥ + Dᵥ fᵤ < 2 √(Dᵤ Dᵥ δ*)` with
`0 < Dᵤ`, `0 < Dᵥ`, and `0 < δ*`), `ieAlgCriterion` fails for all sufficiently small `h_t > 0`
across all nine `IE-S` schemes. -/
theorem not_ieAlgCriterion_eventually_of_turingCoeff_lt (s : ReactionScheme)
    {Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (hδ : 0 < fᵤ * gᵥ - fᵥ * gᵤ)
    (hm : Dᵤ * gᵥ + Dᵥ * fᵤ < 2 * Real.sqrt (Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ))) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), ¬ ieAlgCriterion s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  have hB2 := eventually_iePolyB_pos_one_pos s hDu hDv fᵤ fᵥ gᵤ gᵥ
  by_cases hneg : Dᵤ * gᵥ + Dᵥ * fᵤ < 0
  · filter_upwards [hB2, eventually_iePolyB_neg_one_pos_of_turingCoeff_neg s hneg]
      with h_t hb2 hb1
    rw [ieAlgCriterion_iff]
    rintro ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩ <;> linarith
  · push Not at hneg
    have hsq : (Dᵤ * gᵥ + Dᵥ * fᵤ) ^ 2 < (2 * Real.sqrt (Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ))) ^ 2 :=
      (sq_lt_sq₀ hneg (by positivity)).mpr hm
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hdisc : (Dᵤ * gᵥ + Dᵥ * fᵤ) ^ 2 - 4 * Dᵤ * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ) < 0 := by linarith
    filter_upwards [hB2, eventually_iePolyDelta_neg_one_neg_of_disc_neg s hdisc]
      with h_t hb2 hd1
    rw [ieAlgCriterion_iff]
    rintro ⟨_, ⟨_, h1⟩ | ⟨h2, _⟩⟩ <;> linarith

/-- Every parameter point in the continuous Turing region `gmContTuringRegion` is eventually
classified as `.green` by every `IE-S` scheme as `h_t → 0+`. -/
theorem gmIERegionColour_eventually_green (s : ReactionScheme) {Dᵤ Dᵥ γ c : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) {ab : ℝ × ℝ} (hab : ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), gmIERegionColour s Dᵤ Dᵥ γ c h_t ab = .green := by
  have htur : HasContinuousTuring Dᵤ Dᵥ
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 1)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 0)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1) := hab
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_isStableOnMode_reactionJacobian s htur.1,
    eventually_one_sub_mul_ne_zero (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0),
    eventually_one_sub_mul_ne_zero (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1),
    ieAlgCriterion_eventually_of_hasContinuousTuring s hDu hDv htur]
    with h_t hh hstab hsf hsg halg
  rw [gmIERegionColour_def, classifyRegionColour_eq_green_iff, mem_gmContTuringRegion_iff,
    mem_gmIEAlgTuringRegion_iff]
  exact ⟨⟨hh, htur.1, fun _ ↦ hsf, fun _ ↦ hsg, hstab⟩, htur, halg⟩

/-- Every kinetically stable parameter point strictly inside the continuous non-Turing regime
(`gmTuringBoundaryResidual < 0`) is eventually classified as `.grey` by every `IE-S` scheme as
`h_t → 0+`. -/
theorem gmIERegionColour_eventually_grey (s : ReactionScheme) {Dᵤ Dᵥ γ c : ℝ}
    (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) {ab : ℝ × ℝ}
    (hkin : IsKineticStable
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 0)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 0 1)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 0)
      (gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab) 1 1))
    (hres : gmTuringBoundaryResidual (gmModel Dᵤ Dᵥ γ c ab) < 0) :
    ∀ᶠ h_t : ℝ in 𝓝[>] (0 : ℝ), gmIERegionColour s Dᵤ Dᵥ γ c h_t ab = .grey := by
  set J := gmReactionJacobian (gmModel Dᵤ Dᵥ γ c ab)
  have hm : Dᵤ * J 1 1 + Dᵥ * J 0 0 <
      2 * Real.sqrt (Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0)) := by
    rw [gmTuringBoundaryResidual_def, gmTuringCoeff_def, Matrix.det_fin_two] at hres
    change Dᵤ * J 1 1 + Dᵥ * J 0 0 -
      2 * Real.sqrt (Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0)) < 0 at hres
    linarith
  have hdet_pos : 0 < J 0 0 * J 1 1 - J 0 1 * J 1 0 := hkin.2
  have hprod_nonneg : 0 ≤ Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0) := by positivity
  have hncont : ¬ ab ∈ gmContTuringRegion Dᵤ Dᵥ γ c := by
    rw [mem_gmContTuringRegion_iff, hasContinuousTuring_iff_algebraic hDu hDv]
    rintro ⟨_, hmpos, hsq⟩
    have hlt : 4 * Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0) <
        (2 * Real.sqrt (Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0))) ^ 2 := by
      have hsq2 : (2 * Real.sqrt (Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0))) ^ 2 =
          4 * Dᵤ * Dᵥ * (J 0 0 * J 1 1 - J 0 1 * J 1 0) := by
        rw [mul_pow, Real.sq_sqrt hprod_nonneg]; ring
      nlinarith [(sq_lt_sq₀ hmpos.le (by positivity)).mpr hm]
    rw [mul_pow, Real.sq_sqrt hprod_nonneg] at hlt
    linarith
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_isStableOnMode_reactionJacobian s hkin,
    eventually_one_sub_mul_ne_zero (J 0 0),
    eventually_one_sub_mul_ne_zero (J 1 1),
    not_ieAlgCriterion_eventually_of_turingCoeff_lt s hDu hDv hkin.2 hm]
    with h_t hh hstab hsf hsg hnalg
  rw [gmIERegionColour_def, classifyRegionColour_eq_grey_iff, mem_gmIEAlgTuringRegion_iff]
  exact ⟨⟨hh, hkin, fun _ ↦ hsf, fun _ ↦ hsg, hstab⟩, hncont, hnalg⟩

end Papers.arxiv_2606_23211
