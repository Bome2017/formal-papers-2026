module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio,
   "Reparametrizing the relativistic Kepler equation: a bridge to Levi-Civita-type models",
   arXiv:2604.11500, https://arxiv.org/abs/2604.11500. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11500.Basic
public import Papers.arxiv_2604_11500.IntegralReparam
public import Papers.arxiv_2604_11500.Reparametrization
public import Papers.arxiv_2604_11500.Kepler

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Time Reparametrization Between Relativistic Kepler and Central Power Models

This module bridges the general time-reparametrization theorem of
`Papers.arxiv_2604_11500.Reparametrization` and the three-dimensional Kepler specialization of
`Papers.arxiv_2604_11500.Kepler`, establishing the bidirectional correspondence between solutions
of the special-relativistic Kepler equation at relativistic energy `h` and solutions of the
`ℓ = 4` central power-law equation with an inverse-square correction term, proved in Lean with
standard axioms.

## Main declarations

* `HasKeplerRelativisticEnergyOn`, `hasKeplerRelativisticEnergyOn_iff`: relativistic energy
  conservation along trajectories in the Kepler potential `α / ‖x‖`.
* `HasKeplerCentralEnergyOn`, `hasKeplerCentralEnergyOn_iff`: Newtonian energy conservation for
  the inverse-square-perturbed central force law
  `m • z'' = -(αHat / ‖z‖ ^ 3) • z - (βHat / ‖z‖ ^ 4) • z`.
* `hasRelativisticEnergyOn_keplerPotential_iff`, `hasModifiedEnergyOn_keplerPotential_iff`:
  equivalences relating general relativistic and modified Newtonian energy conservation to their
  Kepler and central power-law forms.
* `kepler_exists_relativisticEnergy`: relativistic energy conservation and energy-sublevel
  confinement on order-connected intervals for solutions of the special-relativistic Kepler
  equation.
* `kepler_reparametrize_relativistic_to_central`: forward time reparametrization sending a
  special-relativistic Kepler solution on `[0, T]` with energy `h` to a central power-law solution
  on `[0, S]` with `ℓ = 4`, `αHat = G * M * m * (1 + h / (m * c ^ 2))`,
  `βHat = G ^ 2 * M ^ 2 * m / c ^ 2`, and central energy `h + h ^ 2 / (2 * m * c ^ 2)`.
* `kepler_reparametrize_central_to_relativistic`: converse time reparametrization sending a
  central power-law solution on `[0, S]` in `{z ∈ ℝ³ \ {0} | 0 ≤ G * M * m / ‖z‖ + h}` with
  central energy `h + h ^ 2 / (2 * m * c ^ 2)` to a special-relativistic Kepler solution on
  `[0, T]` with relativistic energy `h`.
* `kepler_reparametrize_equivalence`: combined bidirectional reparametrization equivalence.

## Source correspondence

Formalizes the Kepler specialization of Section `sec-2` (Theorem `teo-dareladuepunti` and the
ensuing remark) together with the parameter identification `eq-coeffrel` of Section `sec-1` of
`arXiv:2604.11500`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_11500

private lemma keplerPotential_apply (alpha : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    keplerPotential alpha x = alpha / ‖x‖ :=
  rfl

/-! ### Kepler Relativistic and Central Power Energy Predicates -/

/-- Predicate asserting that `x` has constant relativistic energy `h` on `I` for mass `m`, speed
of light `c`, and Kepler coupling `alpha`. -/
def HasKeplerRelativisticEnergyOn (m c alpha h : ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, relativisticEnergy m c (keplerPotential alpha) (x t) (derivWithin x I t) = h

/-- Unfolding equivalence for `HasKeplerRelativisticEnergyOn`. -/
theorem hasKeplerRelativisticEnergyOn_iff (m c alpha h : ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    HasKeplerRelativisticEnergyOn m c alpha h I x ↔
      ∀ t ∈ I, relativisticEnergy m c (keplerPotential alpha) (x t) (derivWithin x I t) = h :=
  Iff.rfl

/-- Predicate asserting that `z` has constant Newtonian energy `lambda` on `J` for mass `m` in
the central potential `-(αHat / ‖z‖ + βHat / (2 * ‖z‖ ^ 2))` corresponding to `ℓ = 4`. -/
def HasKeplerCentralEnergyOn (m alphaHat betaHat lambda : ℝ) (J : Set ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ s ∈ J,
    (1 / 2 : ℝ) * m * ‖derivWithin z J s‖ ^ 2 -
      (alphaHat / ‖z s‖ + betaHat / (2 * ‖z s‖ ^ 2)) = lambda

/-- Unfolding equivalence for `HasKeplerCentralEnergyOn`. -/
theorem hasKeplerCentralEnergyOn_iff (m alphaHat betaHat lambda : ℝ) (J : Set ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) :
    HasKeplerCentralEnergyOn m alphaHat betaHat lambda J z ↔
      ∀ s ∈ J,
        (1 / 2 : ℝ) * m * ‖derivWithin z J s‖ ^ 2 -
          (alphaHat / ‖z s‖ + betaHat / (2 * ‖z s‖ ^ 2)) = lambda :=
  Iff.rfl

/-- Equivalence between `HasRelativisticEnergyOn` for `keplerPotential alpha` and
`HasKeplerRelativisticEnergyOn`. -/
theorem hasRelativisticEnergyOn_keplerPotential_iff (m c alpha h : ℝ) (I : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    HasRelativisticEnergyOn m c (keplerPotential alpha) h I x ↔
      HasKeplerRelativisticEnergyOn m c alpha h I x := by
  rw [hasRelativisticEnergyOn_iff, hasKeplerRelativisticEnergyOn_iff]

/-- Equivalence between modified Newtonian energy conservation for `keplerPotential (G * M * m)`
and central-force energy conservation with `αHat = G * M * m * (1 + h / (m * c ^ 2))`,
`βHat = G ^ 2 * M ^ 2 * m / c ^ 2`, and energy `h + h ^ 2 / (2 * m * c ^ 2)` along trajectories
in `ℝ³ \ {0}`. -/
theorem hasModifiedEnergyOn_keplerPotential_iff (G M m c h : ℝ) (J : Set ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (hz : ∀ s ∈ J, z s ≠ 0) :
    HasModifiedEnergyOn m c (keplerPotential (G * M * m)) h h J z ↔
      HasKeplerCentralEnergyOn m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) (h + h ^ 2 / (2 * m * c ^ 2)) J z := by
  rw [hasModifiedEnergyOn_iff, hasKeplerCentralEnergyOn_iff]
  refine forall₂_congr fun s hs ↦ ?_
  rw [modifiedPotential_keplerPotential_eq G M m c h (hz s hs)]
  have hbeta :
      G ^ 2 * M ^ 2 * m / (2 * c ^ 2) / ‖z s‖ ^ 2 =
        (G ^ 2 * M ^ 2 * m / c ^ 2) / (2 * ‖z s‖ ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hbeta]
  constructor <;> intro hEq <;> linarith

/-! ### Energy Conservation and Time Reparametrization for the Relativistic Kepler Problem -/

/-- Every solution of the special-relativistic Kepler equation on an order-connected interval `I`
with `0 < m` and `0 < c` has constant relativistic energy `h` and remains confined to the
energy sublevel `omegaSublevel (keplerPotential alpha) puncturedSpace3 h`. -/
theorem kepler_exists_relativisticEnergy {m c alpha : ℝ} {I : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hm : 0 < m) (hc : 0 < c) (hI : I.OrdConnected)
    (hx : IsRelativisticKeplerSolutionOn m c alpha I x) :
    ∃ h, HasKeplerRelativisticEnergyOn m c alpha h I x ∧
      ∀ t ∈ I, x t ∈ omegaSublevel (keplerPotential alpha) puncturedSpace3 h := by
  have hxSol : IsRelativisticSolutionOn m c puncturedSpace3 (keplerPotential alpha) I x :=
    (isRelativisticSolutionOn_keplerPotential_iff m c alpha I x).mpr hx
  obtain ⟨h, hE⟩ := exists_relativisticEnergy_of_isRelativisticSolutionOn hm hc
    isOpen_puncturedSpace3 (contDiffOn_keplerPotential alpha) hI hxSol
  rcases (isRelativisticSolutionOn_iff m c puncturedSpace3 (keplerPotential alpha) I x).mp hxSol
    with ⟨hxΩ, _, hv, _, _⟩
  refine ⟨h, (hasRelativisticEnergyOn_keplerPotential_iff m c alpha h I x).mp hE, ?_⟩
  exact mem_omegaSublevel_of_hasRelativisticEnergyOn hm hc hxΩ hv hE

/-- Forward time reparametrization of the special-relativistic Kepler equation: any solution `x`
on `[0, T]` with relativistic energy `h` admits a time change `chi : [0, S] → [0, T]` such that
`x ∘ chi` solves the central power-law equation with `ℓ = 4`,
`αHat = G * M * m * (1 + h / (m * c ^ 2))`, and `βHat = G ^ 2 * M ^ 2 * m / c ^ 2`, and has
conserved central energy `h + h ^ 2 / (2 * m * c ^ 2)`. -/
theorem kepler_reparametrize_relativistic_to_central {G M m c h T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hm : 0 < m) (hc : 0 < c) (hT : 0 < T)
    (hxSol : IsRelativisticKeplerSolutionOn m c (G * M * m) (Set.Icc 0 T) x)
    (hxEnergy : HasKeplerRelativisticEnergyOn m c (G * M * m) h (Set.Icc 0 T) x) :
    ∃ (S : ℝ) (chi : ℝ → ℝ),
      0 < S ∧
      IsTimeChange T S chi ∧
      IsCentralPowerSolutionOn m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) 4 (Set.Icc 0 S) (x ∘ chi) ∧
      HasKeplerCentralEnergyOn m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) (h + h ^ 2 / (2 * m * c ^ 2)) (Set.Icc 0 S) (x ∘ chi) := by
  have hxSol' :
      IsRelativisticSolutionOn m c puncturedSpace3 (keplerPotential (G * M * m))
        (Set.Icc 0 T) x :=
    (isRelativisticSolutionOn_keplerPotential_iff m c (G * M * m) (Set.Icc 0 T) x).mpr hxSol
  have hxEnergy' :
      HasRelativisticEnergyOn m c (keplerPotential (G * M * m)) h (Set.Icc 0 T) x :=
    (hasRelativisticEnergyOn_keplerPotential_iff m c (G * M * m) h (Set.Icc 0 T) x).mpr hxEnergy
  rcases (isRelativisticSolutionOn_iff m c puncturedSpace3 (keplerPotential (G * M * m))
      (Set.Icc 0 T) x).mp hxSol' with ⟨hxΩ, _, hv, _, _⟩
  have hxSub :
      ∀ t ∈ Set.Icc 0 T, x t ∈ omegaSublevel (keplerPotential (G * M * m)) puncturedSpace3 h :=
    mem_omegaSublevel_of_hasRelativisticEnergyOn hm hc hxΩ hv hxEnergy'
  obtain ⟨S, chi, hSPos, hTimeChange, hzSol, hzEnergy⟩ :=
    reparametrize_relativistic_to_modified hm hc isOpen_puncturedSpace3
      (contDiffOn_keplerPotential (G * M * m)) hT hxSub hxSol' hxEnergy'
  have hzSol' :
      IsCentralPowerSolutionOn m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) 4 (Set.Icc 0 S) (x ∘ chi) :=
    (isModifiedNewtonSolutionOn_keplerPotential_iff G M m c h hm.ne' hc.ne'
      (Set.Icc 0 S) (x ∘ chi)).mp hzSol
  rcases (isCentralPowerSolutionOn_iff m (G * M * m * (1 + h / (m * c ^ 2)))
      (G ^ 2 * M ^ 2 * m / c ^ 2) 4 (Set.Icc 0 S) (x ∘ chi)).mp hzSol' with
    ⟨hz0, _, _, _⟩
  have hzEnergy' :
      HasKeplerCentralEnergyOn m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) (h + h ^ 2 / (2 * m * c ^ 2)) (Set.Icc 0 S) (x ∘ chi) :=
    (hasModifiedEnergyOn_keplerPotential_iff G M m c h (Set.Icc 0 S) (x ∘ chi) hz0).mp hzEnergy
  exact ⟨S, chi, hSPos, hTimeChange, hzSol', hzEnergy'⟩

/-- Converse time reparametrization from the central power-law model to the special-relativistic
Kepler equation: any solution `z` on `[0, S]` with `ℓ = 4`,
`αHat = G * M * m * (1 + h / (m * c ^ 2))`, `βHat = G ^ 2 * M ^ 2 * m / c ^ 2`, central energy
`h + h ^ 2 / (2 * m * c ^ 2)`, and `0 ≤ G * M * m / ‖z s‖ + h` on `[0, S]` admits a time change
`eta : [0, T] → [0, S]` such that `z ∘ eta` solves the special-relativistic Kepler equation with
relativistic energy `h`. -/
theorem kepler_reparametrize_central_to_relativistic {G M m c h S : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 3)} (hm : 0 < m) (hc : 0 < c) (hS : 0 < S)
    (hzSub : ∀ s ∈ Set.Icc 0 S, 0 ≤ G * M * m / ‖z s‖ + h)
    (hzSol : IsCentralPowerSolutionOn m (G * M * m * (1 + h / (m * c ^ 2)))
      (G ^ 2 * M ^ 2 * m / c ^ 2) 4 (Set.Icc 0 S) z)
    (hzEnergy : HasKeplerCentralEnergyOn m (G * M * m * (1 + h / (m * c ^ 2)))
      (G ^ 2 * M ^ 2 * m / c ^ 2) (h + h ^ 2 / (2 * m * c ^ 2)) (Set.Icc 0 S) z) :
    ∃ (T : ℝ) (eta : ℝ → ℝ),
      0 < T ∧
      IsTimeChange S T eta ∧
      IsRelativisticKeplerSolutionOn m c (G * M * m) (Set.Icc 0 T) (z ∘ eta) ∧
      HasKeplerRelativisticEnergyOn m c (G * M * m) h (Set.Icc 0 T) (z ∘ eta) := by
  rcases (isCentralPowerSolutionOn_iff m (G * M * m * (1 + h / (m * c ^ 2)))
      (G ^ 2 * M ^ 2 * m / c ^ 2) 4 (Set.Icc 0 S) z).mp hzSol with
    ⟨hz0, _, _, _⟩
  have hzSub' :
      ∀ s ∈ Set.Icc 0 S, z s ∈ omegaSublevel (keplerPotential (G * M * m)) puncturedSpace3 h := by
    intro s hs
    rw [mem_omegaSublevel, mem_puncturedSpace3, keplerPotential_apply]
    exact ⟨hz0 s hs, hzSub s hs⟩
  have hzSol' :
      IsModifiedNewtonSolutionOn m c puncturedSpace3 (keplerPotential (G * M * m)) h
        (Set.Icc 0 S) z :=
    (isModifiedNewtonSolutionOn_keplerPotential_iff G M m c h hm.ne' hc.ne'
      (Set.Icc 0 S) z).mpr hzSol
  have hzEnergy' :
      HasModifiedEnergyOn m c (keplerPotential (G * M * m)) h h (Set.Icc 0 S) z :=
    (hasModifiedEnergyOn_keplerPotential_iff G M m c h (Set.Icc 0 S) z hz0).mpr hzEnergy
  obtain ⟨T, eta, hTPos, hTimeChange, hxSol, hxEnergy⟩ :=
    reparametrize_modified_to_relativistic hm hc isOpen_puncturedSpace3
      (contDiffOn_keplerPotential (G * M * m)) hS hzSub' hzSol' hzEnergy'
  have hxSol' : IsRelativisticKeplerSolutionOn m c (G * M * m) (Set.Icc 0 T) (z ∘ eta) :=
    (isRelativisticSolutionOn_keplerPotential_iff m c (G * M * m) (Set.Icc 0 T) (z ∘ eta)).mp
      hxSol
  have hxEnergy' : HasKeplerRelativisticEnergyOn m c (G * M * m) h (Set.Icc 0 T) (z ∘ eta) :=
    (hasRelativisticEnergyOn_keplerPotential_iff m c (G * M * m) h (Set.Icc 0 T) (z ∘ eta)).mp
      hxEnergy
  exact ⟨T, eta, hTPos, hTimeChange, hxSol', hxEnergy'⟩

/-- Bidirectional equivalence between solutions of the special-relativistic Kepler equation with
relativistic energy `h` and solutions of the `ℓ = 4` central power-law model in
`{z ∈ ℝ³ \ {0} | 0 ≤ G * M * m / ‖z‖ + h}` with central energy `h + h ^ 2 / (2 * m * c ^ 2)`. -/
theorem kepler_reparametrize_equivalence {G M m c h : ℝ} (hm : 0 < m) (hc : 0 < c) :
    (∀ {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}, 0 < T →
      IsRelativisticKeplerSolutionOn m c (G * M * m) (Set.Icc 0 T) x →
      HasKeplerRelativisticEnergyOn m c (G * M * m) h (Set.Icc 0 T) x →
      ∃ (S : ℝ) (chi : ℝ → ℝ),
        0 < S ∧ IsTimeChange T S chi ∧
        IsCentralPowerSolutionOn m (G * M * m * (1 + h / (m * c ^ 2)))
          (G ^ 2 * M ^ 2 * m / c ^ 2) 4 (Set.Icc 0 S) (x ∘ chi) ∧
        HasKeplerCentralEnergyOn m (G * M * m * (1 + h / (m * c ^ 2)))
          (G ^ 2 * M ^ 2 * m / c ^ 2) (h + h ^ 2 / (2 * m * c ^ 2)) (Set.Icc 0 S) (x ∘ chi)) ∧
    (∀ {S : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 3)}, 0 < S →
      (∀ s ∈ Set.Icc 0 S, 0 ≤ G * M * m / ‖z s‖ + h) →
      IsCentralPowerSolutionOn m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) 4 (Set.Icc 0 S) z →
      HasKeplerCentralEnergyOn m (G * M * m * (1 + h / (m * c ^ 2)))
        (G ^ 2 * M ^ 2 * m / c ^ 2) (h + h ^ 2 / (2 * m * c ^ 2)) (Set.Icc 0 S) z →
      ∃ (T : ℝ) (eta : ℝ → ℝ),
        0 < T ∧ IsTimeChange S T eta ∧
        IsRelativisticKeplerSolutionOn m c (G * M * m) (Set.Icc 0 T) (z ∘ eta) ∧
        HasKeplerRelativisticEnergyOn m c (G * M * m) h (Set.Icc 0 T) (z ∘ eta)) :=
  ⟨fun hT hxSol hxEnergy ↦
      kepler_reparametrize_relativistic_to_central hm hc hT hxSol hxEnergy,
   fun hS hzSub hzSol hzEnergy ↦
      kepler_reparametrize_central_to_relativistic hm hc hS hzSub hzSol hzEnergy⟩

end Papers.arxiv_2604_11500
