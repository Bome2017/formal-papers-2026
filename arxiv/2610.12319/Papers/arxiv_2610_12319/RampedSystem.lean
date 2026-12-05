module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hennessy, Nikola Popović, Zak
   Sattar, "A minimal model for rate-induced tipping to extinction", arXiv:2610.12319 (v1),
   https://arxiv.org/abs/2610.12319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2610_12319.GeometricAnalysis
public import Papers.arxiv_2610_12319.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Extended Ramped System, Desingularized Flow, and Folded-Saddle Roots

Formalizes Section 4 and Appendix A.4–A.5 (part 1) of `main.tex`:
the extended 3D slow, fast, and layer ramped systems (`\eqref{eq-ramped system}`, `\eqref{eq-8}`,
`\eqref{eq-ramped fast}`, `\eqref{eq-ramped layer}`), extended critical manifolds and curves,
the reduced flow on `S_{0,\phi}^1` (Proposition 3), the desingularized planar
system (`\eqref{eq-10}`) with time-rescaling equivalence, and Proposition 4 (`\label{prop-4}`,
existence, admissibility, and uniqueness of `FS_{\phi,r}`). The `O(r^2)`/`O(r^3)` asymptotics
and Jacobian saddle linearization (`\eqref{eq-13}`, `\eqref{eq-11}`, `\eqref{eq-12}`) follow in
`FoldedSaddle.lean`.

## Main declarations

- `Papers.arxiv_2610_12319.phiMinDelta`, `phiMaxDelta`, `rampedRate`: shifted capacity bounds
  and piecewise-constant ramping rate on `[\phi_{\min,\delta}, \phi_{\max,\delta})`.
- `Papers.arxiv_2610_12319.rampedSlowVecField`, `rampedFastVecField`, `rampedLayerVecField`:
  the 3D extended slow, fast, and layer vector fields.
- `Papers.arxiv_2610_12319.rampedReducedPreyFlow`, `rampedReducedFlow`,
  `prop3_rampedReducedFlow`, `prop3_lift_critManifold1`: Proposition 3.
- `Papers.arxiv_2610_12319.desingVecField`, `desing_rescaling_relation`: desingularized vector
  field (`\eqref{eq-10}`) and its time-rescaling relation to `\eqref{eq-9}`.
- `Papers.arxiv_2610_12319.fsDisc`, `fsUPlus`, `fsUMinus`, `fsPhiPlus`, `fsPoint`: exact
  folded-singularity roots and folded saddle `FS_{\phi,r}`.
- `Papers.arxiv_2610_12319.prop4_foldedSaddle_classification`: Proposition 4
  existence, admissibility, and uniqueness of `FS_{\phi,r}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.12319v1`), Section 4 and
Appendix A.4–A.5 (first half of Proposition 4).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2610_12319

/-! ### 1. Extended Ramped Systems, Critical Manifold, and Time Equivalence -/

section RampedSystems

/-- Lower ramped inverse carrying capacity threshold `\phi_{\min,\delta} = \phi_{\min} + \delta`. -/
noncomputable def phiMinDelta (a δ : ℝ) : ℝ := phiMin a + δ

theorem phiMinDelta_def (a δ : ℝ) : phiMinDelta a δ = phiMin a + δ := rfl

/-- Upper ramped inverse carrying capacity threshold `\phi_{\max,\delta} = \phi_{\max} - \delta`. -/
def phiMaxDelta (δ : ℝ) : ℝ := phiMax - δ

theorem phiMaxDelta_def (δ : ℝ) : phiMaxDelta δ = phiMax - δ := rfl

/-- Piecewise-constant ramping rate `\dot\phi = r` on `[\phi_{\min,\delta}, \phi_{\max,\delta})`
and `0` elsewhere. -/
noncomputable def rampedRate (a δ r φ : ℝ) : ℝ :=
  if phiMinDelta a δ ≤ φ ∧ φ < phiMaxDelta δ then r else 0

theorem rampedRate_def (a δ r φ : ℝ) :
    rampedRate a δ r φ = if phiMinDelta a δ ≤ φ ∧ φ < phiMaxDelta δ then r else 0 := rfl

@[simp, grind =]
theorem rampedRate_of_mem {a δ r φ : ℝ} (h : φ ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ)) :
    rampedRate a δ r φ = r := by
  simp [rampedRate, h.1, h.2]

@[simp, grind =]
theorem rampedRate_of_notMem {a δ r φ : ℝ} (h : φ ∉ Ico (phiMinDelta a δ) (phiMaxDelta δ)) :
    rampedRate a δ r φ = 0 := by
  rw [rampedRate_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- Extended 3D slow ramped vector field `\eqref{eq-ramped system}` on `(u, v, \phi)`. -/
noncomputable def rampedSlowVecField (a δ ε r : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((z.1 * (1 - z.2.2 * z.1) * (z.1 - a) - z.1 * z.2.1) / ε,
    z.2.1 * (z.1 - 1), rampedRate a δ r z.2.2)

theorem rampedSlowVecField_def (a δ ε r : ℝ) (z : ℝ × ℝ × ℝ) :
    rampedSlowVecField a δ ε r z =
      ((z.1 * (1 - z.2.2 * z.1) * (z.1 - a) - z.1 * z.2.1) / ε,
        z.2.1 * (z.1 - 1), rampedRate a δ r z.2.2) := rfl

@[simp, grind =]
theorem rampedSlowVecField_apply (a δ ε r u v φ : ℝ) :
    rampedSlowVecField a δ ε r (u, v, φ) =
      ((u * (1 - φ * u) * (u - a) - u * v) / ε, v * (u - 1), rampedRate a δ r φ) := rfl

/-- Extended 3D fast ramped vector field `\eqref{eq-ramped fast}` on `(u, v, \phi)`. -/
noncomputable def rampedFastVecField (a δ ε r : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.1 * (1 - z.2.2 * z.1) * (z.1 - a) - z.1 * z.2.1,
    ε * (z.2.1 * (z.1 - 1)), ε * rampedRate a δ r z.2.2)

theorem rampedFastVecField_def (a δ ε r : ℝ) (z : ℝ × ℝ × ℝ) :
    rampedFastVecField a δ ε r z =
      (z.1 * (1 - z.2.2 * z.1) * (z.1 - a) - z.1 * z.2.1,
        ε * (z.2.1 * (z.1 - 1)), ε * rampedRate a δ r z.2.2) := rfl

@[simp, grind =]
theorem rampedFastVecField_apply (a δ ε r u v φ : ℝ) :
    rampedFastVecField a δ ε r (u, v, φ) =
      (u * (1 - φ * u) * (u - a) - u * v, ε * (v * (u - 1)), ε * rampedRate a δ r φ) := rfl

/-- Extended 3D layer vector field `\eqref{eq-ramped layer}` (`\varepsilon = 0` in fast time). -/
def rampedLayerVecField (a : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.1 * (1 - z.2.2 * z.1) * (z.1 - a) - z.1 * z.2.1, 0, 0)

theorem rampedLayerVecField_def (a : ℝ) (z : ℝ × ℝ × ℝ) :
    rampedLayerVecField a z =
      (z.1 * (1 - z.2.2 * z.1) * (z.1 - a) - z.1 * z.2.1, 0, 0) := rfl

@[simp, grind =]
theorem rampedLayerVecField_apply (a u v φ : ℝ) :
    rampedLayerVecField a (u, v, φ) = (u * (1 - φ * u) * (u - a) - u * v, 0, 0) := rfl

theorem rampedLayerVecField_eq_rampedFastVecField_zero (a δ r : ℝ) (z : ℝ × ℝ × ℝ) :
    rampedLayerVecField a z = rampedFastVecField a δ 0 r z := by
  rcases z with ⟨u, v, φ⟩
  simp

private lemma isIntegralCurveOn_hasDerivWithinAt3 {γ : ℝ → ℝ × ℝ × ℝ}
    {v : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} {t : ℝ} (hγ : IsIntegralCurveOn γ v s)
    (ht : t ∈ s) : HasDerivWithinAt γ (v t (γ t)) s t :=
  hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hγ t ht)

/-- Reparameterizing a slow ramped integral curve by `t = \tau / \varepsilon` yields a fast
ramped integral curve (`\eqref{eq-ramped fast}`). -/
theorem rampedFast_of_rampedSlow_sol {a δ ε r : ℝ} (hε : ε ≠ 0) {γ : ℝ → ℝ × ℝ × ℝ}
    {s : Set ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ rampedSlowVecField a δ ε r) s) :
    IsIntegralCurveOn (fun t ↦ γ (ε * t)) (fun _ ↦ rampedFastVecField a δ ε r) ((· / ε) '' s) := by
  rintro t ⟨τ, hτs, rfl⟩
  have ht_mul : ε * (τ / ε) = τ := by field_simp [hε]
  have hderiv : HasDerivWithinAt γ (rampedSlowVecField a δ ε r (γ (ε * (τ / ε)))) s
      (ε * (τ / ε)) := by
    rw [ht_mul]; exact isIntegralCurveOn_hasDerivWithinAt3 hγ hτs
  have hmul : HasDerivWithinAt (fun t' : ℝ ↦ ε * t') ε ((· / ε) '' s) (τ / ε) := by
    simpa using (hasDerivWithinAt_id (τ / ε) ((· / ε) '' s)).const_mul ε
  have hcomp0 : HasDerivWithinAt (γ ∘ fun t' ↦ ε * t')
      (ε • rampedSlowVecField a δ ε r (γ τ)) ((· / ε) '' s) (τ / ε) := by
    have h1 := HasDerivWithinAt.scomp (τ / ε) hderiv hmul (by
      rintro t' ⟨τ', hτ's, rfl⟩
      have heq : ε * (τ' / ε) = τ' := by field_simp [hε]
      simpa [heq] using hτ's)
    simpa [ht_mul] using h1
  have hcomp : HasDerivWithinAt (fun t' ↦ γ (ε * t'))
      (ε • rampedSlowVecField a δ ε r (γ τ)) ((· / ε) '' s) (τ / ε) := hcomp0
  rcases hγτ : γ τ with ⟨u, v, φ⟩
  have hderiv_eq : ε • rampedSlowVecField a δ ε r (γ τ) =
      rampedFastVecField a δ ε r (γ (ε * (τ / ε))) := by
    rw [ht_mul, hγτ]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, rampedSlowVecField_apply, rampedFastVecField_apply]
      field_simp [hε]
    · simp [rampedSlowVecField_apply, rampedFastVecField_apply]
    · simp [rampedSlowVecField_apply, rampedFastVecField_apply]
  exact (hcomp.congr_deriv hderiv_eq).hasFDerivAtFilter

/-- Reparameterizing a fast ramped integral curve by `\tau = \varepsilon t` yields a slow
ramped integral curve (`\eqref{eq-ramped system}`). -/
theorem rampedSlow_of_rampedFast_sol {a δ ε r : ℝ} (hε : ε ≠ 0) {γ : ℝ → ℝ × ℝ × ℝ}
    {s : Set ℝ} (hγ : IsIntegralCurveOn γ (fun _ ↦ rampedFastVecField a δ ε r) s) :
    IsIntegralCurveOn (fun τ ↦ γ (τ / ε)) (fun _ ↦ rampedSlowVecField a δ ε r) ((· * ε) '' s) := by
  rintro τ ⟨t, hts, rfl⟩
  have hτ_div : t * ε / ε = t := by field_simp [hε]
  have hderiv : HasDerivWithinAt γ (rampedFastVecField a δ ε r (γ (t * ε / ε))) s
      (t * ε / ε) := by
    rw [hτ_div]; exact isIntegralCurveOn_hasDerivWithinAt3 hγ hts
  have hdiv : HasDerivWithinAt (fun τ' : ℝ ↦ τ' / ε) (1 / ε) ((· * ε) '' s) (t * ε) :=
    (hasDerivWithinAt_id (t * ε) ((· * ε) '' s)).div_const ε
  have hcomp0 : HasDerivWithinAt (γ ∘ fun τ' ↦ τ' / ε)
      ((1 / ε) • rampedFastVecField a δ ε r (γ t)) ((· * ε) '' s) (t * ε) := by
    have h1 := HasDerivWithinAt.scomp (t * ε) hderiv hdiv (by
      rintro τ' ⟨t', ht's, rfl⟩
      simpa [hε] using ht's)
    simpa [hτ_div] using h1
  have hcomp : HasDerivWithinAt (fun τ' ↦ γ (τ' / ε))
      ((1 / ε) • rampedFastVecField a δ ε r (γ t)) ((· * ε) '' s) (t * ε) := hcomp0
  rcases hγt : γ t with ⟨u, v, φ⟩
  have hderiv_eq : (1 / ε) • rampedFastVecField a δ ε r (γ t) =
      rampedSlowVecField a δ ε r (γ (t * ε / ε)) := by
    rw [hτ_div, hγt]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, rampedFastVecField_apply, rampedSlowVecField_apply]
      field_simp [hε]
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, rampedFastVecField_apply,
        rampedSlowVecField_apply]
      field_simp [hε]
    · simp only [Prod.smul_snd, smul_eq_mul, rampedFastVecField_apply, rampedSlowVecField_apply]
      field_simp [hε]
  exact (hcomp.congr_deriv hderiv_eq).hasFDerivAtFilter

/-- Extended trivial critical manifold `S_{0,\phi}^0` in `(u, v, \phi)` space. -/
def extCritManifold0 : Set (ℝ × ℝ × ℝ) := {z | (z.1, z.2.1) ∈ critManifold0}

theorem extCritManifold0_def : extCritManifold0 = {z | (z.1, z.2.1) ∈ critManifold0} := rfl

@[simp, grind =]
theorem mem_extCritManifold0_iff {z : ℝ × ℝ × ℝ} :
    z ∈ extCritManifold0 ↔ 0 ≤ z.2.1 ∧ z.1 = 0 := by
  simp [extCritManifold0]

/-- Extended parabolic critical manifold `S_{0,\phi}^1` in `(u, v, \phi)` space. -/
def extCritManifold1 (a : ℝ) : Set (ℝ × ℝ × ℝ) := {z | (z.1, z.2.1) ∈ critManifold1 a z.2.2}

theorem extCritManifold1_def (a : ℝ) :
    extCritManifold1 a = {z | (z.1, z.2.1) ∈ critManifold1 a z.2.2} := rfl

@[simp, grind =]
theorem mem_extCritManifold1_iff {a : ℝ} {z : ℝ × ℝ × ℝ} :
    z ∈ extCritManifold1 a ↔ 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ z.2.1 = (1 - z.2.2 * z.1) * (z.1 - a) := by
  simp [extCritManifold1]

/-- Extended attracting sheet `S_{0,\phi}^{1,a}` (`u > u_F(\phi)`). -/
def extCritManifold1Attr (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z ∈ extCritManifold1 a | foldU a z.2.2 < z.1}

theorem extCritManifold1Attr_def (a : ℝ) :
    extCritManifold1Attr a = {z ∈ extCritManifold1 a | foldU a z.2.2 < z.1} := rfl

@[simp, grind =]
theorem mem_extCritManifold1Attr_iff {a : ℝ} {z : ℝ × ℝ × ℝ} :
    z ∈ extCritManifold1Attr a ↔ z ∈ extCritManifold1 a ∧ foldU a z.2.2 < z.1 := Iff.rfl

/-- Extended repelling sheet `S_{0,\phi}^{1,r}` (`u < u_F(\phi)`). -/
def extCritManifold1Rep (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z ∈ extCritManifold1 a | z.1 < foldU a z.2.2}

theorem extCritManifold1Rep_def (a : ℝ) :
    extCritManifold1Rep a = {z ∈ extCritManifold1 a | z.1 < foldU a z.2.2} := rfl

@[simp, grind =]
theorem mem_extCritManifold1Rep_iff {a : ℝ} {z : ℝ × ℝ × ℝ} :
    z ∈ extCritManifold1Rep a ↔ z ∈ extCritManifold1 a ∧ z.1 < foldU a z.2.2 := Iff.rfl

/-- Extended extinction equilibrium curve `O_\phi = (0, 0, \phi)` on `S_{0,\phi}^0`. -/
def extEqO (φ : ℝ) : ℝ × ℝ × ℝ := (0, 0, φ)

/-- Extended lower prey-only equilibrium curve `P_{1,\phi} = (a, 0, \phi)` on `S_{0,\phi}^1`. -/
def extEqP1 (a φ : ℝ) : ℝ × ℝ × ℝ := (a, 0, φ)

/-- Extended upper prey-only curve `P_{2,\phi} = (\phi^{-1}, 0, \phi)` on `S_{0,\phi}^1`. -/
noncomputable def extEqP2 (φ : ℝ) : ℝ × ℝ × ℝ := (φ⁻¹, 0, φ)

/-- Extended coexistence state curve `S_\phi = (1, (1 - \phi)(1 - a), \phi)` on `S_{0,\phi}^1`. -/
def extEqS (a φ : ℝ) : ℝ × ℝ × ℝ := (1, (1 - φ) * (1 - a), φ)

/-- Extended fold curve `F_\phi = (u_F(\phi), v_F(\phi), \phi)` on `S_{0,\phi}^1`. -/
noncomputable def extFoldPoint (a φ : ℝ) : ℝ × ℝ × ℝ := (foldU a φ, foldV a φ, φ)

@[simp, grind =] theorem extEqO_apply (φ : ℝ) : extEqO φ = (0, 0, φ) := rfl
@[simp, grind =] theorem extEqP1_apply (a φ : ℝ) : extEqP1 a φ = (a, 0, φ) := rfl
@[simp, grind =] theorem extEqP2_apply (φ : ℝ) : extEqP2 φ = (φ⁻¹, 0, φ) := rfl
@[simp, grind =] theorem extEqS_apply (a φ : ℝ) : extEqS a φ = (1, (1 - φ) * (1 - a), φ) := rfl
@[simp, grind =]
theorem extFoldPoint_apply (a φ : ℝ) : extFoldPoint a φ = (foldU a φ, foldV a φ, φ) := rfl

/-- On each `\phi`-slice, the fast linearization of `\eqref{eq-ramped layer}` coincides with that
of the planar layer problem `\eqref{eq-4}`, preserving normal hyperbolicity of `S_{0,\phi}`. -/
theorem extCritManifold_slice_hyperbolicity {a φ : ℝ} (ha0 : 0 < a) (hφ0 : 0 < φ) :
    (∀ z ∈ extCritManifold0, layerFastDerivU a z.2.2 z.1 z.2.1 < 0) ∧
    (∀ z ∈ extCritManifold1 a, z.2.2 = φ → 0 < z.1 →
      (z.1 < foldU a φ → 0 < layerFastDerivU a φ z.1 z.2.1) ∧
      (foldU a φ < z.1 → layerFastDerivU a φ z.1 z.2.1 < 0) ∧
      (z.1 = foldU a φ → layerFastDerivU a φ z.1 z.2.1 = 0)) := by
  refine ⟨fun z hz ↦ ?_, fun z hz hφz hu ↦ ?_⟩
  · rw [mem_extCritManifold0_iff] at hz
    rw [hz.2, layerFastDerivU_on_critManifold0]
    linarith [hz.1]
  · subst hφz
    exact (lem1_normalHyperbolicity ha0 hφ0).2.1 (z.1, z.2.1) (by simpa using hz) hu

end RampedSystems

/-! ### 2. Proposition 3 and Desingularized System -/

section Proposition3AndDesing

/-- Projected `\dot u` component of the ramped reduced flow `\eqref{eq-9}` on `S_{0,\phi}^1`. -/
noncomputable def rampedReducedPreyFlow (a r : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1) / (1 + a * z.2 - 2 * z.2 * z.1)

theorem rampedReducedPreyFlow_def (a r : ℝ) (z : ℝ × ℝ) :
    rampedReducedPreyFlow a r z =
      (z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1) / (1 + a * z.2 - 2 * z.2 * z.1) := rfl

@[simp, grind =]
theorem rampedReducedPreyFlow_apply (a r u φ : ℝ) :
    rampedReducedPreyFlow a r (u, φ) =
      (u - a) * ((1 - φ * u) * (u - 1) + r * u) / (1 + a * φ - 2 * φ * u) := rfl

/-- Projected 2D ramped reduced vector field `\eqref{eq-9}` on `(u, \phi) \in S_{0,\phi}^1`. -/
noncomputable def rampedReducedFlow (a r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (rampedReducedPreyFlow a r z, r)

theorem rampedReducedFlow_def (a r : ℝ) (z : ℝ × ℝ) :
    rampedReducedFlow a r z = (rampedReducedPreyFlow a r z, r) := rfl

@[simp, grind =]
theorem rampedReducedFlow_apply (a r u φ : ℝ) :
    rampedReducedFlow a r (u, φ) = (rampedReducedPreyFlow a r (u, φ), r) := rfl

/-- Along a differentiable curve `(u(\tau), v(\tau), \phi(\tau)) \in S_{0,\phi}^1 \setminus F_\phi`
with `\dot\phi = r`, the predator equation `\dot v = v(u - 1)` holds iff
`\dot u = (u - a)[(1 - \phi u)(u - 1) + r u] / (1 + a \phi - 2 \phi u)` (`\eqref{eq-9}`). -/
theorem prop3_rampedReducedFlow {a r : ℝ} {u v φ : ℝ → ℝ} {s : Set ℝ} {τ : ℝ}
    (hs_uniq : UniqueDiffWithinAt ℝ s τ)
    (hcurve : ∀ t ∈ s, v t = critGraph a (φ t) (u t))
    (hu_diff : HasDerivWithinAt u (deriv u τ) s τ)
    (hφ_diff : HasDerivWithinAt φ r s τ)
    (hnonfold : 1 + a * φ τ - 2 * φ τ * u τ ≠ 0)
    (hτ : τ ∈ s) :
    HasDerivWithinAt v
        (-(r * u τ + φ τ * deriv u τ) * (u τ - a) + (1 - φ τ * u τ) * deriv u τ) s τ ∧
    (HasDerivWithinAt v (v τ * (u τ - 1)) s τ ↔
      deriv u τ = rampedReducedPreyFlow a r (u τ, φ τ)) := by
  have hcomp : HasDerivWithinAt (fun t ↦ critGraph a (φ t) (u t))
      (-(r * u τ + φ τ * deriv u τ) * (u τ - a) + (1 - φ τ * u τ) * deriv u τ) s τ := by
    simp only [critGraph_def]
    have h1 := ((hasDerivWithinAt_const τ s (1 : ℝ)).sub (hφ_diff.mul hu_diff))
    have h2 := hu_diff.sub_const a
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  have hv_deriv : HasDerivWithinAt v
      (-(r * u τ + φ τ * deriv u τ) * (u τ - a) + (1 - φ τ * u τ) * deriv u τ) s τ :=
    hcomp.congr (fun t ht ↦ hcurve t ht) (hcurve τ hτ)
  refine ⟨hv_deriv, ?_⟩
  constructor
  · intro hv_ode
    have heq : -(r * u τ + φ τ * deriv u τ) * (u τ - a) + (1 - φ τ * u τ) * deriv u τ =
        v τ * (u τ - 1) :=
      (hv_deriv.derivWithin hs_uniq).symm.trans (hv_ode.derivWithin hs_uniq)
    rw [hcurve τ hτ, critGraph_def] at heq
    rw [rampedReducedPreyFlow_apply, eq_div_iff hnonfold]
    linarith
  · intro hdu
    refine hv_deriv.congr_deriv ?_
    rw [hdu, rampedReducedPreyFlow_apply, hcurve τ hτ, critGraph_def]
    have hfac : -(r * u τ + φ τ * ((u τ - a) * ((1 - φ τ * u τ) * (u τ - 1) + r * u τ) /
          (1 + a * φ τ - 2 * φ τ * u τ))) * (u τ - a) +
        (1 - φ τ * u τ) * ((u τ - a) * ((1 - φ τ * u τ) * (u τ - 1) + r * u τ) /
          (1 + a * φ τ - 2 * φ τ * u τ)) =
        (1 + a * φ τ - 2 * φ τ * u τ) *
          ((u τ - a) * ((1 - φ τ * u τ) * (u τ - 1) + r * u τ) /
            (1 + a * φ τ - 2 * φ τ * u τ)) - r * u τ * (u τ - a) := by ring
    rw [hfac, mul_div_cancel₀ _ hnonfold]
    ring

/-- Conversely, any integral curve `(u, \phi)` of `rampedReducedFlow a r` away from `F_\phi` lifts
to a solution of the reduced problem `\eqref{eq-8}` on `S_{0,\phi}^1`. -/
theorem prop3_lift_critManifold1 {a δ r : ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) s)
    (hnonfold : ∀ τ ∈ s, 1 + a * (γ τ).2 - 2 * (γ τ).2 * (γ τ).1 ≠ 0)
    (hstrip : ∀ τ ∈ s, (γ τ).2 ∈ Ico (phiMinDelta a δ) (phiMaxDelta δ)) :
    ∀ τ ∈ s,
      (0 : ℝ) = (γ τ).1 * (1 - (γ τ).2 * (γ τ).1) * ((γ τ).1 - a) -
        (γ τ).1 * critGraph a (γ τ).2 (γ τ).1 ∧
      HasDerivWithinAt (fun t ↦ critGraph a (γ t).2 (γ t).1)
        (critGraph a (γ τ).2 (γ τ).1 * ((γ τ).1 - 1)) s τ ∧
      HasDerivWithinAt (fun t ↦ (γ t).2) (rampedRate a δ r (γ τ).2) s τ := by
  intro τ hτ
  have hd : HasDerivWithinAt γ (rampedReducedFlow a r (γ τ)) s τ :=
    hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hγ τ hτ)
  have hu : HasDerivWithinAt (fun t ↦ (γ t).1) (rampedReducedPreyFlow a r (γ τ)) s τ :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ τ)).comp_hasDerivWithinAt τ hd
  have hφ : HasDerivWithinAt (fun t ↦ (γ t).2) r s τ :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ τ)).comp_hasDerivWithinAt τ hd
  refine ⟨by rw [critGraph_def]; ring, ?_, ?_⟩
  · simp only [critGraph_def]
    have hmul := ((hasDerivWithinAt_const τ s (1 : ℝ)).sub (hφ.mul hu)).mul (hu.sub_const a)
    refine hmul.congr_deriv ?_
    have hnf : 1 + a * (γ τ).2 - 2 * (γ τ).2 * (γ τ).1 ≠ 0 := hnonfold τ hτ
    simp only [rampedReducedPreyFlow_def, Pi.sub_apply, Pi.mul_apply]
    set u := (γ τ).1
    set φ := (γ τ).2
    set num := (u - a) * ((1 - φ * u) * (u - 1) + r * u)
    set den := 1 + a * φ - 2 * φ * u
    calc (0 - (r * u + φ * (num / den))) * (u - a) + (1 - φ * u) * (num / den)
        = (den * (num / den) - r * u * (u - a)) := by ring
      _ = num - r * u * (u - a) := by rw [mul_div_cancel₀ _ hnf]
      _ = (1 - φ * u) * (u - a) * (u - 1) := by dsimp [num]; ring
  · simpa [rampedRate_of_mem (hstrip τ hτ)] using hφ

/-- Desingularized vector field `\eqref{eq-10}` obtained by rescaling time via
`d/ds = -(1 + a \phi - 2 \phi u) d/d\tau`. -/
def desingVecField (a r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1), -r * (1 + a * z.2 - 2 * z.2 * z.1))

theorem desingVecField_def (a r : ℝ) (z : ℝ × ℝ) :
    desingVecField a r z =
      (-(z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1), -r * (1 + a * z.2 - 2 * z.2 * z.1)) :=
  rfl

@[simp, grind =]
theorem desingVecField_apply (a r u φ : ℝ) :
    desingVecField a r (u, φ) =
      (-(u - a) * ((1 - φ * u) * (u - 1) + r * u), -r * (1 + a * φ - 2 * φ * u)) := rfl

theorem desingVecField_contDiff (a r : ℝ) : ContDiff ℝ 2 (desingVecField a r) := by
  have hfun : desingVecField a r = fun z : ℝ × ℝ ↦
      (-(z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1),
        -r * (1 + a * z.2 - 2 * z.2 * z.1)) := rfl
  rw [hfun]
  have h1 : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ -(z.1 - a) * ((1 - z.2 * z.1) * (z.1 - 1) + r * z.1)) :=
    (contDiff_fst.sub contDiff_const).neg.mul
      (((contDiff_const.sub (contDiff_snd.mul contDiff_fst)).mul
        (contDiff_fst.sub contDiff_const)).add (contDiff_const.mul contDiff_fst))
  have h2 : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ -r * (1 + a * z.2 - 2 * z.2 * z.1)) :=
    contDiff_const.mul ((contDiff_const.add (contDiff_const.mul contDiff_snd)).sub
      ((contDiff_const.mul contDiff_snd).mul contDiff_fst))
  exact h1.prodMk h2

/-- Relation between `\eqref{eq-10}` and `\eqref{eq-9}`, plus orientation preservation on
`S_{0,\phi}^{1,a}` (`0 < -(1 + a \phi - 2 \phi u)` iff `u_F(\phi) < u`). -/
theorem desing_rescaling_relation (a r u φ : ℝ) :
    (1 + a * φ - 2 * φ * u ≠ 0 →
      desingVecField a r (u, φ) =
        (-(1 + a * φ - 2 * φ * u)) • rampedReducedFlow a r (u, φ)) ∧
    (0 < φ → (0 < -(1 + a * φ - 2 * φ * u) ↔ foldU a φ < u)) ∧
    (0 < φ → (-(1 + a * φ - 2 * φ * u) < 0 ↔ u < foldU a φ)) := by
  refine ⟨fun hne ↦ ?_, fun hφ ↦ ?_, fun hφ ↦ ?_⟩
  · ext
    · simp only [desingVecField_apply, Prod.smul_fst, smul_eq_mul, rampedReducedFlow_apply,
        rampedReducedPreyFlow_apply]
      set num := (u - a) * ((1 - φ * u) * (u - 1) + r * u)
      set den := 1 + a * φ - 2 * φ * u
      calc -(u - a) * ((1 - φ * u) * (u - 1) + r * u)
          = -num := by dsimp [num]; ring
        _ = -(den * (num / den)) := by rw [mul_div_cancel₀ _ hne]
        _ = -den * (num / den) := by ring
    · simp only [desingVecField_apply, Prod.smul_snd, smul_eq_mul, rampedReducedFlow_apply]
      ring
  · rw [foldU_def, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · rw [foldU_def, lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith

/-- Time-rescaling equivalence: if `\gamma` is an integral curve of `rampedReducedFlow a r` on
`I` and `s` satisfies `s' = -(1 + a \phi - 2 \phi u)^{-1}` with
`HasDerivWithinAt \tau (-(1 + a \phi(\tau) - 2 \phi(\tau) u(\tau))) J s`, then
`\gamma \circ \tau` is an integral curve of `desingVecField a r`. -/
theorem desing_of_reduced_reparam {a r : ℝ} {γ : ℝ → ℝ × ℝ} {τ : ℝ → ℝ} {J I : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ rampedReducedFlow a r) I)
    (hmaps : MapsTo τ J I)
    (hnonfold : ∀ t ∈ I, 1 + a * (γ t).2 - 2 * (γ t).2 * (γ t).1 ≠ 0)
    (hτ : ∀ s ∈ J,
      HasDerivWithinAt τ (-(1 + a * (γ (τ s)).2 - 2 * (γ (τ s)).2 * (γ (τ s)).1)) J s) :
    IsIntegralCurveOn (γ ∘ τ) (fun _ ↦ desingVecField a r) J := by
  intro s hs
  have hγd : HasDerivWithinAt γ (rampedReducedFlow a r (γ (τ s))) I (τ s) :=
    hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hγ (τ s) (hmaps hs))
  have hcomp := HasDerivWithinAt.scomp s hγd (hτ s hs) hmaps
  have hrel := (desing_rescaling_relation a r (γ (τ s)).1 (γ (τ s)).2).1 (hnonfold (τ s) (hmaps hs))
  rw [show ((-(1 + a * (γ (τ s)).2 - 2 * (γ (τ s)).2 * (γ (τ s)).1)) •
      rampedReducedFlow a r (γ (τ s))) = desingVecField a r (γ (τ s)) from hrel.symm] at hcomp
  exact hcomp.hasFDerivAtFilter

end Proposition3AndDesing

/-! ### 3. Proposition 4: Folded Saddle Singularity, Linearization, and Asymptotics -/

section Proposition4

/-- Discriminant `\Delta(a, r) = 1 - 2 a (1 + 3 r) + a^2 (1 + r)^2` of the quadratic
folded-singularity equation. -/
def fsDisc (a r : ℝ) : ℝ := (1 - a) ^ 2 - 2 * a * (3 - a) * r + a ^ 2 * r ^ 2

theorem fsDisc_def (a r : ℝ) :
    fsDisc a r = (1 - a) ^ 2 - 2 * a * (3 - a) * r + a ^ 2 * r ^ 2 := rfl

theorem fsDisc_eq_paper (a r : ℝ) :
    fsDisc a r = 1 - 2 * a * (1 + 3 * r) + a ^ 2 * (1 + r) ^ 2 := by
  rw [fsDisc_def]; ring

/-- Larger quadratic root `u^*_+(a, r)` giving the ecologically relevant folded saddle `u^*`. -/
noncomputable def fsUPlus (a r : ℝ) : ℝ :=
  (1 + a * (1 + r) + √(fsDisc a r)) / (2 * (1 + 2 * r))

theorem fsUPlus_def (a r : ℝ) :
    fsUPlus a r = (1 + a * (1 + r) + √(fsDisc a r)) / (2 * (1 + 2 * r)) := rfl

/-- Smaller quadratic root `u^*_-(a, r)` (admitting inadmissible `\phi^*_- > 1`). -/
noncomputable def fsUMinus (a r : ℝ) : ℝ :=
  (1 + a * (1 + r) - √(fsDisc a r)) / (2 * (1 + 2 * r))

theorem fsUMinus_def (a r : ℝ) :
    fsUMinus a r = (1 + a * (1 + r) - √(fsDisc a r)) / (2 * (1 + 2 * r)) := rfl

/-- Folded saddle coordinate `\phi^*(a, r) = (2 u^*_+(a, r) - a)^{-1}`. -/
noncomputable def fsPhiPlus (a r : ℝ) : ℝ := (2 * fsUPlus a r - a)⁻¹

theorem fsPhiPlus_def (a r : ℝ) : fsPhiPlus a r = (2 * fsUPlus a r - a)⁻¹ := rfl

/-- Folded saddle equilibrium `FS_{\phi,r} = (u^*(a, r), \phi^*(a, r))`. -/
noncomputable def fsPoint (a r : ℝ) : ℝ × ℝ := (fsUPlus a r, fsPhiPlus a r)

theorem fsPoint_def (a r : ℝ) : fsPoint a r = (fsUPlus a r, fsPhiPlus a r) := rfl

@[simp, grind =] theorem fsPoint_fst (a r : ℝ) : (fsPoint a r).1 = fsUPlus a r := rfl
@[simp, grind =] theorem fsPoint_snd (a r : ℝ) : (fsPoint a r).2 = fsPhiPlus a r := rfl

/-- Explicit small-rate bound `r_{\mathrm{FS}}(a) = (1 - a)^2 / 16` ensuring all admissibility
and folded-saddle bounds hold simultaneously. -/
noncomputable def fsRateBound (a : ℝ) : ℝ := (1 - a) ^ 2 / 16

theorem fsRateBound_def (a : ℝ) : fsRateBound a = (1 - a) ^ 2 / 16 := rfl

theorem fsRateBound_pos {a : ℝ} (ha1 : a < 1) : 0 < fsRateBound a := by
  rw [fsRateBound_def]
  positivity

theorem fsDisc_lower_bound {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr : r ≤ fsRateBound a) : (1 - a) ^ 2 / 2 < fsDisc a r := by
  rw [fsDisc_def]
  rw [fsRateBound] at hr
  have h1 : 2 * a * (3 - a) * r ≤ 6 * r := by
    have : a * (3 - a) ≤ 3 := by nlinarith
    nlinarith
  have h2 : 6 * r ≤ 6 * ((1 - a) ^ 2 / 16) := by linarith
  nlinarith [sq_nonneg (a * r)]

theorem fsDisc_upper_bound {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) :
    fsDisc a r < (1 - a + a * r) ^ 2 := by
  rw [fsDisc_def]
  have hdiff : (1 - a + a * r) ^ 2 - ((1 - a) ^ 2 - 2 * a * (3 - a) * r + a ^ 2 * r ^ 2) =
      4 * a * (2 - a) * r := by ring
  have hpos : 0 < 4 * a * (2 - a) * r := mul_pos (mul_pos (by positivity) (by linarith)) hr0
  linarith

private lemma fsQuadratic_roots {a r u : ℝ} (hr0 : 0 ≤ r) (hdisc : 0 ≤ fsDisc a r) :
    (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a = 0 ↔
      u = fsUMinus a r ∨ u = fsUPlus a r := by
  have hden : 0 < 2 * (1 + 2 * r) := by positivity
  have hsq : √(fsDisc a r) ^ 2 = fsDisc a r := Real.sq_sqrt hdisc
  have hcomp : ((2 * (1 + 2 * r)) * u - (1 + a * (1 + r))) ^ 2 - fsDisc a r =
      4 * (1 + 2 * r) * ((1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a) := by
    rw [fsDisc_def]; ring
  constructor
  · intro hq
    rw [hq, mul_zero, sub_eq_zero] at hcomp
    have hdiff : ((2 * (1 + 2 * r)) * u - (1 + a * (1 + r))) ^ 2 = √(fsDisc a r) ^ 2 := by
      rw [hcomp, hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff with hp | hm
    · right; rw [fsUPlus_def, eq_div_iff hden.ne']; linarith
    · left; rw [fsUMinus_def, eq_div_iff hden.ne']; linarith
  · rintro (rfl | rfl)
    · have hmul : 2 * (1 + 2 * r) * fsUMinus a r = 1 + a * (1 + r) - √(fsDisc a r) := by
        rw [fsUMinus_def]; exact mul_div_cancel₀ _ hden.ne'
      have h0 : ((2 * (1 + 2 * r)) * fsUMinus a r - (1 + a * (1 + r))) ^ 2 - fsDisc a r = 0 := by
        rw [hmul]
        calc (1 + a * (1 + r) - √(fsDisc a r) - (1 + a * (1 + r))) ^ 2 - fsDisc a r
            = √(fsDisc a r) ^ 2 - fsDisc a r := by ring
          _ = 0 := sub_eq_zero.mpr hsq
      rw [hcomp] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    · have hmul : 2 * (1 + 2 * r) * fsUPlus a r = 1 + a * (1 + r) + √(fsDisc a r) := by
        rw [fsUPlus_def]; exact mul_div_cancel₀ _ hden.ne'
      have h0 : ((2 * (1 + 2 * r)) * fsUPlus a r - (1 + a * (1 + r))) ^ 2 - fsDisc a r = 0 := by
        rw [hmul]
        calc (1 + a * (1 + r) + √(fsDisc a r) - (1 + a * (1 + r))) ^ 2 - fsDisc a r
            = √(fsDisc a r) ^ 2 - fsDisc a r := by ring
          _ = 0 := sub_eq_zero.mpr hsq
      rw [hcomp] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)

theorem fsUPlus_bounds {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    (1 + a) / 2 < fsUPlus a r ∧ fsUPlus a r < 1 ∧
    a < fsUPlus a r ∧ phiMin a < fsPhiPlus a r ∧ fsPhiPlus a r < 1 := by
  have hdisc := fsDisc_lower_bound ha0 ha1 hr0.le hr
  have hdisc_pos : 0 < fsDisc a r := lt_trans (by positivity) hdisc
  have hsqrt_gt : (1 - a) / 2 < √(fsDisc a r) := by
    have hsq : ((1 - a) / 2) ^ 2 < fsDisc a r := by nlinarith
    exact Real.lt_sqrt_of_sq_lt hsq
  have hsqrt_lt : √(fsDisc a r) < 1 - a + a * r :=
    Real.sqrt_lt' (by positivity) |>.mpr (fsDisc_upper_bound ha0 ha1 hr0)
  have hr_small : r < (1 - a) / 8 := by
    rw [fsRateBound] at hr
    have h1a : 1 - a ≤ 1 := by linarith
    have : (1 - a) ^ 2 / 16 ≤ (1 - a) / 16 := by nlinarith
    linarith
  have hden : 0 < 2 * (1 + 2 * r) := by positivity
  have hu_gt_mid : (1 + a) / 2 < fsUPlus a r := by
    rw [fsUPlus_def, div_lt_div_iff₀ (by norm_num) hden]
    nlinarith
  have hu_lt_1 : fsUPlus a r < 1 := by
    rw [fsUPlus_def, div_lt_one hden]
    nlinarith
  have hu_gt_a : a < fsUPlus a r := by linarith
  have h2ua_gt1 : 1 < 2 * fsUPlus a r - a := by linarith
  have h2ua_lt2a : 2 * fsUPlus a r - a < 2 - a := by linarith
  have hphi_min : phiMin a < fsPhiPlus a r := by
    rw [phiMin_def, fsPhiPlus_def]
    exact inv_strictAnti₀ (by linarith) h2ua_lt2a
  have hphi_lt1 : fsPhiPlus a r < 1 := by
    rw [fsPhiPlus_def]
    exact inv_lt_one_of_one_lt₀ h2ua_gt1
  exact ⟨hu_gt_mid, hu_lt_1, hu_gt_a, hphi_min, hphi_lt1⟩

theorem fsUMinus_inadmissible {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    a < fsUMinus a r ∧ fsUMinus a r < (1 + a) / 2 ∧
    1 < (2 * fsUMinus a r - a)⁻¹ := by
  have hdisc := fsDisc_lower_bound ha0 ha1 hr0.le hr
  have hdisc_pos : 0 < fsDisc a r := lt_trans (by positivity) hdisc
  have hr_lt : 3 * a * r < 1 - a := by
    rw [fsRateBound] at hr
    have h1a : 1 - a ≤ 1 := by linarith
    nlinarith
  have hsqrt_lt : √(fsDisc a r) < 1 - a - 3 * a * r := by
    apply (Real.sqrt_lt' (by linarith)).mpr
    rw [fsDisc_def]
    have hdiff : (1 - a - 3 * a * r) ^ 2 -
        ((1 - a) ^ 2 - 2 * a * (3 - a) * r + a ^ 2 * r ^ 2) = 4 * a ^ 2 * r * (1 + 2 * r) := by
      ring
    have hpos : 0 < 4 * a ^ 2 * r * (1 + 2 * r) := by positivity
    linarith
  have hden : 0 < 2 * (1 + 2 * r) := by positivity
  have h1 : a < fsUMinus a r := by
    rw [fsUMinus_def, lt_div_iff₀ hden]
    linarith
  have h2 : fsUMinus a r < (1 + a) / 2 := by
    rw [fsUMinus_def, div_lt_div_iff₀ hden (by norm_num)]
    have hsqrt_pos : 0 < √(fsDisc a r) := Real.sqrt_pos.mpr hdisc_pos
    nlinarith
  have h2u_pos : 0 < 2 * fsUMinus a r - a := by linarith
  have h2u_lt1 : 2 * fsUMinus a r - a < 1 := by linarith
  exact ⟨h1, h2, (one_lt_inv₀ h2u_pos).mpr h2u_lt1⟩

theorem fsPoint_zero {a r : ℝ} (hr0 : 0 ≤ r) (hdisc : 0 ≤ fsDisc a r)
    (h2u : 2 * fsUPlus a r - a ≠ 0) :
    desingVecField a r (fsPoint a r) = 0 := by
  have hq := (fsQuadratic_roots hr0 hdisc).mpr (Or.inr rfl)
  have hinv : fsPhiPlus a r * (2 * fsUPlus a r - a) = 1 := by
    rw [fsPhiPlus_def]; exact inv_mul_cancel₀ h2u
  have hrel : (1 - fsPhiPlus a r * fsUPlus a r) * (fsUPlus a r - 1) + r * fsUPlus a r = 0 := by
    have hprod : fsPhiPlus a r * fsUPlus a r * 2 - fsPhiPlus a r * a = 1 := by linarith
    have hexp : ((1 - fsPhiPlus a r * fsUPlus a r) * (fsUPlus a r - 1) + r * fsUPlus a r) *
        (2 * fsUPlus a r - a) =
        (2 * fsUPlus a r - a) * (fsUPlus a r - 1 + r * fsUPlus a r) -
          (fsPhiPlus a r * (2 * fsUPlus a r - a)) * fsUPlus a r * (fsUPlus a r - 1) := by ring
    rw [hinv] at hexp
    have hzero : (2 * fsUPlus a r - a) * (fsUPlus a r - 1 + r * fsUPlus a r) -
        1 * fsUPlus a r * (fsUPlus a r - 1) =
        (1 + 2 * r) * fsUPlus a r ^ 2 - (1 + a * (1 + r)) * fsUPlus a r + a := by ring
    rw [hzero, hq] at hexp
    exact (mul_eq_zero.mp hexp).resolve_right h2u
  have hfold : 1 + a * fsPhiPlus a r - 2 * fsPhiPlus a r * fsUPlus a r = 0 := by linarith
  ext <;> simp [fsPoint_def, hrel, hfold]

theorem fsUPlus_eq_foldU {a r : ℝ} (h2u : 2 * fsUPlus a r - a ≠ 0) :
    fsUPlus a r = foldU a (fsPhiPlus a r) := by
  rw [foldU_def, fsPhiPlus_def]
  have hinv_ne : (2 * fsUPlus a r - a)⁻¹ ≠ 0 := inv_ne_zero h2u
  have hden_ne : 2 * (2 * fsUPlus a r - a)⁻¹ ≠ 0 := mul_ne_zero two_ne_zero hinv_ne
  rw [eq_div_iff hden_ne]
  calc fsUPlus a r * (2 * (2 * fsUPlus a r - a)⁻¹)
      = ((2 * fsUPlus a r - a) + a) * (2 * fsUPlus a r - a)⁻¹ := by ring
    _ = (2 * fsUPlus a r - a) * (2 * fsUPlus a r - a)⁻¹ + a * (2 * fsUPlus a r - a)⁻¹ := by ring
    _ = 1 + a * (2 * fsUPlus a r - a)⁻¹ := by rw [mul_inv_cancel₀ h2u]

/-- Classification of zeros of the desingularized vector field `desingVecField`: every zero
`(u, \phi)` is either `(a, a^{-1})` (inadmissible), `(u^*_-, \phi^*_-)` (inadmissible with
`\phi^*_- > 1`), or `FS_{\phi,r} = (u^*_+, \phi^*_+)`. Consequently, for `a \in (0, 1)` and
`0 < r \le r_{\mathrm{FS}}(a)`, `FS_{\phi,r}` is the unique folded singularity with
`\phi \in (0, 1)`, and lies in `(\phi_{\min,\delta}, \phi_{\max,\delta})` whenever
`0 < \delta < \min(\phi^*(a,r) - \phi_{\min}, 1 - \phi^*(a,r))`. -/
theorem prop4_foldedSaddle_classification {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) :
    desingVecField a r (fsPoint a r) = 0 ∧
    (∀ u φ, desingVecField a r (u, φ) = 0 ↔
      (u = a ∧ φ = a⁻¹) ∨ (u = fsUMinus a r ∧ φ = (2 * u - a)⁻¹) ∨ (u, φ) = fsPoint a r) ∧
    (1 < a⁻¹ ∧ 1 < (2 * fsUMinus a r - a)⁻¹) ∧
    (∀ u φ, desingVecField a r (u, φ) = 0 → φ ∈ Ioo 0 1 → (u, φ) = fsPoint a r) ∧
    (∀ δ > 0, δ < fsPhiPlus a r - phiMin a → δ < 1 - fsPhiPlus a r →
      fsPhiPlus a r ∈ Ioo (phiMinDelta a δ) (phiMaxDelta δ)) := by
  have hdisc : 0 ≤ fsDisc a r :=
    le_of_lt (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr0.le hr))
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr
  have hmin := fsUMinus_inadmissible ha0 ha1 hr0 hr
  have h2u_plus : 2 * fsUPlus a r - a ≠ 0 := by linarith [hbd.1]
  have h2u_minus : 2 * fsUMinus a r - a ≠ 0 := by linarith [hmin.1]
  have hzero : desingVecField a r (fsPoint a r) = 0 := fsPoint_zero hr0.le hdisc h2u_plus
  have hclass : ∀ u φ, desingVecField a r (u, φ) = 0 ↔
      (u = a ∧ φ = a⁻¹) ∨ (u = fsUMinus a r ∧ φ = (2 * u - a)⁻¹) ∨ (u, φ) = fsPoint a r := by
    intro u φ
    constructor
    · intro h
      have h1 : -(u - a) * ((1 - φ * u) * (u - 1) + r * u) = 0 := by
        simpa [desingVecField_apply] using congrArg Prod.fst h
      have h2 : -r * (1 + a * φ - 2 * φ * u) = 0 := by
        simpa [desingVecField_apply] using congrArg Prod.snd h
      have hline : 1 + a * φ - 2 * φ * u = 0 := (mul_eq_zero.mp h2).resolve_left (by linarith)
      have hmul1 : φ * (2 * u - a) = 1 := by linarith
      have h2ua_ne : 2 * u - a ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul1; norm_num at hmul1
      have hphi_eq : φ = (2 * u - a)⁻¹ := eq_inv_of_mul_eq_one_left hmul1
      rcases mul_eq_zero.mp h1 with hua | hfac
      · left; exact ⟨by linarith, by rw [hphi_eq, show u = a by linarith]; ring_nf⟩
      · have hq : (1 + 2 * r) * u ^ 2 - (1 + a * (1 + r)) * u + a = 0 := by
          have hexp : ((1 - φ * u) * (u - 1) + r * u) * (2 * u - a) =
              (2 * u - a) * (u - 1 + r * u) - (φ * (2 * u - a)) * u * (u - 1) := by ring
          rw [hfac, zero_mul, hmul1, one_mul] at hexp
          linarith
        rcases (fsQuadratic_roots hr0.le hdisc).mp hq with rfl | rfl
        · right; left; exact ⟨rfl, hphi_eq⟩
        · right; right; ext <;> [rfl; exact hphi_eq.trans (fsPhiPlus_def a r).symm]
    · rintro (⟨hu, hφ⟩ | ⟨hu, hφ⟩ | heq)
      · rw [hφ, hu]
        have hline : 1 + a * a⁻¹ - 2 * a⁻¹ * a = 0 := by
          have haa : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
          calc 1 + a * a⁻¹ - 2 * a⁻¹ * a = 1 + a * a⁻¹ - 2 * (a * a⁻¹) := by ring
            _ = 0 := by rw [haa]; ring
        ext <;> simp [hline]
      · rw [hφ, hu]
        have hq := (fsQuadratic_roots hr0.le hdisc).mpr (Or.inl rfl)
        have hinv : (2 * fsUMinus a r - a)⁻¹ * (2 * fsUMinus a r - a) = 1 :=
          inv_mul_cancel₀ h2u_minus
        have hrel : (1 - (2 * fsUMinus a r - a)⁻¹ * fsUMinus a r) * (fsUMinus a r - 1) +
            r * fsUMinus a r = 0 := by
          have hexp : ((1 - (2 * fsUMinus a r - a)⁻¹ * fsUMinus a r) * (fsUMinus a r - 1) +
              r * fsUMinus a r) * (2 * fsUMinus a r - a) =
              (2 * fsUMinus a r - a) * (fsUMinus a r - 1 + r * fsUMinus a r) -
                ((2 * fsUMinus a r - a)⁻¹ * (2 * fsUMinus a r - a)) *
                  fsUMinus a r * (fsUMinus a r - 1) := by ring
          rw [hinv] at hexp
          have hzero : (2 * fsUMinus a r - a) * (fsUMinus a r - 1 + r * fsUMinus a r) -
              1 * fsUMinus a r * (fsUMinus a r - 1) =
              (1 + 2 * r) * fsUMinus a r ^ 2 - (1 + a * (1 + r)) * fsUMinus a r + a := by ring
          rw [hzero, hq] at hexp
          exact (mul_eq_zero.mp hexp).resolve_right h2u_minus
        have hfold : 1 + a * (2 * fsUMinus a r - a)⁻¹ -
            2 * (2 * fsUMinus a r - a)⁻¹ * fsUMinus a r = 0 := by linarith
        ext <;> simp [hrel, hfold]
      · rw [heq]; exact hzero
  refine ⟨hzero, hclass, ⟨(one_lt_inv₀ ha0).mpr ha1, hmin.2.2⟩, fun u φ hz hφ ↦ ?_,
    fun δ hδ h1 h2 ↦ ?_⟩
  · rcases (hclass u φ).mp hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | heq
    · exfalso; linarith [(one_lt_inv₀ ha0).mpr ha1, hφ.2]
    · exfalso; linarith [hmin.2.2, hφ.2]
    · exact heq
  · rw [phiMinDelta_def, phiMaxDelta_def, phiMax_def]
    exact ⟨by linarith, by linarith⟩

end Proposition4

end Papers.arxiv_2610_12319
