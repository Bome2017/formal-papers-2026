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

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.ODE.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Minimal Allee Predator-Prey Model and Geometric Singular Perturbation Setup

Dimensional Lotka-Volterra predator-prey system with strong Allee effect, coordinate
nondimensionalization to the slow-fast system, positive-quadrant invariance, singular limits
(reduced problem and layer problem), critical manifold sheets `S₀⁰` and `S₀¹`, fold point `F`,
and equilibria `O`, `P₁`, `P₂`, and `S`.

## Main declarations

- `Papers.arxiv_2610_12319.dimVecField`: dimensional predator-prey vector field.
- `Papers.arxiv_2610_12319.slowVecField`, `fastVecField`, `layerVecField`: dimensionless slow,
  fast, and layer vector fields.
- `Papers.arxiv_2610_12319.nondimEquiv_of_dimSol`, `dimEquiv_of_nondimSol`: exact equivalence
  between the dimensional ODE and the dimensionless slow and fast ODEs.
- `Papers.arxiv_2610_12319.nonnegQuadrant`, `posQuadrant`,
  `slowVecField_posQuadrant_invariant`, `slowVecField_nonnegQuadrant_invariant`,
  `fastVecField_posQuadrant_invariant`, `fastVecField_nonnegQuadrant_invariant`: quadrant
  invariance under the slow and fast flows.
- `Papers.arxiv_2610_12319.critManifold0`, `critManifold1`, `foldPoint`, `eqO`, `eqP1`, `eqP2`,
  `eqS`: critical manifolds and singular equilibria.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.12319v1`), Sections 2–3:
- Dimensional system: `\eqref{eq-dimensional}`.
- Coordinate rescaling and dimensionless slow system: `\eqref{eq-1}`.
- Reduced problem and critical manifolds: `\eqref{eq-2}`, `\eqref{eq-6}`.
- Fast system and layer problem: `\eqref{eq-3}`, `\eqref{eq-4}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2610_12319

/-! ### 1. Dimensional Model and Nondimensionalization -/

section DimensionalAndNondim

/-- Dimensional Lotka-Volterra predator-prey vector field with strong Allee effect
(`\eqref{eq-dimensional}`). -/
noncomputable def dimVecField (R K A p c m : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (R * z.1 * (1 - z.1 / K) * (z.1 - A) - p * z.1 * z.2, c * p * z.1 * z.2 - m * z.2)

theorem dimVecField_def (R K A p c m : ℝ) (z : ℝ × ℝ) :
    dimVecField R K A p c m z =
      (R * z.1 * (1 - z.1 / K) * (z.1 - A) - p * z.1 * z.2, c * p * z.1 * z.2 - m * z.2) :=
  rfl

@[simp, grind =]
theorem dimVecField_apply (R K A p c m U V : ℝ) :
    dimVecField R K A p c m (U, V) =
      (R * U * (1 - U / K) * (U - A) - p * U * V, c * p * U * V - m * V) :=
  rfl

/-- Dimensionless slow vector field `\dot u, \dot v` for `\varepsilon \neq 0` (`\eqref{eq-1}`). -/
noncomputable def slowVecField (a φ ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2) / ε, z.2 * (z.1 - 1))

theorem slowVecField_def (a φ ε : ℝ) (z : ℝ × ℝ) :
    slowVecField a φ ε z =
      ((z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2) / ε, z.2 * (z.1 - 1)) :=
  rfl

@[simp, grind =]
theorem slowVecField_apply (a φ ε u v : ℝ) :
    slowVecField a φ ε (u, v) =
      ((u * (1 - φ * u) * (u - a) - u * v) / ε, v * (u - 1)) :=
  rfl

/-- Dimensionless fast vector field `(u', v')` (`\eqref{eq-3}`). -/
def fastVecField (a φ ε : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2, ε * (z.2 * (z.1 - 1)))

theorem fastVecField_def (a φ ε : ℝ) (z : ℝ × ℝ) :
    fastVecField a φ ε z =
      (z.1 * (1 - φ * z.1) * (z.1 - a) - z.1 * z.2, ε * (z.2 * (z.1 - 1))) :=
  rfl

@[simp, grind =]
theorem fastVecField_apply (a φ ε u v : ℝ) :
    fastVecField a φ ε (u, v) =
      (u * (1 - φ * u) * (u - a) - u * v, ε * (v * (u - 1))) :=
  rfl

/-- Dimensionless layer vector field (`\varepsilon = 0` in the fast system, `\eqref{eq-4}`). -/
def layerVecField (a φ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  fastVecField a φ 0 z

theorem layerVecField_def (a φ : ℝ) (z : ℝ × ℝ) :
    layerVecField a φ z = fastVecField a φ 0 z :=
  rfl

@[simp, grind =]
theorem layerVecField_apply (a φ u v : ℝ) :
    layerVecField a φ (u, v) = (u * (1 - φ * u) * (u - a) - u * v, 0) := by
  simp [layerVecField]

/-- Dimensionless inverse prey carrying capacity `\phi = m / (c p K)`. -/
noncomputable def nondimPhi (K p c m : ℝ) : ℝ := m / (c * p * K)

theorem nondimPhi_def (K p c m : ℝ) : nondimPhi K p c m = m / (c * p * K) := rfl

/-- Dimensionless Allee threshold `a = (c p / m) A`. -/
noncomputable def nondimAllee (A p c m : ℝ) : ℝ := (c * p / m) * A

theorem nondimAllee_def (A p c m : ℝ) : nondimAllee A p c m = (c * p / m) * A := rfl

/-- Dimensionless singular perturbation parameter `\varepsilon = c p / R`. -/
noncomputable def nondimEps (R p c : ℝ) : ℝ := (c * p) / R

theorem nondimEps_def (R p c : ℝ) : nondimEps R p c = (c * p) / R := rfl

/-- Rescaling from dimensional coordinates `(U, V)` at time `T` to `(u, v)` at slow time `\tau`. -/
noncomputable def nondimCoords (R p c m : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((c * p / m) * z.1, (c * p ^ 2 / (m * R)) * z.2)

theorem nondimCoords_def (R p c m : ℝ) (z : ℝ × ℝ) :
    nondimCoords R p c m z = ((c * p / m) * z.1, (c * p ^ 2 / (m * R)) * z.2) :=
  rfl

@[simp, grind =]
theorem nondimCoords_apply (R p c m U V : ℝ) :
    nondimCoords R p c m (U, V) = ((c * p / m) * U, (c * p ^ 2 / (m * R)) * V) :=
  rfl

/-- Parameter ordering `0 < A < m / (c p) < K` places `(a, \phi)` inside `(0, 1) \times (0, 1)`. -/
theorem nondim_params_in_unit_interval {R K A p c m : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hc : 0 < c) (hm : 0 < m)
    (hAK : A < m / (c * p)) (hmK : m / (c * p) < K) (hA : 0 < A) :
    0 < nondimAllee A p c m ∧ nondimAllee A p c m < 1 ∧
    0 < nondimPhi K p c m ∧ nondimPhi K p c m < 1 ∧
    0 < nondimEps R p c := by
  have hcp : 0 < c * p := mul_pos hc hp
  have hK : 0 < K := lt_trans (div_pos hm hcp) hmK
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mul_pos (div_pos hcp hm) hA
  · calc
      nondimAllee A p c m = (c * p / m) * A := rfl
      _ < (c * p / m) * (m / (c * p)) :=
        mul_lt_mul_of_pos_left hAK (div_pos hcp hm)
      _ = 1 := by field_simp [hm.ne', hcp.ne']
  · exact div_pos hm (mul_pos hcp hK)
  · rw [nondimPhi, div_lt_one (mul_pos hcp hK)]
    exact (div_lt_iff₀ hcp).mp hmK |>.trans_eq (by ring)
  · exact div_pos hcp hR

private lemma isIntegralCurveOn_hasDerivWithinAt {γ : ℝ → ℝ × ℝ} {v : ℝ → ℝ × ℝ → ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (hγ : IsIntegralCurveOn γ v s) (ht : t ∈ s) :
    HasDerivWithinAt γ (v t (γ t)) s t :=
  hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hγ t ht)

/-- A dimensional integral curve `(U, V)` of `dimVecField` on `S` transforms via `nondimCoords`
into an integral curve `(u, v)` of the dimensionless slow system `slowVecField` on `(· * m) '' S`
with slow time `\tau = m T`. -/
theorem nondimEquiv_of_dimSol {R K A p c m : ℝ}
    (hR : R ≠ 0) (hK : K ≠ 0) (hp : p ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0)
    {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ dimVecField R K A p c m) s) :
    IsIntegralCurveOn (fun τ ↦ nondimCoords R p c m (γ (τ / m)))
      (fun _ ↦ slowVecField (nondimAllee A p c m) (nondimPhi K p c m) (nondimEps R p c))
      ((· * m) '' s) := by
  rintro τ ⟨T, hTs, rfl⟩
  have hT_div : T * m / m = T := by field_simp [hm]
  have hderiv : HasDerivWithinAt γ (dimVecField R K A p c m (γ (T * m / m))) s (T * m / m) := by
    rw [hT_div]
    exact isIntegralCurveOn_hasDerivWithinAt hγ hTs
  have hdiv : HasDerivWithinAt (fun τ' : ℝ ↦ τ' / m) (1 / m) ((· * m) '' s) (T * m) :=
    ((hasDerivWithinAt_id (T * m) _).div_const m)
  have hcomp0 : HasDerivWithinAt (γ ∘ fun τ' ↦ τ' / m)
      ((1 / m) • dimVecField R K A p c m (γ T)) ((· * m) '' s) (T * m) := by
    have h1 := HasDerivWithinAt.scomp (T * m) hderiv hdiv (by
      rintro τ' ⟨T', hT's, rfl⟩
      simpa [hm] using hT's)
    simpa [hT_div] using h1
  have hcomp : HasDerivWithinAt (fun τ' ↦ γ (τ' / m))
      ((1 / m) • dimVecField R K A p c m (γ T)) ((· * m) '' s) (T * m) := hcomp0
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (((c * p / m) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((c * p ^ 2 / (m * R)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hlin : HasFDerivAt (nondimCoords R p c m) L (γ (T * m / m)) := by
    rw [hT_div]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ T)).const_smul
      (c * p / m)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ T)).const_smul (c * p ^ 2 / (m * R)))
  have hfinal := hlin.comp_hasDerivWithinAt (T * m) hcomp
  rcases hγT : γ T with ⟨U, V⟩
  have hderiv_eq : L ((1 / m) • dimVecField R K A p c m (γ T)) =
      slowVecField (nondimAllee A p c m) (nondimPhi K p c m) (nondimEps R p c)
        (nondimCoords R p c m (γ (T * m / m))) := by
    rw [hT_div, hγT]
    ext
    · simp only [L, nondimCoords_apply, slowVecField_apply, dimVecField_apply, nondimAllee,
        nondimPhi, nondimEps, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.smul_fst,
        Prod.smul_snd]
      field_simp [hR, hK, hp, hc, hm]
    · simp only [L, nondimCoords_apply, slowVecField_apply, dimVecField_apply, nondimAllee,
        nondimPhi, nondimEps, ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.smul_fst,
        Prod.smul_snd]
      field_simp [hR, hK, hp, hc, hm]
  exact (hfinal.congr_deriv hderiv_eq).hasFDerivAtFilter

/-- Reparameterizing a slow integral curve `(u, v)` of `slowVecField` via fast time
`t = \tau / \varepsilon` yields an integral curve of the fast system `fastVecField`
(`\eqref{eq-3}`). -/
theorem fast_of_slow_sol {a φ ε : ℝ} (hε : ε ≠ 0)
    {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ slowVecField a φ ε) s) :
    IsIntegralCurveOn (fun t ↦ γ (ε * t)) (fun _ ↦ fastVecField a φ ε) ((· / ε) '' s) := by
  rintro t ⟨τ, hτs, rfl⟩
  have ht_mul : ε * (τ / ε) = τ := by field_simp [hε]
  have hderiv : HasDerivWithinAt γ (slowVecField a φ ε (γ (ε * (τ / ε)))) s (ε * (τ / ε)) := by
    rw [ht_mul]
    exact isIntegralCurveOn_hasDerivWithinAt hγ hτs
  have hmul : HasDerivWithinAt (fun t' : ℝ ↦ ε * t') ε ((· / ε) '' s) (τ / ε) := by
    simpa using (hasDerivWithinAt_id (τ / ε) ((· / ε) '' s)).const_mul ε
  have hcomp0 : HasDerivWithinAt (γ ∘ fun t' ↦ ε * t')
      (ε • slowVecField a φ ε (γ τ)) ((· / ε) '' s) (τ / ε) := by
    have h1 := HasDerivWithinAt.scomp (τ / ε) hderiv hmul (by
      rintro t' ⟨τ', hτ's, rfl⟩
      have heq : ε * (τ' / ε) = τ' := by field_simp [hε]
      simpa [heq] using hτ's)
    simpa [ht_mul] using h1
  have hcomp : HasDerivWithinAt (fun t' ↦ γ (ε * t'))
      (ε • slowVecField a φ ε (γ τ)) ((· / ε) '' s) (τ / ε) := hcomp0
  rcases hγτ : γ τ with ⟨u, v⟩
  have hderiv_eq : ε • slowVecField a φ ε (γ τ) = fastVecField a φ ε (γ (ε * (τ / ε))) := by
    rw [ht_mul, hγτ]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, slowVecField_apply, fastVecField_apply]
      field_simp [hε]
    · simp only [Prod.smul_snd, smul_eq_mul, slowVecField_apply, fastVecField_apply]
  exact (hcomp.congr_deriv hderiv_eq).hasFDerivAtFilter

/-- Reparameterizing a fast integral curve `(u, v)` of `fastVecField` via slow time
`\tau = \varepsilon t` yields an integral curve of `slowVecField` (`\eqref{eq-1}`). -/
theorem slow_of_fast_sol {a φ ε : ℝ} (hε : ε ≠ 0)
    {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ fastVecField a φ ε) s) :
    IsIntegralCurveOn (fun τ ↦ γ (τ / ε)) (fun _ ↦ slowVecField a φ ε) ((· * ε) '' s) := by
  rintro τ ⟨t, hts, rfl⟩
  have hτ_div : t * ε / ε = t := by field_simp [hε]
  have hderiv : HasDerivWithinAt γ (fastVecField a φ ε (γ (t * ε / ε))) s (t * ε / ε) := by
    rw [hτ_div]
    exact isIntegralCurveOn_hasDerivWithinAt hγ hts
  have hdiv : HasDerivWithinAt (fun τ' : ℝ ↦ τ' / ε) (1 / ε) ((· * ε) '' s) (t * ε) :=
    (hasDerivWithinAt_id (t * ε) ((· * ε) '' s)).div_const ε
  have hcomp0 : HasDerivWithinAt (γ ∘ fun τ' ↦ τ' / ε)
      ((1 / ε) • fastVecField a φ ε (γ t)) ((· * ε) '' s) (t * ε) := by
    have h1 := HasDerivWithinAt.scomp (t * ε) hderiv hdiv (by
      rintro τ' ⟨t', ht's, rfl⟩
      simpa [hε] using ht's)
    simpa [hτ_div] using h1
  have hcomp : HasDerivWithinAt (fun τ' ↦ γ (τ' / ε))
      ((1 / ε) • fastVecField a φ ε (γ t)) ((· * ε) '' s) (t * ε) := hcomp0
  rcases hγt : γ t with ⟨u, v⟩
  have hderiv_eq : (1 / ε) • fastVecField a φ ε (γ t) =
      slowVecField a φ ε (γ (t * ε / ε)) := by
    rw [hτ_div, hγt]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, fastVecField_apply, slowVecField_apply]
      field_simp [hε]
    · simp only [Prod.smul_snd, smul_eq_mul, fastVecField_apply, slowVecField_apply]
      field_simp [hε]
  exact (hcomp.congr_deriv hderiv_eq).hasFDerivAtFilter

/-- Conversely, a slow integral curve of `slowVecField` transforms back to a dimensional integral
curve of `dimVecField`. -/
theorem dimEquiv_of_nondimSol {R K A p c m : ℝ}
    (hR : R ≠ 0) (hK : K ≠ 0) (hp : p ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0)
    {γ : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ
      (fun _ ↦ slowVecField (nondimAllee A p c m) (nondimPhi K p c m) (nondimEps R p c)) s) :
    IsIntegralCurveOn
      (fun T ↦ ((m / (c * p)) * (γ (m * T)).1, (m * R / (c * p ^ 2)) * (γ (m * T)).2))
      (fun _ ↦ dimVecField R K A p c m) ((· / m) '' s) := by
  rintro T ⟨τ, hτs, rfl⟩
  have hT_mul : m * (τ / m) = τ := by field_simp [hm]
  have hderiv : HasDerivWithinAt γ
      (slowVecField (nondimAllee A p c m) (nondimPhi K p c m) (nondimEps R p c)
        (γ (m * (τ / m)))) s (m * (τ / m)) := by
    rw [hT_mul]
    exact isIntegralCurveOn_hasDerivWithinAt hγ hτs
  have hmul : HasDerivWithinAt (fun T' : ℝ ↦ m * T') m ((· / m) '' s) (τ / m) := by
    simpa using (hasDerivWithinAt_id (τ / m) ((· / m) '' s)).const_mul m
  have hcomp0 : HasDerivWithinAt (γ ∘ fun T' ↦ m * T')
      (m • slowVecField (nondimAllee A p c m) (nondimPhi K p c m) (nondimEps R p c) (γ τ))
      ((· / m) '' s) (τ / m) := by
    have h1 := HasDerivWithinAt.scomp (τ / m) hderiv hmul (by
      rintro T' ⟨τ', hτ's, rfl⟩
      have heq : m * (τ' / m) = τ' := by field_simp [hm]
      simpa [heq] using hτ's)
    simpa [hT_mul] using h1
  have hcomp : HasDerivWithinAt (fun T' ↦ γ (m * T'))
      (m • slowVecField (nondimAllee A p c m) (nondimPhi K p c m) (nondimEps R p c) (γ τ))
      ((· / m) '' s) (τ / m) := hcomp0
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (((m / (c * p)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((m * R / (c * p ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hlin : HasFDerivAt
      (fun z : ℝ × ℝ ↦ ((m / (c * p)) * z.1, (m * R / (c * p ^ 2)) * z.2))
      L (γ (m * (τ / m))) := by
    rw [hT_mul]
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ τ)).const_smul
      (m / (c * p))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ τ)).const_smul
        (m * R / (c * p ^ 2)))
  have hfinal := hlin.comp_hasDerivWithinAt (τ / m) hcomp
  rcases hγτ : γ τ with ⟨u, v⟩
  have hderiv_eq :
      L (m • slowVecField (nondimAllee A p c m) (nondimPhi K p c m) (nondimEps R p c) (γ τ)) =
      dimVecField R K A p c m
        ((m / (c * p)) * (γ (m * (τ / m))).1, (m * R / (c * p ^ 2)) * (γ (m * (τ / m))).2) := by
    rw [hT_mul, hγτ]
    ext
    · simp only [L, slowVecField_apply, dimVecField_apply, nondimAllee, nondimPhi, nondimEps,
        ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.smul_fst,
        Prod.smul_snd]
      field_simp [hR, hK, hp, hc, hm]
    · simp only [L, slowVecField_apply, dimVecField_apply, nondimAllee, nondimPhi, nondimEps,
        ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.smul_fst,
        Prod.smul_snd]
      field_simp [hR, hK, hp, hc, hm]
  exact (hfinal.congr_deriv hderiv_eq).hasFDerivAtFilter

end DimensionalAndNondim

/-! ### 2. Quadrant Invariance Under the Dimensionless Slow and Fast Flows -/

section QuadrantInvariance

/-- Closed nonnegative quadrant `\mathbb{R}_+^2 = [0, \infty)^2` containing `S₀⁰`, `S₀¹`, and
boundary equilibria. -/
def nonnegQuadrant : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

theorem nonnegQuadrant_def : nonnegQuadrant = {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} := rfl

@[simp, grind =]
theorem mem_nonnegQuadrant_iff {z : ℝ × ℝ} : z ∈ nonnegQuadrant ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := Iff.rfl

/-- Open positive quadrant `(0, \infty)^2`. -/
def posQuadrant : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}

theorem posQuadrant_def : posQuadrant = {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := rfl

@[simp, grind =]
theorem mem_posQuadrant_iff {z : ℝ × ℝ} : z ∈ posQuadrant ↔ 0 < z.1 ∧ 0 < z.2 := Iff.rfl

private lemma zero_of_hasDerivWithinAt_mul_zero {g f : ℝ → ℝ} {t₀ T : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T)) (hf_cont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t * f t) (Icc 0 T) t)
    (ht₀ : t₀ ∈ Icc 0 T) (hft₀ : f t₀ = 0) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hsq_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ f s ^ 2) (2 * g t * f t ^ 2) (Icc 0 T) t := fun t ht ↦ by
    have hd := (hderiv t ht).pow 2
    refine hd.congr_deriv ?_
    ring
  have hfwd : ∀ t ∈ Icc t₀ T, f t = 0 := by
    intro t ht
    have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc ht₀.1 le_rfl
    have hw_cont : ContinuousOn (fun s ↦ f s ^ 2) (Icc t₀ T) := (hf_cont.mono hsub).pow 2
    have hw_diff : ∀ s ∈ Ioo t₀ T, HasDerivAt (fun x ↦ f x ^ 2) (2 * g s * f s ^ 2) s := by
      intro s hs
      have hs' : s ∈ Icc 0 T := hsub ⟨hs.1.le, hs.2.le⟩
      have hIoo : Ioo t₀ T ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
      exact (hsq_deriv s hs').hasDerivAt
        (Filter.mem_of_superset hIoo fun x hx ↦ hsub ⟨hx.1.le, hx.2.le⟩)
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (-2 * M * s) * f s ^ 2
    have hψ_cont : ContinuousOn ψ (Icc t₀ T) :=
      (continuous_const.mul continuous_id).rexp.continuousOn.mul hw_cont
    have hψ_nonpos : ∀ s ∈ Ioo t₀ T, HasDerivWithinAt ψ
        (Real.exp (-2 * M * s) * (2 * (g s - M) * f s ^ 2)) (Ioo t₀ T) s := by
      intro s hs
      have h1 : HasDerivAt (fun x ↦ Real.exp (-2 * M * x))
          (Real.exp (-2 * M * s) * (-2 * M)) s := by
        simpa [mul_assoc] using ((hasDerivAt_id' s).const_mul (-2 * M)).exp
      have h2 := hw_diff s hs
      have hprod := (h1.mul h2).hasDerivWithinAt (s := Ioo t₀ T)
      refine hprod.congr_deriv ?_
      ring
    have hanti : AntitoneOn ψ (Icc t₀ T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ Real.exp (-2 * M * s) * (2 * (g s - M) * f s ^ 2))
        (convex_Icc t₀ T) hψ_cont ?_ fun s hs ↦ ?_
      · intro s hs
        rw [interior_Icc]
        exact hψ_nonpos s (by rwa [← interior_Icc])
      · rw [interior_Icc] at hs
        have hgs : g s ≤ M := le_trans (le_abs_self _) (hM s (hsub ⟨hs.1.le, hs.2.le⟩))
        have hneg : 2 * (g s - M) * f s ^ 2 ≤ 0 := by
          have : g s - M ≤ 0 := by linarith
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) this)
            (sq_nonneg _)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
    have hle0 : ψ t ≤ ψ t₀ := hanti ⟨le_rfl, ht₀.2⟩ ht ht.1
    have hψ0 : ψ t₀ = 0 := by simp [ψ, hft₀]
    have hnonneg : 0 ≤ ψ t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hψt : ψ t = 0 := le_antisymm (hψ0 ▸ hle0) hnonneg
    have hsq0 : f t ^ 2 = 0 := (mul_eq_zero.mp hψt).resolve_left (Real.exp_ne_zero _)
    exact sq_eq_zero_iff.mp hsq0
  have hbwd : ∀ t ∈ Icc 0 t₀, f t = 0 := by
    intro t ht
    have hsub : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₀.2
    have hw_cont : ContinuousOn (fun s ↦ f s ^ 2) (Icc 0 t₀) := (hf_cont.mono hsub).pow 2
    have hw_diff : ∀ s ∈ Ioo 0 t₀, HasDerivAt (fun x ↦ f x ^ 2) (2 * g s * f s ^ 2) s := by
      intro s hs
      have hs' : s ∈ Icc 0 T := hsub ⟨hs.1.le, hs.2.le⟩
      have hIoo : Ioo 0 t₀ ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
      exact (hsq_deriv s hs').hasDerivAt
        (Filter.mem_of_superset hIoo fun x hx ↦ hsub ⟨hx.1.le, hx.2.le⟩)
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * M * s) * f s ^ 2
    have hψ_cont : ContinuousOn ψ (Icc 0 t₀) :=
      (continuous_const.mul continuous_id).rexp.continuousOn.mul hw_cont
    have hψ_nonneg : ∀ s ∈ Ioo 0 t₀, HasDerivWithinAt ψ
        (Real.exp (2 * M * s) * (2 * (g s + M) * f s ^ 2)) (Ioo 0 t₀) s := by
      intro s hs
      have h1 : HasDerivAt (fun x ↦ Real.exp (2 * M * x))
          (Real.exp (2 * M * s) * (2 * M)) s := by
        simpa [mul_assoc] using ((hasDerivAt_id' s).const_mul (2 * M)).exp
      have h2 := hw_diff s hs
      have hprod := (h1.mul h2).hasDerivWithinAt (s := Ioo 0 t₀)
      refine hprod.congr_deriv ?_
      ring
    have hmono : MonotoneOn ψ (Icc 0 t₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun s ↦ Real.exp (2 * M * s) * (2 * (g s + M) * f s ^ 2))
        (convex_Icc 0 t₀) hψ_cont ?_ fun s hs ↦ ?_
      · intro s hs
        rw [interior_Icc]
        exact hψ_nonneg s (by rwa [← interior_Icc])
      · rw [interior_Icc] at hs
        have hgs : -M ≤ g s := by
          have habs : |g s| ≤ M := hM s (hsub ⟨hs.1.le, hs.2.le⟩)
          exact (abs_le.mp habs).1
        have hpos : 0 ≤ 2 * (g s + M) * f s ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
        exact mul_nonneg (Real.exp_pos _).le hpos
    have hle0 : ψ t ≤ ψ t₀ := hmono ht ⟨ht₀.1, le_rfl⟩ ht.2
    have hψ0 : ψ t₀ = 0 := by simp [ψ, hft₀]
    have hnonneg : 0 ≤ ψ t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hψt : ψ t = 0 := le_antisymm (hψ0 ▸ hle0) hnonneg
    have hsq0 : f t ^ 2 = 0 := (mul_eq_zero.mp hψt).resolve_left (Real.exp_ne_zero _)
    exact sq_eq_zero_iff.mp hsq0
  intro t ht
  rcases le_total t t₀ with hle | hge
  · exact hbwd t ⟨ht.1, hle⟩
  · exact hfwd t ⟨hge, ht.2⟩

private lemma pos_of_nonneg_init_hasDeriv_factor {g f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf0 : 0 < f 0) (hg_cont : ContinuousOn g (Icc 0 t))
    (hderiv : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (g s * f s) (Icc 0 t) s) :
    0 < f t := by
  have hf_cont : ContinuousOn f (Icc 0 t) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  by_contra hle
  push Not at hle
  obtain ⟨t₀, ht₀, hft₀⟩ :=
    intermediate_value_Icc' ht hf_cont ⟨hle, hf0.le⟩
  have hzero := zero_of_hasDerivWithinAt_mul_zero hg_cont hf_cont hderiv ht₀ hft₀ 0 ⟨le_rfl, ht⟩
  linarith

private lemma nonneg_of_nonneg_init_hasDeriv_factor {g f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf0 : 0 ≤ f 0) (hg_cont : ContinuousOn g (Icc 0 t))
    (hderiv : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (g s * f s) (Icc 0 t) s) :
    0 ≤ f t := by
  rcases eq_or_lt_of_le hf0 with h0 | hpos
  · exact (zero_of_hasDerivWithinAt_mul_zero hg_cont
      (fun s hs ↦ (hderiv s hs).continuousWithinAt) hderiv ⟨le_rfl, ht⟩ h0.symm t ⟨ht, le_rfl⟩).ge
  · exact (pos_of_nonneg_init_hasDeriv_factor ht hpos hg_cont hderiv).le

private lemma posQuadrant_invariant_of_factor (f : ℝ × ℝ → ℝ × ℝ)
    (g₁ g₂ : ℝ × ℝ → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hf1 : ∀ z, (f z).1 = g₁ z * z.1) (hf2 : ∀ z, (f z).2 = g₂ z * z.2) :
    ODE.IsPositivelyInvariant f posQuadrant := by
  intro γ hγ hγ0 t ht
  have hcont : ContinuousOn γ (Icc 0 t) := hγ.continuousOn.mono Icc_subset_Ici_self
  have hdu : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun x ↦ (γ x).1) (g₁ (γ s) * (γ s).1) (Icc 0 t) s := fun s hs ↦ by
    have hmono : HasDerivWithinAt γ (f (γ s)) (Icc 0 t) s :=
      (hγ.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivWithinAt s hmono
    exact hd.congr_deriv (by simp [hf1])
  have hdv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun x ↦ (γ x).2) (g₂ (γ s) * (γ s).2) (Icc 0 t) s := fun s hs ↦ by
    have hmono : HasDerivWithinAt γ (f (γ s)) (Icc 0 t) s :=
      (hγ.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
    have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivWithinAt s hmono
    exact hd.congr_deriv (by simp [hf2])
  exact ⟨pos_of_nonneg_init_hasDeriv_factor ht hγ0.1 (hg₁.comp_continuousOn hcont) hdu,
    pos_of_nonneg_init_hasDeriv_factor ht hγ0.2 (hg₂.comp_continuousOn hcont) hdv⟩

private lemma nonnegQuadrant_invariant_of_factor (f : ℝ × ℝ → ℝ × ℝ)
    (g₁ g₂ : ℝ × ℝ → ℝ) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hf1 : ∀ z, (f z).1 = g₁ z * z.1) (hf2 : ∀ z, (f z).2 = g₂ z * z.2) :
    ODE.IsPositivelyInvariant f nonnegQuadrant := by
  intro γ hγ hγ0 t ht
  have hcont : ContinuousOn γ (Icc 0 t) := hγ.continuousOn.mono Icc_subset_Ici_self
  have hdu : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun x ↦ (γ x).1) (g₁ (γ s) * (γ s).1) (Icc 0 t) s := fun s hs ↦ by
    have hmono : HasDerivWithinAt γ (f (γ s)) (Icc 0 t) s :=
      (hγ.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivWithinAt s hmono
    exact hd.congr_deriv (by simp [hf1])
  have hdv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun x ↦ (γ x).2) (g₂ (γ s) * (γ s).2) (Icc 0 t) s := fun s hs ↦ by
    have hmono : HasDerivWithinAt γ (f (γ s)) (Icc 0 t) s :=
      (hγ.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
    have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ s)).comp_hasDerivWithinAt s hmono
    exact hd.congr_deriv (by simp [hf2])
  exact ⟨nonneg_of_nonneg_init_hasDeriv_factor ht hγ0.1 (hg₁.comp_continuousOn hcont) hdu,
    nonneg_of_nonneg_init_hasDeriv_factor ht hγ0.2 (hg₂.comp_continuousOn hcont) hdv⟩

/-- Positive invariance of the open positive quadrant `(0, \infty)^2` under the dimensionless slow
system (`\eqref{eq-1}`). -/
theorem slowVecField_posQuadrant_invariant (a φ ε : ℝ) :
    ODE.IsPositivelyInvariant (slowVecField a φ ε) posQuadrant :=
  posQuadrant_invariant_of_factor (slowVecField a φ ε)
    (fun z ↦ ((1 - φ * z.1) * (z.1 - a) - z.2) / ε) (fun z ↦ z.1 - 1)
    (by fun_prop) (by fun_prop)
    (fun z ↦ by simp [slowVecField]; ring) (fun z ↦ by simp [slowVecField]; ring)

/-- Positive invariance of the closed nonnegative quadrant `[0, \infty)^2` under `slowVecField`. -/
theorem slowVecField_nonnegQuadrant_invariant (a φ ε : ℝ) :
    ODE.IsPositivelyInvariant (slowVecField a φ ε) nonnegQuadrant :=
  nonnegQuadrant_invariant_of_factor (slowVecField a φ ε)
    (fun z ↦ ((1 - φ * z.1) * (z.1 - a) - z.2) / ε) (fun z ↦ z.1 - 1)
    (by fun_prop) (by fun_prop)
    (fun z ↦ by simp [slowVecField]; ring) (fun z ↦ by simp [slowVecField]; ring)

/-- Positive invariance of `(0, \infty)^2` under the dimensionless fast system (`\eqref{eq-3}`). -/
theorem fastVecField_posQuadrant_invariant (a φ ε : ℝ) :
    ODE.IsPositivelyInvariant (fastVecField a φ ε) posQuadrant :=
  posQuadrant_invariant_of_factor (fastVecField a φ ε)
    (fun z ↦ (1 - φ * z.1) * (z.1 - a) - z.2) (fun z ↦ ε * (z.1 - 1))
    (by fun_prop) (by fun_prop)
    (fun z ↦ by simp [fastVecField]; ring) (fun z ↦ by simp [fastVecField]; ring)

/-- Positive invariance of `[0, \infty)^2` under the fast system (`\eqref{eq-3}`). -/
theorem fastVecField_nonnegQuadrant_invariant (a φ ε : ℝ) :
    ODE.IsPositivelyInvariant (fastVecField a φ ε) nonnegQuadrant :=
  nonnegQuadrant_invariant_of_factor (fastVecField a φ ε)
    (fun z ↦ (1 - φ * z.1) * (z.1 - a) - z.2) (fun z ↦ ε * (z.1 - 1))
    (by fun_prop) (by fun_prop)
    (fun z ↦ by simp [fastVecField]; ring) (fun z ↦ by simp [fastVecField]; ring)

end QuadrantInvariance

/-! ### 3. Critical Manifolds, Fold Point, and Equilibria -/

section CriticalManifoldAndEquilibria

/-- Parabolic graph height `v = (1 - \phi u)(u - a)` defining the nontrivial critical sheet
`S₀¹`. -/
def critGraph (a φ u : ℝ) : ℝ := (1 - φ * u) * (u - a)

theorem critGraph_def (a φ u : ℝ) : critGraph a φ u = (1 - φ * u) * (u - a) := rfl

/-- Trivial critical manifold sheet `S₀⁰ = {(u, v) \in \mathbb{R}_+^2 \mid u = 0}`
(`\eqref{eq-6a}`). -/
def critManifold0 : Set (ℝ × ℝ) := {z ∈ nonnegQuadrant | z.1 = 0}

theorem critManifold0_def : critManifold0 = {z ∈ nonnegQuadrant | z.1 = 0} := rfl

@[simp, grind =]
theorem mem_critManifold0_iff {z : ℝ × ℝ} : z ∈ critManifold0 ↔ 0 ≤ z.2 ∧ z.1 = 0 := by
  simp only [critManifold0, mem_ofPred_eq, mem_nonnegQuadrant_iff]
  exact ⟨fun ⟨⟨_, hv⟩, hu⟩ ↦ ⟨hv, hu⟩, fun ⟨hv, hu⟩ ↦ ⟨⟨hu ▸ le_rfl, hv⟩, hu⟩⟩

/-- Nontrivial parabolic critical manifold sheet
`S₀¹ = {(u, v) \in \mathbb{R}_+^2 \mid v = (1 - \phi u)(u - a)}` (`\eqref{eq-6b}`). -/
def critManifold1 (a φ : ℝ) : Set (ℝ × ℝ) := {z ∈ nonnegQuadrant | z.2 = critGraph a φ z.1}

theorem critManifold1_def (a φ : ℝ) :
    critManifold1 a φ = {z ∈ nonnegQuadrant | z.2 = critGraph a φ z.1} := rfl

@[simp, grind =]
theorem mem_critManifold1_iff {a φ : ℝ} {z : ℝ × ℝ} :
    z ∈ critManifold1 a φ ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 = (1 - φ * z.1) * (z.1 - a) := by
  simp [critManifold1, critGraph, and_assoc]

/-- Full critical manifold `S₀ = S₀⁰ \cup S₀¹`. -/
def critManifold (a φ : ℝ) : Set (ℝ × ℝ) := critManifold0 ∪ critManifold1 a φ

theorem critManifold_def (a φ : ℝ) : critManifold a φ = critManifold0 ∪ critManifold1 a φ := rfl

@[simp, grind =]
theorem mem_critManifold_iff {a φ : ℝ} {z : ℝ × ℝ} :
    z ∈ critManifold a φ ↔ z ∈ critManifold0 ∨ z ∈ critManifold1 a φ := Iff.rfl

/-- Fold prey coordinate `u_F = (1 + a \phi) / (2 \phi)`. -/
noncomputable def foldU (a φ : ℝ) : ℝ := (1 + a * φ) / (2 * φ)

theorem foldU_def (a φ : ℝ) : foldU a φ = (1 + a * φ) / (2 * φ) := rfl

/-- Fold predator coordinate `v_F = (1 - a \phi)^2 / (4 \phi)`. -/
noncomputable def foldV (a φ : ℝ) : ℝ := (1 - a * φ) ^ 2 / (4 * φ)

theorem foldV_def (a φ : ℝ) : foldV a φ = (1 - a * φ) ^ 2 / (4 * φ) := rfl

/-- Fold point `F = ((1 + a \phi) / (2 \phi), (1 - a \phi)^2 / (4 \phi))`. -/
noncomputable def foldPoint (a φ : ℝ) : ℝ × ℝ := (foldU a φ, foldV a φ)

theorem foldPoint_def (a φ : ℝ) : foldPoint a φ = (foldU a φ, foldV a φ) := rfl

@[simp, grind =]
theorem foldPoint_fst (a φ : ℝ) : (foldPoint a φ).1 = foldU a φ := rfl

@[simp, grind =]
theorem foldPoint_snd (a φ : ℝ) : (foldPoint a φ).2 = foldV a φ := rfl

/-- Attracting portion `S₀^{1,a}` of `S₀¹` where `u > u_F`. -/
def critManifold1Attr (a φ : ℝ) : Set (ℝ × ℝ) := {z ∈ critManifold1 a φ | foldU a φ < z.1}

theorem critManifold1Attr_def (a φ : ℝ) :
    critManifold1Attr a φ = {z ∈ critManifold1 a φ | foldU a φ < z.1} := rfl

@[simp, grind =]
theorem mem_critManifold1Attr_iff {a φ : ℝ} {z : ℝ × ℝ} :
    z ∈ critManifold1Attr a φ ↔ z ∈ critManifold1 a φ ∧ foldU a φ < z.1 := Iff.rfl

/-- Repelling portion `S₀^{1,r}` of `S₀¹` where `u < u_F`. -/
def critManifold1Rep (a φ : ℝ) : Set (ℝ × ℝ) := {z ∈ critManifold1 a φ | z.1 < foldU a φ}

theorem critManifold1Rep_def (a φ : ℝ) :
    critManifold1Rep a φ = {z ∈ critManifold1 a φ | z.1 < foldU a φ} := rfl

@[simp, grind =]
theorem mem_critManifold1Rep_iff {a φ : ℝ} {z : ℝ × ℝ} :
    z ∈ critManifold1Rep a φ ↔ z ∈ critManifold1 a φ ∧ z.1 < foldU a φ := Iff.rfl

/-- Extinction equilibrium `O = (0, 0)`. -/
def eqO : ℝ × ℝ := (0, 0)

theorem eqO_def : eqO = (0, 0) := rfl

@[simp, grind =]
theorem eqO_fst : eqO.1 = 0 := rfl

@[simp, grind =]
theorem eqO_snd : eqO.2 = 0 := rfl

/-- Lower prey-only equilibrium `P₁ = (a, 0)`. -/
def eqP1 (a : ℝ) : ℝ × ℝ := (a, 0)

theorem eqP1_def (a : ℝ) : eqP1 a = (a, 0) := rfl

@[simp, grind =]
theorem eqP1_fst (a : ℝ) : (eqP1 a).1 = a := rfl

@[simp, grind =]
theorem eqP1_snd (a : ℝ) : (eqP1 a).2 = 0 := rfl

/-- Upper prey-only equilibrium `P₂ = (\phi^{-1}, 0)`. -/
noncomputable def eqP2 (φ : ℝ) : ℝ × ℝ := (φ⁻¹, 0)

theorem eqP2_def (φ : ℝ) : eqP2 φ = (φ⁻¹, 0) := rfl

@[simp, grind =]
theorem eqP2_fst (φ : ℝ) : (eqP2 φ).1 = φ⁻¹ := rfl

@[simp, grind =]
theorem eqP2_snd (φ : ℝ) : (eqP2 φ).2 = 0 := rfl

/-- Coexistence equilibrium `S = (1, (1 - \phi)(1 - a))`. -/
def eqS (a φ : ℝ) : ℝ × ℝ := (1, (1 - φ) * (1 - a))

theorem eqS_def (a φ : ℝ) : eqS a φ = (1, (1 - φ) * (1 - a)) := rfl

@[simp, grind =]
theorem eqS_fst (a φ : ℝ) : (eqS a φ).1 = 1 := rfl

@[simp, grind =]
theorem eqS_snd (a φ : ℝ) : (eqS a φ).2 = (1 - φ) * (1 - a) := rfl

/-- Critical inverse carrying capacity `\phi_{\min} = (2 - a)^{-1}`. -/
noncomputable def phiMin (a : ℝ) : ℝ := (2 - a)⁻¹

theorem phiMin_def (a : ℝ) : phiMin a = (2 - a)⁻¹ := rfl

/-- Upper inverse carrying capacity bound `\phi_{\max} = 1`. -/
def phiMax : ℝ := 1

theorem phiMax_def : phiMax = 1 := rfl

theorem phiMin_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (1 / 2 : ℝ) < phiMin a ∧ phiMin a < 1 := by
  rw [phiMin]
  constructor
  · rw [one_div]
    exact inv_strictAnti₀ (by linarith) (by linarith)
  · rw [inv_lt_one_iff₀]
    right
    linarith

theorem critGraph_foldU {a φ : ℝ} (hφ : φ ≠ 0) :
    critGraph a φ (foldU a φ) = foldV a φ := by
  simp only [critGraph, foldU, foldV]
  field_simp [hφ]
  ring

theorem foldPoint_mem_critManifold1 {a φ : ℝ} (ha0 : 0 < a) (hφ0 : 0 < φ) :
    foldPoint a φ ∈ critManifold1 a φ := by
  simp only [mem_critManifold1_iff, foldPoint, foldU, foldV]
  refine ⟨div_nonneg (by positivity) (by positivity),
    div_nonneg (sq_nonneg _) (by positivity), ?_⟩
  field_simp [hφ0.ne']
  ring

theorem eqO_mem_critManifold0 : eqO ∈ critManifold0 := by
  simp [eqO]

theorem eqP1_mem_critManifold1 {a φ : ℝ} (ha0 : 0 ≤ a) :
    eqP1 a ∈ critManifold1 a φ := by
  simp [eqP1, ha0]

theorem eqP2_mem_critManifold1 {a φ : ℝ} (hφ0 : 0 < φ) :
    eqP2 φ ∈ critManifold1 a φ := by
  simp only [mem_critManifold1_iff, eqP2, inv_nonneg, le_refl, true_and]
  refine ⟨hφ0.le, ?_⟩
  simp [hφ0.ne']

theorem eqS_mem_critManifold1 {a φ : ℝ} (ha1 : a ≤ 1) (hφ1 : φ ≤ 1) :
    eqS a φ ∈ critManifold1 a φ := by
  simp only [mem_critManifold1_iff, eqS, zero_le_one, mul_one, true_and, and_true]
  exact mul_nonneg (sub_nonneg.mpr hφ1) (sub_nonneg.mpr ha1)

/-- Every point of `S₀` annihilates the fast-prey right-hand side (`\eqref{eq-2a}`), and
`O`, `P₁`, `P₂`, `S` are genuine equilibria of `slowVecField` and `fastVecField` for all
`\varepsilon`. -/
theorem layer_eq_zero_on_critManifold {a φ : ℝ} {z : ℝ × ℝ} (hz : z ∈ critManifold a φ) :
    layerVecField a φ z = 0 := by
  rcases z with ⟨u, v⟩
  rcases hz with h0 | h1
  · simp only [mem_critManifold0_iff] at h0
    ext <;> simp [h0.2]
  · simp only [mem_critManifold1_iff] at h1
    ext
    · simp only [layerVecField_apply, h1.2.2, Prod.fst_zero]
      ring
    · simp

theorem equilibria_fastVecField_eq_zero {a φ ε : ℝ} (hφ : φ ≠ 0) :
    fastVecField a φ ε eqO = 0 ∧
    fastVecField a φ ε (eqP1 a) = 0 ∧
    fastVecField a φ ε (eqP2 φ) = 0 ∧
    fastVecField a φ ε (eqS a φ) = 0 := by
  refine ⟨by ext <;> simp [eqO], by ext <;> simp [eqP1], ?_, by ext <;> simp [eqS]⟩
  ext <;> simp [eqP2, hφ]

theorem equilibria_slowVecField_eq_zero {a φ ε : ℝ} (hφ : φ ≠ 0) :
    slowVecField a φ ε eqO = 0 ∧
    slowVecField a φ ε (eqP1 a) = 0 ∧
    slowVecField a φ ε (eqP2 φ) = 0 ∧
    slowVecField a φ ε (eqS a φ) = 0 := by
  refine ⟨by ext <;> simp [eqO], by ext <;> simp [eqP1], ?_, by ext <;> simp [eqS]⟩
  ext <;> simp [eqP2, hφ]

end CriticalManifoldAndEquilibria

end Papers.arxiv_2610_12319
