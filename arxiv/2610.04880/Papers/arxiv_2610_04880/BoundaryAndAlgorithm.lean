module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Zeng and Wei Su, "A general synthetic
   iterative scheme with high-order spatial discretization for rarefied gas mixture flows",
   arXiv:2610.04880, https://arxiv.org/abs/2610.04880. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, analyses, and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_04880/README.md.
-/

public import Papers.arxiv_2610_04880.DGOperators

/-!
# Boundary VDF Treatment, Synthetic Boundary Flux Correction, and GSIS-DG Algorithm

Formalization of the physical boundary distribution treatments,
zero-flux diffuse wall density `ρ_{s,w}`, synthetic boundary flux correction
`\widehat{\bm F}_{s,b}^{k,k_{\mathrm{NS}}}`, coupled GSIS-DG outer/inner iteration, CIS-DG
reduction, and NS-DG reduction from Sections 4.3–4.4 of
Jianan Zeng and Wei Su, *A general synthetic iterative scheme with high-order spatial
discretization for rarefied gas mixture flows* (`arXiv:2610.04880`).

## Main declarations

* **Diffuse-wall, reservoir, and vacuum-outlet boundary VDFs (`\eqref{eq:dg-wall-vdf}`,
  Section 4.3)**:
  `boundaryNormalRelVel`, `diffuseWallReflectedDensity`,
  `diffuseWallVDF`, `reservoirVDF`, `vacuumVDF`,
  `diffuseWallReflectedDensity_nonneg`,
  `diffuseWallReflectedDensity_pos`,
  `diffuseWallReflectedDensity_maxwellian_pos`,
  `sum_normalMassFlux_diffuseWallVDF_eq_zero`,
  `sum_upwindFlux_diffuseWallVDF_eq_zero`,
  `upwindFlux_vacuumVDF`, `sum_incoming_vacuumVDF_eq_zero`.
* **Kinetic and corrected synthetic boundary fluxes (`\eqref{eq:dg-boundary-correction}`)**:
  `kineticBoundaryFlux`, `correctedBoundaryFlux`,
  `diffuseWallMaxwellianFlux`,
  `correctedBoundaryFlux_eq_kinetic_of_state_eq`,
  `correctedBoundaryFlux_no_correction`,
  `correctedBoundaryFlux_firstComponent_diffuseWall`,
  `correctedBoundaryFlux_diffuseWallMaxwellian_mass_eq_zero`.
* **Discrete GSIS-DG operators, outer/inner loop, and reductions (Section 4.4)**:
  `kineticLUGSStep`, `lusgsBackwardSweep_eq_zero_iff`,
  `kineticLUGSStep_eq_self_iff`, `kineticPointMoments`,
  `kineticProjectedMoments`, `hotVolumeFlux`,
  `dgMacroVolumeHoTResidual`, `dgMacroFaceResidual`,
  `macroSyntheticResidual`, `macroSystemMatrix`,
  `isUnit_det_macroSystemMatrix_zero`, `macroNewtonStep`,
  `macroNewtonStep_eq_self_iff`, `gsisInnerLoop`,
  `gsisOuterStep`, `cisStep`,
  `gsis_fixedPoint_iff`, `gsis_one_fixedPoint_iff`,
  `gsis_cis_reduction_zero`, `gsis_cis_iterate_reduction`,
  `gsis_ns_reduction`, `gsis_dg_fixedPoint_consistency`.
* **Non-vacuity witness**:
  `twoVelocityBoundaryGSIS_witness`.

## Source correspondence

* `4_schemes.tex`:
  * Section 4.3:
    - `\eqref{eq:dg-wall-vdf}`: `boundaryNormalRelVel`, `diffuseWallReflectedDensity`,
      `diffuseWallVDF`, positivity, and zero normal mass-flux conservation;
    - Reservoir and vacuum-outlet incoming boundary conditions: `reservoirVDF`, `vacuumVDF`;
    - `\eqref{eq:dg-boundary-correction}`: `kineticBoundaryFlux`, `correctedBoundaryFlux`,
      `diffuseWallMaxwellianFlux`, kinetic-flux consistency at `W^* = W^f`, and mass-flux
      conservation.
  * Section 4.4:
    - Coupled outer-inner GSIS-DG cycle (`gsisInnerLoop`, `gsisOuterStep`), kinetic LU-SGS and
      coupled macroscopic block-solve fixed-point characterizations, CIS-DG reduction (`cisStep`),
      and reference mixture NS-DG reduction (`macroSyntheticResidual`, `gsis_ns_reduction`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_04880

@[expose] public section

noncomputable section

open scoped Matrix RealInnerProductSpace

section DiffuseWallBoundary

/-- Boundary normal relative velocity `ξ_n = ⟪ξ - u_w, n⟫` for molecular velocity `ξ`, boundary
velocity `u_w`, and outward unit normal `n`. -/
def boundaryNormalRelVel (ξ uW n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (ξ - uW) n

theorem boundaryNormalRelVel_def (ξ uW n : EuclideanSpace ℝ (Fin 3)) :
    boundaryNormalRelVel ξ uW n = inner ℝ (ξ - uW) n :=
  rfl

/-- For walls with zero normal velocity (`⟪u_w, n⟫ = 0`), `ξ_n` simplifies to `⟪ξ, n⟫`. -/
theorem boundaryNormalRelVel_eq_of_ortho (ξ : EuclideanSpace ℝ (Fin 3))
    {uW n : EuclideanSpace ℝ (Fin 3)} (hOrtho : inner ℝ uW n = 0) :
    boundaryNormalRelVel ξ uW n = inner ℝ ξ n := by
  rw [boundaryNormalRelVel_def, inner_sub_left, hOrtho, sub_zero]

/-- For a stationary boundary (`u_w = 0`), `ξ_n = ⟪ξ, n⟫`. -/
@[simp, grind =]
theorem boundaryNormalRelVel_zero (ξ n : EuclideanSpace ℝ (Fin 3)) :
    boundaryNormalRelVel ξ 0 n = inner ℝ ξ n := by
  rw [boundaryNormalRelVel_def, sub_zero]

/-- Reflected diffuse-wall density (`\eqref{eq:dg-wall-vdf}`):
`ρ_{s,w} = -(∑_{ξ_n > 0} w_m ξ_n f_m^-) / (∑_{ξ_n < 0} w_m ξ_n M_m)`. -/
def diffuseWallReflectedDensity {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uW n : EuclideanSpace ℝ (Fin 3)) (fMinus eqDist : Fin M → ℝ) : ℝ :=
  -(∑ m ∈ Finset.univ.filter (fun m ↦ 0 < boundaryNormalRelVel (ξV m) uW n),
      w m * boundaryNormalRelVel (ξV m) uW n * fMinus m) /
    (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m)

theorem diffuseWallReflectedDensity_def {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uW n : EuclideanSpace ℝ (Fin 3)) (fMinus eqDist : Fin M → ℝ) :
    diffuseWallReflectedDensity w ξV uW n fMinus eqDist =
      -(∑ m ∈ Finset.univ.filter (fun m ↦ 0 < boundaryNormalRelVel (ξV m) uW n),
          w m * boundaryNormalRelVel (ξV m) uW n * fMinus m) /
        (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
          w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) :=
  rfl

private lemma sum_incoming_eqDist_neg {M : ℕ} {w : Fin M → ℝ}
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    {eqDist : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (heq : ∀ m, 0 ≤ eqDist m)
    (hIn : ∃ m₀, 0 < w m₀ ∧ boundaryNormalRelVel (ξV m₀) uW n < 0 ∧ 0 < eqDist m₀) :
    (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) < 0 := by
  rcases hIn with ⟨m₀, hw₀, hξ₀, heq₀⟩
  have hPos : 0 < -(∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun m hm ↦ ?_)
      ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ₀⟩, ?_⟩
    · rw [Finset.mem_filter] at hm
      have hξm : 0 < -boundaryNormalRelVel (ξV m) uW n := neg_pos.mpr hm.2
      rw [show -(w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) =
        w m * (-boundaryNormalRelVel (ξV m) uW n) * eqDist m by ring]
      exact mul_nonneg (mul_nonneg (hw m) hξm.le) (heq m)
    · rw [show -(w m₀ * boundaryNormalRelVel (ξV m₀) uW n * eqDist m₀) =
        w m₀ * (-boundaryNormalRelVel (ξV m₀) uW n) * eqDist m₀ by ring]
      exact mul_pos (mul_pos hw₀ (neg_pos.mpr hξ₀)) heq₀
  linarith

private lemma sum_outgoing_fMinus_nonneg {M : ℕ} {w : Fin M → ℝ}
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    {fMinus : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (hf : ∀ m, 0 ≤ fMinus m) :
    0 ≤ ∑ m ∈ Finset.univ.filter (fun m ↦ 0 < boundaryNormalRelVel (ξV m) uW n),
      w m * boundaryNormalRelVel (ξV m) uW n * fMinus m := by
  refine Finset.sum_nonneg fun m hm ↦ ?_
  rw [Finset.mem_filter] at hm
  exact mul_nonneg (mul_nonneg (hw m) hm.2.le) (hf m)

/-- Reflected diffuse-wall density `ρ_{s,w}` is nonnegative when weights `w`, interior trace
`fMinus`, and equilibrium values `eqDist` are nonnegative and the incoming equilibrium flux sum
is strictly negative. -/
theorem diffuseWallReflectedDensity_nonneg {M : ℕ} {w : Fin M → ℝ}
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    {fMinus eqDist : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (hf : ∀ m, 0 ≤ fMinus m)
    (heq : ∀ m, 0 ≤ eqDist m)
    (hIn : ∃ m₀, 0 < w m₀ ∧ boundaryNormalRelVel (ξV m₀) uW n < 0 ∧ 0 < eqDist m₀) :
    0 ≤ diffuseWallReflectedDensity w ξV uW n fMinus eqDist := by
  have hDenNeg := sum_incoming_eqDist_neg ξV uW n hw heq hIn
  have hOutNonneg := sum_outgoing_fMinus_nonneg ξV uW n hw hf
  rw [diffuseWallReflectedDensity_def, neg_div, ← div_neg]
  exact div_nonneg hOutNonneg (neg_pos.mpr hDenNeg).le

/-- Reflected diffuse-wall density `ρ_{s,w}` is strictly positive when weights `w`, interior trace
`fMinus`, and equilibrium values `eqDist` are nonnegative, at least one incoming equilibrium node
is active, and at least one outgoing node has positive flux `w m * ξ_n * fMinus m > 0`. -/
theorem diffuseWallReflectedDensity_pos {M : ℕ} {w : Fin M → ℝ}
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    {fMinus eqDist : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (hf : ∀ m, 0 ≤ fMinus m)
    (heq : ∀ m, 0 ≤ eqDist m)
    (hIn : ∃ m₀, 0 < w m₀ ∧ boundaryNormalRelVel (ξV m₀) uW n < 0 ∧ 0 < eqDist m₀)
    (hOut : ∃ m₁, 0 < w m₁ ∧ 0 < boundaryNormalRelVel (ξV m₁) uW n ∧ 0 < fMinus m₁) :
    0 < diffuseWallReflectedDensity w ξV uW n fMinus eqDist := by
  have hDenNeg := sum_incoming_eqDist_neg ξV uW n hw heq hIn
  rcases hOut with ⟨m₁, hw₁, hξ₁, hf₁⟩
  have hOutPos :
      0 < ∑ m ∈ Finset.univ.filter (fun m ↦ 0 < boundaryNormalRelVel (ξV m) uW n),
        w m * boundaryNormalRelVel (ξV m) uW n * fMinus m := by
    refine Finset.sum_pos' (fun m hm ↦ ?_)
      ⟨m₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ₁⟩, mul_pos (mul_pos hw₁ hξ₁) hf₁⟩
    rw [Finset.mem_filter] at hm
    exact mul_nonneg (mul_nonneg (hw m) hm.2.le) (hf m)
  rw [diffuseWallReflectedDensity_def, neg_div, ← div_neg]
  exact div_pos hOutPos (neg_pos.mpr hDenNeg)

/-- Specialization of `diffuseWallReflectedDensity_pos` to the unit-density 3D Maxwellian
`M_s(ξ; u_w, T_w) = (m_s / (2 π T_w))^(3/2) exp(-m_s ‖ξ - u_w‖^2 / (2 T_w))` for positive
molecular mass `m_s` and wall temperature `T_w`. -/
theorem diffuseWallReflectedDensity_maxwellian_pos {M : ℕ} {w : Fin M → ℝ}
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    {fMinus : Fin M → ℝ} {mSpecies Tw : ℝ} (hm : 0 < mSpecies) (hTw : 0 < Tw)
    (hw : ∀ m, 0 ≤ w m) (hf : ∀ m, 0 ≤ fMinus m)
    (hIn : ∃ m₀, 0 < w m₀ ∧ boundaryNormalRelVel (ξV m₀) uW n < 0)
    (hOut : ∃ m₁, 0 < w m₁ ∧ 0 < boundaryNormalRelVel (ξV m₁) uW n ∧ 0 < fMinus m₁) :
    0 < diffuseWallReflectedDensity w ξV uW n fMinus (fun m ↦
      (mSpecies / (2 * Real.pi * Tw)) ^ (3 / 2 : ℝ) *
        Real.exp (-(mSpecies * ‖ξV m - uW‖ ^ 2) / (2 * Tw))) := by
  have hEqPos : ∀ m : Fin M,
      0 < (mSpecies / (2 * Real.pi * Tw)) ^ (3 / 2 : ℝ) *
        Real.exp (-(mSpecies * ‖ξV m - uW‖ ^ 2) / (2 * Tw)) := fun m ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  rcases hIn with ⟨m₀, hw₀, hξ₀⟩
  exact diffuseWallReflectedDensity_pos ξV uW n hw hf (fun m ↦ (hEqPos m).le)
    ⟨m₀, hw₀, hξ₀, hEqPos m₀⟩ hOut

/-- Homogeneity of `diffuseWallReflectedDensity` in the interior outgoing trace `fMinus`. -/
theorem diffuseWallReflectedDensity_smul_fMinus {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    (c : ℝ) (fMinus eqDist : Fin M → ℝ) :
    diffuseWallReflectedDensity w ξV uW n (c • fMinus) eqDist =
      c * diffuseWallReflectedDensity w ξV uW n fMinus eqDist := by
  simp only [diffuseWallReflectedDensity_def, Pi.smul_apply, smul_eq_mul]
  have hNum :
      (∑ m ∈ Finset.univ.filter (fun m ↦ 0 < boundaryNormalRelVel (ξV m) uW n),
        w m * boundaryNormalRelVel (ξV m) uW n * (c * fMinus m)) =
      c * ∑ m ∈ Finset.univ.filter (fun m ↦ 0 < boundaryNormalRelVel (ξV m) uW n),
        w m * boundaryNormalRelVel (ξV m) uW n * fMinus m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hNum]
  ring

/-- Inverse scaling of `diffuseWallReflectedDensity` under nonzero rescaling of `eqDist`. -/
theorem diffuseWallReflectedDensity_smul_eqDist {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} (hc : c ≠ 0) (fMinus eqDist : Fin M → ℝ)
    (hDenom : (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) ≠ 0) :
    diffuseWallReflectedDensity w ξV uW n fMinus (c • eqDist) =
      c⁻¹ * diffuseWallReflectedDensity w ξV uW n fMinus eqDist := by
  simp only [diffuseWallReflectedDensity_def, Pi.smul_apply, smul_eq_mul]
  have hDen :
      (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
        w m * boundaryNormalRelVel (ξV m) uW n * (c * eqDist m)) =
      c * ∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
        w m * boundaryNormalRelVel (ξV m) uW n * eqDist m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hDen]
  field_simp [hc, hDenom]

/-- Diffuse-wall boundary VDF (`\eqref{eq:dg-wall-vdf}`): equals the interior trace `fMinus m` on
outgoing/tangential nodes (`0 ≤ ξ_n`) and `ρ_{s,w} * eqDist m` on incoming nodes (`ξ_n < 0`). -/
def diffuseWallVDF {M : ℕ} (w : Fin M → ℝ) (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uW n : EuclideanSpace ℝ (Fin 3)) (fMinus eqDist : Fin M → ℝ) (m : Fin M) : ℝ :=
  if 0 ≤ boundaryNormalRelVel (ξV m) uW n then
    fMinus m
  else
    diffuseWallReflectedDensity w ξV uW n fMinus eqDist * eqDist m

theorem diffuseWallVDF_def {M : ℕ} (w : Fin M → ℝ) (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uW n : EuclideanSpace ℝ (Fin 3)) (fMinus eqDist : Fin M → ℝ) (m : Fin M) :
    diffuseWallVDF w ξV uW n fMinus eqDist m =
      if 0 ≤ boundaryNormalRelVel (ξV m) uW n then
        fMinus m
      else
        diffuseWallReflectedDensity w ξV uW n fMinus eqDist * eqDist m :=
  rfl

/-- Outgoing/tangential branch (`0 ≤ ξ_n`) of `diffuseWallVDF`. -/
@[simp, grind =]
theorem diffuseWallVDF_of_nonneg {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    (fMinus eqDist : Fin M → ℝ) {m : Fin M} (hm : 0 ≤ boundaryNormalRelVel (ξV m) uW n) :
    diffuseWallVDF w ξV uW n fMinus eqDist m = fMinus m := by
  rw [diffuseWallVDF_def]
  simp [hm]

/-- Incoming branch (`ξ_n < 0`) of `diffuseWallVDF`. -/
@[simp, grind =]
theorem diffuseWallVDF_of_neg {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    (fMinus eqDist : Fin M → ℝ) {m : Fin M} (hm : boundaryNormalRelVel (ξV m) uW n < 0) :
    diffuseWallVDF w ξV uW n fMinus eqDist m =
      diffuseWallReflectedDensity w ξV uW n fMinus eqDist * eqDist m := by
  rw [diffuseWallVDF_def]
  simp [not_le_of_gt hm]

/-- Nonnegativity of `diffuseWallVDF` when weights `w`, interior trace `fMinus`, and equilibrium
values `eqDist` are nonnegative and an active incoming equilibrium node is present. -/
theorem diffuseWallVDF_nonneg {M : ℕ} {w : Fin M → ℝ}
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    {fMinus eqDist : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (hf : ∀ m, 0 ≤ fMinus m)
    (heq : ∀ m, 0 ≤ eqDist m)
    (hIn : ∃ m₀, 0 < w m₀ ∧ boundaryNormalRelVel (ξV m₀) uW n < 0 ∧ 0 < eqDist m₀)
    (m : Fin M) :
    0 ≤ diffuseWallVDF w ξV uW n fMinus eqDist m := by
  by_cases hm : 0 ≤ boundaryNormalRelVel (ξV m) uW n
  · rw [diffuseWallVDF_of_nonneg w ξV uW n fMinus eqDist hm]
    exact hf m
  · rw [diffuseWallVDF_of_neg w ξV uW n fMinus eqDist (lt_of_not_ge hm)]
    exact mul_nonneg (diffuseWallReflectedDensity_nonneg ξV uW n hw hf heq hIn) (heq m)

/-- At a diffuse wall, the upwind numerical flux between `fMinus` and `diffuseWallVDF` reduces
to the physical boundary flux `ξ_n * diffuseWallVDF`. -/
theorem upwindFlux_diffuseWallVDF {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    (fMinus eqDist : Fin M → ℝ) (m : Fin M) :
    upwindFlux (boundaryNormalRelVel (ξV m) uW n) (fMinus m)
        (diffuseWallVDF w ξV uW n fMinus eqDist m) =
      boundaryNormalRelVel (ξV m) uW n * diffuseWallVDF w ξV uW n fMinus eqDist m := by
  rcases le_total 0 (boundaryNormalRelVel (ξV m) uW n) with hm | hm
  · rw [upwindFlux_of_nonneg hm, diffuseWallVDF_of_nonneg w ξV uW n fMinus eqDist hm]
  · rw [upwindFlux_of_nonpos hm]

/-- Discrete zero normal mass-flux conservation at a diffuse wall (`\eqref{eq:dg-wall-vdf}`):
whenever the incoming equilibrium flux denominator is nonzero,
`∑ m, w m * ξ_n * diffuseWallVDF ... m = 0`. -/
theorem sum_normalMassFlux_diffuseWallVDF_eq_zero {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    (fMinus eqDist : Fin M → ℝ)
    (hDenom : (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) ≠ 0) :
    (∑ m : Fin M,
      w m * boundaryNormalRelVel (ξV m) uW n *
        diffuseWallVDF w ξV uW n fMinus eqDist m) = 0 := by
  have hSplit : ∀ m : Fin M,
      w m * boundaryNormalRelVel (ξV m) uW n * diffuseWallVDF w ξV uW n fMinus eqDist m =
        (if 0 < boundaryNormalRelVel (ξV m) uW n then
          w m * boundaryNormalRelVel (ξV m) uW n * fMinus m
        else 0) +
        (if boundaryNormalRelVel (ξV m) uW n < 0 then
          diffuseWallReflectedDensity w ξV uW n fMinus eqDist *
            (w m * boundaryNormalRelVel (ξV m) uW n * eqDist m)
        else 0) := fun m ↦ by
    rcases lt_trichotomy (boundaryNormalRelVel (ξV m) uW n) 0 with hlt | heq | hgt
    · have hNotGt : ¬ (0 < boundaryNormalRelVel (ξV m) uW n) := not_lt_of_gt hlt
      rw [diffuseWallVDF_of_neg w ξV uW n fMinus eqDist hlt]
      simp [hlt, hNotGt]
      ring
    · simp [heq]
    · have hNotLt : ¬ (boundaryNormalRelVel (ξV m) uW n < 0) := not_lt_of_gt hgt
      rw [diffuseWallVDF_of_nonneg w ξV uW n fMinus eqDist hgt.le]
      simp [hgt, hNotLt]
  calc
    (∑ m : Fin M,
        w m * boundaryNormalRelVel (ξV m) uW n * diffuseWallVDF w ξV uW n fMinus eqDist m)
        = (∑ m : Fin M,
            if 0 < boundaryNormalRelVel (ξV m) uW n then
              w m * boundaryNormalRelVel (ξV m) uW n * fMinus m
            else 0) +
          ∑ m : Fin M,
            if boundaryNormalRelVel (ξV m) uW n < 0 then
              diffuseWallReflectedDensity w ξV uW n fMinus eqDist *
                (w m * boundaryNormalRelVel (ξV m) uW n * eqDist m)
            else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ hSplit m
    _ = (∑ m ∈ Finset.univ.filter (fun m ↦ 0 < boundaryNormalRelVel (ξV m) uW n),
            w m * boundaryNormalRelVel (ξV m) uW n * fMinus m) +
          diffuseWallReflectedDensity w ξV uW n fMinus eqDist *
            ∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
              w m * boundaryNormalRelVel (ξV m) uW n * eqDist m := by
          rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> ring
    _ = 0 := by
          rw [diffuseWallReflectedDensity_def, div_mul_cancel₀ _ hDenom]
          ring

/-- Discrete zero upwind mass-flux conservation at a diffuse wall. -/
theorem sum_upwindFlux_diffuseWallVDF_eq_zero {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    (fMinus eqDist : Fin M → ℝ)
    (hDenom : (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) ≠ 0) :
    (∑ m : Fin M,
      w m * upwindFlux (boundaryNormalRelVel (ξV m) uW n) (fMinus m)
        (diffuseWallVDF w ξV uW n fMinus eqDist m)) = 0 := by
  have hCongr :
      (∑ m : Fin M,
        w m * upwindFlux (boundaryNormalRelVel (ξV m) uW n) (fMinus m)
          (diffuseWallVDF w ξV uW n fMinus eqDist m)) =
      ∑ m : Fin M,
        w m * boundaryNormalRelVel (ξV m) uW n *
          diffuseWallVDF w ξV uW n fMinus eqDist m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [upwindFlux_diffuseWallVDF, mul_assoc]
  rw [hCongr]
  exact sum_normalMassFlux_diffuseWallVDF_eq_zero w ξV uW n fMinus eqDist hDenom

/-- When the wall has zero normal velocity (`⟪u_w, n⟫ = 0`), the diffuse-wall normal mass flux
`∑ m, w m * ⟪ξ_m, n⟫ * diffuseWallVDF ... m` vanishes as well. -/
theorem sum_normalVel_diffuseWallVDF_eq_zero_of_ortho {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) {uW n : EuclideanSpace ℝ (Fin 3)}
    (hOrtho : inner ℝ uW n = 0) (fMinus eqDist : Fin M → ℝ)
    (hDenom : (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) ≠ 0) :
    (∑ m : Fin M,
      w m * inner ℝ (ξV m) n * diffuseWallVDF w ξV uW n fMinus eqDist m) = 0 := by
  have hCongr :
      (∑ m : Fin M,
        w m * inner ℝ (ξV m) n * diffuseWallVDF w ξV uW n fMinus eqDist m) =
      ∑ m : Fin M,
        w m * boundaryNormalRelVel (ξV m) uW n *
          diffuseWallVDF w ξV uW n fMinus eqDist m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [boundaryNormalRelVel_eq_of_ortho (ξV m) hOrtho]
  rw [hCongr]
  exact sum_normalMassFlux_diffuseWallVDF_eq_zero w ξV uW n fMinus eqDist hDenom

end DiffuseWallBoundary

section ReservoirAndVacuumBoundaries

/-- Reservoir boundary VDF (Section 4.3): uses interior trace `fMinus m` for outgoing/tangential
velocities (`0 ≤ ξ_n`) and prescribed incoming equilibrium values `fIn m` for `ξ_n < 0`. -/
def reservoirVDF {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus fIn : Fin M → ℝ) (m : Fin M) : ℝ :=
  if 0 ≤ boundaryNormalRelVel (ξV m) uB n then fMinus m else fIn m

theorem reservoirVDF_def {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus fIn : Fin M → ℝ) (m : Fin M) :
    reservoirVDF ξV uB n fMinus fIn m =
      if 0 ≤ boundaryNormalRelVel (ξV m) uB n then fMinus m else fIn m :=
  rfl

/-- Outgoing/tangential branch (`0 ≤ ξ_n`) of `reservoirVDF`. -/
@[simp, grind =]
theorem reservoirVDF_of_nonneg {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus fIn : Fin M → ℝ) {m : Fin M}
    (hm : 0 ≤ boundaryNormalRelVel (ξV m) uB n) :
    reservoirVDF ξV uB n fMinus fIn m = fMinus m := by
  rw [reservoirVDF_def]
  simp [hm]

/-- Incoming branch (`ξ_n < 0`) of `reservoirVDF`. -/
@[simp, grind =]
theorem reservoirVDF_of_neg {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus fIn : Fin M → ℝ) {m : Fin M}
    (hm : boundaryNormalRelVel (ξV m) uB n < 0) :
    reservoirVDF ξV uB n fMinus fIn m = fIn m := by
  rw [reservoirVDF_def]
  simp [not_le_of_gt hm]

/-- Nonnegativity of `reservoirVDF` when both `fMinus` and `fIn` are nonnegative. -/
theorem reservoirVDF_nonneg {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) {fMinus fIn : Fin M → ℝ}
    (hf : ∀ m, 0 ≤ fMinus m) (hIn : ∀ m, 0 ≤ fIn m) (m : Fin M) :
    0 ≤ reservoirVDF ξV uB n fMinus fIn m := by
  by_cases hm : 0 ≤ boundaryNormalRelVel (ξV m) uB n
  · rw [reservoirVDF_of_nonneg ξV uB n fMinus fIn hm]; exact hf m
  · rw [reservoirVDF_of_neg ξV uB n fMinus fIn (lt_of_not_ge hm)]; exact hIn m

/-- At a reservoir boundary, the upwind flux with exterior trace `reservoirVDF` equals
`ξ_n * reservoirVDF`. -/
theorem upwindFlux_reservoirVDF {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus fIn : Fin M → ℝ) (m : Fin M) :
    upwindFlux (boundaryNormalRelVel (ξV m) uB n) (fMinus m)
        (reservoirVDF ξV uB n fMinus fIn m) =
      boundaryNormalRelVel (ξV m) uB n * reservoirVDF ξV uB n fMinus fIn m := by
  rcases le_total 0 (boundaryNormalRelVel (ξV m) uB n) with hm | hm
  · rw [upwindFlux_of_nonneg hm, reservoirVDF_of_nonneg ξV uB n fMinus fIn hm]
  · rw [upwindFlux_of_nonpos hm]

/-- Vacuum-outlet boundary VDF (Section 4.3): uses interior trace `fMinus m` for outgoing/
tangential velocities (`0 ≤ ξ_n`) and zero for incoming velocities (`ξ_n < 0`). -/
def vacuumVDF {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus : Fin M → ℝ) (m : Fin M) : ℝ :=
  if 0 ≤ boundaryNormalRelVel (ξV m) uB n then fMinus m else 0

theorem vacuumVDF_def {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus : Fin M → ℝ) (m : Fin M) :
    vacuumVDF ξV uB n fMinus m =
      if 0 ≤ boundaryNormalRelVel (ξV m) uB n then fMinus m else 0 :=
  rfl

/-- Outgoing/tangential branch (`0 ≤ ξ_n`) of `vacuumVDF`. -/
@[simp, grind =]
theorem vacuumVDF_of_nonneg {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus : Fin M → ℝ) {m : Fin M}
    (hm : 0 ≤ boundaryNormalRelVel (ξV m) uB n) :
    vacuumVDF ξV uB n fMinus m = fMinus m := by
  rw [vacuumVDF_def]
  simp [hm]

/-- Incoming branch (`ξ_n < 0`) of `vacuumVDF`. -/
@[simp, grind =]
theorem vacuumVDF_of_neg {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus : Fin M → ℝ) {m : Fin M}
    (hm : boundaryNormalRelVel (ξV m) uB n < 0) :
    vacuumVDF ξV uB n fMinus m = 0 := by
  rw [vacuumVDF_def]
  simp [not_le_of_gt hm]

/-- Vacuum-outlet VDF coincides with the reservoir VDF at zero incoming distribution. -/
theorem vacuumVDF_eq_reservoirVDF_zero {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus : Fin M → ℝ) :
    vacuumVDF ξV uB n fMinus = reservoirVDF ξV uB n fMinus 0 := by
  ext m
  rw [vacuumVDF_def, reservoirVDF_def]
  rfl

/-- Nonnegativity of `vacuumVDF` when the interior trace `fMinus` is nonnegative. -/
theorem vacuumVDF_nonneg {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) {fMinus : Fin M → ℝ}
    (hf : ∀ m, 0 ≤ fMinus m) (m : Fin M) :
    0 ≤ vacuumVDF ξV uB n fMinus m := by
  rw [vacuumVDF_eq_reservoirVDF_zero]
  exact reservoirVDF_nonneg ξV uB n hf (fun _ ↦ le_rfl) m

/-- At a vacuum outlet, the upwind numerical flux reduces to pure outflow `ξ_n⁺ * fMinus m`. -/
theorem upwindFlux_vacuumVDF {M : ℕ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) (fMinus : Fin M → ℝ) (m : Fin M) :
    upwindFlux (boundaryNormalRelVel (ξV m) uB n) (fMinus m)
        (vacuumVDF ξV uB n fMinus m) =
      xiPos (boundaryNormalRelVel (ξV m) uB n) * fMinus m := by
  rcases le_total 0 (boundaryNormalRelVel (ξV m) uB n) with hm | hm
  · rw [upwindFlux_of_nonneg hm, xiPos_of_nonneg hm]
  · rcases eq_or_lt_of_le hm with h0 | hlt
    · simp [h0]
    · rw [upwindFlux_of_nonpos hlt.le, vacuumVDF_of_neg ξV uB n fMinus hlt,
        xiPos_of_nonpos hlt.le, mul_zero, zero_mul]

/-- At a vacuum outlet, the incoming normal mass-flux contribution vanishes identically. -/
theorem sum_incoming_vacuumVDF_eq_zero {M : ℕ} (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3))
    (fMinus : Fin M → ℝ) :
    (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uB n < 0),
      w m * boundaryNormalRelVel (ξV m) uB n * vacuumVDF ξV uB n fMinus m) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_filter] at hm
  rw [vacuumVDF_of_neg ξV uB n fMinus hm.2, mul_zero]

/-- At a vacuum outlet with nonnegative weights and interior trace, the net outward normal mass
flux is nonnegative. -/
theorem sum_normalMassFlux_vacuumVDF_nonneg {M : ℕ} {w : Fin M → ℝ}
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3))
    {fMinus : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m) (hf : ∀ m, 0 ≤ fMinus m) :
    0 ≤ ∑ m : Fin M,
      w m * boundaryNormalRelVel (ξV m) uB n * vacuumVDF ξV uB n fMinus m := by
  refine Finset.sum_nonneg fun m _ ↦ ?_
  by_cases hm : 0 ≤ boundaryNormalRelVel (ξV m) uB n
  · rw [vacuumVDF_of_nonneg ξV uB n fMinus hm]
    exact mul_nonneg (mul_nonneg (hw m) hm) (hf m)
  · rw [vacuumVDF_of_neg ξV uB n fMinus (lt_of_not_ge hm), mul_zero]

end ReservoirAndVacuumBoundaries

section BoundaryFluxCorrection

/-- Kinetic boundary moment flux (`\eqref{eq:dg-boundary-correction}`):
`F̂_kin = ∑ m, w_m ξ_n f_b(ξ_m) ψ_d(ξ_m)`. -/
def kineticBoundaryFlux {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3))
    (fB : Fin M → ℝ) : Fin (d + 2) → ℝ :=
  ∑ m : Fin M, (w m * boundaryNormalRelVel (ξV m) uB n * fB m) • momentBasis d hd (ξV m)

theorem kineticBoundaryFlux_def {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3))
    (fB : Fin M → ℝ) :
    kineticBoundaryFlux d hd w ξV uB n fB =
      ∑ m : Fin M, (w m * boundaryNormalRelVel (ξV m) uB n * fB m) • momentBasis d hd (ξV m) :=
  rfl

/-- Componentwise evaluation of `kineticBoundaryFlux`. -/
@[simp, grind =]
theorem kineticBoundaryFlux_apply {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3))
    (fB : Fin M → ℝ) (k : Fin (d + 2)) :
    kineticBoundaryFlux d hd w ξV uB n fB k =
      ∑ m : Fin M,
        w m * boundaryNormalRelVel (ξV m) uB n * fB m * momentBasis d hd (ξV m) k := by
  rw [kineticBoundaryFlux_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]

/-- Zero preservation of `kineticBoundaryFlux`. -/
@[simp, grind =]
theorem kineticBoundaryFlux_zero {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3)) :
    kineticBoundaryFlux d hd w ξV uB n 0 = 0 := by
  ext k
  simp [kineticBoundaryFlux_apply]

/-- Additivity of `kineticBoundaryFlux` in the boundary distribution `fB`. -/
theorem kineticBoundaryFlux_add {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3))
    (f₁ f₂ : Fin M → ℝ) :
    kineticBoundaryFlux d hd w ξV uB n (f₁ + f₂) =
      kineticBoundaryFlux d hd w ξV uB n f₁ + kineticBoundaryFlux d hd w ξV uB n f₂ := by
  ext k
  simp only [kineticBoundaryFlux_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Scalar homogeneity of `kineticBoundaryFlux` in the boundary distribution `fB`. -/
theorem kineticBoundaryFlux_smul {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3))
    (α : ℝ) (fB : Fin M → ℝ) :
    kineticBoundaryFlux d hd w ξV uB n (α • fB) =
      α • kineticBoundaryFlux d hd w ξV uB n fB := by
  ext k
  simp only [kineticBoundaryFlux_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- The zeroth component of `kineticBoundaryFlux` is the discrete normal mass flux. -/
theorem kineticBoundaryFlux_massComponent {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uB n : EuclideanSpace ℝ (Fin 3))
    (fB : Fin M → ℝ) :
    kineticBoundaryFlux d hd w ξV uB n fB 0 =
      ∑ m : Fin M, w m * boundaryNormalRelVel (ξV m) uB n * fB m := by
  simp [kineticBoundaryFlux_apply, momentBasis_zero]

/-- At a diffuse wall (`\eqref{eq:dg-wall-vdf}`), the mass-flux component (`k = 0`) of
`kineticBoundaryFlux` vanishes identically whenever the incoming equilibrium denominator is
nonzero. -/
theorem kineticBoundaryFlux_diffuseWall_mass_eq_zero {M : ℕ} (d : ℕ) (hd : d ≤ 3)
    (w : Fin M → ℝ) (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uW n : EuclideanSpace ℝ (Fin 3)) (fMinus eqDist : Fin M → ℝ)
    (hDenom : (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) ≠ 0) :
    kineticBoundaryFlux d hd w ξV uW n (diffuseWallVDF w ξV uW n fMinus eqDist) 0 = 0 := by
  rw [kineticBoundaryFlux_massComponent]
  exact sum_normalMassFlux_diffuseWallVDF_eq_zero w ξV uW n fMinus eqDist hDenom

/-- At a vacuum outlet with nonnegative weights and interior trace, the mass-flux component
(`k = 0`) of `kineticBoundaryFlux` is nonnegative. -/
theorem kineticBoundaryFlux_vacuum_mass_nonneg {M : ℕ} (d : ℕ) (hd : d ≤ 3)
    {w : Fin M → ℝ} (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uB n : EuclideanSpace ℝ (Fin 3)) {fMinus : Fin M → ℝ}
    (hw : ∀ m, 0 ≤ w m) (hf : ∀ m, 0 ≤ fMinus m) :
    0 ≤ kineticBoundaryFlux d hd w ξV uB n (vacuumVDF ξV uB n fMinus) 0 := by
  rw [kineticBoundaryFlux_massComponent]
  exact sum_normalMassFlux_vacuumVDF_nonneg ξV uB n hw hf

/-- Corrected synthetic boundary flux (`\eqref{eq:dg-boundary-correction}`):
`F̂^{k, k_NS}_{s,b} = F̂^M(W^*) + [F̂_kin - F̂^M(W^f)]`. -/
def correctedBoundaryFlux {d : ℕ} (FMaxWStar FKin FMaxWf : Fin (d + 2) → ℝ) :
    Fin (d + 2) → ℝ :=
  FMaxWStar + (FKin - FMaxWf)

theorem correctedBoundaryFlux_def {d : ℕ} (FMaxWStar FKin FMaxWf : Fin (d + 2) → ℝ) :
    correctedBoundaryFlux FMaxWStar FKin FMaxWf = FMaxWStar + (FKin - FMaxWf) :=
  rfl

/-- Componentwise evaluation of `correctedBoundaryFlux`. -/
@[simp, grind =]
theorem correctedBoundaryFlux_apply {d : ℕ} (FMaxWStar FKin FMaxWf : Fin (d + 2) → ℝ)
    (k : Fin (d + 2)) :
    correctedBoundaryFlux FMaxWStar FKin FMaxWf k = FMaxWStar k + (FKin k - FMaxWf k) :=
  rfl

/-- Consistency at the kinetic moment state (`\eqref{eq:dg-boundary-correction}`): when the
synthetic state `WStar` equals the kinetic moment state `Wf`, `correctedBoundaryFlux` agrees
identically with the kinetic boundary flux `FKin`. -/
theorem correctedBoundaryFlux_eq_kinetic_of_state_eq {α : Type*} {d : ℕ}
    (FMax : α → Fin (d + 2) → ℝ) {WStar Wf : α} (hEq : WStar = Wf)
    (FKin : Fin (d + 2) → ℝ) :
    correctedBoundaryFlux (FMax WStar) FKin (FMax Wf) = FKin := by
  subst hEq
  ext k
  simp [correctedBoundaryFlux_apply]

/-- When the kinetic boundary flux agrees with the Maxwellian boundary flux at `W^f`, the
correction vanishes and `correctedBoundaryFlux` reduces to `FMaxWStar`. -/
theorem correctedBoundaryFlux_no_correction {d : ℕ} (FMaxWStar FKin FMaxWf : Fin (d + 2) → ℝ)
    (hNoCorr : FKin = FMaxWf) :
    correctedBoundaryFlux FMaxWStar FKin FMaxWf = FMaxWStar := by
  subst hNoCorr
  ext k
  simp [correctedBoundaryFlux_apply]

/-- Mass-flux conservation of `correctedBoundaryFlux` at a diffuse wall whenever the Maxwellian
flux operator preserves zero normal mass flux at both `W^*` and `W^f`. -/
theorem correctedBoundaryFlux_firstComponent_diffuseWall {M d : ℕ} (hd : d ≤ 3)
    (w : Fin M → ℝ) (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uW n : EuclideanSpace ℝ (Fin 3)) (fMinus eqDist : Fin M → ℝ)
    (hDenom : (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) ≠ 0)
    {FMaxWStar FMaxWf : Fin (d + 2) → ℝ}
    (hStarZero : FMaxWStar 0 = 0) (hWfZero : FMaxWf 0 = 0) :
    correctedBoundaryFlux FMaxWStar
      (kineticBoundaryFlux d hd w ξV uW n (diffuseWallVDF w ξV uW n fMinus eqDist))
      FMaxWf 0 = 0 := by
  rw [correctedBoundaryFlux_apply, hStarZero, hWfZero,
    kineticBoundaryFlux_diffuseWall_mass_eq_zero d hd w ξV uW n fMinus eqDist hDenom,
    sub_zero, zero_add]

/-- Concrete diffuse-wall Maxwellian boundary flux `\widehat{\bm F}_{s,b}^M(\mathbb W)` formed
from an outgoing Maxwellian distribution `M_out` and the reflected wall equilibrium distribution
`eqDistWall` satisfying the zero-flux diffuse-wall boundary condition. -/
def diffuseWallMaxwellianFlux {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    (MOut eqDistWall : Fin M → ℝ) : Fin (d + 2) → ℝ :=
  kineticBoundaryFlux d hd w ξV uW n (diffuseWallVDF w ξV uW n MOut eqDistWall)

theorem diffuseWallMaxwellianFlux_def {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3)) (uW n : EuclideanSpace ℝ (Fin 3))
    (MOut eqDistWall : Fin M → ℝ) :
    diffuseWallMaxwellianFlux d hd w ξV uW n MOut eqDistWall =
      kineticBoundaryFlux d hd w ξV uW n (diffuseWallVDF w ξV uW n MOut eqDistWall) :=
  rfl

/-- Concrete zero normal mass-flux conservation for `diffuseWallMaxwellianFlux` and the resulting
`correctedBoundaryFlux` at any diffuse wall with nonzero incoming equilibrium denominator. -/
theorem correctedBoundaryFlux_diffuseWallMaxwellian_mass_eq_zero {M d : ℕ} (hd : d ≤ 3)
    (w : Fin M → ℝ) (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (uW n : EuclideanSpace ℝ (Fin 3)) (fMinus MOutStar MOutWf eqDistWall : Fin M → ℝ)
    (hDenom : (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
      w m * boundaryNormalRelVel (ξV m) uW n * eqDistWall m) ≠ 0) :
    correctedBoundaryFlux
      (diffuseWallMaxwellianFlux d hd w ξV uW n MOutStar eqDistWall)
      (kineticBoundaryFlux d hd w ξV uW n (diffuseWallVDF w ξV uW n fMinus eqDistWall))
      (diffuseWallMaxwellianFlux d hd w ξV uW n MOutWf eqDistWall) 0 = 0 := by
  exact correctedBoundaryFlux_firstComponent_diffuseWall hd w ξV uW n fMinus eqDistWall hDenom
    (kineticBoundaryFlux_diffuseWall_mass_eq_zero d hd w ξV uW n MOutStar eqDistWall hDenom)
    (kineticBoundaryFlux_diffuseWall_mass_eq_zero d hd w ξV uW n MOutWf eqDistWall hDenom)

end BoundaryFluxCorrection

section DGAlgorithmAndCoupling

/-- One kinetic LU-SGS update step (`\eqref{eq:delta_form_micro}`, `\eqref{eq:dg-kinetic-sweeps}`):
`f^{k+1} = f^k + Δf` where `Δf = lusgsBackwardSweep A R`. -/
def kineticLUGSStep {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) (f : Fin N → Fin Np → ℝ) : Fin N → Fin Np → ℝ :=
  f + lusgsBackwardSweep A R

theorem kineticLUGSStep_def {N Np : ℕ} (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (R : Fin N → Fin Np → ℝ) (f : Fin N → Fin Np → ℝ) :
    kineticLUGSStep A R f = f + lusgsBackwardSweep A R :=
  rfl

private lemma lusgsForwardSweep_zero {N Np : ℕ}
    (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ) :
    lusgsForwardSweep A 0 = 0 := by
  have hAux : ∀ k (i : Fin N), i.1 < k → lusgsForwardSweep A 0 i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi
      omega
    | succ k ih =>
      intro i hi
      rw [lusgsForwardSweep_eq]
      have hSum : (∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A 0 j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hlt
        · have hj : j.1 < k := by
            have hjlt : j.1 < i.1 := hlt
            omega
          rw [ih j hj, Matrix.mulVec_zero]
        · rfl
      simp only [Pi.zero_apply, hSum, sub_zero, Matrix.mulVec_zero]
  ext i a
  have hi : lusgsForwardSweep A 0 i = 0 := hAux N i i.2
  rw [hi]
  rfl

/-- At zero residual (`R = 0`), the backward LU-SGS sweep yields zero increment. -/
theorem lusgsBackwardSweep_zero {N Np : ℕ}
    (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ) :
    lusgsBackwardSweep A 0 = 0 := by
  have hAux : ∀ k (i : Fin N), N - 1 - i.1 < k → lusgsBackwardSweep A 0 i = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi
      omega
    | succ k ih =>
      intro i hi
      rw [lusgsBackwardSweep_eq]
      have hFwd : lusgsForwardSweep A 0 i = 0 := by
        rw [lusgsForwardSweep_zero]
        rfl
      have hSum : (∑ j : Fin N, if i < j then A i j *ᵥ lusgsBackwardSweep A 0 j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hlt
        · have hj : N - 1 - j.1 < k := by
            have hjlt : i.1 < j.1 := hlt
            have hjbd : j.1 < N := j.2
            omega
          rw [ih j hj, Matrix.mulVec_zero]
        · rfl
      rw [hFwd, hSum, Matrix.mulVec_zero, sub_zero]
  ext i a
  have hi : lusgsBackwardSweep A 0 i = 0 := hAux N i (by omega)
  rw [hi]
  rfl

/-- Exact fixed-point characterization of the two-sweep LU-SGS increment: whenever every
diagonal element block `A i i` is invertible, `lusgsBackwardSweep A R = 0 ↔ R = 0`. -/
theorem lusgsBackwardSweep_eq_zero_iff {N Np : ℕ}
    (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (hDiag : ∀ i, IsUnit (A i i).det) (R : Fin N → Fin Np → ℝ) :
    lusgsBackwardSweep A R = 0 ↔ R = 0 := by
  constructor
  · intro hBwd
    have hFwd : ∀ i : Fin N, lusgsForwardSweep A R i = 0 := fun i ↦ by
      have hRow := diag_mulVec_lusgsBackwardSweep_add A hDiag R i
      have hLhs : A i i *ᵥ lusgsBackwardSweep A R i +
          (∑ j : Fin N, if i < j then A i j *ᵥ lusgsBackwardSweep A R j else 0) = 0 := by
        have hBwdZero : ∀ j, lusgsBackwardSweep A R j = 0 := fun j ↦ by
          rw [hBwd]
          rfl
        simp [hBwdZero]
      have hMul : A i i *ᵥ lusgsForwardSweep A R i = 0 := hRow.symm.trans hLhs
      have hInv := congr_arg ((A i i)⁻¹ *ᵥ ·) hMul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hDiag i), Matrix.one_mulVec,
        Matrix.mulVec_zero] at hInv
      exact hInv
    ext i a
    have hRowF := diag_mulVec_lusgsForwardSweep_add A hDiag R i
    have hLhsF : A i i *ᵥ lusgsForwardSweep A R i +
        (∑ j : Fin N, if j < i then A i j *ᵥ lusgsForwardSweep A R j else 0) = 0 := by
      simp [hFwd]
    have hRi : R i = 0 := hRowF.symm.trans hLhsF
    rw [hRi]
    rfl
  · rintro rfl
    exact lusgsBackwardSweep_zero A

/-- Exact steady-state equivalence of `kineticLUGSStep`: under invertible diagonal blocks, the
kinetic LU-SGS update fixes `f` if and only if the mesoscopic residual vanishes (`R = 0`). -/
theorem kineticLUGSStep_eq_self_iff {N Np : ℕ}
    (A : Fin N → Fin N → Matrix (Fin Np) (Fin Np) ℝ)
    (hDiag : ∀ i, IsUnit (A i i).det) (R f : Fin N → Fin Np → ℝ) :
    kineticLUGSStep A R f = f ↔ R = 0 := by
  rw [kineticLUGSStep_def, add_eq_left, lusgsBackwardSweep_eq_zero_iff A hDiag R]

/-- Discrete conservative velocity moments `⟨ψ_d, f⟩` evaluated at spatial point `x` via
quadrature `(w, ξV)`. -/
def kineticPointMoments {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (f : Fin M → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin (d + 2)) : ℝ :=
  ∑ m : Fin M, w m * momentBasis d hd (ξV m) k * f m x

theorem kineticPointMoments_def {M : ℕ} (d : ℕ) (hd : d ≤ 3) (w : Fin M → ℝ)
    (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (f : Fin M → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin (d + 2)) :
    kineticPointMoments d hd w ξV f x k =
      ∑ m : Fin M, w m * momentBasis d hd (ξV m) k * f m x :=
  rfl

/-- Elementwise mass-projected kinetic moments `W_h^f = Π_h ⟨ψ_d, f_h⟩` (`Section 4.2`). -/
def kineticProjectedMoments {M Np Nq d : ℕ} (hd : d ≤ 3)
    (massMat : Matrix (Fin Np) (Fin Np) ℝ) (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin M → ℝ) (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (f : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin (d + 2)) : Fin Np → ℝ :=
  massProjection massMat ω xQ ℓ fun x ↦
    ∑ m : Fin M, w m * momentBasis d hd (ξV m) k * f m x

theorem kineticProjectedMoments_def {M Np Nq d : ℕ} (hd : d ≤ 3)
    (massMat : Matrix (Fin Np) (Fin Np) ℝ) (ω : Fin Nq → ℝ)
    (xQ : Fin Nq → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin Np → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin M → ℝ) (ξV : Fin M → EuclideanSpace ℝ (Fin 3))
    (f : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin (d + 2)) :
    kineticProjectedMoments hd massMat ω xQ ℓ w ξV f k =
      massProjection massMat ω xQ ℓ fun x ↦
        ∑ m : Fin M, w m * momentBasis d hd (ξV m) k * f m x :=
  rfl

/-- Volume flux contribution of the kinetic higher-order terms `(HoT_σ, HoT_q)` at macroscopic
velocity `u` in coordinate direction `α : Fin d` (`d ≤ 3`). -/
def hotVolumeFlux {d : ℕ} (hd : d ≤ 3) (HoTσ : Matrix (Fin 3) (Fin 3) ℝ)
    (HoTq u : EuclideanSpace ℝ (Fin 3)) (α : Fin d) (c : Fin (d + 2)) : ℝ :=
  if h0 : c.1 = 0 then 0
  else if hc : c.1 ≤ d then
    HoTσ ⟨c.1 - 1, by omega⟩ ⟨α.1, lt_of_lt_of_le α.2 hd⟩
  else
    (∑ β : Fin 3, HoTσ ⟨α.1, lt_of_lt_of_le α.2 hd⟩ β * u β) +
      HoTq ⟨α.1, lt_of_lt_of_le α.2 hd⟩

theorem hotVolumeFlux_def {d : ℕ} (hd : d ≤ 3) (HoTσ : Matrix (Fin 3) (Fin 3) ℝ)
    (HoTq u : EuclideanSpace ℝ (Fin 3)) (α : Fin d) (c : Fin (d + 2)) :
    hotVolumeFlux hd HoTσ HoTq u α c =
      if h0 : c.1 = 0 then 0
      else if hc : c.1 ≤ d then
        HoTσ ⟨c.1 - 1, by omega⟩ ⟨α.1, lt_of_lt_of_le α.2 hd⟩
      else
        (∑ β : Fin 3, HoTσ ⟨α.1, lt_of_lt_of_le α.2 hd⟩ β * u β) +
          HoTq ⟨α.1, lt_of_lt_of_le α.2 hd⟩ :=
  rfl

/-- When both `HoT_σ` and `HoT_q` vanish, `hotVolumeFlux` vanishes identically. -/
@[simp, grind =]
theorem hotVolumeFlux_zero {d : ℕ} (hd : d ≤ 3) (u : EuclideanSpace ℝ (Fin 3)) :
    hotVolumeFlux hd 0 0 u = 0 := by
  ext α c
  rw [hotVolumeFlux_def]
  split_ifs <;> simp

/-- Element volume quadrature integral `∑ q, ω_q * ∑ α, (∇ℓ_a)_α * F_{q,α,c}` entering
`\eqref{eq:dg-macro-residual}`. -/
def dgMacroVolumeHoTResidual {Ne Np Nq d : ℕ}
    (ωVol : Fin Ne → Fin Nq → ℝ)
    (gradℓ : Fin Ne → Fin Np → Fin Nq → Fin d → ℝ)
    (FHoT : Fin 2 → Fin Ne → Fin Nq → Fin d → Fin (d + 2) → ℝ) :
    Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ :=
  fun ⟨s, i, a, c⟩ ↦
    ∑ q : Fin Nq, ωVol i q * ∑ α : Fin d, gradℓ i a q α * FHoT s i q α c

theorem dgMacroVolumeHoTResidual_def {Ne Np Nq d : ℕ}
    (ωVol : Fin Ne → Fin Nq → ℝ)
    (gradℓ : Fin Ne → Fin Np → Fin Nq → Fin d → ℝ)
    (FHoT : Fin 2 → Fin Ne → Fin Nq → Fin d → Fin (d + 2) → ℝ)
    (s : Fin 2) (i : Fin Ne) (a : Fin Np) (c : Fin (d + 2)) :
    dgMacroVolumeHoTResidual ωVol gradℓ FHoT (s, i, a, c) =
      ∑ q : Fin Nq, ωVol i q * ∑ α : Fin d, gradℓ i a q α * FHoT s i q α c :=
  rfl

/-- Vanishing of `dgMacroVolumeHoTResidual` when the volume HoT flux `FHoT` vanishes. -/
@[simp, grind =]
theorem dgMacroVolumeHoTResidual_zero {Ne Np Nq d : ℕ}
    (ωVol : Fin Ne → Fin Nq → ℝ)
    (gradℓ : Fin Ne → Fin Np → Fin Nq → Fin d → ℝ) :
    dgMacroVolumeHoTResidual ωVol gradℓ (0 : Fin 2 → Fin Ne → Fin Nq → Fin d → Fin (d + 2) → ℝ) =
      0 := by
  ext ⟨s, i, a, c⟩
  simp [dgMacroVolumeHoTResidual_def]

/-- Element face quadrature integral `∑ f, ∑ q, ω_{f,q} * ℓ_a(x_{f,q}) * F_{f,q,c}` entering
`\eqref{eq:dg-macro-residual}`. -/
def dgMacroFaceResidual {Ne Np Kf Nfq d : ℕ}
    (ωFace : Fin Ne → Fin Kf → Fin Nfq → ℝ)
    (ℓFace : Fin Ne → Fin Kf → Fin Np → Fin Nfq → ℝ)
    (FFace : Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ) :
    Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ :=
  fun ⟨s, i, a, c⟩ ↦
    ∑ f : Fin Kf, ∑ q : Fin Nfq, ωFace i f q * ℓFace i f a q * FFace s i f q c

theorem dgMacroFaceResidual_def {Ne Np Kf Nfq d : ℕ}
    (ωFace : Fin Ne → Fin Kf → Fin Nfq → ℝ)
    (ℓFace : Fin Ne → Fin Kf → Fin Np → Fin Nfq → ℝ)
    (FFace : Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ)
    (s : Fin 2) (i : Fin Ne) (a : Fin Np) (c : Fin (d + 2)) :
    dgMacroFaceResidual ωFace ℓFace FFace (s, i, a, c) =
      ∑ f : Fin Kf, ∑ q : Fin Nfq, ωFace i f q * ℓFace i f a q * FFace s i f q c :=
  rfl

/-- Vanishing of `dgMacroFaceResidual` when the face flux correction `FFace` vanishes. -/
@[simp, grind =]
theorem dgMacroFaceResidual_zero {Ne Np Kf Nfq d : ℕ}
    (ωFace : Fin Ne → Fin Kf → Fin Nfq → ℝ)
    (ℓFace : Fin Ne → Fin Kf → Fin Np → Fin Nfq → ℝ) :
    dgMacroFaceResidual ωFace ℓFace
        (0 : Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ) = 0 := by
  ext ⟨s, i, a, c⟩
  simp [dgMacroFaceResidual_def]

/-- Total macroscopic DG synthetic residual (`\eqref{eq:dg-macro-residual}` +
`\eqref{eq:dg-boundary-correction}`) decomposed into the reference mixture NS-DG residual
`RRef W`, frozen volume HoT contribution, frozen interior-face HoT contribution, and frozen
boundary flux correction `FKin - FMaxWf`. -/
def macroSyntheticResidual {Ne Np Nq Kf Nfq d : ℕ}
    (RRef : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ))
    (ωVol : Fin Ne → Fin Nq → ℝ)
    (gradℓ : Fin Ne → Fin Np → Fin Nq → Fin d → ℝ)
    (ωFace : Fin Ne → Fin Kf → Fin Nfq → ℝ)
    (ℓFace : Fin Ne → Fin Kf → Fin Np → Fin Nfq → ℝ)
    (FHoT : Fin 2 → Fin Ne → Fin Nq → Fin d → Fin (d + 2) → ℝ)
    (faceHoT FKin FMaxWf : Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ)
    (W : Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) :
    Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ :=
  RRef W + dgMacroVolumeHoTResidual ωVol gradℓ FHoT -
    dgMacroFaceResidual ωFace ℓFace faceHoT -
    dgMacroFaceResidual ωFace ℓFace (fun s i f q ↦ FKin s i f q - FMaxWf s i f q)

theorem macroSyntheticResidual_def {Ne Np Nq Kf Nfq d : ℕ}
    (RRef : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ))
    (ωVol : Fin Ne → Fin Nq → ℝ)
    (gradℓ : Fin Ne → Fin Np → Fin Nq → Fin d → ℝ)
    (ωFace : Fin Ne → Fin Kf → Fin Nfq → ℝ)
    (ℓFace : Fin Ne → Fin Kf → Fin Np → Fin Nfq → ℝ)
    (FHoT : Fin 2 → Fin Ne → Fin Nq → Fin d → Fin (d + 2) → ℝ)
    (faceHoT FKin FMaxWf : Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ)
    (W : Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) :
    macroSyntheticResidual RRef ωVol gradℓ ωFace ℓFace FHoT faceHoT FKin FMaxWf W =
      RRef W + dgMacroVolumeHoTResidual ωVol gradℓ FHoT -
        dgMacroFaceResidual ωFace ℓFace faceHoT -
        dgMacroFaceResidual ωFace ℓFace (fun s i f q ↦ FKin s i f q - FMaxWf s i f q) :=
  rfl

/-- Omitting kinetic HoTs (`FHoT = 0`, `faceHoT = 0`) and boundary flux corrections
(`FKin = FMaxWf`) reduces `macroSyntheticResidual` identically to the reference mixture NS-DG
residual `RRef W` (`Section 4.4`). -/
theorem macroSyntheticResidual_ns_reduction {Ne Np Nq Kf Nfq d : ℕ}
    (RRef : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ))
    (ωVol : Fin Ne → Fin Nq → ℝ)
    (gradℓ : Fin Ne → Fin Np → Fin Nq → Fin d → ℝ)
    (ωFace : Fin Ne → Fin Kf → Fin Nfq → ℝ)
    (ℓFace : Fin Ne → Fin Kf → Fin Np → Fin Nfq → ℝ)
    (FMaxWf : Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ)
    (W : Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) :
    macroSyntheticResidual RRef ωVol gradℓ ωFace ℓFace 0 0 FMaxWf FMaxWf W = RRef W := by
  have hBnd : (fun s i f q ↦ FMaxWf s i f q - FMaxWf s i f q) =
      (0 : Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ) := by
    ext s i f q c
    simp
  rw [macroSyntheticResidual_def, dgMacroVolumeHoTResidual_zero, dgMacroFaceResidual_zero,
    hBnd, dgMacroFaceResidual_zero, add_zero, sub_zero, sub_zero]

/-- Coupled macroscopic block increment matrix (`\eqref{eq:dis_macro}`):
`B_{ij}^{ss'} = δ_{ss'} δ_{ij} (M_i^W / Δt_i^{NS}) - ∂R_{s,i}^{NS} / ∂W_{s',j}^*`. -/
def macroSystemMatrix {Ne Np d : ℕ} (ΔtNS : Fin Ne → ℝ)
    (M : Fin Ne → Matrix (Fin Np) (Fin Np) ℝ)
    (J : (Fin 2 × Fin Ne) → (Fin 2 × Fin Ne) →
      Matrix (Fin Np × Fin (d + 2)) (Fin Np × Fin (d + 2)) ℝ) :
    Matrix (Fin 2 × Fin Ne × Fin Np × Fin (d + 2))
      (Fin 2 × Fin Ne × Fin Np × Fin (d + 2)) ℝ :=
  Matrix.of fun ⟨s, i, a, c⟩ ⟨s', j, b, c'⟩ ↦
    (if s = s' ∧ i = j then (ΔtNS i)⁻¹ * macroBlockMassMatrix (M i) d (a, c) (b, c') else 0) -
      J (s, i) (s', j) (a, c) (b, c')

theorem macroSystemMatrix_def {Ne Np d : ℕ} (ΔtNS : Fin Ne → ℝ)
    (M : Fin Ne → Matrix (Fin Np) (Fin Np) ℝ)
    (J : (Fin 2 × Fin Ne) → (Fin 2 × Fin Ne) →
      Matrix (Fin Np × Fin (d + 2)) (Fin Np × Fin (d + 2)) ℝ)
    (p q : Fin 2 × Fin Ne × Fin Np × Fin (d + 2)) :
    macroSystemMatrix ΔtNS M J p q =
      (if p.1 = q.1 ∧ p.2.1 = q.2.1 then
        (ΔtNS p.2.1)⁻¹ * macroBlockMassMatrix (M p.2.1) d p.2.2 q.2.2
      else 0) - J (p.1, p.2.1) (q.1, q.2.1) p.2.2 q.2.2 :=
  rfl

/-- At zero Jacobian (`J = 0`), `macroSystemMatrix` is invertible whenever all local pseudo time
steps `ΔtNS i` are positive and all element mass matrices `M i` are invertible. -/
theorem isUnit_det_macroSystemMatrix_zero {Ne Np d : ℕ} {ΔtNS : Fin Ne → ℝ}
    (hΔt : ∀ i, 0 < ΔtNS i) {M : Fin Ne → Matrix (Fin Np) (Fin Np) ℝ}
    (hM : ∀ i, IsUnit (M i).det) :
    IsUnit (macroSystemMatrix ΔtNS M (0 : (Fin 2 × Fin Ne) → (Fin 2 × Fin Ne) →
      Matrix (Fin Np × Fin (d + 2)) (Fin Np × Fin (d + 2)) ℝ)).det := by
  let Binv : Matrix (Fin 2 × Fin Ne × Fin Np × Fin (d + 2))
      (Fin 2 × Fin Ne × Fin Np × Fin (d + 2)) ℝ :=
    Matrix.of fun ⟨s, i, a, c⟩ ⟨s', j, b, c'⟩ ↦
      if s = s' ∧ i = j then ΔtNS i * (macroBlockMassMatrix (M i) d)⁻¹ (a, c) (b, c') else 0
  have hMul : macroSystemMatrix ΔtNS M 0 * Binv = 1 := by
    ext ⟨s, i, a, c⟩ ⟨s'', k, a', c''⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Fintype.sum_prod_type, macroSystemMatrix_def, Pi.zero_apply, Matrix.zero_apply,
      sub_zero, Binv, Matrix.of_apply]
    have hInner : ∀ s' : Fin 2, ∀ j : Fin Ne,
        (∑ b : Fin Np, ∑ c' : Fin (d + 2),
          (if s = s' ∧ i = j then
            (ΔtNS i)⁻¹ * macroBlockMassMatrix (M i) d (a, c) (b, c') else 0) *
          (if s' = s'' ∧ j = k then
            ΔtNS j * (macroBlockMassMatrix (M j) d)⁻¹ (b, c') (a', c'') else 0)) =
        if s = s' ∧ i = j ∧ s' = s'' ∧ j = k then
          if (a, c) = (a', c'') then 1 else 0
        else 0 := fun s' j ↦ by
      by_cases h : s = s' ∧ i = j ∧ s' = s'' ∧ j = k
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hProd :
            (∑ b : Fin Np, ∑ c' : Fin (d + 2),
              ((ΔtNS i)⁻¹ * macroBlockMassMatrix (M i) d (a, c) (b, c')) *
              (ΔtNS i * (macroBlockMassMatrix (M i) d)⁻¹ (b, c') (a', c''))) =
            ((ΔtNS i)⁻¹ * ΔtNS i) *
              (macroBlockMassMatrix (M i) d * (macroBlockMassMatrix (M i) d)⁻¹)
                (a, c) (a', c'') := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c' _ ↦ by ring
        rw [hProd, inv_mul_cancel₀ (hΔt i).ne', one_mul,
          Matrix.mul_nonsing_inv _ (isUnit_det_macroBlockMassMatrix (hM i) d), Matrix.one_apply]
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
        by_cases h1 : s = s' ∧ i = j
        · have h2 : ¬ (s' = s'' ∧ j = k) := fun h2 ↦ h ⟨h1.1, h1.2, h2.1, h2.2⟩
          simp [h1, h2]
        · simp [h1]
    simp_rw [hInner]
    by_cases hsk : s = s'' ∧ i = k
    · rcases hsk with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single s
          (fun s' _ hs' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hs'.symm])
          (fun hs ↦ False.elim (hs (Finset.mem_univ s))),
        Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
      simp only [and_self, ↓reduceIte]
      by_cases hac : (a, c) = (a', c'')
      · simp [hac]
      · have hNe : (s, i, a, c) ≠ (s, i, a', c'') := fun hEq ↦ hac <|
          Prod.ext (congrArg (fun p ↦ p.2.2.1) hEq) (congrArg (fun p ↦ p.2.2.2) hEq)
        simp [hac, hNe]
    · have hZero : (∑ s' : Fin 2, ∑ j : Fin Ne,
          if s = s' ∧ i = j ∧ s' = s'' ∧ j = k then
            if (a, c) = (a', c'') then (1 : ℝ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hNot : ¬ (s = s' ∧ i = j ∧ s' = s'' ∧ j = k) := fun h ↦
            hsk ⟨h.1.trans h.2.2.1, h.2.1.trans h.2.2.2⟩
          simp [hNot]
      have hNe : (s, i, a, c) ≠ (s'', k, a', c'') := fun hEq ↦
        hsk ⟨congrArg (fun p ↦ p.1) hEq, congrArg (fun p ↦ p.2.1) hEq⟩
      rw [hZero]
      simp [hNe]
  have hDet : (macroSystemMatrix (d := d) ΔtNS M 0).det * Binv.det = 1 := by
    rw [← Matrix.det_mul, hMul, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hDet

/-- One macroscopic inner update (`\eqref{eq:dis_macro}`): `W^{new} = W + B⁻¹ *ᵥ R`. -/
def macroNewtonStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (R W : ι → ℝ) : ι → ℝ :=
  W + B⁻¹ *ᵥ R

theorem macroNewtonStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (R W : ι → ℝ) :
    macroNewtonStep B R W = W + B⁻¹ *ᵥ R :=
  rfl

/-- Exact fixed-point equivalence for `macroNewtonStep`: whenever `B` is invertible,
`macroNewtonStep B R W = W ↔ R = 0`. -/
theorem macroNewtonStep_eq_self_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : IsUnit B.det) (R W : ι → ℝ) :
    macroNewtonStep B R W = W ↔ R = 0 := by
  rw [macroNewtonStep_def, add_eq_left]
  constructor
  · intro hInv
    have hMul := congr_arg (B *ᵥ ·) hInv
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hMul
    exact hMul
  · rintro rfl
    rw [Matrix.mulVec_zero]

/-- Tolerance-controlled inner macroscopic iteration (`Section 4.4`, Step 2): iterates
`innerStep` up to `Lmax` steps, stopping early as soon as `resNorm W ≤ tol`. -/
def gsisInnerLoop {MacroState : Type*} (innerStep : MacroState → MacroState)
    (resNorm : MacroState → ℝ) (tol : ℝ) : ℕ → MacroState → MacroState
  | 0, W => W
  | k + 1, W =>
    if resNorm W ≤ tol then W
    else gsisInnerLoop innerStep resNorm tol k (innerStep W)

/-- At `Lmax = 0`, `gsisInnerLoop` performs zero inner updates. -/
@[simp, grind =]
theorem gsisInnerLoop_zero {MacroState : Type*} (innerStep : MacroState → MacroState)
    (resNorm : MacroState → ℝ) (tol : ℝ) (W : MacroState) :
    gsisInnerLoop innerStep resNorm tol 0 W = W :=
  rfl

/-- When `resNorm W ≤ tol`, `gsisInnerLoop` stops immediately and returns `W`. -/
theorem gsisInnerLoop_of_le_tol {MacroState : Type*} (innerStep : MacroState → MacroState)
    (resNorm : MacroState → ℝ) {tol : ℝ} (Lmax : ℕ) {W : MacroState} (hTol : resNorm W ≤ tol) :
    gsisInnerLoop innerStep resNorm tol Lmax W = W := by
  cases Lmax with
  | zero => rfl
  | succ k => simp [gsisInnerLoop, hTol]

/-- Every execution of `gsisInnerLoop` equals `innerStep^[L] W` for some actual iteration count
`L ≤ Lmax`. -/
theorem gsisInnerLoop_exists_iterate {MacroState : Type*} (innerStep : MacroState → MacroState)
    (resNorm : MacroState → ℝ) (tol : ℝ) (Lmax : ℕ) (W : MacroState) :
    ∃ L ≤ Lmax, gsisInnerLoop innerStep resNorm tol Lmax W = innerStep^[L] W := by
  induction Lmax generalizing W with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    by_cases hTol : resNorm W ≤ tol
    · exact ⟨0, Nat.zero_le _, gsisInnerLoop_of_le_tol innerStep resNorm (k + 1) hTol⟩
    · rcases ih (innerStep W) with ⟨L, hL, hEq⟩
      refine ⟨L + 1, Nat.succ_le_succ hL, ?_⟩
      simp only [gsisInnerLoop, hTol, ↓reduceIte, hEq, Function.iterate_succ_apply]

/-- One outer GSIS-DG iteration `(f^k, W^{*,k}) ↦ (f^{k+1}, W^{*,k+1})` (`Section 4.4`) with `L`
inner macroscopic updates. -/
def gsisOuterStep {VDF MacroState : Type*}
    (kinStep : MacroState → VDF → VDF)
    (macroInnerStep : VDF → MacroState → MacroState)
    (L : ℕ) (state : VDF × MacroState) : VDF × MacroState :=
  let fNext := kinStep state.2 state.1
  (fNext, (macroInnerStep fNext)^[L] state.2)

theorem gsisOuterStep_def {VDF MacroState : Type*}
    (kinStep : MacroState → VDF → VDF)
    (macroInnerStep : VDF → MacroState → MacroState)
    (L : ℕ) (state : VDF × MacroState) :
    gsisOuterStep kinStep macroInnerStep L state =
      (kinStep state.2 state.1, (macroInnerStep (kinStep state.2 state.1))^[L] state.2) :=
  rfl

/-- Fixed-point characterization of `gsisOuterStep` for any inner iteration count `L`. -/
theorem gsis_fixedPoint_iff {VDF MacroState : Type*}
    (kinStep : MacroState → VDF → VDF)
    (macroInnerStep : VDF → MacroState → MacroState)
    (L : ℕ) (f : VDF) (W : MacroState) :
    gsisOuterStep kinStep macroInnerStep L (f, W) = (f, W) ↔
      kinStep W f = f ∧ (macroInnerStep f)^[L] W = W := by
  rw [gsisOuterStep_def, Prod.ext_iff]
  constructor
  · rintro ⟨hf, hW⟩
    dsimp only at hf hW
    rw [hf] at hW
    exact ⟨hf, hW⟩
  · rintro ⟨hf, hW⟩
    dsimp only
    refine ⟨hf, ?_⟩
    rw [hf]
    exact hW

/-- Any simultaneous fixed point of `kinStep` and `macroInnerStep` is a fixed point of
`gsisOuterStep` for every inner iteration count `L : ℕ`. -/
theorem gsis_fixed_of_step_fixed {VDF MacroState : Type*}
    (kinStep : MacroState → VDF → VDF)
    (macroInnerStep : VDF → MacroState → MacroState)
    (L : ℕ) {f : VDF} {W : MacroState}
    (hf : kinStep W f = f) (hW : macroInnerStep f W = W) :
    gsisOuterStep kinStep macroInnerStep L (f, W) = (f, W) := by
  rw [gsis_fixedPoint_iff]
  exact ⟨hf, Function.iterate_fixed hW L⟩

/-- Exact single-step fixed-point equivalence for `L = 1`: `gsisOuterStep` fixes `(f, W)` if and
only if both `kinStep W f = f` and `macroInnerStep f W = W`. -/
theorem gsis_one_fixedPoint_iff {VDF MacroState : Type*}
    (kinStep : MacroState → VDF → VDF)
    (macroInnerStep : VDF → MacroState → MacroState)
    (f : VDF) (W : MacroState) :
    gsisOuterStep kinStep macroInnerStep 1 (f, W) = (f, W) ↔
      kinStep W f = f ∧ macroInnerStep f W = W := by
  simpa using gsis_fixedPoint_iff kinStep macroInnerStep 1 f W

/-- Conventional iterative scheme (CIS-DG) update (`Section 4.4`): evaluates collision parameters
directly from the moments of `f` without solving the macroscopic synthetic equations. -/
def cisStep {VDF MacroState : Type*} (moments : VDF → MacroState)
    (kinStep : MacroState → VDF → VDF) (f : VDF) : VDF :=
  kinStep (moments f) f

theorem cisStep_def {VDF MacroState : Type*} (moments : VDF → MacroState)
    (kinStep : MacroState → VDF → VDF) (f : VDF) :
    cisStep moments kinStep f = kinStep (moments f) f :=
  rfl

/-- CIS-DG single-step reduction (`Section 4.4`): omitting the macroscopic step (`L = 0`) with
synthetic state initialized to `moments f` advances `f` by `cisStep moments kinStep f` while
leaving `moments f` unchanged. -/
theorem gsis_cis_reduction_zero {VDF MacroState : Type*} (moments : VDF → MacroState)
    (kinStep : MacroState → VDF → VDF)
    (macroInnerStep : VDF → MacroState → MacroState) (f : VDF) :
    gsisOuterStep kinStep macroInnerStep 0 (f, moments f) =
      (cisStep moments kinStep f, moments f) := by
  rw [gsisOuterStep_def, cisStep_def, Function.iterate_zero_apply]

/-- Multi-step CIS-DG trajectory reduction (`Section 4.4`): setting the inner update to reset the
macroscopic state to `moments fNext` with `L + 1` inner steps reproduces the iterated CIS-DG
trajectory `(cisStep moments kinStep)^[k] f₀` for every outer iteration `k`. -/
theorem gsis_cis_iterate_reduction {VDF MacroState : Type*} (moments : VDF → MacroState)
    (kinStep : MacroState → VDF → VDF) (L k : ℕ) (f₀ : VDF) :
    (gsisOuterStep kinStep (fun fNext _ ↦ moments fNext) (L + 1))^[k] (f₀, moments f₀) =
      ((cisStep moments kinStep)^[k] f₀, moments ((cisStep moments kinStep)^[k] f₀)) := by
  induction k generalizing f₀ with
  | zero => rfl
  | succ k ih =>
    have hStep :
        gsisOuterStep kinStep (fun fNext _ ↦ moments fNext) (L + 1) (f₀, moments f₀) =
          (cisStep moments kinStep f₀, moments (cisStep moments kinStep f₀)) := by
      simp [gsisOuterStep_def, cisStep_def, Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply, hStep, ih, Function.iterate_succ_apply]

/-- Reference NS-DG reduction (`Section 4.4`): omitting kinetic volume HoTs, face HoTs, and
boundary flux corrections (`FKin = FMaxWf`) reduces the GSIS-DG inner update to the reference
mixture NS-DG solver `macroNewtonStep (B W) (RRef W) W`. -/
theorem gsis_ns_reduction {VDF : Type*} {Ne Np Nq Kf Nfq d : ℕ}
    (kinStep : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) → VDF → VDF)
    (B : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      Matrix (Fin 2 × Fin Ne × Fin Np × Fin (d + 2))
        (Fin 2 × Fin Ne × Fin Np × Fin (d + 2)) ℝ)
    (RRef : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ))
    (ωVol : Fin Ne → Fin Nq → ℝ)
    (gradℓ : Fin Ne → Fin Np → Fin Nq → Fin d → ℝ)
    (ωFace : Fin Ne → Fin Kf → Fin Nfq → ℝ)
    (ℓFace : Fin Ne → Fin Kf → Fin Np → Fin Nfq → ℝ)
    (FMaxWf : VDF → Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ)
    (L : ℕ) (state : VDF × (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ)) :
    gsisOuterStep kinStep
        (fun fNext W ↦ macroNewtonStep (B W)
          (macroSyntheticResidual RRef ωVol gradℓ ωFace ℓFace 0 0 (FMaxWf fNext) (FMaxWf fNext) W)
          W)
        L state =
      gsisOuterStep kinStep (fun _ W ↦ macroNewtonStep (B W) (RRef W) W) L state := by
  rw [gsisOuterStep_def, gsisOuterStep_def]
  congr 1
  have hInner :
      (fun W ↦ macroNewtonStep (B W)
        (macroSyntheticResidual RRef ωVol gradℓ ωFace ℓFace 0 0
          (FMaxWf (kinStep state.2 state.1)) (FMaxWf (kinStep state.2 state.1)) W) W) =
      (fun W ↦ macroNewtonStep (B W) (RRef W) W) := by
    ext W i
    rw [macroSyntheticResidual_ns_reduction]
  rw [hInner]

/-- Fixed-point consistency of the coupled GSIS-DG outer step (`L = 1`) using `kineticLUGSStep`
for the kinetic sweep and `macroNewtonStep` with `macroSyntheticResidual` for the macroscopic
synthetic equation: under invertible diagonal kinetic blocks and invertible macroscopic block
matrix, `(f, W)` is a fixed point iff both the kinetic and macroscopic residuals vanish. -/
theorem gsis_dg_fixedPoint_consistency {Ne Np Nq Kf Nfq d M : ℕ}
    (A : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      Fin Ne → Fin Ne → Matrix (Fin Np) (Fin Np) ℝ)
    (hDiag : ∀ W i, IsUnit (A W i i).det)
    (Rk : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      (Fin 2 × Fin M → Fin Ne → Fin Np → ℝ) →
      Fin 2 × Fin M → Fin Ne → Fin Np → ℝ)
    (B : (Fin 2 × Fin M → Fin Ne → Fin Np → ℝ) →
      (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      Matrix (Fin 2 × Fin Ne × Fin Np × Fin (d + 2))
        (Fin 2 × Fin Ne × Fin Np × Fin (d + 2)) ℝ)
    (hB : ∀ f W, IsUnit (B f W).det)
    (RRef : (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) →
      (Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ))
    (ωVol : Fin Ne → Fin Nq → ℝ)
    (gradℓ : Fin Ne → Fin Np → Fin Nq → Fin d → ℝ)
    (ωFace : Fin Ne → Fin Kf → Fin Nfq → ℝ)
    (ℓFace : Fin Ne → Fin Kf → Fin Np → Fin Nfq → ℝ)
    (FHoT : (Fin 2 × Fin M → Fin Ne → Fin Np → ℝ) →
      Fin 2 → Fin Ne → Fin Nq → Fin d → Fin (d + 2) → ℝ)
    (faceHoT FKin FMaxWf : (Fin 2 × Fin M → Fin Ne → Fin Np → ℝ) →
      Fin 2 → Fin Ne → Fin Kf → Fin Nfq → Fin (d + 2) → ℝ)
    (f : Fin 2 × Fin M → Fin Ne → Fin Np → ℝ)
    (W : Fin 2 × Fin Ne × Fin Np × Fin (d + 2) → ℝ) :
    gsisOuterStep
        (fun W' f' sm ↦ kineticLUGSStep (A W') (Rk W' f' sm) (f' sm))
        (fun f' W' ↦ macroNewtonStep (B f' W')
          (macroSyntheticResidual RRef ωVol gradℓ ωFace ℓFace
            (FHoT f') (faceHoT f') (FKin f') (FMaxWf f') W') W')
        1 (f, W) = (f, W) ↔
      (∀ sm, Rk W f sm = 0) ∧
        macroSyntheticResidual RRef ωVol gradℓ ωFace ℓFace
          (FHoT f) (faceHoT f) (FKin f) (FMaxWf f) W = 0 := by
  rw [gsis_one_fixedPoint_iff]
  constructor
  · rintro ⟨hf, hW⟩
    refine ⟨fun sm ↦ ?_, ?_⟩
    · have hsm := congr_fun hf sm
      exact (kineticLUGSStep_eq_self_iff (A W) (hDiag W) (Rk W f sm) (f sm)).mp hsm
    · exact (macroNewtonStep_eq_self_iff (hB f W) _ W).mp hW
  · rintro ⟨hRk, hRns⟩
    refine ⟨?_, ?_⟩
    · ext sm i a
      have hsm : kineticLUGSStep (A W) (Rk W f sm) (f sm) = f sm :=
        (kineticLUGSStep_eq_self_iff (A W) (hDiag W) (Rk W f sm) (f sm)).mpr (hRk sm)
      rw [hsm]
    · exact (macroNewtonStep_eq_self_iff (hB f W) _ W).mpr hRns

end DGAlgorithmAndCoupling

section BoundaryAndAlgorithmWitness

/-- Concrete non-vacuity witness on a 2-velocity discrete grid (`ξ₀ = (-1, 0, 0)`,
`ξ₁ = (1, 0, 0)`) with stationary diffuse wall normal `n = (1, 0, 0)` and positive Maxwellian
wall distribution: verifies strict positivity of `diffuseWallReflectedDensity`, exact discrete zero
net normal mass flux, exact diffuse-wall `correctedBoundaryFlux` zero mass flux, consistency at
`W^* = W^f`, invertibility of `macroSystemMatrix`, and fixed-point consistency of `gsisOuterStep`.
-/
theorem twoVelocityBoundaryGSIS_witness :
    let ξV : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[-1, 0, 0], !₂[1, 0, 0]]
    let w : Fin 2 → ℝ := ![1, 1]
    let uW : EuclideanSpace ℝ (Fin 3) := 0
    let n : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let fMinus : Fin 2 → ℝ := ![1 / 2, 2]
    let eqDist : Fin 2 → ℝ := fun m ↦
      (1 / (2 * Real.pi * 1)) ^ (3 / 2 : ℝ) * Real.exp (-(1 * ‖ξV m - uW‖ ^ 2) / (2 * 1))
    let fWall := diffuseWallVDF w ξV uW n fMinus eqDist
    let FKin := kineticBoundaryFlux 1 (by decide) w ξV uW n fWall
    let FMax : (Fin 2 × Fin 1 × Fin 1 × Fin 3 → ℝ) → Fin 3 → ℝ := fun W ↦
      diffuseWallMaxwellianFlux 1 (by decide) w ξV uW n
        (fun m ↦ W (0, 0, 0, 0) * eqDist m) eqDist
    let WStar : Fin 2 × Fin 1 × Fin 1 × Fin 3 → ℝ := fun _ ↦ 2
    let fStar : Fin 2 × Fin 2 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 2
    let A : (Fin 2 × Fin 1 × Fin 1 × Fin 3 → ℝ) →
        Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ _ _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Rk : (Fin 2 × Fin 1 × Fin 1 × Fin 3 → ℝ) →
        (Fin 2 × Fin 2 → Fin 1 → Fin 1 → ℝ) →
        Fin 2 × Fin 2 → Fin 1 → Fin 1 → ℝ :=
      fun W f sm i a ↦ W (sm.1, i, a, 0) - f sm i a
    let B : Matrix (Fin 2 × Fin 1 × Fin 1 × Fin 3) (Fin 2 × Fin 1 × Fin 1 × Fin 3) ℝ :=
      macroSystemMatrix (fun _ ↦ 1) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
    let RRef : (Fin 2 × Fin 1 × Fin 1 × Fin 3 → ℝ) →
        (Fin 2 × Fin 1 × Fin 1 × Fin 3 → ℝ) :=
      fun W p ↦ W p - 2
    0 < diffuseWallReflectedDensity w ξV uW n fMinus eqDist ∧
      (∑ m : Fin 2, w m * boundaryNormalRelVel (ξV m) uW n * fWall m) = 0 ∧
      correctedBoundaryFlux (FMax WStar) FKin (FMax WStar) = FKin ∧
      correctedBoundaryFlux (FMax WStar) FKin (FMax (fun _ ↦ 3)) 0 = 0 ∧
      IsUnit B.det ∧
      gsisOuterStep
        (fun W' f' sm ↦ kineticLUGSStep (A W') (Rk W' f' sm) (f' sm))
        (fun _ W' ↦ macroNewtonStep B (RRef W') W')
        1 (fStar, WStar) = (fStar, WStar) := by
  intro ξV w uW n fMinus eqDist fWall FKin FMax WStar fStar A Rk B RRef
  have hξ0 : boundaryNormalRelVel (ξV 0) uW n = -1 := by
    rw [boundaryNormalRelVel_def, sub_zero, PiLp.inner_apply, Fin.sum_univ_three]
    simp [ξV, n]
  have hξ1 : boundaryNormalRelVel (ξV 1) uW n = 1 := by
    rw [boundaryNormalRelVel_def, sub_zero, PiLp.inner_apply, Fin.sum_univ_three]
    simp [ξV, n]
  have hw : ∀ m : Fin 2, 0 ≤ w m := fun m ↦ by fin_cases m <;> norm_num [w]
  have hf : ∀ m : Fin 2, 0 ≤ fMinus m := fun m ↦ by fin_cases m <;> norm_num [fMinus]
  have hEqPos : ∀ m : Fin 2, 0 < eqDist m := fun m ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hRhoPos : 0 < diffuseWallReflectedDensity w ξV uW n fMinus eqDist :=
    diffuseWallReflectedDensity_maxwellian_pos ξV uW n one_pos one_pos hw hf
      ⟨0, by norm_num [w], by rw [hξ0]; norm_num⟩
      ⟨1, by norm_num [w], by rw [hξ1]; norm_num, by norm_num [fMinus]⟩
  have hDenomNe :
      (∑ m ∈ Finset.univ.filter (fun m ↦ boundaryNormalRelVel (ξV m) uW n < 0),
        w m * boundaryNormalRelVel (ξV m) uW n * eqDist m) ≠ 0 :=
    (sum_incoming_eqDist_neg ξV uW n hw (fun m ↦ (hEqPos m).le)
      ⟨0, by norm_num [w], by rw [hξ0]; norm_num, hEqPos 0⟩).ne
  have hFluxZero :
      (∑ m : Fin 2, w m * boundaryNormalRelVel (ξV m) uW n * fWall m) = 0 :=
    sum_normalMassFlux_diffuseWallVDF_eq_zero w ξV uW n fMinus eqDist hDenomNe
  have hCorrId : correctedBoundaryFlux (FMax WStar) FKin (FMax WStar) = FKin :=
    correctedBoundaryFlux_eq_kinetic_of_state_eq FMax rfl FKin
  have hCorrMass :
      correctedBoundaryFlux (FMax WStar) FKin (FMax (fun _ ↦ 3)) 0 = 0 :=
    correctedBoundaryFlux_diffuseWallMaxwellian_mass_eq_zero (by decide) w ξV uW n fMinus
      (fun m ↦ WStar (0, 0, 0, 0) * eqDist m)
      (fun m ↦ (3 : ℝ) * eqDist m) eqDist hDenomNe
  have hMUnit : ∀ i : Fin 1, IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ).det) := fun _ ↦ by
    rw [Matrix.det_one]
    exact isUnit_one
  have hBUnit : IsUnit B.det :=
    isUnit_det_macroSystemMatrix_zero (fun _ ↦ one_pos) hMUnit
  have hDiagA : ∀ W' i, IsUnit (A W' i i).det := fun W' i ↦ by
    have hMat : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.diagonal (fun _ ↦ (2 : ℝ)) := by
      ext x y
      fin_cases x
      fin_cases y
      simp
    rw [show A W' i i = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl, hMat,
      Matrix.det_diagonal]
    norm_num
  have hRkZero : ∀ sm, Rk WStar fStar sm = 0 := fun sm ↦ by
    ext i a
    simp [Rk, WStar, fStar]
  have hRRefZero : RRef WStar = 0 := by
    ext p
    simp [RRef, WStar]
  have hStep :
      gsisOuterStep
        (fun W' f' sm ↦ kineticLUGSStep (A W') (Rk W' f' sm) (f' sm))
        (fun _ W' ↦ macroNewtonStep B (RRef W') W')
        1 (fStar, WStar) = (fStar, WStar) := by
    refine gsis_fixed_of_step_fixed _ _ 1 ?_ ?_
    · ext sm i a
      have hsm : kineticLUGSStep (A WStar) (Rk WStar fStar sm) (fStar sm) = fStar sm :=
        (kineticLUGSStep_eq_self_iff (A WStar) (hDiagA WStar)
          (Rk WStar fStar sm) (fStar sm)).mpr (hRkZero sm)
      rw [hsm]
    · exact (macroNewtonStep_eq_self_iff hBUnit (RRef WStar) WStar).mpr hRRefZero
  exact ⟨hRhoPos, hFluxZero, hCorrId, hCorrMass, hBUnit, hStep⟩

end BoundaryAndAlgorithmWitness

end

end

end Papers.arxiv_2610_04880
