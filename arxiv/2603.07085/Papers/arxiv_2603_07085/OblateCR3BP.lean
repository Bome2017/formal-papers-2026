module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Pozzi, Mauro Pontani, Alessandro
   Beolchi, Hadi Susanto, Elena Fantino, "Low-Energy and Low-Thrust Exploration Tour of
   Saturnian Moons with Full Lunar Surface Coverage", arXiv:2603.07085,
   https://arxiv.org/abs/2603.07085, DOI: https://doi.org/10.1016/j.actaastro.2026.03.002.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.OblateCircular
public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.Equilibria
public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.PoincareSymmetry
public import Papers.arxiv_2603_07085.ReferenceFrames

/-!
# $J_2$-Perturbed CR3BP Dynamics, Equilibria, Poincaré Sections, and Saturn–ILM Parameters

This module formalizes the $J_2$-perturbed Circular Restricted Three-Body Problem (CR3BP)
dynamics, Poincaré section geometry, transfer symmetries, and Saturn–Inner Large Moon (ILM)
physical parameters from Sections 2.2 and 4.1 (and Tables 1 and 3) of Pozzi, Pontani, Beolchi,
Susanto, and Fantino, *Low-Energy and Low-Thrust Exploration Tour of Saturnian Moons with Full
Lunar Surface Coverage* (`arXiv:2603.07085`), proved under standard Lean axioms:

1. **Dimensional and normalized $J_2$-CR3BP dynamics (Section 2.2, Eqs. (3)–(11))**:
   exact algebraic forms of the dimensional and normalized gravitational potentials (`eq:potential`,
   `potentialJ2scFINAL`), dimensional and normalized perturbed mean motions (`meanmotionOblate`,
   `meanmotionJ2`), nondimensionalization scaling and converse uniqueness of
   $A_i = J_2^i R_i^2 / d^2$ (pinpointing the inline $1/d$ typographical omission in Section 2.2),
   radial and vertical oblateness force coefficients $C_i, \tilde{C}_i$ (`eq:C_i`, `eq:Ctilde_i`),
   synodic component and gradient equations of motion (`eqMotJ2synNEW`), the paper's effective
   potential $\Omega$ (`OmegaPotential`), Jacobi integral $C_J$ conservation, Hill zero-velocity
   regions, and existence/uniqueness/ordering of the five Lagrange equilibria $L_1, \dots, L_5$.
2. **Science-orbit Poincaré sections, safety tolerances, connection types A–F, and
   $xz$-symmetry (Section 4.1, Fig. 6)**:
   the half-plane and plane sections $\Sigma_1^{\mathrm{paper}} = \{y = 0, x < \mu - 1\}$,
   $\Sigma_2^{\mathrm{paper}} = \{x = \mu - 1\}$, and
   $\Sigma_3^{\mathrm{paper}} = \{y = 0, x > \mu - 1\}$ matching Fig. 6 (`fig:PsectionPic`),
   proof that the collinear equilibrium points satisfy
   $L_2 \in \Sigma_1^{\mathrm{paper}} \setminus \Sigma_3^{\mathrm{paper}}$ and
   $L_1, L_3 \in \Sigma_3^{\mathrm{paper}} \setminus \Sigma_1^{\mathrm{paper}}$ while
   moon-encircling $L_1$-to-$L_1$ connections (Types C and E) cross the far-side section
   $\Sigma_1^{\mathrm{paper}}$ ($x < \mu - 1$) and $L_2$-to-$L_2$ connections (Types D and F)
   cross the near-side section $\Sigma_3^{\mathrm{paper}}$ ($x > \mu - 1$) as in Section 4.1
   (lines 600–602), minimum lunar safety distance $r_2 \ge R_{\mathrm{moon}} + 20\,\mathrm{km}$,
   state-error connection tolerances $\Delta r \le 1\,\mathrm{km}$ and
   $\Delta v \le 1\,\mathrm{m/s}$, non-vacuous orbit-connection predicates
   (`IsOrbitAsymptoticConnection`, `IsOrbitHomoclinicConnection`), the six heteroclinic and
   homoclinic connection types A–F, and the $xz$-plane time-reversal bijection to inverse
   transfers.
3. **Concrete Saturn–ILM system parameters (Tables 1 and 3)**:
   physical constants for Saturn and its five Inner Large Moons (Mimas, Enceladus, Tethys, Dione,
   Rhea), verifying $0 < \mu < 1/2$, $A_1, A_2 > 0$, $n > 1$, the collinear equilibrium ordering
   $x_{L_2} < \mu - 1 < x_{L_1} < \mu < x_{L_3}$ across all five systems, and a concrete
   Saturn–Enceladus non-vacuity witness.

## Main declarations

- Section 2.2 dynamics and equilibria:
  `Papers.arxiv_2603_07085.dimJ2Potential_eq_paper`,
  `Papers.arxiv_2603_07085.dimMeanMotion_eq_paper`,
  `Papers.arxiv_2603_07085.nondim_scaling_and_oblateness_uniqueness`,
  `Papers.arxiv_2603_07085.gravPotential_eq_paper`,
  `Papers.arxiv_2603_07085.radialForceCoeff_eq_paper`,
  `Papers.arxiv_2603_07085.verticalForceCoeff_eq_paper`,
  `Papers.arxiv_2603_07085.synodic_eom_components_iff`,
  `Papers.arxiv_2603_07085.paperOmegaPotential`,
  `Papers.arxiv_2603_07085.paperOmegaPotential_sub_effPotential`,
  `Papers.arxiv_2603_07085.synodic_eom_gradient_iff`,
  `Papers.arxiv_2603_07085.jacobiIntegral_conservation_and_hillRegion`,
  `Papers.arxiv_2603_07085.five_lagrange_equilibria_existence_ordering`.
- Section 4.1 Poincaré sections, tolerances, connection types A–F, and $xz$-symmetry:
  `Papers.arxiv_2603_07085.paperSection₁`, `Papers.arxiv_2603_07085.paperSection₂`,
  `Papers.arxiv_2603_07085.paperSection₃`,
  `Papers.arxiv_2603_07085.paperSections_disjoint_and_partition`,
  `Papers.arxiv_2603_07085.collinear_equilibria_mem_paperSections`,
  `Papers.arxiv_2603_07085.xzSymmetry_paperSections`,
  `Papers.arxiv_2603_07085.IsLunarSafe`, `Papers.arxiv_2603_07085.IsWithinSectionTolerance`,
  `Papers.arxiv_2603_07085.IsOrbitAsymptoticConnection`,
  `Papers.arxiv_2603_07085.IsOrbitHomoclinicConnection`,
  `Papers.arxiv_2603_07085.isOrbitAsymptoticConnection_iff_infEdist`,
  `Papers.arxiv_2603_07085.not_isOrbitAsymptoticConnection_empty_left`,
  `Papers.arxiv_2603_07085.not_isOrbitAsymptoticConnection_empty_right`,
  `Papers.arxiv_2603_07085.not_isOrbitHomoclinicConnection_empty`,
  `Papers.arxiv_2603_07085.isOrbitAsymptoticConnection_xzSymmetry_neg_iff`,
  `Papers.arxiv_2603_07085.isOrbitHomoclinicConnection_xzSymmetry_neg_iff`,
  `Papers.arxiv_2603_07085.HaloBranch`, `Papers.arxiv_2603_07085.CollinearLibration`,
  `Papers.arxiv_2603_07085.ConnectionType`,
  `Papers.arxiv_2603_07085.ConnectionType.targetSection`,
  `Papers.arxiv_2603_07085.ConnectionType.targetSection_eq`,
  `Papers.arxiv_2603_07085.inverse_transfer_symmetry_bijection`.
- Tables 1 and 3 Saturn–ILM parameters and witness:
  `Papers.arxiv_2603_07085.saturnJ2`, `Papers.arxiv_2603_07085.SaturnILM`,
  `Papers.arxiv_2603_07085.SaturnILM.table3MassRatio`,
  `Papers.arxiv_2603_07085.SaturnILM.table3XL1`,
  `Papers.arxiv_2603_07085.SaturnILM.table3XL2`,
  `Papers.arxiv_2603_07085.saturnILM_cr3bp_bounds`,
  `Papers.arxiv_2603_07085.saturnEnceladus_poincare_connection_witness`.
-/

public section

namespace Papers.arxiv_2603_07085

open PaperLib.Dynamics Filter InnerProductSpace Set Topology

/-! ### 1. Dimensional and normalized $J_2$-CR3BP dynamics (Section 2.2, Eqs. (3)–(11)) -/

section OblateCR3BPDynamics

/-- Algebraic equivalence between `Dynamics.dimJ2Potential` and the dimensional $J_2$-perturbed
gravitational potential in Eq. (3) (`eq:potential`) away from the two primaries. -/
theorem dimJ2Potential_eq_paper (G m₁ m₂ d R₁ R₂ J₂₁ J₂₂ : ℝ)
    {R : EuclideanSpace ℝ (Fin 3)}
    (hr₁ : ‖R - d • primaryOne (m₂ / (m₁ + m₂))‖ ≠ 0)
    (hr₂ : ‖R - d • primaryTwo (m₂ / (m₁ + m₂))‖ ≠ 0) :
    let μ := m₂ / (m₁ + m₂)
    let r₁ := ‖R - d • primaryOne μ‖
    let r₂ := ‖R - d • primaryTwo μ‖
    dimJ2Potential G m₁ m₂ d R₁ R₂ J₂₁ J₂₂ R =
      (G * m₁ / r₁) * (1 - (J₂₁ / 2) * (R₁ / r₁) ^ 2 * (3 * (R 2 / r₁) ^ 2 - 1)) +
        (G * m₂ / r₂) * (1 - (J₂₂ / 2) * (R₂ / r₂) ^ 2 * (3 * (R 2 / r₂) ^ 2 - 1)) := by
  intro μ r₁ r₂
  rw [dimJ2Potential_def]
  dsimp only [μ, r₁, r₂] at hr₁ hr₂ ⊢
  field_simp [hr₁, hr₂]
  ring

/-- Algebraic equivalence between `Dynamics.dimMeanMotion` and the dimensional oblate mean motion
in Eq. (4) (`meanmotionOblate`). -/
theorem dimMeanMotion_eq_paper (G m₁ m₂ d R₁ R₂ J₂₁ J₂₂ : ℝ) :
    dimMeanMotion G m₁ m₂ d R₁ R₂ J₂₁ J₂₂ =
      Real.sqrt ((G * (m₁ + m₂) / d ^ 3) *
        (1 + (3 / 2 : ℝ) * ((J₂₁ * R₁ ^ 2 + J₂₂ * R₂ ^ 2) / d ^ 2))) := by
  rw [dimMeanMotion_def, oblatenessParam_def, oblatenessParam_def]
  congr 3
  ring

/-- Nondimensionalization scaling of Eqs. (3)–(6) and converse uniqueness of the oblateness
parameters $A_i = J_2^i R_i^2 / d^2$: any $(A_1, A_2)$ satisfying the potential scaling law
$U_{\mathrm{dim}}(d\mathbf{r}) = \frac{d^2}{T_*^2}\tilde{U}(\mathbf{r})$ on $\mathcal{D}_\mu$
must equal $J_2^i R_i^2 / d^2$ (distinguishing the exact scaling from the inline $J_2^i R_i^2 / d$
typographical expression in Section 2.2). -/
theorem nondim_scaling_and_oblateness_uniqueness {G m₁ m₂ d : ℝ} (hG : 0 < G) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hd : 0 < d) (R₁ R₂ J₂₁ J₂₂ : ℝ) :
    let Tstar := Real.sqrt (d ^ 3 / (G * (m₁ + m₂)))
    let μ := m₂ / (m₁ + m₂)
    let A₁ := oblatenessParam J₂₁ R₁ d
    let A₂ := oblatenessParam J₂₂ R₂ d
    Tstar * dimMeanMotion G m₁ m₂ d R₁ R₂ J₂₁ J₂₂ = oblateMeanMotion A₁ A₂ ∧
      (∀ r : EuclideanSpace ℝ (Fin 3),
        dimJ2Potential G m₁ m₂ d R₁ R₂ J₂₁ J₂₂ (d • r) =
          (d ^ 2 / Tstar ^ 2) * gravPotential μ A₁ A₂ r) ∧
      (∀ B₁ B₂ : ℝ,
        (∀ r ∈ collisionFreeDomain μ,
          dimJ2Potential G m₁ m₂ d R₁ R₂ J₂₁ J₂₂ (d • r) =
            (d ^ 2 / Tstar ^ 2) * gravPotential μ B₁ B₂ r) →
          B₁ = A₁ ∧ B₂ = A₂) := by
  intro Tstar μ A₁ A₂
  refine ⟨(dimMeanMotion_mul_timeUnit hG hm₁ hm₂ hd R₁ R₂ J₂₁ J₂₂).1,
    fun r ↦ dimJ2Potential_smul hG hm₁ hm₂ hd R₁ R₂ J₂₁ J₂₂ r,
    fun B₁ B₂ hscale ↦ oblatenessParam_eq_of_dimJ2Potential_smul hG hm₁ hm₂ hd R₁ R₂ J₂₁ J₂₂
      B₁ B₂ hscale⟩

/-- Normalized $J_2$-perturbed gravitational potential $\tilde{U}$ in Eq. (5) (`potentialJ2scFINAL`)
on $\mathcal{D}_\mu$. -/
theorem gravPotential_eq_paper (μ A₁ A₂ : ℝ) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ collisionFreeDomain μ) :
    let r₁ := ‖r - primaryOne μ‖
    let r₂ := ‖r - primaryTwo μ‖
    gravPotential μ A₁ A₂ r =
      ((1 - μ) / r₁) * (1 - (A₁ / (2 * r₁ ^ 2)) * (3 * (r 2 / r₁) ^ 2 - 1)) +
        (μ / r₂) * (1 - (A₂ / (2 * r₂ ^ 2)) * (3 * (r 2 / r₂) ^ 2 - 1)) := by
  intro r₁ r₂
  have hr₁ : r₁ ≠ 0 := (norm_sub_primaryOne_pos hr).ne'
  have hr₂ : r₂ ≠ 0 := (norm_sub_primaryTwo_pos hr).ne'
  rw [gravPotential_def, singleOblateTerm_def, singleOblateTerm_def]
  change ((1 - μ) * (1 / r₁ + A₁ / (2 * r₁ ^ 3) * (1 - 3 * r 2 ^ 2 / r₁ ^ 2)) +
      μ * (1 / r₂ + A₂ / (2 * r₂ ^ 3) * (1 - 3 * r 2 ^ 2 / r₂ ^ 2))) =
    (1 - μ) / r₁ * (1 - A₁ / (2 * r₁ ^ 2) * (3 * (r 2 / r₁) ^ 2 - 1)) +
      μ / r₂ * (1 - A₂ / (2 * r₂ ^ 2) * (3 * (r 2 / r₂) ^ 2 - 1))
  clear_value r₁ r₂
  field_simp [hr₁, hr₂]
  ring

/-- Identification of `Dynamics.radialForceCoeff` with $C_i / r_i^3$ in Eq. (8) (`eq:C_i`). -/
theorem radialForceCoeff_eq_paper (A : ℝ) {p r : EuclideanSpace ℝ (Fin 3)} (hrp : r ≠ p) :
    let d := ‖r - p‖
    let C := 1 - (3 * A / (2 * d ^ 2)) * (5 * (r 2 / d) ^ 2 - 1)
    radialForceCoeff A p r = C / d ^ 3 := by
  intro d C
  have hd : d ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hrp)).ne'
  rw [radialForceCoeff_def]
  change 1 / d ^ 3 + 3 * A / (2 * d ^ 5) * (1 - 5 * r 2 ^ 2 / d ^ 2) =
    (1 - 3 * A / (2 * d ^ 2) * (5 * (r 2 / d) ^ 2 - 1)) / d ^ 3
  clear_value d
  field_simp [hd]
  ring

/-- Identification of `Dynamics.verticalForceCoeff` with $\tilde{C}_i / r_i^3$ in Eq. (9)
(`eq:Ctilde_i`). -/
theorem verticalForceCoeff_eq_paper (A : ℝ) {p r : EuclideanSpace ℝ (Fin 3)} (hrp : r ≠ p) :
    let d := ‖r - p‖
    let C := 1 - (3 * A / (2 * d ^ 2)) * (5 * (r 2 / d) ^ 2 - 1)
    let Ctilde := C + 3 * A / d ^ 2
    verticalForceCoeff A p r = Ctilde / d ^ 3 := by
  intro d C Ctilde
  have hd : d ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hrp)).ne'
  have hrad := radialForceCoeff_eq_paper A hrp
  dsimp only at hrad
  rw [verticalForceCoeff_def, hrad]
  change (1 - 3 * A / (2 * d ^ 2) * (5 * (r 2 / d) ^ 2 - 1)) / d ^ 3 + 3 * A / d ^ 5 =
    (1 - 3 * A / (2 * d ^ 2) * (5 * (r 2 / d) ^ 2 - 1) + 3 * A / d ^ 2) / d ^ 3
  clear_value d
  field_simp [hd]

/-- Equivalence between the autonomous CR3BP phase-space ODE $(\dot{\mathbf{r}}, \dot{\mathbf{v}})
= X(\mathbf{r}, \mathbf{v})$ and the explicit synodic component equations of motion in Eq. (7)
in terms of $C_1, C_2, \tilde{C}_1, \tilde{C}_2$ on $\mathcal{D}_\mu$. -/
theorem synodic_eom_components_iff {μ A₁ A₂ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {t : ℝ}
    (hr : r t ∈ collisionFreeDomain μ) :
    let n := oblateMeanMotion A₁ A₂
    let d₁ := ‖r t - primaryOne μ‖
    let d₂ := ‖r t - primaryTwo μ‖
    let C₁ := 1 - (3 * A₁ / (2 * d₁ ^ 2)) * (5 * (r t 2 / d₁) ^ 2 - 1)
    let C₂ := 1 - (3 * A₂ / (2 * d₂ ^ 2)) * (5 * (r t 2 / d₂) ^ 2 - 1)
    let Ctilde₁ := C₁ + 3 * A₁ / d₁ ^ 2
    let Ctilde₂ := C₂ + 3 * A₂ / d₂ ^ 2
    HasDerivWithinAt (fun s ↦ (r s, v s)) (cr3bpField μ A₁ A₂ (r t, v t)) I t ↔
      HasDerivWithinAt (fun s ↦ r s 0) (v t 0) I t ∧
      HasDerivWithinAt (fun s ↦ r s 1) (v t 1) I t ∧
      HasDerivWithinAt (fun s ↦ r s 2) (v t 2) I t ∧
      HasDerivWithinAt (fun s ↦ v s 0)
        (2 * n * v t 1 + n ^ 2 * r t 0 - (1 - μ) * ((r t 0 - μ) / d₁ ^ 3) * C₁ -
          μ * ((r t 0 + 1 - μ) / d₂ ^ 3) * C₂) I t ∧
      HasDerivWithinAt (fun s ↦ v s 1)
        (-2 * n * v t 0 + r t 1 * (n ^ 2 - (1 - μ) * (C₁ / d₁ ^ 3) - μ * (C₂ / d₂ ^ 3))) I t ∧
      HasDerivWithinAt (fun s ↦ v s 2)
        (-r t 2 * ((1 - μ) * (Ctilde₁ / d₁ ^ 3) + μ * (Ctilde₂ / d₂ ^ 3))) I t := by
  intro n d₁ d₂ C₁ C₂ Ctilde₁ Ctilde₂
  obtain ⟨hr₁, hr₂⟩ := mem_collisionFreeDomain_iff.mp hr
  have hc₁ : radialForceCoeff A₁ (primaryOne μ) (r t) = C₁ / d₁ ^ 3 :=
    radialForceCoeff_eq_paper A₁ hr₁
  have hc₂ : radialForceCoeff A₂ (primaryTwo μ) (r t) = C₂ / d₂ ^ 3 :=
    radialForceCoeff_eq_paper A₂ hr₂
  have htc₁ : verticalForceCoeff A₁ (primaryOne μ) (r t) = Ctilde₁ / d₁ ^ 3 :=
    verticalForceCoeff_eq_paper A₁ hr₁
  have htc₂ : verticalForceCoeff A₂ (primaryTwo μ) (r t) = Ctilde₂ / d₂ ^ 3 :=
    verticalForceCoeff_eq_paper A₂ hr₂
  rw [hasDerivWithinAt_cr3bpField_iff_components]
  have hax : 2 * oblateMeanMotion A₁ A₂ * v t 1 + effPotentialGrad μ A₁ A₂ (r t) 0 =
      2 * n * v t 1 + n ^ 2 * r t 0 - (1 - μ) * ((r t 0 - μ) / d₁ ^ 3) * C₁ -
        μ * ((r t 0 + 1 - μ) / d₂ ^ 3) * C₂ := by
    rw [effPotentialGrad_zero, hc₁, hc₂]
    dsimp only [n]
    ring
  have hay : -2 * oblateMeanMotion A₁ A₂ * v t 0 + effPotentialGrad μ A₁ A₂ (r t) 1 =
      -2 * n * v t 0 + r t 1 * (n ^ 2 - (1 - μ) * (C₁ / d₁ ^ 3) - μ * (C₂ / d₂ ^ 3)) := by
    rw [effPotentialGrad_one, hc₁, hc₂]
    dsimp only [n]
    ring
  have haz : effPotentialGrad μ A₁ A₂ (r t) 2 =
      -r t 2 * ((1 - μ) * (Ctilde₁ / d₁ ^ 3) + μ * (Ctilde₂ / d₂ ^ 3)) := by
    rw [effPotentialGrad_two, htc₁, htc₂]
    ring
  rw [hax, hay, haz]

/-- Effective potential $\Omega$ in Eq. (11) (`OmegaPotential`) with the paper's constant additive
normalization $+\frac{\mu(1-\mu)}{2}$. -/
@[expose]
noncomputable def paperOmegaPotential (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  gravPotential μ A₁ A₂ r +
    (oblateMeanMotion A₁ A₂ ^ 2 / 2) *
      ((1 - μ) * ‖r - primaryOne μ‖ ^ 2 + μ * ‖r - primaryTwo μ‖ ^ 2 - r 2 ^ 2) +
    μ * (1 - μ) / 2

/-- Definitional characterization of `Papers.arxiv_2603_07085.paperOmegaPotential`. -/
theorem paperOmegaPotential_def (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    paperOmegaPotential μ A₁ A₂ r =
      gravPotential μ A₁ A₂ r +
        (oblateMeanMotion A₁ A₂ ^ 2 / 2) *
          ((1 - μ) * ‖r - primaryOne μ‖ ^ 2 + μ * ‖r - primaryTwo μ‖ ^ 2 - r 2 ^ 2) +
        μ * (1 - μ) / 2 := rfl

/-- Exact constant offset between Eq. (11) (`paperOmegaPotential`) and `Dynamics.effPotential`:
their difference is $\frac{1 + n^2}{2}\mu(1-\mu)$, independent of position $\mathbf{r}$. -/
theorem paperOmegaPotential_sub_effPotential (μ A₁ A₂ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    paperOmegaPotential μ A₁ A₂ r - effPotential μ A₁ A₂ r =
      (1 + oblateMeanMotion A₁ A₂ ^ 2) * (μ * (1 - μ)) / 2 := by
  rw [paperOmegaPotential_def, effPotential_eq_barycentric]
  ring

/-- Gradient of `paperOmegaPotential` on $\mathcal{D}_\mu$ and compact gradient form of the
synodic equations of motion in Eq. (10) (`eqMotJ2synNEW`). -/
theorem synodic_eom_gradient_iff {μ A₁ A₂ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} {t : ℝ}
    (hr : r t ∈ collisionFreeDomain μ) :
    HasGradientAt (paperOmegaPotential μ A₁ A₂) (effPotentialGrad μ A₁ A₂ (r t)) (r t) ∧
      (HasDerivWithinAt (fun s ↦ (r s, v s)) (cr3bpField μ A₁ A₂ (r t, v t)) I t ↔
        HasDerivWithinAt (fun s ↦ r s 0) (v t 0) I t ∧
        HasDerivWithinAt (fun s ↦ r s 1) (v t 1) I t ∧
        HasDerivWithinAt (fun s ↦ r s 2) (v t 2) I t ∧
        HasDerivWithinAt (fun s ↦ v s 0)
          (effPotentialGrad μ A₁ A₂ (r t) 0 + 2 * oblateMeanMotion A₁ A₂ * v t 1) I t ∧
        HasDerivWithinAt (fun s ↦ v s 1)
          (effPotentialGrad μ A₁ A₂ (r t) 1 - 2 * oblateMeanMotion A₁ A₂ * v t 0) I t ∧
        HasDerivWithinAt (fun s ↦ v s 2) (effPotentialGrad μ A₁ A₂ (r t) 2) I t) := by
  refine ⟨?_, ?_⟩
  · have hg := hasGradientAt_effPotential (A₁ := A₁) (A₂ := A₂) hr
    have hfun : (fun q ↦ effPotential μ A₁ A₂ q +
        (1 + oblateMeanMotion A₁ A₂ ^ 2) * (μ * (1 - μ)) / 2) = paperOmegaPotential μ A₁ A₂ := by
      funext q
      linarith [paperOmegaPotential_sub_effPotential μ A₁ A₂ q]
    exact hfun ▸ hg.add_const ((1 + oblateMeanMotion A₁ A₂ ^ 2) * (μ * (1 - μ)) / 2)
  · rw [hasDerivWithinAt_cr3bpField_iff_components]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have h0 : 2 * oblateMeanMotion A₁ A₂ * v t 1 + effPotentialGrad μ A₁ A₂ (r t) 0 =
        effPotentialGrad μ A₁ A₂ (r t) 0 + 2 * oblateMeanMotion A₁ A₂ * v t 1 := by ring
    have h1 : -2 * oblateMeanMotion A₁ A₂ * v t 0 + effPotentialGrad μ A₁ A₂ (r t) 1 =
        effPotentialGrad μ A₁ A₂ (r t) 1 - 2 * oblateMeanMotion A₁ A₂ * v t 0 := by ring
    rw [h0, h1]

/-- Conservation of the Jacobi integral $C_J = 2\Omega(\mathbf{r}) - \|\mathbf{v}\|^2$ along
collision-free trajectories on preconnected intervals, confinement to the Hill region
$\mathcal{H}(C_J)$, and the zero-velocity boundary characterization. -/
theorem jacobiIntegral_conservation_and_hillRegion {μ A₁ A₂ : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hI : IsPreconnected I)
    (hr : ∀ t ∈ I, r t ∈ collisionFreeDomain μ)
    (hsol : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ (r s, v s)) (cr3bpField μ A₁ A₂ (r t, v t)) I t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    jacobiConstant μ A₁ A₂ (r t₁) (v t₁) = jacobiConstant μ A₁ A₂ (r t₂) (v t₂) ∧
      r t₂ ∈ hillRegion μ A₁ A₂ (jacobiConstant μ A₁ A₂ (r t₁) (v t₁)) ∧
      (2 * effPotential μ A₁ A₂ (r t₂) = jacobiConstant μ A₁ A₂ (r t₁) (v t₁) ↔ v t₂ = 0) := by
  have hconst := jacobiConstant_eq_const_of_isPreconnected hI hr hsol ht₁ ht₂
  refine ⟨hconst, mem_hillRegion_of_jacobiConstant (hr t₂ ht₂) hconst.symm,
    two_mul_effPotential_eq_iff_vel_eq_zero hconst.symm⟩

/-- Existence, uniqueness, and spatial ordering of the five Lagrange equilibrium points
$L_1, L_2, L_3$ ($x_{L_2} < \mu - 1 < x_{L_1} < \mu < x_{L_3}$) and $L_4, L_5$ in the
$J_2$-perturbed CR3BP for all $\mu \in (0, 1)$ and $A_1, A_2 \ge 0$. -/
theorem five_lagrange_equilibria_existence_ordering {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    IsEquilibrium μ A₁ A₂ (collinearL1 μ A₁ A₂) ∧
      IsEquilibrium μ A₁ A₂ (collinearL2 μ A₁ A₂) ∧
      IsEquilibrium μ A₁ A₂ (collinearL3 μ A₁ A₂) ∧
      IsEquilibrium μ A₁ A₂ (triangularL4 μ A₁ A₂) ∧
      IsEquilibrium μ A₁ A₂ (triangularL5 μ A₁ A₂) ∧
      (collinearL2 μ A₁ A₂) 0 < (primaryTwo μ) 0 ∧
      (primaryTwo μ) 0 < (collinearL1 μ A₁ A₂) 0 ∧
      (collinearL1 μ A₁ A₂) 0 < (primaryOne μ) 0 ∧
      (primaryOne μ) 0 < (collinearL3 μ A₁ A₂) 0 := by
  obtain ⟨_, _, _, _, _, _, heq4, heq5⟩ := existsUnique_triangular_equilibria hμ₀ hμ₁ hA₁ hA₂
  exact ⟨(collinearL1_spec hμ₀ hμ₁ hA₁ hA₂).2,
    (collinearL2_spec hμ₀ hμ₁ hA₁ hA₂).2,
    (collinearL3_spec hμ₀ hμ₁ hA₁ hA₂).2,
    heq4, heq5,
    collinearL2_lt_primaryTwo hμ₀ hμ₁ hA₁ hA₂,
    primaryTwo_lt_collinearL1 hμ₀ hμ₁ hA₁ hA₂,
    collinearL1_lt_primaryOne hμ₀ hμ₁ hA₁ hA₂,
    primaryOne_lt_collinearL3 hμ₀ hμ₁ hA₁ hA₂⟩

end OblateCR3BPDynamics

/-! ### 2. Poincaré sections, tolerances, connection types A–F, and $xz$-symmetry (Section 4.1) -/

section ScienceOrbitsPoincare

/-- Paper Poincaré half-plane $\Sigma_1^{\mathrm{paper}} = \{(\mathbf{r}, \mathbf{v}) \in
\mathcal{D}_\mu \times \mathbb{R}^3 \mid y = 0 \land x < \mu - 1\}$ from Section 4.1 and
Fig. 6 (`fig:PsectionPic`). -/
@[expose]
noncomputable def paperSection₁ (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {z ∈ cr3bpSection₃ μ | z.1 0 < μ - 1}

/-- Paper Poincaré plane $\Sigma_2^{\mathrm{paper}} = \{(\mathbf{r}, \mathbf{v}) \in
\mathcal{D}_\mu \times \mathbb{R}^3 \mid x = \mu - 1\}$ passing through the moon $m_2$. -/
@[expose]
noncomputable def paperSection₂ (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  cr3bpSection₂ μ

/-- Paper Poincaré half-plane $\Sigma_3^{\mathrm{paper}} = \{(\mathbf{r}, \mathbf{v}) \in
\mathcal{D}_\mu \times \mathbb{R}^3 \mid y = 0 \land x > \mu - 1\}$ from Section 4.1 and
Fig. 6 (`fig:PsectionPic`). -/
@[expose]
noncomputable def paperSection₃ (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {z ∈ cr3bpSection₃ μ | μ - 1 < z.1 0}

private lemma paperSection₁_def (μ : ℝ) :
    paperSection₁ μ = {z ∈ cr3bpSection₃ μ | z.1 0 < μ - 1} := rfl

private lemma paperSection₃_def (μ : ℝ) :
    paperSection₃ μ = {z ∈ cr3bpSection₃ μ | μ - 1 < z.1 0} := rfl

@[simp, grind =]
theorem mem_paperSection₁_iff {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ paperSection₁ μ ↔ z.1 1 = 0 ∧ z.1 0 < μ - 1 ∧ z.1 ∈ collisionFreeDomain μ := by
  rw [paperSection₁_def, mem_ofPred_eq, mem_cr3bpSection₃_iff]
  tauto

@[simp, grind =]
theorem mem_paperSection₂_iff {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ paperSection₂ μ ↔ z.1 0 = μ - 1 ∧ z.1 ∈ collisionFreeDomain μ :=
  mem_cr3bpSection₂_iff

@[simp, grind =]
theorem mem_paperSection₃_iff {μ : ℝ}
    {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    z ∈ paperSection₃ μ ↔ z.1 1 = 0 ∧ μ - 1 < z.1 0 ∧ z.1 ∈ collisionFreeDomain μ := by
  rw [paperSection₃_def, mem_ofPred_eq, mem_cr3bpSection₃_iff]
  tauto

/-- Pairwise disjointness of the three paper Poincaré sections $\Sigma_1^{\mathrm{paper}},
\Sigma_2^{\mathrm{paper}}, \Sigma_3^{\mathrm{paper}}$ and decomposition of $\{y = 0\} \cap
(\mathcal{D}_\mu \times \mathbb{R}^3)$. -/
theorem paperSections_disjoint_and_partition (μ : ℝ) :
    Disjoint (paperSection₁ μ) (paperSection₂ μ) ∧
      Disjoint (paperSection₂ μ) (paperSection₃ μ) ∧
      Disjoint (paperSection₁ μ) (paperSection₃ μ) ∧
      paperSection₁ μ ∪ paperSection₃ μ = cr3bpSection₃ μ \ paperSection₂ μ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z h1 h2
    rw [mem_paperSection₁_iff] at h1
    rw [mem_paperSection₂_iff] at h2
    linarith
  · rw [Set.disjoint_left]
    intro z h2 h3
    rw [mem_paperSection₂_iff] at h2
    rw [mem_paperSection₃_iff] at h3
    linarith
  · rw [Set.disjoint_left]
    intro z h1 h3
    rw [mem_paperSection₁_iff] at h1
    rw [mem_paperSection₃_iff] at h3
    linarith
  · ext z
    rw [mem_union, Set.mem_sdiff, mem_paperSection₁_iff, mem_paperSection₂_iff,
      mem_paperSection₃_iff, mem_cr3bpSection₃_iff]
    constructor
    · rintro (⟨hy, hx, hd⟩ | ⟨hy, hx, hd⟩)
      · exact ⟨⟨hy, hd⟩, fun ⟨heq, _⟩ ↦ by linarith⟩
      · exact ⟨⟨hy, hd⟩, fun ⟨heq, _⟩ ↦ by linarith⟩
    · rintro ⟨⟨hy, hd⟩, hne⟩
      rcases lt_trichotomy (z.1 0) (μ - 1) with hlt | heq | hgt
      · exact Or.inl ⟨hy, hlt, hd⟩
      · exact False.elim (hne ⟨heq, hd⟩)
      · exact Or.inr ⟨hy, hgt, hd⟩

/-- Exact Poincaré-section membership of the collinear Lagrange points:
$L_2 \in \Sigma_1^{\mathrm{paper}} \setminus \Sigma_3^{\mathrm{paper}}$ and
$L_1, L_3 \in \Sigma_3^{\mathrm{paper}} \setminus \Sigma_1^{\mathrm{paper}}$, matching
Fig. 6 (`fig:PsectionPic`). In Section 4.1 (lines 600–602), moon-encircling $L_1$-to-$L_1$
connections (Types C and E) cross the far-side section $\Sigma_1^{\mathrm{paper}}$
($x < \mu - 1$) and $L_2$-to-$L_2$ connections (Types D and F) cross the near-side section
$\Sigma_3^{\mathrm{paper}}$ ($x > \mu - 1$). -/
theorem collinear_equilibria_mem_paperSections {μ A₁ A₂ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    equilState (collinearL2 μ A₁ A₂) ∈ paperSection₁ μ ∧
      equilState (collinearL2 μ A₁ A₂) ∉ paperSection₃ μ ∧
      equilState (collinearL1 μ A₁ A₂) ∈ paperSection₃ μ ∧
      equilState (collinearL1 μ A₁ A₂) ∉ paperSection₁ μ ∧
      equilState (collinearL3 μ A₁ A₂) ∈ paperSection₃ μ ∧
      equilState (collinearL3 μ A₁ A₂) ∉ paperSection₁ μ := by
  obtain ⟨hx1, heq1⟩ := collinearL1_spec hμ₀ hμ₁ hA₁ hA₂
  obtain ⟨hx2, heq2⟩ := collinearL2_spec hμ₀ hμ₁ hA₁ hA₂
  obtain ⟨hx3, heq3⟩ := collinearL3_spec hμ₀ hμ₁ hA₁ hA₂
  rw [mem_Ioo] at hx1
  rw [mem_Iio] at hx2
  rw [mem_Ioi] at hx3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_paperSection₁_iff]
    exact ⟨collinearL2_one μ A₁ A₂, hx2, heq2.1⟩
  · rw [mem_paperSection₃_iff]
    intro h
    simp only [equilState_fst] at h
    linarith [hx2, h.2.1]
  · rw [mem_paperSection₃_iff]
    exact ⟨collinearL1_one μ A₁ A₂, hx1.1, heq1.1⟩
  · rw [mem_paperSection₁_iff]
    intro h
    simp only [equilState_fst] at h
    linarith [hx1.1, h.2.1]
  · rw [mem_paperSection₃_iff]
    refine ⟨collinearL3_one μ A₁ A₂, ?_, heq3.1⟩
    change μ - 1 < (collinearL3 μ A₁ A₂) 0
    linarith
  · rw [mem_paperSection₁_iff]
    intro h
    simp only [equilState_fst] at h
    linarith [hx3, h.2.1]

/-- Invariance of all three paper Poincaré sections $\Sigma_1^{\mathrm{paper}},
\Sigma_2^{\mathrm{paper}}, \Sigma_3^{\mathrm{paper}}$ under the spatial-velocity $xz$-symmetry
involution `Dynamics.xzSymmetry`. -/
theorem xzSymmetry_paperSections (μ : ℝ) :
    xzSymmetry '' paperSection₁ μ = paperSection₁ μ ∧
      xzSymmetry '' paperSection₂ μ = paperSection₂ μ ∧
      xzSymmetry '' paperSection₃ μ = paperSection₃ μ := by
  refine ⟨?_, (xzSymmetry_cr3bpSections_and_fix μ 0 0).2.2.1, ?_⟩
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_paperSection₁_iff] at hu ⊢
      exact ⟨by simp [hu.1], by simp [hu.2.1],
        mem_collisionFreeDomain_xzSymmetryPos_iff.mpr hu.2.2⟩
    · intro hw
      rw [mem_paperSection₁_iff] at hw
      exact ⟨xzSymmetry w, mem_paperSection₁_iff.mpr ⟨by simp [hw.1], by simp [hw.2.1],
        mem_collisionFreeDomain_xzSymmetryPos_iff.mpr hw.2.2⟩, xzSymmetry_involutive w⟩
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_paperSection₃_iff] at hu ⊢
      exact ⟨by simp [hu.1], by simp [hu.2.1],
        mem_collisionFreeDomain_xzSymmetryPos_iff.mpr hu.2.2⟩
    · intro hw
      rw [mem_paperSection₃_iff] at hw
      exact ⟨xzSymmetry w, mem_paperSection₃_iff.mpr ⟨by simp [hw.1], by simp [hw.2.1],
        mem_collisionFreeDomain_xzSymmetryPos_iff.mpr hw.2.2⟩, xzSymmetry_involutive w⟩

/-- Minimum safety altitude margin of $20\,\mathrm{km}$ above the lunar surface from Section 4.1. -/
@[expose]
def lunarSafetyMarginKm : ℝ := 20

/-- Maximum position mismatch tolerance of $1\,\mathrm{km}$ at a Poincaré section from Section 4.1.
-/
@[expose]
def sectionPosToleranceKm : ℝ := 1

/-- Maximum velocity mismatch tolerance of $1\,\mathrm{m/s}$ at a Poincaré section from
Section 4.1. -/
@[expose]
def sectionVelToleranceMs : ℝ := 1

/-- Minimum lunar safety distance predicate $d_{\mathrm{km}} \|\mathbf{r} - \mathbf{r}_2\| \ge
R_{\mathrm{moon,km}} + 20\,\mathrm{km}$ in normalized synodic coordinates. -/
@[expose]
def IsLunarSafe (μ moonRadiusKm distUnitKm : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Prop :=
  moonRadiusKm + lunarSafetyMarginKm ≤ distUnitKm * ‖r - primaryTwo μ‖

lemma isLunarSafe_def (μ moonRadiusKm distUnitKm : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    IsLunarSafe μ moonRadiusKm distUnitKm r =
      (moonRadiusKm + lunarSafetyMarginKm ≤ distUnitKm * ‖r - primaryTwo μ‖) := rfl

/-- Poincaré-section state-matching tolerance predicate requiring position error
$\Delta r \le 1\,\mathrm{km}$ and velocity error $\Delta v \le 1\,\mathrm{m/s}$ between
unstable and stable manifold states. -/
@[expose]
def IsWithinSectionTolerance (distUnitKm velUnitMs : ℝ)
    (z_u z_s : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  distUnitKm * ‖z_u.1 - z_s.1‖ ≤ sectionPosToleranceKm ∧
    velUnitMs * ‖z_u.2 - z_s.2‖ ≤ sectionVelToleranceMs

lemma isWithinSectionTolerance_def (distUnitKm velUnitMs : ℝ)
    (z_u z_s : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    IsWithinSectionTolerance distUnitKm velUnitMs z_u z_s =
      (distUnitKm * ‖z_u.1 - z_s.1‖ ≤ sectionPosToleranceKm ∧
        velUnitMs * ‖z_u.2 - z_s.2‖ ≤ sectionVelToleranceMs) := rfl

/-- Invariance of lunar safety distance and Poincaré-section state tolerances under
`Dynamics.xzSymmetryPos` and `Dynamics.xzSymmetry`. -/
theorem xzSymmetry_preserves_safety_and_tolerance (μ moonRadiusKm distUnitKm velUnitMs : ℝ)
    (r : EuclideanSpace ℝ (Fin 3))
    (z_u z_s : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (IsLunarSafe μ moonRadiusKm distUnitKm (xzSymmetryPos r) ↔
        IsLunarSafe μ moonRadiusKm distUnitKm r) ∧
      (IsWithinSectionTolerance distUnitKm velUnitMs (xzSymmetry z_u) (xzSymmetry z_s) ↔
        IsWithinSectionTolerance distUnitKm velUnitMs z_u z_s) := by
  have hp2 : xzSymmetryPos (primaryTwo μ) = primaryTwo μ := by
    ext i; fin_cases i <;> simp
  have hnorm2 : ‖xzSymmetryPos r - primaryTwo μ‖ = ‖r - primaryTwo μ‖ := by
    calc ‖xzSymmetryPos r - primaryTwo μ‖
        = ‖xzSymmetryPos r - xzSymmetryPos (primaryTwo μ)‖ := by rw [hp2]
      _ = ‖xzSymmetryPos (r - primaryTwo μ)‖ := by rw [← map_sub]
      _ = ‖r - primaryTwo μ‖ := xzSymmetryPos.norm_map _
  have hnorm_z1 : ‖(xzSymmetry z_u).1 - (xzSymmetry z_s).1‖ = ‖z_u.1 - z_s.1‖ := by
    change ‖xzSymmetryPos z_u.1 - xzSymmetryPos z_s.1‖ = ‖z_u.1 - z_s.1‖
    rw [← map_sub, xzSymmetryPos.norm_map]
  have hnorm_z2 : ‖(xzSymmetry z_u).2 - (xzSymmetry z_s).2‖ = ‖z_u.2 - z_s.2‖ := by
    change ‖-xzSymmetryPos z_u.2 - -xzSymmetryPos z_s.2‖ = ‖z_u.2 - z_s.2‖
    rw [neg_sub_neg, ← map_sub, xzSymmetryPos.norm_map, norm_sub_rev]
  simp only [isLunarSafe_def, isWithinSectionTolerance_def, hnorm2, hnorm_z1, hnorm_z2,
    and_self]

/-- Non-vacuous global collision-free asymptotic heteroclinic connection from $A_-$
($t \to -\infty$) to $A_+$ ($t \to +\infty$) under the $J_2$-CR3BP flow, requiring both
endpoint sets to be nonempty in addition to `Dynamics.IsAsymptoticConnection` (eliminating
the empty-set vacuity `Metric.infDist x ∅ = 0`). -/
@[expose]
def IsOrbitAsymptoticConnection (μ A₁ A₂ : ℝ)
    (A_neg A_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  A_neg.Nonempty ∧ A_pos.Nonempty ∧ IsAsymptoticConnection μ A₁ A₂ A_neg A_pos γ

/-- Non-vacuous global collision-free asymptotic homoclinic connection to a nonempty target set
$A$ (not wholly contained in $A$). -/
@[expose]
def IsOrbitHomoclinicConnection (μ A₁ A₂ : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsOrbitAsymptoticConnection μ A₁ A₂ A A γ ∧ ∃ t : ℝ, γ t ∉ A

/-- Exact equivalence between `IsOrbitAsymptoticConnection` and extended-metric convergence
`Metric.infEDist (γ t) A_neg → 0` and `Metric.infEDist (γ t) A_pos → 0` without explicit
`Nonempty` hypotheses (since `Metric.infEDist x ∅ = ⊤`). -/
theorem isOrbitAsymptoticConnection_iff_infEdist {μ A₁ A₂ : ℝ}
    {A_neg A_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    IsOrbitAsymptoticConnection μ A₁ A₂ A_neg A_pos γ ↔
      (∀ t : ℝ, (γ t).1 ∈ collisionFreeDomain μ) ∧
        (∀ t : ℝ, HasDerivAt γ (cr3bpField μ A₁ A₂ (γ t)) t) ∧
        Tendsto (fun t ↦ Metric.infEDist (γ t) A_neg) atBot (𝓝 0) ∧
        Tendsto (fun t ↦ Metric.infEDist (γ t) A_pos) atTop (𝓝 0) := by
  rw [IsOrbitAsymptoticConnection, isAsymptoticConnection_def]
  constructor
  · rintro ⟨hneg, hpos, hdom, hsol, hbot, htop⟩
    refine ⟨hdom, hsol, ?_, ?_⟩
    · have hof : Tendsto (fun t ↦ ENNReal.ofReal (Metric.infDist (γ t) A_neg)) atBot (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hbot
      refine hof.congr fun t ↦ ?_
      rw [Metric.infDist]
      exact ENNReal.ofReal_toReal (Metric.infEDist_ne_top hneg)
    · have hof : Tendsto (fun t ↦ ENNReal.ofReal (Metric.infDist (γ t) A_pos)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp htop
      refine hof.congr fun t ↦ ?_
      rw [Metric.infDist]
      exact ENNReal.ofReal_toReal (Metric.infEDist_ne_top hpos)
  · rintro ⟨hdom, hsol, hbot, htop⟩
    have hne_neg : A_neg.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      subst h
      simp only [Metric.infEDist_empty, tendsto_const_nhds_iff, ENNReal.top_ne_zero] at hbot
    have hne_pos : A_pos.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      subst h
      simp only [Metric.infEDist_empty, tendsto_const_nhds_iff, ENNReal.top_ne_zero] at htop
    refine ⟨hne_neg, hne_pos, hdom, hsol, ?_, ?_⟩
    · simp_rw [Metric.infDist]
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbot
    · simp_rw [Metric.infDist]
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htop

/-- A non-vacuous asymptotic orbit connection cannot originate from the empty set. -/
theorem not_isOrbitAsymptoticConnection_empty_left {μ A₁ A₂ : ℝ}
    {A_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    ¬ IsOrbitAsymptoticConnection μ A₁ A₂ ∅ A_pos γ := by
  rintro ⟨hne, -⟩
  exact Set.not_nonempty_empty hne

/-- A non-vacuous asymptotic orbit connection cannot terminate on the empty set. -/
theorem not_isOrbitAsymptoticConnection_empty_right {μ A₁ A₂ : ℝ}
    {A_neg : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    ¬ IsOrbitAsymptoticConnection μ A₁ A₂ A_neg ∅ γ := by
  rintro ⟨-, hne, -⟩
  exact Set.not_nonempty_empty hne

/-- A non-vacuous homoclinic orbit connection cannot connect to the empty set. -/
theorem not_isOrbitHomoclinicConnection_empty {μ A₁ A₂ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    ¬ IsOrbitHomoclinicConnection μ A₁ A₂ ∅ γ := by
  rintro ⟨h, -⟩
  exact not_isOrbitAsymptoticConnection_empty_left h

/-- $xz$-plane time-reversal bijection for non-vacuous asymptotic orbit connections. -/
theorem isOrbitAsymptoticConnection_xzSymmetry_neg_iff {μ A₁ A₂ : ℝ}
    {A_neg A_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    IsOrbitAsymptoticConnection μ A₁ A₂ A_neg A_pos γ ↔
      IsOrbitAsymptoticConnection μ A₁ A₂ (xzSymmetry '' A_pos) (xzSymmetry '' A_neg)
        (fun t ↦ xzSymmetry (γ (-t))) := by
  rw [IsOrbitAsymptoticConnection, IsOrbitAsymptoticConnection,
    Set.image_nonempty, Set.image_nonempty, ← isAsymptoticConnection_xzSymmetry_neg_iff]
  tauto

/-- $xz$-plane time-reversal bijection for non-vacuous homoclinic orbit connections to an
$xz$-symmetric target set. -/
theorem isOrbitHomoclinicConnection_xzSymmetry_neg_iff {μ A₁ A₂ : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    (hA : xzSymmetry '' A = A)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    IsOrbitHomoclinicConnection μ A₁ A₂ A γ ↔
      IsOrbitHomoclinicConnection μ A₁ A₂ A (fun t ↦ xzSymmetry (γ (-t))) := by
  rw [IsOrbitHomoclinicConnection, IsOrbitHomoclinicConnection,
    IsOrbitAsymptoticConnection, IsOrbitAsymptoticConnection]
  have hhom := isHomoclinicConnection_xzSymmetry_neg_iff hA (μ := μ) (A₁ := A₁) (A₂ := A₂)
    (γ := γ)
  rw [isHomoclinicConnection_def, isHomoclinicConnection_def] at hhom
  tauto

/-- Northern ($z > 0$ dominant) and Southern ($z < 0$ dominant) halo orbit families from
Section 4.1. -/
inductive HaloBranch where
  | northern
  | southern
  deriving DecidableEq, Repr

/-- Collinear equilibrium region ($L_1$ or $L_2$) of a halo orbit family in Section 4.1. -/
inductive CollinearLibration where
  | l1
  | l2
  deriving DecidableEq, Repr

/-- The six heteroclinic (Types A–D) and homoclinic (Types E–F) halo-to-halo connection classes
investigated in Section 4.1 (lines 615–630). -/
inductive ConnectionType where
  | typeA
  | typeB
  | typeC
  | typeD
  | typeE
  | typeF
  deriving DecidableEq, Repr

/-- Departure libration point ($L_1$ or $L_2$) for each connection type A–F. -/
@[expose]
def ConnectionType.departureLibration : ConnectionType → CollinearLibration
  | .typeA | .typeB | .typeC | .typeE => .l1
  | .typeD | .typeF => .l2

/-- Departure halo branch (Northern or Southern) for each connection type A–F. -/
@[expose]
def ConnectionType.departureBranch : ConnectionType → HaloBranch
  | .typeA | .typeB | .typeC | .typeE => .northern
  | .typeD | .typeF => .southern

/-- Arrival libration point ($L_1$ or $L_2$) for each connection type A–F. -/
@[expose]
def ConnectionType.arrivalLibration : ConnectionType → CollinearLibration
  | .typeC | .typeE => .l1
  | .typeA | .typeB | .typeD | .typeF => .l2

/-- Arrival halo branch (Northern or Southern) for each connection type A–F. -/
@[expose]
def ConnectionType.arrivalBranch : ConnectionType → HaloBranch
  | .typeA | .typeD | .typeE => .northern
  | .typeB | .typeC | .typeF => .southern

/-- Whether a connection type is heteroclinic (Types A–D) rather than homoclinic (Types E–F). -/
@[expose]
def ConnectionType.isHeteroclinic : ConnectionType → Bool
  | .typeA | .typeB | .typeC | .typeD => true
  | .typeE | .typeF => false

/-- Poincaré section used to patch unstable and stable invariant manifolds for each connection
type (Section 4.1, lines 600–602 and 630, Fig. 6): $\Sigma_2^{\mathrm{paper}}$ for
$L_1 \leftrightarrow L_2$ (Types A and B), $\Sigma_1^{\mathrm{paper}}$ ($y = 0, x < \mu - 1$)
for moon-encircling $L_1 \to L_1$ connections (Types C and E), and $\Sigma_3^{\mathrm{paper}}$
($y = 0, x > \mu - 1$) for moon-encircling $L_2 \to L_2$ connections (Types D and F). -/
@[expose]
noncomputable def ConnectionType.targetSection (c : ConnectionType) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  match c with
  | .typeA | .typeB => paperSection₂ μ
  | .typeC | .typeE => paperSection₁ μ
  | .typeD | .typeF => paperSection₃ μ

/-- Explicit Poincaré-section assignment for all six connection types A–F
(Section 4.1, lines 600–602 and 630). -/
theorem ConnectionType.targetSection_eq (μ : ℝ) :
    ConnectionType.typeA.targetSection μ = paperSection₂ μ ∧
      ConnectionType.typeB.targetSection μ = paperSection₂ μ ∧
      ConnectionType.typeC.targetSection μ = paperSection₁ μ ∧
      ConnectionType.typeD.targetSection μ = paperSection₃ μ ∧
      ConnectionType.typeE.targetSection μ = paperSection₁ μ ∧
      ConnectionType.typeF.targetSection μ = paperSection₃ μ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Crossing index (first vs. second intersection with the Poincaré section) specified in
Section 4.1 (line 630). -/
@[expose]
def ConnectionType.crossingIndex : ConnectionType → ℕ
  | .typeA => 2
  | .typeB | .typeC | .typeD | .typeE | .typeF => 1

/-- $xz$-symmetry bijection to inverse transfers (Section 4.1, line 628): $\boldsymbol{\gamma}$ is
a non-vacuous asymptotic connection from $\Gamma_-$ to $\Gamma_+$ if and only if
$t \mapsto \mathcal{S}(\boldsymbol{\gamma}(-t))$ is a non-vacuous asymptotic connection from
$\mathcal{S}(\Gamma_+)$ to $\mathcal{S}(\Gamma_-)$, preserving the Jacobi constant $C_J$,
vertical coordinate $z$ (hence Northern/Southern halo orientation), lunar safety, and Poincaré
section crossings. -/
theorem inverse_transfer_symmetry_bijection {μ A₁ A₂ moonRadiusKm distUnitKm : ℝ}
    {Γ_neg Γ_pos : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    (IsOrbitAsymptoticConnection μ A₁ A₂ Γ_neg Γ_pos γ ↔
        IsOrbitAsymptoticConnection μ A₁ A₂ (xzSymmetry '' Γ_pos) (xzSymmetry '' Γ_neg)
          (fun t ↦ xzSymmetry (γ (-t)))) ∧
      (∀ t : ℝ,
        jacobiConstant μ A₁ A₂ (xzSymmetry (γ (-t))).1 (xzSymmetry (γ (-t))).2 =
          jacobiConstant μ A₁ A₂ (γ (-t)).1 (γ (-t)).2 ∧
        (xzSymmetry (γ (-t))).1 2 = (γ (-t)).1 2 ∧
        (IsLunarSafe μ moonRadiusKm distUnitKm (xzSymmetry (γ (-t))).1 ↔
          IsLunarSafe μ moonRadiusKm distUnitKm (γ (-t)).1) ∧
        (∀ c : ConnectionType,
          xzSymmetry (γ (-t)) ∈ c.targetSection μ ↔ γ (-t) ∈ c.targetSection μ)) := by
  refine ⟨isOrbitAsymptoticConnection_xzSymmetry_neg_iff, fun t ↦ ?_⟩
  refine ⟨jacobiConstant_xzSymmetry μ A₁ A₂ (γ (-t)), rfl,
    (xzSymmetry_preserves_safety_and_tolerance μ moonRadiusKm distUnitKm 1
      (γ (-t)).1 (γ (-t)) (γ (-t))).1, fun c ↦ ?_⟩
  cases c <;>
    simp only [ConnectionType.targetSection, mem_paperSection₁_iff, mem_paperSection₂_iff,
      mem_paperSection₃_iff, xzSymmetry_fst, xzSymmetryPos_zero, xzSymmetryPos_one, neg_eq_zero,
      mem_collisionFreeDomain_xzSymmetryPos_iff]

end ScienceOrbitsPoincare

/-! ### 3. Concrete Saturn–ILM system parameters (Tables 1 and 3) -/

section SaturnILMParameters

/-- Second zonal harmonic coefficient $J_2^1 = 1.6291 \times 10^{-2}$ of Saturn from Table 1. -/
@[expose]
noncomputable def saturnJ2 : ℝ := 1.6291 * 10 ^ (-2 : ℤ)

/-- The five Inner Large Moons (ILMs) of Saturn studied in Tables 1 and 3: Mimas (SMi),
Enceladus (SEn), Tethys (STe), Dione (SDi), and Rhea (SRh). -/
inductive SaturnILM where
  | mimas
  | enceladus
  | tethys
  | dione
  | rhea
  deriving DecidableEq, Repr

/-- Lunar mass $m_2$ in $\mathrm{kg}$ from Table 1. -/
@[expose]
def SaturnILM.massKg : SaturnILM → ℝ
  | .mimas => 0.3799 * 10 ^ 20
  | .enceladus => 1.0805 * 10 ^ 20
  | .tethys => 6.1742 * 10 ^ 20
  | .dione => 10.954 * 10 ^ 20
  | .rhea => 23.066 * 10 ^ 20

/-- Lunar equatorial radius $R_2$ in $\mathrm{km}$ from Table 1. -/
@[expose]
def SaturnILM.radiusKm : SaturnILM → ℝ
  | .mimas => 207.4
  | .enceladus => 256.6
  | .tethys => 540.4
  | .dione => 563.8
  | .rhea => 767.2

/-- Mean Saturn–moon orbital radius $d$ in $\mathrm{km}$ from Table 1. -/
@[expose]
def SaturnILM.orbitalRadiusKm : SaturnILM → ℝ
  | .mimas => 185.52 * 10 ^ 3
  | .enceladus => 238.02 * 10 ^ 3
  | .tethys => 294.66 * 10 ^ 3
  | .dione => 377.40 * 10 ^ 3
  | .rhea => 527.04 * 10 ^ 3

/-- Lunar second zonal harmonic coefficient $J_2^2$ from Table 1. -/
@[expose]
noncomputable def SaturnILM.j2Coeff : SaturnILM → ℝ
  | .mimas => 3.1089 * 10 ^ (-2 : ℤ)
  | .enceladus => 5.4352 * 10 ^ (-3 : ℤ)
  | .tethys => 9.4345 * 10 ^ (-3 : ℤ)
  | .dione => 1.4368 * 10 ^ (-3 : ℤ)
  | .rhea => 9.4961 * 10 ^ (-4 : ℤ)

/-- Tabulated mass ratio $\mu_{\mathrm{tab}}$ reported in Table 3. -/
@[expose]
noncomputable def SaturnILM.table3MassRatio : SaturnILM → ℝ
  | .mimas => 6.67 * 10 ^ (-8 : ℤ)
  | .enceladus => 1.89 * 10 ^ (-7 : ℤ)
  | .tethys => 1.09 * 10 ^ (-6 : ℤ)
  | .dione => 1.93 * 10 ^ (-6 : ℤ)
  | .rhea => 4.06 * 10 ^ (-6 : ℤ)

/-- Tabulated collinear equilibrium coordinate $x_{L_1}$ in normalized units from Table 3. -/
@[expose]
def SaturnILM.table3XL1 : SaturnILM → ℝ
  | .mimas => -0.9971878
  | .enceladus => -0.9960222
  | .tethys => -0.9928877
  | .dione => -0.9913849
  | .rhea => -0.9889734

/-- Tabulated collinear equilibrium coordinate $x_{L_2}$ in normalized units from Table 3. -/
@[expose]
def SaturnILM.table3XL2 : SaturnILM → ℝ
  | .mimas => -1.0028172
  | .enceladus => -1.0039880
  | .tethys => -1.0071440
  | .dione => -1.0086609
  | .rhea => -1.0111001

/-- Exact CR3BP mass ratio $\mu = m_2 / (m_1 + m_2)$ computed from Table 1 masses. -/
@[expose]
noncomputable def SaturnILM.massRatio (m : SaturnILM) : ℝ :=
  m.massKg / (saturnMassKg + m.massKg)

/-- Dimensionless oblateness parameter $A_1 = J_2^1 R_1^2 / d^2$ of Saturn in the Saturn–moon
system. -/
@[expose]
noncomputable def SaturnILM.primaryOblateness (m : SaturnILM) : ℝ :=
  oblatenessParam saturnJ2 saturnRadiusKm m.orbitalRadiusKm

/-- Dimensionless oblateness parameter $A_2 = J_2^2 R_2^2 / d^2$ of the target moon in the
Saturn–moon system. -/
@[expose]
noncomputable def SaturnILM.secondaryOblateness (m : SaturnILM) : ℝ :=
  oblatenessParam m.j2Coeff m.radiusKm m.orbitalRadiusKm

/-- Normalized $J_2$-perturbed mean motion $n = \sqrt{1 + \frac{3}{2}(A_1 + A_2)}$ of the
Saturn–moon system. -/
@[expose]
noncomputable def SaturnILM.meanMotion (m : SaturnILM) : ℝ :=
  oblateMeanMotion m.primaryOblateness m.secondaryOblateness

/-- Verification across all five Saturn–ILM systems (Mimas, Enceladus, Tethys, Dione, Rhea) from
Tables 1 and 3 that:
1. $0 < \mu < 1/2$ (both for the exact Table 1 mass ratio and the Table 3 rounded value),
2. $A_1 > 0$ and $A_2 > 0$,
3. $n > 1$,
4. the exact collinear equilibria satisfy $x_{L_2} < \mu - 1 < x_{L_1} < \mu < x_{L_3}$, and
5. the Table 3 tabulated coordinates satisfy $x_{L_2,\mathrm{tab}} < \mu_{\mathrm{tab}} - 1 <
   x_{L_1,\mathrm{tab}} < \mu_{\mathrm{tab}}$. -/
theorem saturnILM_cr3bp_bounds (m : SaturnILM) :
    0 < m.massRatio ∧ m.massRatio < 1 / 2 ∧
      0 < m.table3MassRatio ∧ m.table3MassRatio < 1 / 2 ∧
      0 < m.primaryOblateness ∧ 0 < m.secondaryOblateness ∧
      1 < m.meanMotion ∧
      (collinearL2 m.massRatio m.primaryOblateness m.secondaryOblateness) 0 <
        (primaryTwo m.massRatio) 0 ∧
      (primaryTwo m.massRatio) 0 <
        (collinearL1 m.massRatio m.primaryOblateness m.secondaryOblateness) 0 ∧
      (collinearL1 m.massRatio m.primaryOblateness m.secondaryOblateness) 0 <
        (primaryOne m.massRatio) 0 ∧
      (primaryOne m.massRatio) 0 <
        (collinearL3 m.massRatio m.primaryOblateness m.secondaryOblateness) 0 ∧
      m.table3XL2 < m.table3MassRatio - 1 ∧
      m.table3MassRatio - 1 < m.table3XL1 ∧
      m.table3XL1 < m.table3MassRatio := by
  have hm₁ : 0 < saturnMassKg := by rw [saturnMassKg_def]; positivity
  have hm₂_pos : 0 < m.massKg := by cases m <;> simp only [SaturnILM.massKg] <;> positivity
  have hm₂_lt : m.massKg < saturnMassKg := by
    cases m <;> simp only [SaturnILM.massKg, saturnMassKg_def] <;> norm_num
  have hμ₀ : 0 < m.massRatio := by
    rw [SaturnILM.massRatio]
    positivity
  have hμ_half : m.massRatio < 1 / 2 := by
    rw [SaturnILM.massRatio, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hμ_tab₀ : 0 < m.table3MassRatio := by
    cases m <;> simp only [SaturnILM.table3MassRatio] <;> positivity
  have hμ_tab_half : m.table3MassRatio < 1 / 2 := by
    cases m <;> simp only [SaturnILM.table3MassRatio] <;> norm_num
  have hJ₁ : 0 < saturnJ2 := by rw [saturnJ2]; positivity
  have hR₁ : 0 < saturnRadiusKm := by rw [saturnRadiusKm_def]; positivity
  have hJ₂ : 0 < m.j2Coeff := by cases m <;> simp only [SaturnILM.j2Coeff] <;> positivity
  have hR₂ : 0 < m.radiusKm := by cases m <;> simp only [SaturnILM.radiusKm] <;> positivity
  have hd : 0 < m.orbitalRadiusKm := by
    cases m <;> simp only [SaturnILM.orbitalRadiusKm] <;> positivity
  have hA₁ : 0 < m.primaryOblateness := by
    rw [SaturnILM.primaryOblateness, oblatenessParam_def]
    positivity
  have hA₂ : 0 < m.secondaryOblateness := by
    rw [SaturnILM.secondaryOblateness, oblatenessParam_def]
    positivity
  have hn : 1 < m.meanMotion := by
    rw [SaturnILM.meanMotion, oblateMeanMotion_def, Real.lt_sqrt (by norm_num)]
    linarith
  have htab_ord : m.table3XL2 < m.table3MassRatio - 1 ∧
      m.table3MassRatio - 1 < m.table3XL1 ∧
      m.table3XL1 < m.table3MassRatio := by
    cases m <;>
      simp only [SaturnILM.table3XL2, SaturnILM.table3XL1, SaturnILM.table3MassRatio] <;>
      norm_num
  have hμ₁ : m.massRatio < 1 := by linarith
  exact ⟨hμ₀, hμ_half, hμ_tab₀, hμ_tab_half, hA₁, hA₂, hn,
    collinearL2_lt_primaryTwo hμ₀ hμ₁ hA₁.le hA₂.le,
    primaryTwo_lt_collinearL1 hμ₀ hμ₁ hA₁.le hA₂.le,
    collinearL1_lt_primaryOne hμ₀ hμ₁ hA₁.le hA₂.le,
    primaryOne_lt_collinearL3 hμ₀ hμ₁ hA₁.le hA₂.le,
    htab_ord.1, htab_ord.2.1, htab_ord.2.2⟩

/-- Non-vacuous Saturn–Enceladus (`SaturnILM.enceladus`) Poincaré-section and asymptotic
connection witness:
1. the constant equilibrium trajectory $\boldsymbol{\gamma}(t) = (\mathbf{r}_{L_1}, \mathbf{0})$
   satisfies `IsOrbitAsymptoticConnection` with nonempty singleton target $\{(\mathbf{r}_{L_1},
   \mathbf{0})\}$, whereas empty target sets (`∅`) fail `IsOrbitAsymptoticConnection` and
   `IsOrbitHomoclinicConnection`;
2. Table 3's Enceladus $L_1$ coordinate and a $\Sigma_2^{\mathrm{paper}}$ state at
   $2380.2\,\mathrm{km}$ from Enceladus satisfy `IsLunarSafe`, while an interior point at
   $238.02\,\mathrm{km} < 276.6\,\mathrm{km}$ violates `IsLunarSafe`;
3. two distinct $\Sigma_2^{\mathrm{paper}}$ states separated by $0.23802\,\mathrm{km} \le 1$ km
   and $0.1263\,\mathrm{m/s} \le 1$ m/s satisfy `IsWithinSectionTolerance`, while a larger
   separation violates it;
4. every connection type `typeA`–`typeF` admits an inhabitant of `ConnectionType.targetSection`.
-/
theorem saturnEnceladus_poincare_connection_witness :
    let m := SaturnILM.enceladus
    let μ := m.massRatio
    let A₁ := m.primaryOblateness
    let A₂ := m.secondaryOblateness
    let zL1 := equilState (collinearL1 μ A₁ A₂)
    let zL2 := equilState (collinearL2 μ A₁ A₂)
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun _ ↦ zL1
    let r_tabL1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![m.table3XL1, 0, 0]
    let r_unsafe : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![μ - 1 + 1 / 1000, 0, 0]
    let z_sec2_u : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      (WithLp.toLp 2 ![μ - 1, 1 / 100, 0], WithLp.toLp 2 ![0, 1, 0])
    let z_sec2_s : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      (WithLp.toLp 2 ![μ - 1, 1 / 100 + 1 / 10 ^ 6, 0], WithLp.toLp 2 ![0, 1 + 1 / 10 ^ 5, 0])
    let z_bad_tol : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
      (WithLp.toLp 2 ![μ - 1, 1 / 50, 0], WithLp.toLp 2 ![0, 1, 0])
    IsOrbitAsymptoticConnection μ A₁ A₂ {zL1} {zL1} γ ∧
      ¬ IsOrbitAsymptoticConnection μ A₁ A₂ ∅ {zL1} γ ∧
      ¬ IsOrbitAsymptoticConnection μ A₁ A₂ {zL1} ∅ γ ∧
      ¬ IsOrbitHomoclinicConnection μ A₁ A₂ ∅ γ ∧
      IsLunarSafe μ m.radiusKm m.orbitalRadiusKm r_tabL1 ∧
      IsLunarSafe μ m.radiusKm m.orbitalRadiusKm z_sec2_u.1 ∧
      ¬ IsLunarSafe μ m.radiusKm m.orbitalRadiusKm r_unsafe ∧
      z_sec2_u ≠ z_sec2_s ∧
      IsWithinSectionTolerance m.orbitalRadiusKm 12630 z_sec2_u z_sec2_s ∧
      ¬ IsWithinSectionTolerance m.orbitalRadiusKm 12630 z_sec2_u z_bad_tol ∧
      z_sec2_u ∈ ConnectionType.typeA.targetSection μ ∧
      z_sec2_u ∈ ConnectionType.typeB.targetSection μ ∧
      zL2 ∈ ConnectionType.typeC.targetSection μ ∧
      zL1 ∈ ConnectionType.typeD.targetSection μ ∧
      zL2 ∈ ConnectionType.typeE.targetSection μ ∧
      zL1 ∈ ConnectionType.typeF.targetSection μ := by
  intro m μ A₁ A₂ zL1 zL2 γ r_tabL1 r_unsafe z_sec2_u z_sec2_s z_bad_tol
  obtain ⟨hμ₀, hμ_half, _, _, hA₁, hA₂, _⟩ := saturnILM_cr3bp_bounds m
  have hμ₁ : μ < 1 := by linarith
  obtain ⟨_, heq1⟩ := collinearL1_spec hμ₀ hμ₁ hA₁.le hA₂.le
  have hconn : IsOrbitAsymptoticConnection μ A₁ A₂ {zL1} {zL1} γ := by
    refine ⟨singleton_nonempty zL1, singleton_nonempty zL1, fun _ ↦ heq1.1, fun t ↦ ?_, ?_, ?_⟩
    · have hderiv : HasDerivAt γ 0 t := hasDerivAt_const t zL1
      have hzero : cr3bpField μ A₁ A₂ (γ t) = 0 := heq1.2
      rwa [hzero]
    · have hzero : (fun t ↦ Metric.infDist (γ t) {zL1}) = fun _ ↦ (0 : ℝ) := by
        funext t
        exact Metric.infDist_zero_of_mem (mem_singleton zL1)
      rw [hzero]
      exact tendsto_const_nhds
    · have hzero : (fun t ↦ Metric.infDist (γ t) {zL1}) = fun _ ↦ (0 : ℝ) := by
        funext t
        exact Metric.infDist_zero_of_mem (mem_singleton zL1)
      rw [hzero]
      exact tendsto_const_nhds
  have hnorm_x : ∀ a : ℝ, ‖WithLp.toLp 2 ![a, 0, 0]‖ = |a| := fun a ↦ by
    have hsq : ‖WithLp.toLp 2 ![a, 0, 0]‖ ^ 2 = |a| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hnorm_y : ∀ b : ℝ, ‖WithLp.toLp 2 ![0, b, 0]‖ = |b| := fun b ↦ by
    have hsq : ‖WithLp.toLp 2 ![0, b, 0]‖ ^ 2 = |b| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hμ_small : μ < 1 / 10 ^ 6 := by
    dsimp only [μ, m]
    rw [SaturnILM.massRatio, SaturnILM.massKg, saturnMassKg_def]
    norm_num
  have hsafe_tab : IsLunarSafe μ m.radiusKm m.orbitalRadiusKm r_tabL1 := by
    have hdiff : r_tabL1 - primaryTwo μ = WithLp.toLp 2 ![m.table3XL1 - (μ - 1), 0, 0] := by
      ext i
      fin_cases i <;> simp [r_tabL1, primaryTwo_def]
    rw [isLunarSafe_def, hdiff, hnorm_x]
    have hpos_dx : 0.003 ≤ m.table3XL1 - (μ - 1) := by
      have hx : m.table3XL1 = -0.9960222 := by dsimp only [m]; rfl
      linarith
    have hge : 0.003 ≤ |m.table3XL1 - (μ - 1)| := hpos_dx.trans (le_abs_self _)
    have hrad : m.radiusKm + lunarSafetyMarginKm = 276.6 := by
      dsimp only [m]
      rw [SaturnILM.radiusKm, lunarSafetyMarginKm]
      norm_num
    have horb : m.orbitalRadiusKm = 238020 := by
      dsimp only [m]
      rw [SaturnILM.orbitalRadiusKm]
      norm_num
    rw [hrad, horb]
    nlinarith
  have hsafe_sec2 : IsLunarSafe μ m.radiusKm m.orbitalRadiusKm z_sec2_u.1 := by
    have hdiff : z_sec2_u.1 - primaryTwo μ = WithLp.toLp 2 ![0, 1 / 100, 0] := by
      ext i
      fin_cases i <;> simp [z_sec2_u, primaryTwo_def]
    rw [isLunarSafe_def, hdiff, hnorm_y]
    dsimp only [m]
    rw [SaturnILM.radiusKm, SaturnILM.orbitalRadiusKm, lunarSafetyMarginKm]
    norm_num
  have hunsafe : ¬ IsLunarSafe μ m.radiusKm m.orbitalRadiusKm r_unsafe := by
    have hdiff : r_unsafe - primaryTwo μ = WithLp.toLp 2 ![1 / 1000, 0, 0] := by
      ext i
      fin_cases i <;> simp [r_unsafe, primaryTwo_def]
    rw [isLunarSafe_def, hdiff, hnorm_x]
    dsimp only [m]
    rw [SaturnILM.radiusKm, SaturnILM.orbitalRadiusKm, lunarSafetyMarginKm]
    norm_num
  have hne : z_sec2_u ≠ z_sec2_s := by
    intro heq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 1) heq
    simp only [z_sec2_u, z_sec2_s, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    norm_num at h1
  have htol_ok : IsWithinSectionTolerance m.orbitalRadiusKm 12630 z_sec2_u z_sec2_s := by
    have hdx : z_sec2_u.1 - z_sec2_s.1 = WithLp.toLp 2 ![0, -(1 / 10 ^ 6), 0] := by
      ext i
      fin_cases i <;> simp [z_sec2_u, z_sec2_s]
    have hdv : z_sec2_u.2 - z_sec2_s.2 = WithLp.toLp 2 ![0, -(1 / 10 ^ 5), 0] := by
      ext i
      fin_cases i <;> simp [z_sec2_u, z_sec2_s]
    rw [isWithinSectionTolerance_def, hdx, hdv, hnorm_y, hnorm_y]
    dsimp only [m]
    rw [SaturnILM.orbitalRadiusKm, sectionPosToleranceKm, sectionVelToleranceMs]
    norm_num
  have htol_bad : ¬ IsWithinSectionTolerance m.orbitalRadiusKm 12630 z_sec2_u z_bad_tol := by
    have hdx : z_sec2_u.1 - z_bad_tol.1 = WithLp.toLp 2 ![0, -(1 / 100), 0] := by
      ext i
      fin_cases i <;> simp [z_sec2_u, z_bad_tol]
      ring
    rw [isWithinSectionTolerance_def, hdx, hnorm_y]
    dsimp only [m]
    rw [SaturnILM.orbitalRadiusKm, sectionPosToleranceKm]
    norm_num
  have hsec2_mem : z_sec2_u ∈ paperSection₂ μ := by
    rw [mem_paperSection₂_iff, mem_collisionFreeDomain_iff]
    refine ⟨rfl, ?_, ?_⟩ <;> intro h <;>
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
        simp only [z_sec2_u, Matrix.cons_val_one, Matrix.cons_val_zero, primaryOne_one,
          primaryTwo_one] at h1
        norm_num at h1
  have hsec := collinear_equilibria_mem_paperSections hμ₀ hμ₁ hA₁.le hA₂.le
  obtain ⟨htA, htB, htC, htD, htE, htF⟩ := ConnectionType.targetSection_eq μ
  refine ⟨hconn, not_isOrbitAsymptoticConnection_empty_left,
    not_isOrbitAsymptoticConnection_empty_right, not_isOrbitHomoclinicConnection_empty,
    hsafe_tab, hsafe_sec2, hunsafe, hne, htol_ok, htol_bad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htA]; exact hsec2_mem
  · rw [htB]; exact hsec2_mem
  · rw [htC]; exact hsec.1
  · rw [htD]; exact hsec.2.2.1
  · rw [htE]; exact hsec.1
  · rw [htF]; exact hsec.2.2.1

end SaturnILMParameters

end Papers.arxiv_2603_07085
