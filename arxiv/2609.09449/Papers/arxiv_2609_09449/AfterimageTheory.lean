module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Afterimage Slow
   Regions in First-Order Methods for Linear Conic Programming", arXiv:2609.09449v1,
   https://arxiv.org/abs/2609.09449v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_09449.DriftAndSetLimits
public import Papers.arxiv_2609_09449.Setup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Forward Drift Tags and Afterimage Slow Region Theorems

Variational and asymptotic theory of parameterized forward drift, four-regime parameter tags, and
afterimage slow region (ASR) families for first-order fixed-point methods on linear conic
programming (`arXiv:2609.09449v1`), proved under standard Lean axioms:

1. **Forward drift, parameter tags, and shifted fixed-point sets**: `forwardDrift`, strong
   residual convergence along Picard orbits, monotone dynamic-metric residual norms, ray invariance
   of attained drift, escaping approximate-drift sequences when $\mathrm{Fix}(T_\theta) = \emptyset$
   in finite dimensions, four-regime `paramTag` classification in
   `DriftSign × DriftAttainment`, `shiftedFixedSet`, and equivalence between
   `paramTag G T θ = (.zero, .fin)` and $\theta \in \mathcal{D}_{\mathrm{KKT}}$.
2. **Afterimage slow region families and three sufficient geometric regimes**:
   `IsAfterimageSlowRegionFamily`, the strengthened triangle-inequality certificate
   `isAfterimageSlowRegionFamily_of_strength`, and the face-selection, Hölder-sensitivity (for
   general ball-fraction radius $\alpha \in (0, 1)$ via `holderRegionAlpha` as well as $\alpha =
   1/2$ via `holderRegion`, in both bounded-witness and uniform-Lipschitz regimes), and
   escape-to-horizon theorems.

## Main declarations

- Forward drift & parameter tags: `forwardDrift`, `forwardDrift_def`, `forwardDrift_apply`,
  `antitone_metricNorm_residualMap_iterate`, `tendsto_residualMap_iterate_forwardDrift`,
  `tendsto_metricNorm_residualMap_iterate`, `residualMap_add_smul_forwardDrift`,
  `exists_norm_tendsto_atTop_and_residualMap_tendsto_of_fixedPoints_empty`, `DriftSign`,
  `DriftAttainment`, `paramTag`, `paramTag_def`, `fst_paramTag_eq_zero_iff`,
  `fst_paramTag_eq_pos_iff`, `snd_paramTag_eq_fin_iff`, `snd_paramTag_eq_inf_iff`,
  `paramTag_eq_zero_fin_iff`, `shiftedFixedSet`, `shiftedFixedSet_def`, `mem_shiftedFixedSet_iff`,
  `shiftedFixedSet_eq_fixedPoints_sub_forwardDrift`,
  `shiftedFixedSet_nonempty_iff_snd_paramTag_eq_fin`,
  `shiftedFixedSet_eq_fixedPoints_of_fst_paramTag_eq_zero`,
  `shiftedFixedSet_eq_fixedPoints_of_paramTag_zero_fin`,
  `paramTag_eq_zero_fin_iff_mem_kktDomain`.
- Afterimage slow region families & three sufficient theorems: `IsAfterimageSlowRegionFamily`,
  `isAfterimageSlowRegionFamily_def`, `isAfterimageSlowRegionFamily_iff`,
  `IsAfterimageSlowRegionFamily.isSlowRegionFamily`, `isAfterimageSlowRegionFamily_of_strength`,
  `isAfterimageSlowRegionFamily_faceSelection`, `holderRegionAlpha`, `holderRegionAlpha_def`,
  `mem_holderRegionAlpha_iff`, `holderRegion`, `holderRegion_def`,
  `holderRegion_eq_holderRegionAlpha`, `mem_holderRegion_iff`,
  `isAfterimageSlowRegionFamily_holderRegionAlpha`, `isAfterimageSlowRegionFamily_holderRegion`,
  `exists_isAfterimageSlowRegionFamily_holderSensitivity`,
  `isAfterimageSlowRegionFamily_holderRegionAlpha_of_uniformLip`,
  `isAfterimageSlowRegionFamily_holderRegion_of_uniformLip`,
  `exists_isAfterimageSlowRegionFamily_holderSensitivity_of_uniformLip`, `horizonNormInf`,
  `horizonNormInf_def`, `horizonNormInf_apply`, `horizonGap`, `horizonGap_def`,
  `horizonGap_apply`, `horizonGap_nonneg`, `antitoneOn_horizonGap`,
  `exists_mem_closedBall_eq_horizonGap`, `tendsto_horizonGap_atTop`, `escapeRegion`,
  `escapeRegion_def`, `mem_escapeRegion_iff`, `isAfterimageSlowRegionFamily_escapeToHorizon`.

## Source correspondence

Anchored to `sections/afterimage.tex` (Section 2.2) and
`sections/appendix.tex` (Appendix A.2):
- `\label{prop:asr:forward-drift}` and parameter tag discussion: `forwardDrift`,
  `antitone_metricNorm_residualMap_iterate`, `tendsto_residualMap_iterate_forwardDrift`,
  `tendsto_metricNorm_residualMap_iterate`, `residualMap_add_smul_forwardDrift`,
  `exists_norm_tendsto_atTop_and_residualMap_tendsto_of_fixedPoints_empty`, `DriftSign`,
  `DriftAttainment`, `paramTag`, `shiftedFixedSet`, `paramTag_eq_zero_fin_iff_mem_kktDomain`.
- `\label{def:asr:asr}`, `\label{eq:asr:asr-strength}`:
  `IsAfterimageSlowRegionFamily`, `isAfterimageSlowRegionFamily_of_strength`.
- `\label{thm:asr:face-selection}`: `isAfterimageSlowRegionFamily_faceSelection`.
- `\label{thm:asr:holder-sensitivity}`: `holderRegionAlpha`, `holderRegion`,
  `isAfterimageSlowRegionFamily_holderRegionAlpha`, `isAfterimageSlowRegionFamily_holderRegion`,
  `exists_isAfterimageSlowRegionFamily_holderSensitivity`,
  `isAfterimageSlowRegionFamily_holderRegionAlpha_of_uniformLip`,
  `isAfterimageSlowRegionFamily_holderRegion_of_uniformLip`,
  `exists_isAfterimageSlowRegionFamily_holderSensitivity_of_uniformLip`.
- `\label{thm:asr:escape-to-horizon}`: `horizonNormInf`, `horizonGap`, `escapeRegion`,
  `tendsto_horizonGap_atTop`, `isAfterimageSlowRegionFamily_escapeToHorizon`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Bornology Filter Function MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2609_09449

/-! ### 1. Forward Drift, Shifted Fixed Sets, and Parameter Tags -/

section ForwardDriftAndTags

/-- Parameterized forward drift
$v_\theta = \Pi_{\mathrm{cl}(\mathrm{ran}(\delta_\theta))}^{G_\theta}(0)$
of an operator family $T$ with metric family $G$ at parameter $\theta$. -/
noncomputable def forwardDrift {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θ : D) : H :=
  metricForwardDrift (G θ) (T θ)

/-- Definitional equality for `forwardDrift`. -/
theorem forwardDrift_def {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) :
    forwardDrift G T = fun θ ↦ metricForwardDrift (G θ) (T θ) := rfl

/-- Pointwise evaluation formula for `forwardDrift`. -/
theorem forwardDrift_apply {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θ : D) :
    forwardDrift G T θ = metricForwardDrift (G θ) (T θ) := rfl

section ForwardDriftStanding

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under `StandingAssumptions`, for every $\theta \in U$ and initial state $z_0 \in H$, the
dynamic-metric residual norms $\|\delta_\theta((T_\theta)^k(z_0))\|_{G_\theta}$ are nonincreasing
in $k$. -/
theorem antitone_metricNorm_residualMap_iterate {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    (z₀ : H) :
    Antitone (fun k : ℕ ↦ metricNorm (G θ) (residualMap T θ ((T θ)^[k] z₀))) :=
  antitone_metricNorm_displacement_iterate (hAss.metric_op θ hθ) (hAss.metric_averaged θ hθ) z₀

/-- Under `StandingAssumptions` on a complete state space $H$, for every $\theta \in U$ and
$z_0 \in H$, the Picard residuals $\delta_\theta((T_\theta)^k(z_0))$ converge strongly to
`forwardDrift G T θ` as $k \to \infty$. -/
theorem tendsto_residualMap_iterate_forwardDrift [CompleteSpace H] {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    (z₀ : H) :
    Tendsto (fun k : ℕ ↦ residualMap T θ ((T θ)^[k] z₀)) atTop (𝓝 (forwardDrift G T θ)) :=
  tendsto_displacement_iterate (hAss.metric_op θ hθ) (hAss.metric_averaged θ hθ) z₀

/-- Under `StandingAssumptions` on a complete state space $H$, for every $\theta \in U$ and
$z_0 \in H$, the dynamic-metric residual norms $\|\delta_\theta((T_\theta)^k(z_0))\|_{G_\theta}$
converge to $\|v_\theta\|_{G_\theta}$ as $k \to \infty$. -/
theorem tendsto_metricNorm_residualMap_iterate [CompleteSpace H] {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    (z₀ : H) :
    Tendsto (fun k : ℕ ↦ metricNorm (G θ) (residualMap T θ ((T θ)^[k] z₀))) atTop
      (𝓝 (metricNorm (G θ) (forwardDrift G T θ))) :=
  tendsto_metricNorm_displacement_iterate (hAss.metric_op θ hθ) (hAss.metric_averaged θ hθ) z₀

/-- **Ray invariance of attained forward drift**: under `StandingAssumptions` on a complete state
space $H$, if $\theta \in U$, $\delta_\theta(z) = v_\theta$, and $t \ge 0$, then
$\delta_\theta(z + t v_\theta) = v_\theta$. -/
theorem residualMap_add_smul_forwardDrift [CompleteSpace H] {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    {z : H} (hz : residualMap T θ z = forwardDrift G T θ) {t : ℝ} (ht : 0 ≤ t) :
    residualMap T θ (z + t • forwardDrift G T θ) = forwardDrift G T θ :=
  displacement_add_smul_metricForwardDrift (hAss.metric_op θ hθ) (hAss.metric_averaged θ hθ) hz ht

/-- **Escaping approximate-drift sequence when $\mathrm{Fix}(T_\theta) = \emptyset$**: under
`StandingAssumptions` on a finite-dimensional state space $H$, if $\theta \in U$ and
$\mathrm{Fix}(T_\theta) = \emptyset$, there exists a sequence $(z_j)$ in $H$ with
$\|z_j\| \to \infty$ and $\delta_\theta(z_j) \to v_\theta$. -/
theorem exists_norm_tendsto_atTop_and_residualMap_tendsto_of_fixedPoints_empty
    [FiniteDimensional ℝ H] {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U)
    (hfix : fixedPoints (T θ) = ∅) :
    ∃ z : ℕ → H, Tendsto (fun j ↦ ‖z j‖) atTop atTop ∧
      Tendsto (fun j ↦ residualMap T θ (z j)) atTop (𝓝 (forwardDrift G T θ)) :=
  exists_norm_tendsto_atTop_and_displacement_tendsto
    (hAss.metric_op θ hθ) (hAss.metric_averaged θ hθ) hfix

end ForwardDriftStanding

/-- Sign classification $\{0, +\}$ of the forward drift $v_\theta$: `.zero` when $v_\theta = 0$
and `.pos` when $v_\theta \ne 0$. -/
inductive DriftSign
  /-- Zero forward drift ($v_\theta = 0$). -/
  | zero
  /-- Nonzero forward drift ($v_\theta \ne 0$). -/
  | pos
  deriving DecidableEq

/-- Attainment classification $\{\mathrm{fin}, \mathrm{inf}\}$ of the forward drift $v_\theta$:
`.fin` when $v_\theta \in \mathrm{ran}(\delta_\theta)$ and `.inf` otherwise. -/
inductive DriftAttainment
  /-- Forward drift attained at a finite state ($v_\theta \in \mathrm{ran}(\delta_\theta)$). -/
  | fin
  /-- Forward drift not attained in $\mathrm{ran}(\delta_\theta)$. -/
  | inf
  deriving DecidableEq

section ParamTagAndShiftedFixedSet

variable {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Four-regime parameter tag
$\mathrm{tag}(\theta) \in \{0, +\} \times \{\mathrm{fin}, \mathrm{inf}\}$
classifying whether the forward drift $v_\theta$ vanishes and whether it is attained in
$\mathrm{ran}(\delta_\theta)$. -/
noncomputable def paramTag (G : D → H →L[ℝ] H) (T : D → H → H) (θ : D) :
    DriftSign × DriftAttainment := by
  classical
  exact (if forwardDrift G T θ = 0 then .zero else .pos,
    if forwardDrift G T θ ∈ Set.range (residualMap T θ) then .fin else .inf)

/-- Definitional unfolding of `paramTag`. -/
theorem paramTag_def (G : D → H →L[ℝ] H) (T : D → H → H) (θ : D) :
    paramTag G T θ = (by
      classical
      exact (if forwardDrift G T θ = 0 then DriftSign.zero else DriftSign.pos,
        if forwardDrift G T θ ∈ Set.range (residualMap T θ) then DriftAttainment.fin
        else DriftAttainment.inf)) := rfl

/-- The sign component of `paramTag G T θ` is `.zero` if and only if `forwardDrift G T θ = 0`. -/
@[simp, grind =]
theorem fst_paramTag_eq_zero_iff {G : D → H →L[ℝ] H} {T : D → H → H} {θ : D} :
    (paramTag G T θ).1 = .zero ↔ forwardDrift G T θ = 0 := by
  classical
  rw [paramTag_def]
  dsimp only
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The sign component of `paramTag G T θ` is `.pos` if and only if `forwardDrift G T θ ≠ 0`. -/
@[simp, grind =]
theorem fst_paramTag_eq_pos_iff {G : D → H →L[ℝ] H} {T : D → H → H} {θ : D} :
    (paramTag G T θ).1 = .pos ↔ forwardDrift G T θ ≠ 0 := by
  classical
  rw [paramTag_def]
  dsimp only
  split_ifs with h
  · exact iff_of_false (by decide) (not_not_intro h)
  · exact iff_of_true rfl h

/-- The attainment component of `paramTag G T θ` is `.fin` if and only if
`forwardDrift G T θ ∈ Set.range (residualMap T θ)`. -/
@[simp, grind =]
theorem snd_paramTag_eq_fin_iff {G : D → H →L[ℝ] H} {T : D → H → H} {θ : D} :
    (paramTag G T θ).2 = .fin ↔ forwardDrift G T θ ∈ Set.range (residualMap T θ) := by
  classical
  rw [paramTag_def]
  dsimp only
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The attainment component of `paramTag G T θ` is `.inf` if and only if
`forwardDrift G T θ ∉ Set.range (residualMap T θ)`. -/
@[simp, grind =]
theorem snd_paramTag_eq_inf_iff {G : D → H →L[ℝ] H} {T : D → H → H} {θ : D} :
    (paramTag G T θ).2 = .inf ↔ forwardDrift G T θ ∉ Set.range (residualMap T θ) := by
  classical
  rw [paramTag_def]
  dsimp only
  split_ifs with h
  · exact iff_of_false (by decide) (not_not_intro h)
  · exact iff_of_true rfl h

/-- Characterization of `paramTag G T θ = (.zero, .fin)` in terms of vanishing and attainment of
`forwardDrift G T θ`. -/
theorem paramTag_eq_zero_fin_iff {G : D → H →L[ℝ] H} {T : D → H → H} {θ : D} :
    paramTag G T θ = (.zero, .fin) ↔
      forwardDrift G T θ = 0 ∧ forwardDrift G T θ ∈ Set.range (residualMap T θ) := by
  rw [Prod.ext_iff, fst_paramTag_eq_zero_iff, snd_paramTag_eq_fin_iff]

/-- Shifted fixed-point set $V_\theta = \{z \in H \mid \delta_\theta(z) = v_\theta\}$, consisting
of all states attaining the forward drift of $T_\theta$. -/
def shiftedFixedSet (G : D → H →L[ℝ] H) (T : D → H → H) (θ : D) : Set H :=
  {z : H | residualMap T θ z = forwardDrift G T θ}

/-- Definitional equality for `shiftedFixedSet`. -/
theorem shiftedFixedSet_def (G : D → H →L[ℝ] H) (T : D → H → H) (θ : D) :
    shiftedFixedSet G T θ = {z : H | residualMap T θ z = forwardDrift G T θ} := rfl

/-- Membership characterization for `shiftedFixedSet`. -/
@[simp, grind =]
theorem mem_shiftedFixedSet_iff {G : D → H →L[ℝ] H} {T : D → H → H} {θ : D} {z : H} :
    z ∈ shiftedFixedSet G T θ ↔ residualMap T θ z = forwardDrift G T θ := Iff.rfl

/-- `shiftedFixedSet G T θ` coincides with the fixed-point set of the drift-shifted operator
$z \mapsto T_\theta(z) - v_\theta$. -/
theorem shiftedFixedSet_eq_fixedPoints_sub_forwardDrift (G : D → H →L[ℝ] H) (T : D → H → H)
    (θ : D) :
    shiftedFixedSet G T θ = fixedPoints (fun z ↦ T θ z - forwardDrift G T θ) := by
  ext z
  simp only [mem_shiftedFixedSet_iff, residualMap_apply, Function.mem_fixedPoints_iff]
  constructor <;> intro h
  · rw [← h]; abel
  · calc T θ z - z
        = (T θ z - forwardDrift G T θ) - z + forwardDrift G T θ := by abel
      _ = forwardDrift G T θ := by rw [h, sub_self, zero_add]

/-- The shifted fixed-point set $V_\theta$ is nonempty if and only if the attainment component of
`paramTag G T θ` is `.fin`. -/
theorem shiftedFixedSet_nonempty_iff_snd_paramTag_eq_fin {G : D → H →L[ℝ] H} {T : D → H → H}
    {θ : D} :
    (shiftedFixedSet G T θ).Nonempty ↔ (paramTag G T θ).2 = .fin := by
  rw [snd_paramTag_eq_fin_iff, Set.range, Set.Nonempty]
  rfl

/-- Whenever the sign component of `paramTag G T θ` is `.zero`, the shifted fixed-point set
$V_\theta$ coincides with $\mathrm{Fix}(T_\theta)$. -/
theorem shiftedFixedSet_eq_fixedPoints_of_fst_paramTag_eq_zero {G : D → H →L[ℝ] H}
    {T : D → H → H} {θ : D} (h : (paramTag G T θ).1 = .zero) :
    shiftedFixedSet G T θ = fixedPoints (T θ) := by
  ext z
  rw [mem_shiftedFixedSet_iff, fst_paramTag_eq_zero_iff.mp h,
    residualMap_eq_zero_iff_mem_fixedPoints]

/-- Whenever `paramTag G T θ = (.zero, .fin)`, the shifted fixed-point set $V_\theta$ coincides
with $\mathrm{Fix}(T_\theta)$. -/
theorem shiftedFixedSet_eq_fixedPoints_of_paramTag_zero_fin {G : D → H →L[ℝ] H}
    {T : D → H → H} {θ : D} (h : paramTag G T θ = (.zero, .fin)) :
    shiftedFixedSet G T θ = fixedPoints (T θ) :=
  shiftedFixedSet_eq_fixedPoints_of_fst_paramTag_eq_zero (congrArg Prod.fst h)

end ParamTagAndShiftedFixedSet

section ParamTagKKT

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under `StandingAssumptions` on a complete state space $H$, for every $\theta \in U$,
$\mathrm{tag}(\theta) = (0, \mathrm{fin})$ if and only if $\theta \in \mathcal{D}_{\mathrm{KKT}}$.
-/
theorem paramTag_eq_zero_fin_iff_mem_kktDomain {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U) {θ : ConicLPParam X Y} (hθ : θ ∈ U) :
    paramTag G T θ = (.zero, .fin) ↔ θ ∈ kktDomain K := by
  rw [paramTag_eq_zero_fin_iff, forwardDrift_apply,
    show residualMap T θ = fun z : H ↦ T θ z - z from funext (residualMap_apply T θ),
    metricForwardDrift_eq_zero_and_mem_range_iff_fixedPoints_nonempty
      (hAss.metric_op θ hθ) (hAss.metric_averaged θ hθ),
    hAss.fix_nonempty_iff θ hθ]

end ParamTagKKT

end ForwardDriftAndTags

/-! ### 2. Afterimage Slow Region Families and the Three Sufficient Regimes -/

section AfterimageSlowRegions

section GeneralASR

variable {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An **afterimage slow region (ASR) family** $\{\mathcal{S}_\varepsilon\}$ for a center parameter
family $\{\theta_\varepsilon^{\mathrm{c}}\}$ with respect to a petal parameter family
$\{\theta_\varepsilon^{\mathrm{p}}\}$ is a slow region family of
$\{\theta_\varepsilon^{\mathrm{c}}\}$ along which the petal drift defect
$\|\delta_{\theta_\varepsilon^{\mathrm{p}}}(z) - v_{\theta_\varepsilon^{\mathrm{p}}}\|$ is
uniformly bounded by a nonnegative modulus $\mu_\varepsilon \to 0$ as $\varepsilon \downarrow 0$. -/
def IsAfterimageSlowRegionFamily (G : D → H →L[ℝ] H) (T : D → H → H) (θc θp : ℝ → D)
    (S : ℝ → Set H) : Prop :=
  IsSlowRegionFamily T θc S ∧
    ∃ μ : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ μ ε) ∧
      Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S ε,
        ‖residualMap T (θp ε) z - forwardDrift G T (θp ε)‖ ≤ μ ε

/-- Definitional equality for `IsAfterimageSlowRegionFamily`. -/
theorem isAfterimageSlowRegionFamily_def (G : D → H →L[ℝ] H) (T : D → H → H) (θc θp : ℝ → D)
    (S : ℝ → Set H) :
    IsAfterimageSlowRegionFamily G T θc θp S =
      (IsSlowRegionFamily T θc S ∧
        ∃ μ : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ μ ε) ∧
          Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S ε,
            ‖residualMap T (θp ε) z - forwardDrift G T (θp ε)‖ ≤ μ ε) := rfl

/-- Unfolding equivalence for `IsAfterimageSlowRegionFamily`. -/
@[simp, grind =]
theorem isAfterimageSlowRegionFamily_iff {G : D → H →L[ℝ] H} {T : D → H → H} {θc θp : ℝ → D}
    {S : ℝ → Set H} :
    IsAfterimageSlowRegionFamily G T θc θp S ↔
      IsSlowRegionFamily T θc S ∧
        ∃ μ : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ μ ε) ∧
          Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S ε,
            ‖residualMap T (θp ε) z - forwardDrift G T (θp ε)‖ ≤ μ ε := Iff.rfl

/-- Projection from `IsAfterimageSlowRegionFamily` to `IsSlowRegionFamily`. -/
theorem IsAfterimageSlowRegionFamily.isSlowRegionFamily {G : D → H →L[ℝ] H} {T : D → H → H}
    {θc θp : ℝ → D} {S : ℝ → Set H} (h : IsAfterimageSlowRegionFamily G T θc θp S) :
    IsSlowRegionFamily T θc S := h.1

/-- **Strengthened triangle-inequality certificate for afterimage slow region families**: if
$\mathcal{S}_\varepsilon$ is eventually nonempty and disjoint from
$\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})$, the petal drift defect satisfies
$\|\delta_{\theta_\varepsilon^{\mathrm{p}}}(z) - v_{\theta_\varepsilon^{\mathrm{p}}}\| \le
\mu_\varepsilon$ with $0 \le \mu_\varepsilon \to 0$, and
$\|\delta_{\theta_\varepsilon^{\mathrm{p}}}(z)\| +
\|\delta_{\theta_\varepsilon^{\mathrm{p}}}(z) - \delta_{\theta_\varepsilon^{\mathrm{c}}}(z)\| \le
\hat{\rho}_\varepsilon\,\mathrm{dist}(z, \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}))$ with
$0 \le \hat{\rho}_\varepsilon \to 0$, then $\{\mathcal{S}_\varepsilon\}$ is an ASR family with
$\rho_\varepsilon \le \hat{\rho}_\varepsilon$ eventually. -/
theorem isAfterimageSlowRegionFamily_of_strength {G : D → H →L[ℝ] H} {T : D → H → H}
    {θc θp : ℝ → D} {S : ℝ → Set H} {μ ρ_hat : ℝ → ℝ}
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (S ε).Nonempty ∧ Disjoint (S ε) (fixedPoints (T (θc ε))))
    (hμ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ μ ε)
    (hμ_tendsto : Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hμ_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S ε,
      ‖residualMap T (θp ε) z - forwardDrift G T (θp ε)‖ ≤ μ ε)
    (hρ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ρ_hat ε)
    (hρ_tendsto : Tendsto ρ_hat (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hstrength : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S ε,
      ‖residualMap T (θp ε) z‖ + ‖residualMap T (θp ε) z - residualMap T (θc ε) z‖ ≤
        ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε)))) :
    IsAfterimageSlowRegionFamily G T θc θp S ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), vanishingModulus T θc S ε ≤ ρ_hat ε := by
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S ε,
      ‖residualMap T (θc ε) z‖ ≤ ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε))) := by
    refine hstrength.mono fun ε hε z hz ↦ ?_
    have htri : ‖residualMap T (θc ε) z‖ ≤
        ‖residualMap T (θp ε) z‖ + ‖residualMap T (θp ε) z - residualMap T (θc ε) z‖ := by
      simpa only [sub_sub_cancel] using
        norm_sub_le (residualMap T (θp ε) z) (residualMap T (θp ε) z - residualMap T (θc ε) z)
    exact htri.trans (hε z hz)
  obtain ⟨hSR, hle⟩ := isSlowRegionFamily_of_majorant hS hρ_nonneg hbound hρ_tendsto
  exact ⟨⟨hSR, μ, hμ_nonneg, hμ_tendsto, hμ_bound⟩, hle⟩

end GeneralASR

/-! #### 2.1. Face Selection Cases -/

section FaceSelection

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Face selection theorem for afterimage slow regions**: if $\mathrm{tag}(\bar{\theta}) =
(0, \mathrm{fin})$, $\mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}}) \to F$ in the
Painlevé–Kuratowski sense where $F$ is a proper face of $\mathrm{Fix}(T_{\bar{\theta}})$, and
$S \subseteq \mathrm{Fix}(T_{\bar{\theta}})$ is nonempty, bounded, and strictly separated from $F$
($\inf_{z \in S} \mathrm{dist}(z, F) > 0$), then the constant family $\varepsilon \mapsto S$ is an
afterimage slow region family with respect to the frozen petal $\varepsilon \mapsto \bar{\theta}$
satisfying $\rho_\varepsilon = O(\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|)$. -/
theorem isAfterimageSlowRegionFamily_faceSelection {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θc : ℝ → ConicLPParam X Y} {F S : Set H}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hCenter : IsCenterFamily K U θbar θc)
    (htag : paramTag G T θbar = (.zero, .fin))
    (hPK : PainleveKuratowskiTendsto (fun ε ↦ fixedPoints (T (θc ε))) (𝓝[>] (0 : ℝ)) F)
    (hF : IsProperFace (fixedPoints (T θbar)) F)
    (hS_sub : S ⊆ fixedPoints (T θbar))
    (hS_ne : S.Nonempty)
    (hS_bdd : IsBounded S)
    (hS_sep : 0 < sInf ((fun z ↦ Metric.infDist z F) '' S)) :
    IsAfterimageSlowRegionFamily G T θc (fun _ ↦ θbar) (fun _ ↦ S) ∧
      vanishingModulus T θc (fun _ ↦ S) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ‖θc ε - θbar‖) := by
  let d_star : ℝ := sInf ((fun z ↦ Metric.infDist z F) '' S)
  let d : ℝ → ℝ := fun ε ↦ sInf ((fun z ↦ Metric.infDist z (fixedPoints (T (θc ε)))) '' S)
  have hd_tendsto : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 d_star) :=
    tendsto_sInf_infDist_of_painleveKuratowskiTendsto hPK hF.nonempty hS_ne hS_bdd
  have hd_half_pos : 0 < d_star / 2 := half_pos hS_sep
  have hd_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), d_star / 2 ≤ d ε :=
    ((tendsto_order.mp hd_tendsto).1 (d_star / 2) (half_lt_self hS_sep)).mono fun _ h ↦ h.le
  obtain ⟨R₀, hR₀⟩ := hS_bdd.subset_closedBall (0 : H)
  let r_S : ℝ := max R₀ 0
  have hr_S_nn : 0 ≤ r_S := le_max_right R₀ 0
  have hnorm_le_rS : ∀ z ∈ S, ‖z‖ ≤ r_S := fun z hz ↦ by
    have h1 : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hz
    exact h1.trans (le_max_left R₀ 0)
  have hL_nn : 0 ≤ L_U r_S := hAss.affine_modulus.nonneg_of_nonneg hr_S_nn
  let C : ℝ := L_U r_S / (d_star / 2)
  have hC_nn : 0 ≤ C := div_nonneg hL_nn hd_half_pos.le
  let ρ_hat : ℝ → ℝ := fun ε ↦ C * ‖θc ε - θbar‖
  have hv0 : forwardDrift G T θbar = 0 := fst_paramTag_eq_zero_iff.mp (congrArg Prod.fst htag)
  have hδ0 : ∀ z ∈ S, residualMap T θbar z = 0 := fun z hz ↦
    (residualMap_eq_zero_iff_mem_fixedPoints T θbar z).mpr (hS_sub hz)
  have hS_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.Nonempty ∧ Disjoint S (fixedPoints (T (θc ε))) := by
    refine hd_ge.mono fun ε hε ↦ ⟨hS_ne, Set.disjoint_left.mpr fun z hz hzV ↦ ?_⟩
    have hbdd_below : BddBelow ((fun w ↦ Metric.infDist w (fixedPoints (T (θc ε)))) '' S) :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Metric.infDist_nonneg⟩
    have hle : d ε ≤ Metric.infDist z (fixedPoints (T (θc ε))) := csInf_le hbdd_below ⟨z, hz, rfl⟩
    exact (hd_half_pos.trans_le (hε.trans hle)).ne' (Metric.infDist_zero_of_mem hzV)
  have hμ_bound : ∀ᶠ _ in 𝓝[>] (0 : ℝ), ∀ z ∈ S,
      ‖residualMap T θbar z - forwardDrift G T θbar‖ ≤ (0 : ℝ) :=
    Eventually.of_forall fun _ z hz ↦ by rw [hδ0 z hz, hv0, sub_self, norm_zero]
  have hρ_tendsto : Tendsto ρ_hat (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [ρ_hat] using (tendsto_iff_norm_sub_tendsto_zero.mp hCenter.tendsto_limit).const_mul C
  have hstrength : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S,
      ‖residualMap T θbar z‖ + ‖residualMap T θbar z - residualMap T (θc ε) z‖ ≤
        ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε))) := by
    filter_upwards [hCenter.eventually_mem, hd_ge] with ε ⟨hθU, _⟩ hdε z hz
    have hbdd_below : BddBelow ((fun w ↦ Metric.infDist w (fixedPoints (T (θc ε)))) '' S) :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Metric.infDist_nonneg⟩
    have hdz : d_star / 2 ≤ Metric.infDist z (fixedPoints (T (θc ε))) :=
      hdε.trans (csInf_le hbdd_below ⟨z, hz, rfl⟩)
    have hfirst : ‖residualMap T θbar z‖ = 0 := by rw [hδ0 z hz, norm_zero]
    rw [hfirst, zero_add, norm_sub_rev]
    calc ‖residualMap T (θc ε) z - residualMap T θbar z‖
        ≤ L_U ‖z‖ * ‖θc ε - θbar‖ := hAss.norm_residualMap_sub_le hθU hCenter.mem_limit z
      _ ≤ L_U r_S * ‖θc ε - θbar‖ :=
          mul_le_mul_of_nonneg_right (hAss.affine_modulus.mono (hnorm_le_rS z hz))
            (norm_nonneg _)
      _ = ρ_hat ε * (d_star / 2) := by
          dsimp only [ρ_hat, C]
          rw [mul_right_comm, div_mul_cancel₀ _ hd_half_pos.ne']
      _ ≤ ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε))) :=
          mul_le_mul_of_nonneg_left hdz (mul_nonneg hC_nn (norm_nonneg _))
  obtain ⟨hASR, hle⟩ := isAfterimageSlowRegionFamily_of_strength (G := G) (θp := fun _ ↦ θbar)
    hS_ev (Eventually.of_forall fun _ ↦ le_rfl) tendsto_const_nhds hμ_bound
    (Eventually.of_forall fun _ ↦ mul_nonneg hC_nn (norm_nonneg _)) hρ_tendsto hstrength
  refine ⟨hASR, IsBigO.of_bound C (hle.mono fun ε hε ↦ ?_)⟩
  rw [Real.norm_of_nonneg (vanishingModulus_nonneg T θc (fun _ ↦ S) ε),
    Real.norm_of_nonneg (norm_nonneg _)]
  exact hε

end FaceSelection

/-! #### 2.2. Hölder Sensitivity Cases -/

section HolderSensitivity

/-- Explicit slow-region ball slice
$\mathcal{S}_\varepsilon = V_{\theta_\varepsilon^{\mathrm{p}}} \cap
\overline{B}(z_\varepsilon, \alpha\,\mathrm{dist}(z_\varepsilon,
\mathrm{Fix}(T_{\bar{\theta}})))$ of arbitrary relative radius $\alpha \in (0, 1)$ used in the
Hölder sensitivity theorem. -/
noncomputable def holderRegionAlpha {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (θp : ℝ → D) (z : ℝ → H) (α : ℝ)
    (ε : ℝ) : Set H :=
  shiftedFixedSet G T (θp ε) ∩
    Metric.closedBall (z ε) (α * Metric.infDist (z ε) (fixedPoints (T θbar)))

/-- Definitional equality for `holderRegionAlpha`. -/
theorem holderRegionAlpha_def {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (θp : ℝ → D) (z : ℝ → H) (α : ℝ)
    (ε : ℝ) :
    holderRegionAlpha G T θbar θp z α ε =
      shiftedFixedSet G T (θp ε) ∩
        Metric.closedBall (z ε) (α * Metric.infDist (z ε) (fixedPoints (T θbar))) := rfl

/-- Membership characterization for `holderRegionAlpha`. -/
@[simp, grind =]
theorem mem_holderRegionAlpha_iff {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : D → H →L[ℝ] H} {T : D → H → H} {θbar : D} {θp : ℝ → D} {z : ℝ → H} {α ε : ℝ} {w : H} :
    w ∈ holderRegionAlpha G T θbar θp z α ε ↔
      residualMap T (θp ε) w = forwardDrift G T (θp ε) ∧
        dist w (z ε) ≤ α * Metric.infDist (z ε) (fixedPoints (T θbar)) :=
  Iff.rfl

/-- Explicit slow-region ball slice
$\mathcal{S}_\varepsilon = V_{\theta_\varepsilon^{\mathrm{p}}} \cap
\overline{B}(z_\varepsilon, \tfrac{1}{2}\,\mathrm{dist}(z_\varepsilon,
\mathrm{Fix}(T_{\bar{\theta}})))$ specializing `holderRegionAlpha` at $\alpha = 1 / 2$. -/
noncomputable def holderRegion {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (θp : ℝ → D) (z : ℝ → H) (ε : ℝ) :
    Set H :=
  holderRegionAlpha G T θbar θp z (1 / 2) ε

/-- Definitional equality for `holderRegion`. -/
theorem holderRegion_def {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (θp : ℝ → D) (z : ℝ → H) (ε : ℝ) :
    holderRegion G T θbar θp z ε =
      shiftedFixedSet G T (θp ε) ∩
        Metric.closedBall (z ε) ((1 / 2) * Metric.infDist (z ε) (fixedPoints (T θbar))) := rfl

/-- Specialization identity relating `holderRegion` and `holderRegionAlpha` at $\alpha = 1 / 2$. -/
theorem holderRegion_eq_holderRegionAlpha {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (θp : ℝ → D)
    (z : ℝ → H) :
    holderRegion G T θbar θp z = holderRegionAlpha G T θbar θp z (1 / 2) := rfl

/-- Membership characterization for `holderRegion`. -/
@[simp, grind =]
theorem mem_holderRegion_iff {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : D → H →L[ℝ] H} {T : D → H → H} {θbar : D} {θp : ℝ → D} {z : ℝ → H} {ε : ℝ} {w : H} :
    w ∈ holderRegion G T θbar θp z ε ↔
      residualMap T (θp ε) w = forwardDrift G T (θp ε) ∧
        dist w (z ε) ≤ (1 / 2) * Metric.infDist (z ε) (fixedPoints (T θbar)) :=
  Iff.rfl

section HolderSensitivityStanding

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isAfterimageSlowRegionFamily_holderRegionAlpha_core {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θp : ℝ → ConicLPParam X Y} {z : ℝ → H} {γ a K_lip : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hPetal : IsPetalFamily U θbar θp)
    (htag_bar : paramTag G T θbar = (.zero, .fin))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hθp_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ≠ θbar)
    (htag_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), paramTag G T (θp ε) = (.zero, .fin))
    (hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ shiftedFixedSet G T (θp ε))
    (hz_dist : (fun ε ↦ Metric.infDist (z ε) (fixedPoints (T θbar))) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ‖θp ε - θbar‖ ^ γ))
    (hK_nn : 0 ≤ K_lip)
    (hlip_on : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ holderRegionAlpha G T θbar θp z a ε,
      ‖residualMap T (θp ε) w - residualMap T θbar w‖ ≤ K_lip * ‖θp ε - θbar‖) :
    IsAfterimageSlowRegionFamily G T (fun _ ↦ θbar) θp (holderRegionAlpha G T θbar θp z a) ∧
      vanishingModulus T (fun _ ↦ θbar) (holderRegionAlpha G T θbar θp z a) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ‖θp ε - θbar‖ ^ (1 - γ)) := by
  have hV_ne : (fixedPoints (T θbar)).Nonempty :=
    (hAss.fix_nonempty_iff θbar hPetal.mem_limit).mpr
      ((paramTag_eq_zero_fin_iff_mem_kktDomain hAss hPetal.mem_limit).mp htag_bar)
  obtain ⟨c₀, hc₀_pos, hc₀_ev⟩ := isBigO_iff''.mp hz_dist.2
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  let c : ℝ := (1 - a) * c₀
  have hc_pos : 0 < c := mul_pos h1a hc₀_pos
  let C : ℝ := K_lip / c
  have hC_nn : 0 ≤ C := div_nonneg hK_nn hc_pos.le
  let ρ_hat : ℝ → ℝ := fun ε ↦ C * ‖θp ε - θbar‖ ^ (1 - γ)
  have hdist_lower : ∀ {ε : ℝ} {w : H},
      dist w (z ε) ≤ a * Metric.infDist (z ε) (fixedPoints (T θbar)) →
        (1 - a) * Metric.infDist (z ε) (fixedPoints (T θbar)) ≤
          Metric.infDist w (fixedPoints (T θbar)) := by
    intro ε w hw
    refine (Metric.le_infDist hV_ne).mpr fun v hv ↦ ?_
    have hzv : Metric.infDist (z ε) (fixedPoints (T θbar)) ≤ dist (z ε) v :=
      Metric.infDist_le_dist_of_mem hv
    have htri : dist (z ε) v ≤ dist w (z ε) + dist w v := by
      rw [dist_comm w (z ε)]; exact dist_triangle (z ε) w v
    linarith
  have hS_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (holderRegionAlpha G T θbar θp z a ε).Nonempty ∧
        Disjoint (holderRegionAlpha G T θbar θp z a ε) (fixedPoints (T θbar)) := by
    filter_upwards [hz_mem, hθp_ne, hc₀_ev] with ε hzε hne hc₀ε
    have hz_in : z ε ∈ holderRegionAlpha G T θbar θp z a ε :=
      ⟨hzε, Metric.mem_closedBall_self (mul_nonneg ha.1.le Metric.infDist_nonneg)⟩
    refine ⟨⟨z ε, hz_in⟩, Set.disjoint_left.mpr fun w hw hwV ↦ ?_⟩
    have hw_dist : dist w (z ε) ≤ a * Metric.infDist (z ε) (fixedPoints (T θbar)) :=
      Metric.mem_closedBall.mp hw.2
    have hh_pos : 0 < ‖θp ε - θbar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hrpow_pos : 0 < ‖θp ε - θbar‖ ^ γ := Real.rpow_pos_of_pos hh_pos γ
    rw [Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg Metric.infDist_nonneg] at hc₀ε
    have hd_pos : 0 < (1 - a) * Metric.infDist (z ε) (fixedPoints (T θbar)) :=
      mul_pos h1a ((mul_pos hc₀_pos hrpow_pos).trans_le hc₀ε)
    exact (hd_pos.trans_le (hdist_lower hw_dist)).ne' (Metric.infDist_zero_of_mem hwV)
  have hμ_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ holderRegionAlpha G T θbar θp z a ε,
      ‖residualMap T (θp ε) w - forwardDrift G T (θp ε)‖ ≤ (0 : ℝ) := by
    refine Eventually.of_forall fun ε w hw ↦ ?_
    rw [hw.1, sub_self, norm_zero]
  have hρ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ρ_hat ε :=
    Eventually.of_forall fun ε ↦
      mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) (1 - γ))
  have hρ_tendsto : Tendsto ρ_hat (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh0 : Tendsto (fun ε ↦ ‖θp ε - θbar‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hPetal.tendsto_limit
    simpa [ρ_hat] using (hh0.rpow_const_nhds_zero (sub_pos.mpr hγ.2)).const_mul C
  have hstrength : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ holderRegionAlpha G T θbar θp z a ε,
      ‖residualMap T (θp ε) w‖ + ‖residualMap T (θp ε) w - residualMap T θbar w‖ ≤
        ρ_hat ε * Metric.infDist w (fixedPoints (T θbar)) := by
    filter_upwards [htag_p, hθp_ne, hc₀_ev, hlip_on] with ε htagε hne hc₀ε hlipε w hw
    have hw_dist : dist w (z ε) ≤ a * Metric.infDist (z ε) (fixedPoints (T θbar)) :=
      Metric.mem_closedBall.mp hw.2
    have hv_p0 : forwardDrift G T (θp ε) = 0 :=
      fst_paramTag_eq_zero_iff.mp (congrArg Prod.fst htagε)
    have hδ_p0 : residualMap T (θp ε) w = 0 := hw.1.trans hv_p0
    have hh_pos : 0 < ‖θp ε - θbar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hrpow_pos : 0 < ‖θp ε - θbar‖ ^ γ := Real.rpow_pos_of_pos hh_pos γ
    rw [Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg Metric.infDist_nonneg] at hc₀ε
    have hdw_ge : c * ‖θp ε - θbar‖ ^ γ ≤ Metric.infDist w (fixedPoints (T θbar)) := by
      calc c * ‖θp ε - θbar‖ ^ γ
          = (1 - a) * (c₀ * ‖θp ε - θbar‖ ^ γ) := by dsimp only [c]; ring
        _ ≤ (1 - a) * Metric.infDist (z ε) (fixedPoints (T θbar)) :=
            mul_le_mul_of_nonneg_left hc₀ε h1a.le
        _ ≤ Metric.infDist w (fixedPoints (T θbar)) := hdist_lower hw_dist
    have hfirst : ‖residualMap T (θp ε) w‖ = 0 := by rw [hδ_p0, norm_zero]
    rw [hfirst, zero_add]
    calc ‖residualMap T (θp ε) w - residualMap T θbar w‖
        ≤ K_lip * ‖θp ε - θbar‖ := hlipε w hw
      _ = K_lip * (‖θp ε - θbar‖ ^ (1 - γ) * ‖θp ε - θbar‖ ^ γ) := by
          rw [← Real.rpow_add hh_pos (1 - γ) γ, sub_add_cancel, Real.rpow_one]
      _ = ρ_hat ε * (c * ‖θp ε - θbar‖ ^ γ) := by
          dsimp only [ρ_hat, C]; field_simp [hc_pos.ne']
      _ ≤ ρ_hat ε * Metric.infDist w (fixedPoints (T θbar)) :=
          mul_le_mul_of_nonneg_left hdw_ge
            (mul_nonneg hC_nn (Real.rpow_nonneg hh_pos.le (1 - γ)))
  obtain ⟨hASR, hle⟩ := isAfterimageSlowRegionFamily_of_strength
    (G := G) (θc := fun _ ↦ θbar) (θp := θp)
    hS_ev (Eventually.of_forall fun _ ↦ le_rfl) tendsto_const_nhds hμ_bound
    hρ_nonneg hρ_tendsto hstrength
  refine ⟨hASR, IsBigO.of_bound C (hle.mono fun ε hε ↦ ?_)⟩
  rw [Real.norm_of_nonneg (vanishingModulus_nonneg T (fun _ ↦ θbar) _ ε),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) (1 - γ))]
  exact hε

/-- **Explicit `holderRegionAlpha` certificate under bounded witnesses**: for any relative radius
$a \in (0, 1)$, if $\mathrm{tag}(\bar{\theta}) = (0, \mathrm{fin})$, $\gamma \in (0, 1)$,
eventually $\theta_\varepsilon^{\mathrm{p}} \ne \bar{\theta}$ with
$\mathrm{tag}(\theta_\varepsilon^{\mathrm{p}}) = (0, \mathrm{fin})$, and bounded witnesses
$z_\varepsilon \in V_{\theta_\varepsilon^{\mathrm{p}}}$ satisfy
$\mathrm{dist}(z_\varepsilon, \mathrm{Fix}(T_{\bar{\theta}})) =
\Theta(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^\gamma)$, then
`holderRegionAlpha G T θbar θp z a` forms an afterimage slow region family with
$\rho_\varepsilon = O(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^{1 - \gamma})$. -/
theorem isAfterimageSlowRegionFamily_holderRegionAlpha {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θp : ℝ → ConicLPParam X Y} {z : ℝ → H} {γ a : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hPetal : IsPetalFamily U θbar θp)
    (htag_bar : paramTag G T θbar = (.zero, .fin))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hθp_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ≠ θbar)
    (htag_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), paramTag G T (θp ε) = (.zero, .fin))
    (hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ shiftedFixedSet G T (θp ε))
    (hz_bdd : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖z ε‖ ≤ B)
    (hz_dist : (fun ε ↦ Metric.infDist (z ε) (fixedPoints (T θbar))) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ‖θp ε - θbar‖ ^ γ)) :
    IsAfterimageSlowRegionFamily G T (fun _ ↦ θbar) θp (holderRegionAlpha G T θbar θp z a) ∧
      vanishingModulus T (fun _ ↦ θbar) (holderRegionAlpha G T θbar θp z a) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ‖θp ε - θbar‖ ^ (1 - γ)) := by
  obtain ⟨B, hB_ev⟩ := hz_bdd
  obtain ⟨C₀, hC₀_pos, hC₀_ev⟩ := isBigO_iff'.mp hz_dist.1
  let R : ℝ := max B 0 + a * C₀
  have hR_nn : 0 ≤ R := add_nonneg (le_max_right B 0) (mul_nonneg ha.1.le hC₀_pos.le)
  have hh_gamma_tendsto : Tendsto (fun ε ↦ ‖θp ε - θbar‖ ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hPetal.tendsto_limit).rpow_const_nhds_zero hγ.1
  have hh_gamma_le1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖θp ε - θbar‖ ^ γ ≤ 1 :=
    ((tendsto_order.mp hh_gamma_tendsto).2 1 zero_lt_one).mono fun _ h ↦ h.le
  refine isAfterimageSlowRegionFamily_holderRegionAlpha_core hAss hPetal htag_bar hγ ha hθp_ne
    htag_p hz_mem hz_dist (hAss.affine_modulus.nonneg_of_nonneg hR_nn) ?_
  filter_upwards [hPetal.eventually_mem, hB_ev, hC₀_ev, hh_gamma_le1] with
    ε hθpU hzB hC₀ε hγ1 w hw
  rw [Real.norm_of_nonneg Metric.infDist_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ)] at hC₀ε
  have hw_rad : ‖w - z ε‖ ≤ a * C₀ := by
    have h1 : ‖w - z ε‖ ≤ a * Metric.infDist (z ε) (fixedPoints (T θbar)) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hw.2
    have h2 : Metric.infDist (z ε) (fixedPoints (T θbar)) ≤ C₀ :=
      hC₀ε.trans (mul_le_of_le_one_right hC₀_pos.le hγ1)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 ha.1.le)
  have hw_norm : ‖w‖ ≤ R := by
    have htri : ‖w‖ ≤ ‖z ε‖ + ‖w - z ε‖ := by
      simpa only [add_sub_cancel] using norm_add_le (z ε) (w - z ε)
    exact htri.trans (add_le_add (hzB.trans (le_max_left B 0)) hw_rad)
  exact (hAss.norm_residualMap_sub_le hθpU hPetal.mem_limit w).trans
    (mul_le_mul_of_nonneg_right (hAss.affine_modulus.mono hw_norm) (norm_nonneg _))

/-- **Explicit `holderRegion` certificate under bounded witnesses**: if
$\mathrm{tag}(\bar{\theta}) = (0, \mathrm{fin})$, $\gamma \in (0, 1)$, eventually
$\theta_\varepsilon^{\mathrm{p}} \ne \bar{\theta}$ with
$\mathrm{tag}(\theta_\varepsilon^{\mathrm{p}}) = (0, \mathrm{fin})$, and bounded witnesses
$z_\varepsilon \in V_{\theta_\varepsilon^{\mathrm{p}}}$ satisfy
$\mathrm{dist}(z_\varepsilon, \mathrm{Fix}(T_{\bar{\theta}})) =
\Theta(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^\gamma)$, then `holderRegion` forms an
afterimage slow region family with $\rho_\varepsilon =
O(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^{1 - \gamma})$. -/
theorem isAfterimageSlowRegionFamily_holderRegion {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θp : ℝ → ConicLPParam X Y} {z : ℝ → H} {γ : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hPetal : IsPetalFamily U θbar θp)
    (htag_bar : paramTag G T θbar = (.zero, .fin))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hθp_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ≠ θbar)
    (htag_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), paramTag G T (θp ε) = (.zero, .fin))
    (hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ shiftedFixedSet G T (θp ε))
    (hz_bdd : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖z ε‖ ≤ B)
    (hz_dist : (fun ε ↦ Metric.infDist (z ε) (fixedPoints (T θbar))) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ‖θp ε - θbar‖ ^ γ)) :
    IsAfterimageSlowRegionFamily G T (fun _ ↦ θbar) θp (holderRegion G T θbar θp z) ∧
      vanishingModulus T (fun _ ↦ θbar) (holderRegion G T θbar θp z) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ‖θp ε - θbar‖ ^ (1 - γ)) :=
  isAfterimageSlowRegionFamily_holderRegionAlpha hAss hPetal htag_bar hγ
    ⟨by norm_num, by norm_num⟩ hθp_ne htag_p hz_mem hz_bdd hz_dist

/-- **Hölder sensitivity theorem for afterimage slow regions (bounded witnesses)**: under
`StandingAssumptions`, if $\mathrm{tag}(\bar{\theta}) = (0, \mathrm{fin})$, $\gamma \in (0, 1)$,
and eventually $\theta_\varepsilon^{\mathrm{p}} \ne \bar{\theta}$ with
$\mathrm{tag}(\theta_\varepsilon^{\mathrm{p}}) = (0, \mathrm{fin})$ and bounded witnesses
$z_\varepsilon \in V_{\theta_\varepsilon^{\mathrm{p}}}$ satisfying
$\mathrm{dist}(z_\varepsilon, \mathrm{Fix}(T_{\bar{\theta}})) =
\Theta(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^\gamma)$, then there exists an afterimage
slow region family $\{\mathcal{S}_\varepsilon\}$ for the frozen center
$\varepsilon \mapsto \bar{\theta}$ with
$\rho_\varepsilon = O(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^{1 - \gamma})$. -/
theorem exists_isAfterimageSlowRegionFamily_holderSensitivity {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θp : ℝ → ConicLPParam X Y} {z : ℝ → H} {γ : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hPetal : IsPetalFamily U θbar θp)
    (htag_bar : paramTag G T θbar = (.zero, .fin))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hθp_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ≠ θbar)
    (htag_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), paramTag G T (θp ε) = (.zero, .fin))
    (hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ shiftedFixedSet G T (θp ε))
    (hz_bdd : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖z ε‖ ≤ B)
    (hz_dist : (fun ε ↦ Metric.infDist (z ε) (fixedPoints (T θbar))) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ‖θp ε - θbar‖ ^ γ)) :
    ∃ S : ℝ → Set H,
      IsAfterimageSlowRegionFamily G T (fun _ ↦ θbar) θp S ∧
        vanishingModulus T (fun _ ↦ θbar) S =O[𝓝[>] (0 : ℝ)]
          (fun ε ↦ ‖θp ε - θbar‖ ^ (1 - γ)) :=
  ⟨holderRegion G T θbar θp z, isAfterimageSlowRegionFamily_holderRegion
    hAss hPetal htag_bar hγ hθp_ne htag_p hz_mem hz_bdd hz_dist⟩

/-- **Explicit `holderRegionAlpha` certificate under state-uniform residual Lipschitz continuity**:
for any relative radius $a \in (0, 1)$, under `HasUniformResidualLip U T l_U`,
`holderRegionAlpha G T θbar θp z a` forms an afterimage slow region family with
$\rho_\varepsilon = O(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^{1 - \gamma})$ without
requiring norm boundedness of the witnesses $z_\varepsilon$. -/
theorem isAfterimageSlowRegionFamily_holderRegionAlpha_of_uniformLip {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θp : ℝ → ConicLPParam X Y} {z : ℝ → H} {γ a l_U : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hPetal : IsPetalFamily U θbar θp)
    (htag_bar : paramTag G T θbar = (.zero, .fin))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hθp_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ≠ θbar)
    (htag_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), paramTag G T (θp ε) = (.zero, .fin))
    (hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ shiftedFixedSet G T (θp ε))
    (hlip : HasUniformResidualLip U T l_U)
    (hz_dist : (fun ε ↦ Metric.infDist (z ε) (fixedPoints (T θbar))) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ‖θp ε - θbar‖ ^ γ)) :
    IsAfterimageSlowRegionFamily G T (fun _ ↦ θbar) θp (holderRegionAlpha G T θbar θp z a) ∧
      vanishingModulus T (fun _ ↦ θbar) (holderRegionAlpha G T θbar θp z a) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ‖θp ε - θbar‖ ^ (1 - γ)) :=
  isAfterimageSlowRegionFamily_holderRegionAlpha_core hAss hPetal htag_bar hγ ha hθp_ne htag_p
    hz_mem hz_dist hlip.1
    (hPetal.eventually_mem.mono fun _ hθpU w _ ↦ hlip.2 _ hθpU θbar hPetal.mem_limit w)

/-- **Explicit `holderRegion` certificate under state-uniform residual Lipschitz continuity**:
under `HasUniformResidualLip U T l_U`, `holderRegion` forms an afterimage slow region family with
$\rho_\varepsilon = O(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^{1 - \gamma})$ without
requiring norm boundedness of the witnesses $z_\varepsilon$. -/
theorem isAfterimageSlowRegionFamily_holderRegion_of_uniformLip {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θp : ℝ → ConicLPParam X Y} {z : ℝ → H} {γ l_U : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hPetal : IsPetalFamily U θbar θp)
    (htag_bar : paramTag G T θbar = (.zero, .fin))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hθp_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ≠ θbar)
    (htag_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), paramTag G T (θp ε) = (.zero, .fin))
    (hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ shiftedFixedSet G T (θp ε))
    (hlip : HasUniformResidualLip U T l_U)
    (hz_dist : (fun ε ↦ Metric.infDist (z ε) (fixedPoints (T θbar))) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ‖θp ε - θbar‖ ^ γ)) :
    IsAfterimageSlowRegionFamily G T (fun _ ↦ θbar) θp (holderRegion G T θbar θp z) ∧
      vanishingModulus T (fun _ ↦ θbar) (holderRegion G T θbar θp z) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ‖θp ε - θbar‖ ^ (1 - γ)) :=
  isAfterimageSlowRegionFamily_holderRegionAlpha_of_uniformLip hAss hPetal htag_bar hγ
    ⟨by norm_num, by norm_num⟩ hθp_ne htag_p hz_mem hlip hz_dist

/-- **Hölder sensitivity theorem for afterimage slow regions (unbounded witnesses under uniform
residual Lipschitzness)**: when `HasUniformResidualLip U T l_U` holds, the witness trajectory
$z_\varepsilon \in V_{\theta_\varepsilon^{\mathrm{p}}}$ need not be bounded to certify an ASR
family with $\rho_\varepsilon = O(\|\theta_\varepsilon^{\mathrm{p}} - \bar{\theta}\|^{1 - \gamma})$.
-/
theorem exists_isAfterimageSlowRegionFamily_holderSensitivity_of_uniformLip {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θp : ℝ → ConicLPParam X Y} {z : ℝ → H} {γ l_U : ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hPetal : IsPetalFamily U θbar θp)
    (htag_bar : paramTag G T θbar = (.zero, .fin))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hθp_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θp ε ≠ θbar)
    (htag_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), paramTag G T (θp ε) = (.zero, .fin))
    (hz_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ shiftedFixedSet G T (θp ε))
    (hlip : HasUniformResidualLip U T l_U)
    (hz_dist : (fun ε ↦ Metric.infDist (z ε) (fixedPoints (T θbar))) =Θ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ‖θp ε - θbar‖ ^ γ)) :
    ∃ S : ℝ → Set H,
      IsAfterimageSlowRegionFamily G T (fun _ ↦ θbar) θp S ∧
        vanishingModulus T (fun _ ↦ θbar) S =O[𝓝[>] (0 : ℝ)]
          (fun ε ↦ ‖θp ε - θbar‖ ^ (1 - γ)) :=
  ⟨holderRegion G T θbar θp z, isAfterimageSlowRegionFamily_holderRegion_of_uniformLip
    hAss hPetal htag_bar hγ hθp_ne htag_p hz_mem hlip hz_dist⟩

end HolderSensitivityStanding

end HolderSensitivity

/-! #### 2.3. Escape-to-Horizon Cases -/

section EscapeToHorizon

/-- Minimal fixed-point norm
$D_\varepsilon = \inf_{z \in \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})} \|z\|$
measuring the escape radius of the center fixed-point set. -/
noncomputable def horizonNormInf {D H : Type*} [NormedAddCommGroup H]
    (T : D → H → H) (θc : ℝ → D) (ε : ℝ) : ℝ :=
  sInf (norm '' fixedPoints (T (θc ε)))

/-- Definitional equality for `horizonNormInf`. -/
theorem horizonNormInf_def {D H : Type*} [NormedAddCommGroup H]
    (T : D → H → H) (θc : ℝ → D) :
    horizonNormInf T θc = fun ε ↦ sInf (norm '' fixedPoints (T (θc ε))) := rfl

/-- Pointwise evaluation formula for `horizonNormInf`. -/
theorem horizonNormInf_apply {D H : Type*} [NormedAddCommGroup H]
    (T : D → H → H) (θc : ℝ → D) (ε : ℝ) :
    horizonNormInf T θc ε = sInf (norm '' fixedPoints (T (θc ε))) := rfl

/-- Minimal drift defect $g_{\bar{\theta}}(r) = \inf_{\|z\| \le r}
\|\delta_{\bar{\theta}}(z) - v_{\bar{\theta}}\|$ on the closed Euclidean ball of radius $r$. -/
noncomputable def horizonGap {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (r : ℝ) : ℝ :=
  sInf ((fun z ↦ ‖residualMap T θbar z - forwardDrift G T θbar‖) '' Metric.closedBall (0 : H) r)

/-- Definitional equality for `horizonGap`. -/
theorem horizonGap_def {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) :
    horizonGap G T θbar = fun r ↦
      sInf ((fun z ↦ ‖residualMap T θbar z - forwardDrift G T θbar‖) ''
        Metric.closedBall (0 : H) r) := rfl

/-- Pointwise evaluation formula for `horizonGap`. -/
theorem horizonGap_apply {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (r : ℝ) :
    horizonGap G T θbar r =
      sInf ((fun z ↦ ‖residualMap T θbar z - forwardDrift G T θbar‖) ''
        Metric.closedBall (0 : H) r) := rfl

/-- Nonnegativity of `horizonGap` at every radius $r \in \mathbb{R}$. -/
theorem horizonGap_nonneg {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (r : ℝ) :
    0 ≤ horizonGap G T θbar r :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- `horizonGap` is antitone (nonincreasing) on $[0, \infty)$. -/
theorem antitoneOn_horizonGap {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) :
    AntitoneOn (horizonGap G T θbar) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hr
  have hne : (Metric.closedBall (0 : H) r₁).Nonempty :=
    ⟨0, by simpa [Metric.mem_closedBall] using hr₁⟩
  exact csInf_le_csInf ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ (hne.image _)
    (image_mono (Metric.closedBall_subset_closedBall hr))

/-- Escape-to-horizon candidate slow region
$\mathcal{S}_\varepsilon = \{z \in \overline{B}(0, D_\varepsilon^\gamma) \mid
\|\delta_{\bar{\theta}}(z) - v_{\bar{\theta}}\| \le g_{\bar{\theta}}(D_\varepsilon^\gamma) +
\nu_\varepsilon\}$. -/
def escapeRegion {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (θc : ℝ → D) (γ : ℝ)
    (ν : ℝ → ℝ) (ε : ℝ) : Set H :=
  {z ∈ Metric.closedBall (0 : H) (horizonNormInf T θc ε ^ γ) |
    ‖residualMap T θbar z - forwardDrift G T θbar‖ ≤
      horizonGap G T θbar (horizonNormInf T θc ε ^ γ) + ν ε}

/-- Definitional equality for `escapeRegion`. -/
theorem escapeRegion_def {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : D → H →L[ℝ] H) (T : D → H → H) (θbar : D) (θc : ℝ → D) (γ : ℝ)
    (ν : ℝ → ℝ) (ε : ℝ) :
    escapeRegion G T θbar θc γ ν ε =
      {z ∈ Metric.closedBall (0 : H) (horizonNormInf T θc ε ^ γ) |
        ‖residualMap T θbar z - forwardDrift G T θbar‖ ≤
          horizonGap G T θbar (horizonNormInf T θc ε ^ γ) + ν ε} := rfl

/-- Membership characterization for `escapeRegion`. -/
@[simp, grind =]
theorem mem_escapeRegion_iff {D H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : D → H →L[ℝ] H} {T : D → H → H} {θbar : D} {θc : ℝ → D} {γ : ℝ}
    {ν : ℝ → ℝ} {ε : ℝ} {z : H} :
    z ∈ escapeRegion G T θbar θc γ ν ε ↔
      z ∈ Metric.closedBall (0 : H) (horizonNormInf T θc ε ^ γ) ∧
        ‖residualMap T θbar z - forwardDrift G T θbar‖ ≤
          horizonGap G T θbar (horizonNormInf T θc ε ^ γ) + ν ε := Iff.rfl

section EscapeToHorizonStanding

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Under `StandingAssumptions` in finite dimensions, for every $\bar{\theta} \in U$ and $r \ge 0$,
the infimum defining `horizonGap G T θbar r` is attained on `Metric.closedBall (0 : H) r`. -/
theorem exists_mem_closedBall_eq_horizonGap {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U) {θbar : ConicLPParam X Y}
    (hθbar : θbar ∈ U) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z ∈ Metric.closedBall (0 : H) r,
      ‖residualMap T θbar z - forwardDrift G T θbar‖ = horizonGap G T θbar r := by
  let φ : H → ℝ := fun z ↦ ‖residualMap T θbar z - forwardDrift G T θbar‖
  have hcont : Continuous φ :=
    (((hAss.continuous_map hθbar).sub continuous_id).sub continuous_const).norm
  have hne : (Metric.closedBall (0 : H) r).Nonempty := ⟨0, by simpa using hr⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    (isCompact_closedBall (0 : H) r).exists_isMinOn hne hcont.continuousOn
  refine ⟨z₀, hz₀_mem, le_antisymm ?_ ?_⟩
  · exact le_csInf (hne.image φ) (by rintro _ ⟨w, hw, rfl⟩; exact hz₀_min hw)
  · exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨z₀, hz₀_mem, rfl⟩

/-- Under `StandingAssumptions` in finite dimensions, for every $\bar{\theta} \in U$,
$g_{\bar{\theta}}(r) \to 0$ as $r \to \infty$. -/
theorem tendsto_horizonGap_atTop {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U) {θbar : ConicLPParam X Y}
    (hθbar : θbar ∈ U) :
    Tendsto (horizonGap G T θbar) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun r ↦
    ha.trans_le (horizonGap_nonneg G T θbar r), fun b hb ↦ ?_⟩
  have hbdd_below : ∀ r : ℝ, BddBelow
      ((fun z ↦ ‖residualMap T θbar z - forwardDrift G T θbar‖) ''
        Metric.closedBall (0 : H) r) :=
    fun _ ↦ ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
  by_cases hfix : (fixedPoints (T θbar)).Nonempty
  · obtain ⟨zStar, hzStar⟩ := hfix
    have hv0 : forwardDrift G T θbar = 0 :=
      ((metricForwardDrift_eq_zero_and_mem_range_iff_fixedPoints_nonempty
        (hAss.metric_op θbar hθbar) (hAss.metric_averaged θbar hθbar)).mpr ⟨zStar, hzStar⟩).1
    have hδ0 : residualMap T θbar zStar = 0 :=
      (residualMap_eq_zero_iff_mem_fixedPoints T θbar zStar).mpr hzStar
    refine (eventually_ge_atTop ‖zStar‖).mono fun r hr ↦ ?_
    have hz_ball : zStar ∈ Metric.closedBall (0 : H) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hr
    have hle0 : horizonGap G T θbar r ≤ 0 := by
      rw [horizonGap_apply]
      refine (csInf_le (hbdd_below r) ⟨zStar, hz_ball, rfl⟩).trans ?_
      dsimp only
      rw [hδ0, hv0, sub_self, norm_zero]
    exact hle0.trans_lt hb
  · have hfix_empty : fixedPoints (T θbar) = ∅ := Set.not_nonempty_iff_eq_empty.mp hfix
    obtain ⟨z, _, hz_lim⟩ :=
      exists_norm_tendsto_atTop_and_residualMap_tendsto_of_fixedPoints_empty hAss hθbar hfix_empty
    have hnorm_lim : Tendsto (fun j ↦ ‖residualMap T θbar (z j) - forwardDrift G T θbar‖)
        atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hz_lim
    obtain ⟨j₀, hj₀⟩ := ((tendsto_order.mp hnorm_lim).2 b hb).exists
    refine (eventually_ge_atTop ‖z j₀‖).mono fun r hr ↦ ?_
    have hz_ball : z j₀ ∈ Metric.closedBall (0 : H) r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hr
    exact (csInf_le (hbdd_below r) ⟨z j₀, hz_ball, rfl⟩).trans_lt hj₀

/-- **Escape-to-horizon theorem for afterimage slow regions**: if $D_\varepsilon =
\inf_{z \in \mathrm{Fix}(T_{\theta_\varepsilon^{\mathrm{c}}})} \|z\| \to \infty$ as
$\varepsilon \downarrow 0$, $\gamma \in (0, 1)$, and $0 \le \nu_\varepsilon \to 0$, then
`escapeRegion G T θbar θc γ ν` is an afterimage slow region family for
$\{\theta_\varepsilon^{\mathrm{c}}\}$ with respect to the frozen petal
$\varepsilon \mapsto \bar{\theta}$, with vanishing modulus satisfying
$\rho_\varepsilon = O(D_\varepsilon^{-1} + D_\varepsilon^{\gamma - 1}
\|\theta_\varepsilon^{\mathrm{c}} - \bar{\theta}\|)$. -/
theorem isAfterimageSlowRegionFamily_escapeToHorizon {K : ProperCone ℝ X}
    {U : Set (ConicLPParam X Y)} {T : ConicLPParam X Y → H → H}
    {G : ConicLPParam X Y → H →L[ℝ] H} {α : ConicLPParam X Y → ℝ} {m_U M_U : ℝ} {L_U : ℝ → ℝ}
    {θbar : ConicLPParam X Y} {θc : ℝ → ConicLPParam X Y} {γ : ℝ} {ν : ℝ → ℝ}
    (hAss : StandingAssumptions K U T G α m_U M_U L_U)
    (hCenter : IsCenterFamily K U θbar θc)
    (hD : Tendsto (horizonNormInf T θc) (𝓝[>] (0 : ℝ)) atTop)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hν_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ν ε)
    (hν_tendsto : Tendsto ν (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IsAfterimageSlowRegionFamily G T θc (fun _ ↦ θbar) (escapeRegion G T θbar θc γ ν) ∧
      vanishingModulus T θc (escapeRegion G T θbar θc γ ν) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ (horizonNormInf T θc ε)⁻¹ +
          horizonNormInf T θc ε ^ (γ - 1) * ‖θc ε - θbar‖) := by
  let D : ℝ → ℝ := horizonNormInf T θc
  let μ : ℝ → ℝ := fun ε ↦ horizonGap G T θbar (D ε ^ γ) + ν ε
  have hD_gamma_atTop : Tendsto (fun ε ↦ D ε ^ γ) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_atTop hγ.1).comp hD
  have hD_sub_zero : Tendsto (fun ε ↦ D ε ^ (γ - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ.2)).comp hD
    simpa only [Function.comp_def, neg_sub] using h
  have hμ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ μ ε :=
    hν_nonneg.mono fun ε hν ↦ add_nonneg (horizonGap_nonneg G T θbar _) hν
  have hμ_tendsto : Tendsto μ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_horizonGap_atTop hAss hCenter.mem_limit).comp hD_gamma_atTop).add
      hν_tendsto
  have hD_ge1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ D ε := hD.eventually (eventually_ge_atTop 1)
  have hD_sub_half : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D ε ^ (γ - 1) ≤ 1 / 2 :=
    ((tendsto_order.mp hD_sub_zero).2 (1 / 2) one_half_pos).mono fun _ h ↦ h.le
  have hμ_le1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ ε ≤ 1 :=
    ((tendsto_order.mp hμ_tendsto).2 1 zero_lt_one).mono fun _ h ↦ h.le
  have hgap_D : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 / 2) * D ε ≤ D ε - D ε ^ γ := by
    filter_upwards [hD_ge1, hD_sub_half] with ε h1 hhalf
    have hD_pos : 0 < D ε := zero_lt_one.trans_le h1
    have hmul : D ε ^ γ = D ε * D ε ^ (γ - 1) := by
      conv_lhs => rw [show γ = 1 + (γ - 1) by ring, Real.rpow_add hD_pos 1 (γ - 1), Real.rpow_one]
    have hle : D ε ^ γ ≤ (1 / 2) * D ε := by
      rw [hmul]; nlinarith
    linarith
  obtain ⟨a_L, ha_L, b_L, hb_L, hL_eq⟩ := hAss.affine_modulus
  let C : ℝ := max (2 * (‖forwardDrift G T θbar‖ + 1)) (2 * (a_L + b_L))
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  let rate : ℝ → ℝ := fun ε ↦ (D ε)⁻¹ + D ε ^ (γ - 1) * ‖θc ε - θbar‖
  let ρ_hat : ℝ → ℝ := fun ε ↦ C * rate ε
  have hrate_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ rate ε := by
    filter_upwards [hD_ge1] with ε h1
    have hD_pos : 0 < D ε := zero_lt_one.trans_le h1
    exact add_nonneg (inv_nonneg.mpr hD_pos.le)
      (mul_nonneg (Real.rpow_nonneg hD_pos.le (γ - 1)) (norm_nonneg _))
  have hρ_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ρ_hat ε :=
    hrate_nonneg.mono fun _ hr ↦ mul_nonneg hC_nn hr
  have hρ_tendsto : Tendsto ρ_hat (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hinv0 : Tendsto (fun ε ↦ (D ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hD
    have hθ0 : Tendsto (fun ε ↦ ‖θc ε - θbar‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hCenter.tendsto_limit
    have hrate0 : Tendsto rate (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [rate] using hinv0.add (hD_sub_zero.mul hθ0)
    simpa [ρ_hat] using hrate0.const_mul C
  have hdist_lower : ∀ {ε : ℝ}, θc ε ∈ U → θc ε ∈ kktDomain K →
      ∀ {z : H}, z ∈ Metric.closedBall (0 : H) (D ε ^ γ) →
        D ε - D ε ^ γ ≤ Metric.infDist z (fixedPoints (T (θc ε))) := by
    intro ε hθU hθK z hz_ball
    have hV_ne : (fixedPoints (T (θc ε))).Nonempty := (hAss.fix_nonempty_iff (θc ε) hθU).mpr hθK
    have hz_norm : ‖z‖ ≤ D ε ^ γ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
    refine (Metric.le_infDist hV_ne).mpr fun w hw ↦ ?_
    have hw_norm : D ε ≤ ‖w‖ :=
      csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨w, hw, rfl⟩
    rw [dist_comm, dist_eq_norm]
    linarith [norm_sub_norm_le w z]
  have hS_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (escapeRegion G T θbar θc γ ν ε).Nonempty ∧
        Disjoint (escapeRegion G T θbar θc γ ν ε) (fixedPoints (T (θc ε))) := by
    filter_upwards [hCenter.eventually_mem, hD_ge1, hgap_D, hν_nonneg] with
      ε ⟨hθU, hθK⟩ h1 hgap hν0
    have hD_pos : 0 < D ε := zero_lt_one.trans_le h1
    obtain ⟨z₀, hz₀_ball, hz₀_eq⟩ := exists_mem_closedBall_eq_horizonGap hAss hCenter.mem_limit
      (Real.rpow_nonneg hD_pos.le γ)
    have hz₀_in : z₀ ∈ escapeRegion G T θbar θc γ ν ε :=
      ⟨hz₀_ball, by linarith⟩
    refine ⟨⟨z₀, hz₀_in⟩, Set.disjoint_left.mpr fun z hz hzV ↦ ?_⟩
    have hd_pos : 0 < Metric.infDist z (fixedPoints (T (θc ε))) :=
      (mul_pos one_half_pos hD_pos).trans_le (hgap.trans (hdist_lower hθU hθK hz.1))
    exact hd_pos.ne' (Metric.infDist_zero_of_mem hzV)
  have hμ_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ escapeRegion G T θbar θc γ ν ε,
      ‖residualMap T θbar z - forwardDrift G T θbar‖ ≤ μ ε :=
    Eventually.of_forall fun _ _ hz ↦ hz.2
  have hstrength : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ escapeRegion G T θbar θc γ ν ε,
      ‖residualMap T θbar z‖ + ‖residualMap T θbar z - residualMap T (θc ε) z‖ ≤
        ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε))) := by
    filter_upwards [hCenter.eventually_mem, hD_ge1, hgap_D, hμ_nonneg, hμ_le1, hrate_nonneg] with
      ε ⟨hθU, hθK⟩ h1 hgap hμ0 hμ1 hrate0 z hz
    have hD_pos : 0 < D ε := zero_lt_one.trans_le h1
    have hden_pos : 0 < D ε - D ε ^ γ := (mul_pos one_half_pos hD_pos).trans_le hgap
    have hz_norm : ‖z‖ ≤ D ε ^ γ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hδ_bar : ‖residualMap T θbar z‖ ≤ ‖forwardDrift G T θbar‖ + μ ε := by
      have htri : ‖residualMap T θbar z‖ ≤
          ‖forwardDrift G T θbar‖ + ‖residualMap T θbar z - forwardDrift G T θbar‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (forwardDrift G T θbar) (residualMap T θbar z - forwardDrift G T θbar)
      have hz2 : ‖residualMap T θbar z - forwardDrift G T θbar‖ ≤ μ ε := hz.2
      linarith
    have hδ_diff : ‖residualMap T θbar z - residualMap T (θc ε) z‖ ≤
        L_U (D ε ^ γ) * ‖θc ε - θbar‖ := by
      rw [norm_sub_rev]
      exact (hAss.norm_residualMap_sub_le hθU hCenter.mem_limit z).trans
        (mul_le_mul_of_nonneg_right (hAss.affine_modulus.mono hz_norm) (norm_nonneg _))
    have hLU_le : L_U (D ε ^ γ) ≤ (a_L + b_L) * D ε ^ γ := by
      have h1_rpow : 1 ≤ D ε ^ γ := Real.one_le_rpow h1 hγ.1.le
      rw [hL_eq (D ε ^ γ)]
      nlinarith
    have hinv_le : (D ε - D ε ^ γ)⁻¹ ≤ 2 * (D ε)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀' hden_pos]
      have hmul :=
        mul_le_mul_of_nonneg_left hgap (mul_nonneg zero_le_two (inv_nonneg.mpr hD_pos.le))
      have hsimp : 2 * (D ε)⁻¹ * (1 / 2 * D ε) = 1 := by field_simp [hD_pos.ne']
      linarith
    have hrpow_inv : D ε ^ γ * (D ε)⁻¹ = D ε ^ (γ - 1) := by
      rw [← Real.rpow_neg_one (D ε), ← Real.rpow_add hD_pos γ (-1), sub_eq_add_neg]
    have hquot_le :
        (‖forwardDrift G T θbar‖ + μ ε + L_U (D ε ^ γ) * ‖θc ε - θbar‖) * (D ε - D ε ^ γ)⁻¹ ≤
          ρ_hat ε := by
      calc (‖forwardDrift G T θbar‖ + μ ε + L_U (D ε ^ γ) * ‖θc ε - θbar‖) * (D ε - D ε ^ γ)⁻¹
          ≤ (‖forwardDrift G T θbar‖ + 1 + (a_L + b_L) * D ε ^ γ * ‖θc ε - θbar‖) *
              (2 * (D ε)⁻¹) := by
            refine mul_le_mul (add_le_add (add_le_add le_rfl hμ1)
              (mul_le_mul_of_nonneg_right hLU_le (norm_nonneg _))) hinv_le
              (inv_nonneg.mpr hden_pos.le) ?_
            positivity
        _ = 2 * (‖forwardDrift G T θbar‖ + 1) * (D ε)⁻¹ +
              2 * (a_L + b_L) * (D ε ^ γ * (D ε)⁻¹) * ‖θc ε - θbar‖ := by ring
        _ = 2 * (‖forwardDrift G T θbar‖ + 1) * (D ε)⁻¹ +
              2 * (a_L + b_L) * D ε ^ (γ - 1) * ‖θc ε - θbar‖ := by rw [hrpow_inv]
        _ ≤ C * (D ε)⁻¹ + C * (D ε ^ (γ - 1) * ‖θc ε - θbar‖) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hD_pos.le)) ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (Real.rpow_nonneg hD_pos.le (γ - 1)) (norm_nonneg _))
        _ = ρ_hat ε := by dsimp only [ρ_hat, rate]; ring
    calc ‖residualMap T θbar z‖ + ‖residualMap T θbar z - residualMap T (θc ε) z‖
        ≤ ‖forwardDrift G T θbar‖ + μ ε + L_U (D ε ^ γ) * ‖θc ε - θbar‖ :=
          add_le_add hδ_bar hδ_diff
      _ = ((‖forwardDrift G T θbar‖ + μ ε + L_U (D ε ^ γ) * ‖θc ε - θbar‖) *
            (D ε - D ε ^ γ)⁻¹) * (D ε - D ε ^ γ) := by
          rw [mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one]
      _ ≤ ρ_hat ε * (D ε - D ε ^ γ) := mul_le_mul_of_nonneg_right hquot_le hden_pos.le
      _ ≤ ρ_hat ε * Metric.infDist z (fixedPoints (T (θc ε))) :=
          mul_le_mul_of_nonneg_left (hdist_lower hθU hθK hz.1) (mul_nonneg hC_nn hrate0)
  obtain ⟨hASR, hle⟩ := isAfterimageSlowRegionFamily_of_strength (G := G) (θp := fun _ ↦ θbar)
    hS_ev hμ_nonneg hμ_tendsto hμ_bound hρ_nonneg hρ_tendsto hstrength
  refine ⟨hASR, IsBigO.of_bound C ((hle.and hrate_nonneg).mono fun ε ⟨hε, hr0⟩ ↦ ?_)⟩
  rw [Real.norm_of_nonneg (vanishingModulus_nonneg T θc _ ε), Real.norm_of_nonneg hr0]
  exact hε

end EscapeToHorizonStanding

end EscapeToHorizon

end AfterimageSlowRegions

end Papers.arxiv_2609_09449
