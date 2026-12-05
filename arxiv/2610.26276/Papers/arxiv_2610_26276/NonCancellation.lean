module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, Tapio Helin, Sean Holman,
   Shubham R. Jathar, Jesse Railo, "Singular Stability Estimates for Passive Gamma Emission
   Tomography of Spent Nuclear Fuel", arXiv:2610.26276, https://arxiv.org/abs/2610.26276.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26276.SingularAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Boundary Tangency Parametrization and Common-Tangent Non-Cancellation

Formalizes the boundary tangency parametrization and non-cancellation analysis from Section 3 of
`arXiv:2610.26276` under standard Lean axioms:
- Non-cancellation condition (`\label{def:noncancellation}`, `RodGeometry.IsNonCancelling`,
  `RodGeometry.IsCircleNonCancelling`).
- Positive-branch boundary tangency parametrization `\eqref{eq:tangent:para}`
  (`RodGeometry.tangentParamReal`, `RodGeometry.tangentParamCircle`, and the homeomorphism
  `RodGeometry.tangentPosBranchHomeomorph` onto $\{\tau \in \mathcal{T}_p : \epsilon_\tau = +1\}$).
- Essential common-tangent non-cancellation assumption (`\label{ass:essential_noncancel}`,
  `RodGeometry.EssentialNonCancel`) and Lemma `\label{lm:noncancellation}`
  (`RodGeometry.exists_relOpen_nonCancelling`).
- Sufficient-condition identities (`\label{rm:noncancel_sufficient}`,
  `RodGeometry.nonCancelCoeff_eq_of_no_emitting_crossed`,
  `RodGeometry.phiD_eq_zero_and_phiN_eq_zero_of_moderator_match`).

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.IsNonCancelling`
- `Papers.arxiv_2610_26276.RodGeometry.IsCircleNonCancelling`
- `Papers.arxiv_2610_26276.RodGeometry.tangentParamCircle`
- `Papers.arxiv_2610_26276.RodGeometry.tangentPosBranchHomeomorph`
- `Papers.arxiv_2610_26276.RodGeometry.EssentialNonCancel`
- `Papers.arxiv_2610_26276.RodGeometry.exists_real_nonCancelling_of_essentialNonCancel`
- `Papers.arxiv_2610_26276.RodGeometry.exists_relOpen_nonCancelling`

## Source correspondence

- `Article.tex:1175-1185`: `IsNonCancelling`,
  `IsCircleNonCancelling`.
- `Article.tex:1188-1199` (`\eqref{eq:tangent:para}`): `tangentPt`, `tangentExitLen`,
  `tangentExitPt`, `tangentPsiReal`, `tangentParamReal`, `tangentParamCircle`,
  `tangentPosBranchHomeomorph`.
- `Article.tex:1206-1241`: `EssentialNonCancel`.
- `Article.tex:1242-1385`:
  `exists_real_nonCancelling_of_essentialNonCancel`, `exists_relOpen_nonCancelling`.
- `Article.tex:1386-1397`:
  `nonCancelCoeff_eq_of_no_emitting_crossed`,
  `phiD_eq_zero_and_phiN_eq_zero_of_moderator_match`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26276

open Filter InnerProductSpace MeasureTheory Real Set Topology

local instance instFactTwoPiPosNonCancel : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section NonCancellationAndBranch

private lemma exists_rep_abs_sub_le_pi (c : AddCircle (2 * Real.pi)) (ω₁ : ℝ) :
    ∃ ω : ℝ, (ω : AddCircle (2 * Real.pi)) = c ∧ |ω - ω₁| ≤ Real.pi := by
  obtain ⟨ω₀, rfl⟩ := Quotient.exists_rep c
  let p := 2 * Real.pi
  have hp : 0 < p := Real.two_pi_pos
  let k : ℤ := ⌊(ω₀ - (ω₁ - Real.pi)) / p⌋
  let ω : ℝ := ω₀ - k * p
  have hcoe : (ω : AddCircle (2 * Real.pi)) = (ω₀ : AddCircle (2 * Real.pi)) := by
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩)
    dsimp [ω, p]; rw [zsmul_eq_mul]; ring
  have hlo : (k : ℝ) ≤ (ω₀ - (ω₁ - Real.pi)) / p := Int.floor_le _
  have hhi : (ω₀ - (ω₁ - Real.pi)) / p < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (k : ℝ) * p ≤ ω₀ - (ω₁ - Real.pi) := (le_div_iff₀ hp).mp hlo
  have h2 : ω₀ - (ω₁ - Real.pi) < ((k : ℝ) + 1) * p := (div_lt_iff₀ hp).mp hhi
  refine ⟨ω, hcoe, abs_le.mpr ⟨?_, ?_⟩⟩
  · dsimp [ω, p] at h1 ⊢; linarith
  · dsimp [ω, p] at h2 ⊢; linarith

private lemma continuous_circleDir : Continuous circleDir :=
  ((QuotientAddGroup.isQuotientMap_mk
    (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff).mpr
    (by simpa [Function.comp_def] using (contDiff_dirVec (n := 0)).continuous)

private lemma continuous_circlePerp : Continuous circlePerp :=
  ((QuotientAddGroup.isQuotientMap_mk
    (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff).mpr
    (by simpa [Function.comp_def] using (contDiff_perpVec (n := 0)).continuous)

namespace RodGeometry
variable (G : RodGeometry)

/-- Continuity of `RodGeometry.circleOuterPt` on $\mathbb{R}/2\pi\mathbb{Z}$. -/
theorem continuous_circleOuterPt : Continuous G.circleOuterPt := by
  have hc : Continuous G.outerPt := by
    rw [funext G.outerPt_apply]
    exact (contDiff_dirVec (n := 0)).continuous.const_smul G.rOut
  exact ((QuotientAddGroup.isQuotientMap_mk
    (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff).mpr
    (by simpa [Function.comp_def] using hc)

/-- Continuity of `RodGeometry.nProj` on $(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
theorem continuous_nProj (p : Fin G.K) :
    Continuous (fun τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      G.nProj p τ.1 τ.2) := by
  rw [show (fun τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ G.nProj p τ.1 τ.2) =
    fun τ ↦ ⟪circlePerp τ.2, G.centers p - G.circleOuterPt τ.1⟫_ℝ from
      funext fun τ ↦ G.nProj_apply p τ.1 τ.2]
  exact Continuous.inner (𝕜 := ℝ) (continuous_circlePerp.comp continuous_snd)
    (continuous_const.sub (G.continuous_circleOuterPt.comp continuous_fst))

/-- Torus lift of `RodGeometry.tangentialTrace` on $(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
noncomputable def circleTangentialTrace (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K)
    (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  transportBackward (G.attenuationFn a₀ aVec) (G.sourceFn fVec)
    (G.circleTangencyPoint m τ.1 τ.2) (circleDir τ.2)

@[simp, grind =]
theorem circleTangentialTrace_coe (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K)
    (ψ ω₀ : ℝ) :
    G.circleTangentialTrace a₀ aVec fVec m
        ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) =
      G.tangentialTrace a₀ aVec fVec m ψ ω₀ := by
  simp [circleTangentialTrace, tangentialTrace_apply]

/-- Torus lift of `RodGeometry.nonCancelCoeff` on $(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
noncomputable def circleNonCancelCoeff (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K)
    (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : ℝ :=
  fVec m - (aVec m - a₀) * G.circleTangentialTrace a₀ aVec fVec m τ

@[simp, grind =]
theorem circleNonCancelCoeff_coe (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (m : Fin G.K)
    (ψ ω₀ : ℝ) :
    G.circleNonCancelCoeff a₀ aVec fVec m
        ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) =
      G.nonCancelCoeff a₀ aVec fVec m ψ ω₀ := by
  simp [circleNonCancelCoeff, nonCancelCoeff_apply]

/-- Non-cancellation condition at real angles $(\psi, \omega_0)$:
$(\psi, \omega_0) \in \mathcal{S}_p$ and $F_p^{(a,f)}(\psi, \omega_0) \ne 0$. -/
def IsNonCancelling (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (p : Fin G.K) (ψ ω₀ : ℝ) : Prop :=
  ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.simpleTangencySet p ∧
    G.nonCancelCoeff a₀ aVec fVec p ψ ω₀ ≠ 0

@[simp, grind =]
theorem isNonCancelling_iff (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (p : Fin G.K) (ψ ω₀ : ℝ) :
    G.IsNonCancelling a₀ aVec fVec p ψ ω₀ ↔
      ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.simpleTangencySet p ∧
        G.nonCancelCoeff a₀ aVec fVec p ψ ω₀ ≠ 0 := by rfl

/-- Torus version of the non-cancellation condition on
$(\mathbb{R}/2\pi\mathbb{Z})^2$. -/
def IsCircleNonCancelling (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (p : Fin G.K)
    (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) : Prop :=
  τ ∈ G.simpleTangencySet p ∧ G.circleNonCancelCoeff a₀ aVec fVec p τ ≠ 0

@[simp, grind =]
theorem isCircleNonCancelling_iff (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (p : Fin G.K)
    (τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    G.IsCircleNonCancelling a₀ aVec fVec p τ ↔
      τ ∈ G.simpleTangencySet p ∧ G.circleNonCancelCoeff a₀ aVec fVec p τ ≠ 0 := by rfl

/-- Equivalence between `IsCircleNonCancelling` at `((ψ : AddCircle (2 * π)), (ω₀ : ...))` and
`IsNonCancelling`. -/
theorem isCircleNonCancelling_coe (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (p : Fin G.K)
    (ψ ω₀ : ℝ) :
    G.IsCircleNonCancelling a₀ aVec fVec p
        ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ↔
      G.IsNonCancelling a₀ aVec fVec p ψ ω₀ := by
  simp [IsCircleNonCancelling, IsNonCancelling]

/-- Boundary point $c_p + r\theta(\phi) \in \partial B_p$ in `\eqref{eq:tangent:para}`. -/
noncomputable def tangentPt (p : Fin G.K) (ϕ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  G.centers p + G.r • dirVec ϕ

@[simp, grind =]
theorem tangentPt_apply (p : Fin G.K) (ϕ : ℝ) :
    G.tangentPt p ϕ = G.centers p + G.r • dirVec ϕ := by rfl

/-- Membership $c_p + r\theta(\phi) \in \partial B_p$. -/
theorem tangentPt_mem_sphere (p : Fin G.K) (ϕ : ℝ) :
    G.tangentPt p ϕ ∈ Metric.sphere (G.centers p) G.r := by
  rw [Metric.mem_sphere, dist_eq_norm, tangentPt_apply, add_sub_cancel_left, norm_smul,
    norm_dirVec, mul_one, Real.norm_of_nonneg G.r_pos.le]

/-- Strict containment $\|c_p + r\theta(\phi)\| < r_{\mathrm{out}}$. -/
theorem norm_tangentPt_lt_rOut (p : Fin G.K) (ϕ : ℝ) :
    ‖G.tangentPt p ϕ‖ < G.rOut := by
  have htri : ‖G.tangentPt p ϕ‖ ≤ ‖G.centers p‖ + G.r := by
    rw [tangentPt_apply]
    calc ‖G.centers p + G.r • dirVec ϕ‖ ≤ ‖G.centers p‖ + ‖G.r • dirVec ϕ‖ := norm_add_le _ _
      _ = ‖G.centers p‖ + G.r := by
        rw [norm_smul, norm_dirVec, mul_one, Real.norm_of_nonneg G.r_pos.le]
  linarith [G.centers_in_ball p]

/-- Backward ray exit distance from $c_p + r\theta(\phi)$ along $-\theta^\perp(\phi)$ to
$\partial\Omega$. -/
noncomputable def tangentExitLen (p : Fin G.K) (ϕ : ℝ) : ℝ :=
  ⟪G.centers p, perpVec ϕ⟫_ℝ +
    Real.sqrt (⟪G.centers p, perpVec ϕ⟫_ℝ ^ 2 + G.rOut ^ 2 - ‖G.tangentPt p ϕ‖ ^ 2)

/-- Strict positivity of `RodGeometry.tangentExitLen`. -/
theorem tangentExitLen_pos (p : Fin G.K) (ϕ : ℝ) : 0 < G.tangentExitLen p ϕ := by
  let a := ⟪G.centers p, perpVec ϕ⟫_ℝ
  have hgap : 0 < G.rOut ^ 2 - ‖G.tangentPt p ϕ‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) G.rOut_pos.le).mpr (G.norm_tangentPt_lt_rOut p ϕ))
  have hlt : |a| < Real.sqrt (a ^ 2 + G.rOut ^ 2 - ‖G.tangentPt p ϕ‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
  change 0 < a + Real.sqrt (a ^ 2 + G.rOut ^ 2 - ‖G.tangentPt p ϕ‖ ^ 2)
  linarith [neg_abs_le a]

/-- Exit point $x(\psi(\phi)) \in \partial\Omega$ where $\mathcal{R}(c_p + r\theta(\phi),
\phi + \pi/2)$ leaves $\Omega$. -/
noncomputable def tangentExitPt (p : Fin G.K) (ϕ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  G.tangentPt p ϕ - G.tangentExitLen p ϕ • perpVec ϕ

/-- Exact norm $\|x_{\mathrm{exit}}(\phi)\| = r_{\mathrm{out}}$. -/
theorem norm_tangentExitPt (p : Fin G.K) (ϕ : ℝ) : ‖G.tangentExitPt p ϕ‖ = G.rOut := by
  let a := ⟪G.centers p, perpVec ϕ⟫_ℝ
  have hinner : ⟪G.tangentPt p ϕ, perpVec ϕ⟫_ℝ = a := by
    rw [tangentPt_apply, inner_add_left, inner_smul_left, inner_dirVec_perpVec, mul_zero,
      add_zero]
  have hgap : 0 ≤ a ^ 2 + G.rOut ^ 2 - ‖G.tangentPt p ϕ‖ ^ 2 := by
    have hlt := (sq_lt_sq₀ (norm_nonneg _) G.rOut_pos.le).mpr (G.norm_tangentPt_lt_rOut p ϕ)
    nlinarith [sq_nonneg a]
  refine (sq_eq_sq₀ (norm_nonneg _) G.rOut_pos.le).mp ?_
  dsimp [tangentExitPt]
  rw [norm_sub_sq_real, norm_smul, norm_perpVec, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_right, hinner]
  have hsq := Real.sq_sqrt hgap
  dsimp [tangentExitLen, a] at hsq ⊢
  linear_combination hsq

/-- Periodicity of `RodGeometry.tangentExitPt` modulo $2\pi$. -/
theorem tangentExitPt_add_two_pi (p : Fin G.K) (ϕ : ℝ) :
    G.tangentExitPt p (ϕ + 2 * Real.pi) = G.tangentExitPt p ϕ := by
  simp [tangentExitPt, tangentExitLen, tangentPt, dirVec_add_two_pi, perpVec_add_two_pi]

/-- Continuity of $\phi \mapsto x_{\mathrm{exit}}(\phi)$. -/
theorem continuous_tangentExitPt (p : Fin G.K) : Continuous (G.tangentExitPt p) := by
  have hpt : Continuous (G.tangentPt p) :=
    continuous_const.add ((contDiff_dirVec (n := 0)).continuous.const_smul G.r)
  have ha : Continuous (fun ϕ : ℝ ↦ ⟪G.centers p, perpVec ϕ⟫_ℝ) :=
    Continuous.inner (𝕜 := ℝ) continuous_const (contDiff_perpVec (n := 0)).continuous
  have hlen : Continuous (G.tangentExitLen p) :=
    ha.add (((ha.pow 2).add continuous_const |>.sub (hpt.norm.pow 2)).sqrt)
  exact hpt.sub (hlen.smul (contDiff_perpVec (n := 0)).continuous)

/-- Real entry angle representative $\psi(\phi) \in \mathbb{R}$ satisfying
$x(\psi(\phi)) = x_{\mathrm{exit}}(\phi)$ in `\eqref{eq:tangent:para}`. -/
noncomputable def tangentPsiReal (p : Fin G.K) (ϕ : ℝ) : ℝ :=
  Classical.choose (exists_dirVec_eq_of_norm_eq_one (u := G.rOut⁻¹ • G.tangentExitPt p ϕ)
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr G.rOut_pos.le),
      G.norm_tangentExitPt, inv_mul_cancel₀ G.rOut_pos.ne']))

/-- Exact boundary point identity $x(\psi(\phi)) = x_{\mathrm{exit}}(\phi)$. -/
theorem outerPt_tangentPsiReal (p : Fin G.K) (ϕ : ℝ) :
    G.outerPt (G.tangentPsiReal p ϕ) = G.tangentExitPt p ϕ := by
  have h := Classical.choose_spec (exists_dirVec_eq_of_norm_eq_one
    (u := G.rOut⁻¹ • G.tangentExitPt p ϕ)
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr G.rOut_pos.le),
      G.norm_tangentExitPt, inv_mul_cancel₀ G.rOut_pos.ne']))
  rw [G.outerPt_apply, tangentPsiReal, h, smul_smul, mul_inv_cancel₀ G.rOut_pos.ne', one_smul]

/-- Real-angle tangent parametrization $\tau(\phi) = (\psi(\phi), \phi + \pi/2)$ from
`\eqref{eq:tangent:para}`. -/
noncomputable def tangentParamReal (p : Fin G.K) (ϕ : ℝ) : ℝ × ℝ :=
  (G.tangentPsiReal p ϕ, ϕ + Real.pi / 2)

/-- Projections $t_p(\psi(\phi), \phi + \pi/2) = L_{\mathrm{exit}}(\phi)$ and
$n_p(\psi(\phi), \phi + \pi/2) = r$. -/
theorem proj_tangentPsiReal (p : Fin G.K) (ϕ : ℝ) :
    G.tProjReal p (G.tangentPsiReal p ϕ) (ϕ + Real.pi / 2) = G.tangentExitLen p ϕ ∧
      G.nProjReal p (G.tangentPsiReal p ϕ) (ϕ + Real.pi / 2) = G.r := by
  have hdiff : G.centers p - G.outerPt (G.tangentPsiReal p ϕ) =
      G.tangentExitLen p ϕ • dirVec (ϕ + Real.pi / 2) +
        G.r • perpVec (ϕ + Real.pi / 2) := by
    rw [G.outerPt_tangentPsiReal, dirVec_add_pi_div_two, perpVec_add_pi_div_two]
    dsimp [tangentExitPt, tangentPt]
    module
  refine ⟨?_, ?_⟩
  · rw [G.tProjReal_apply, hdiff, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_dirVec, one_pow, mul_one, inner_dirVec_perpVec,
      mul_zero, add_zero]
  · rw [G.nProjReal_apply, hdiff, inner_add_right, inner_smul_right, inner_smul_right,
      inner_perpVec_dirVec, mul_zero, zero_add, real_inner_self_eq_norm_sq, norm_perpVec,
      one_pow, mul_one]

/-- Membership $(\psi(\phi), \phi + \pi/2) \in \mathcal{T}_p$ and $\epsilon_{\tau(\phi)} = +1$
(`\eqref{eq:tangent:para}`). -/
theorem coe_tangentParamReal_mem_and_singSide (p : Fin G.K) (ϕ : ℝ) :
    ((G.tangentPsiReal p ϕ : AddCircle (2 * Real.pi)),
      ((ϕ + Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) ∈ G.tangencySet p ∧
      G.singSide p (G.tangentPsiReal p ϕ) (ϕ + Real.pi / 2) = 1 := by
  obtain ⟨ht, hn⟩ := G.proj_tangentPsiReal p ϕ
  refine ⟨(G.coe_mem_tangencySet_iff p _ _).mpr ⟨by rw [hn, abs_of_pos G.r_pos],
    ht ▸ G.tangentExitLen_pos p ϕ⟩, ?_⟩
  rw [G.singSide_apply, hn]
  exact ite_eq_left_iff.mpr fun h ↦ absurd G.r_pos.le h

/-- Exact tangency point identity $y_{\tau(\phi)} = c_p + r\theta(\phi)$ and direction
$\theta_{\tau(\phi)} = \theta^\perp(\phi)$ (`\eqref{eq:tangent:para}`). -/
theorem tangencyPoint_tangentPsiReal (p : Fin G.K) (ϕ : ℝ) :
    G.tangencyPoint p (G.tangentPsiReal p ϕ) (ϕ + Real.pi / 2) = G.tangentPt p ϕ ∧
      dirVec (ϕ + Real.pi / 2) = perpVec ϕ := by
  refine ⟨?_, dirVec_add_pi_div_two ϕ⟩
  rw [G.tangencyPoint_apply, G.outerPt_tangentPsiReal, (G.proj_tangentPsiReal p ϕ).1,
    dirVec_add_pi_div_two]
  dsimp [tangentExitPt]
  abel

/-- Torus tangency parametrization $\phi \mapsto \tau(\phi) \in \mathcal{T}_p$ on
$\mathbb{R}/2\pi\mathbb{Z}$ (`\eqref{eq:tangent:para}`). -/
noncomputable def tangentParamCircle (p : Fin G.K) (ϕ : AddCircle (2 * Real.pi)) :
    AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) :=
  (Classical.choose (G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl)
    (ϕ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))),
    ϕ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))

/-- Agreement of `tangentParamCircle` with `tangentPsiReal` on real angles. -/
theorem tangentParamCircle_coe (p : Fin G.K) (ϕ : ℝ) :
    G.tangentParamCircle p (ϕ : AddCircle (2 * Real.pi)) =
      ((G.tangentPsiReal p ϕ : AddCircle (2 * Real.pi)),
        ((ϕ + Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by
  have hspec := Classical.choose_spec (G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl)
    ((ϕ : AddCircle (2 * Real.pi)) + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))))
  have hcoe : (ϕ : AddCircle (2 * Real.pi)) + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) =
      ((ϕ + Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) :=
    (AddCircle.coe_add (2 * Real.pi) ϕ (Real.pi / 2)).symm
  obtain ⟨hmem, hside⟩ := G.coe_tangentParamReal_mem_and_singSide p ϕ
  have hpsi : (G.tangentPsiReal p ϕ : AddCircle (2 * Real.pi)) =
      Classical.choose (G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl)
        ((ϕ : AddCircle (2 * Real.pi)) + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))) := by
    refine hspec.2 _ ⟨by rwa [hcoe], ?_⟩
    rw [hcoe, G.circleSingSide_coe]
    exact hside
  exact Prod.ext hpsi.symm hcoe

/-- Membership of `tangentParamCircle` in the positive branch $\{\tau \in \mathcal{T}_p :
\epsilon_\tau = +1\}$. -/
theorem tangentParamCircle_mem_posBranch (p : Fin G.K) (ϕ : AddCircle (2 * Real.pi)) :
    G.tangentParamCircle p ϕ ∈ G.tangencySet p ∧
      G.circleSingSide p (G.tangentParamCircle p ϕ).1 (G.tangentParamCircle p ϕ).2 = 1 :=
  (Classical.choose_spec (G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl)
    (ϕ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))))).1

/-- Positive singular-side branch $\{\tau \in \mathcal{T}_p : \epsilon_\tau = +1\}$. -/
noncomputable def posTangencyBranch (p : Fin G.K) :
    Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  {τ ∈ G.tangencySet p | G.circleSingSide p τ.1 τ.2 = 1}

/-- Homeomorphism $\phi \mapsto \tau(\phi)$ from $\mathbb{R}/2\pi\mathbb{Z}$ onto the positive
branch $\{\tau \in \mathcal{T}_p : \epsilon_\tau = +1\}$ with inverse $(\psi, \omega_0) \mapsto
\omega_0 - \pi/2$ (`Article.tex:1195-1198`). -/
noncomputable def tangentPosBranchHomeomorph (p : Fin G.K) :
    AddCircle (2 * Real.pi) ≃ₜ ↥(G.posTangencyBranch p) := by
  have hemb : Topology.IsClosedEmbedding G.circleOuterPt :=
    G.continuous_circleOuterPt.isClosedEmbedding G.circleOuterPt_injective
  let exitCircle : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 2) :=
    Quotient.lift (G.tangentExitPt p) (fun a b hab ↦ by
      change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)) a b at hab
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
      obtain ⟨k, hk⟩ := hab
      have hper : Function.Periodic (G.tangentExitPt p) (2 * Real.pi) :=
        G.tangentExitPt_add_two_pi p
      rw [show b = a + k • (2 * Real.pi) by rw [hk]; abel, hper.zsmul])
  have hexit_cont : Continuous exitCircle :=
    continuous_quot_lift _ (G.continuous_tangentExitPt p)
  have hcomp_eq : G.circleOuterPt ∘ (fun ϕ ↦ (G.tangentParamCircle p ϕ).1) = exitCircle := by
    funext ϕ
    obtain ⟨ϕr, rfl⟩ := Quotient.exists_rep ϕ
    simp only [Function.comp_apply, G.tangentParamCircle_coe, G.circleOuterPt_coe]
    exact G.outerPt_tangentPsiReal p ϕr
  have hfst_cont : Continuous (fun ϕ ↦ (G.tangentParamCircle p ϕ).1) :=
    hemb.isEmbedding.continuous_iff.mpr (by rw [hcomp_eq]; exact hexit_cont)
  have hsnd_cont : Continuous (fun ϕ ↦ (G.tangentParamCircle p ϕ).2) :=
    continuous_id.add continuous_const
  have hparam_cont : Continuous (G.tangentParamCircle p) := hfst_cont.prodMk hsnd_cont
  let toFun : AddCircle (2 * Real.pi) → ↥(G.posTangencyBranch p) :=
    fun ϕ ↦ ⟨G.tangentParamCircle p ϕ, G.tangentParamCircle_mem_posBranch p ϕ⟩
  let invFun : ↥(G.posTangencyBranch p) → AddCircle (2 * Real.pi) :=
    fun τ ↦ τ.1.2 - ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
  have hleft : Function.LeftInverse invFun toFun := fun ϕ ↦ by
    dsimp [invFun, toFun, tangentParamCircle]
    abel
  have hright : Function.RightInverse invFun toFun := fun ⟨⟨ψc, ωc⟩, hmem, hside⟩ ↦ by
    dsimp [invFun, toFun]
    have hω : ωc - ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) +
        ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = ωc := sub_add_cancel _ _
    have huniq := (Classical.choose_spec (G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl)
      (ωc - ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) +
        ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))))).2
    have hψ : Classical.choose (G.existsUnique_tangency_of_singSide_omega p (Or.inl rfl)
        (ωc - ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) +
          ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))) = ψc :=
      (huniq ψc ⟨by rwa [hω], by rwa [hω]⟩).symm
    ext1; exact Prod.ext hψ hω
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hparam_cont.subtype_mk _
      continuous_invFun := (continuous_subtype_val.snd).sub continuous_const }

end RodGeometry
end NonCancellationAndBranch

section EssentialNonCancellation

namespace RodGeometry
variable (G : RodGeometry)

/-- Assumption `\label{ass:essential_noncancel}` (`Article.tex:1206-1241`) for target rod $B_p$:
(i) $a_p - a_0 \ne 0$; (ii) there exist $m \ne p$ and $\phi_* \in \mathbb{R}$ such that at
$\tau_* = \tau(\phi_*)$, $|\rho_m(y_{\tau_*}, \omega_*)| = r$, $\sigma_m(y_{\tau_*}, \omega_*) > 0$,
$f_m \ne 0$, and $|\rho_q(y_{\tau_*}, \omega_*)| \ne r$ for all $q \notin \{p, m\}$; (iii) every
rod $q \in \mathcal{C}(y_{\tau_*}, \omega_*)$ satisfies $d_q + \ell_q < \sigma_m$. -/
def EssentialNonCancel (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (p : Fin G.K) : Prop :=
  aVec p - a₀ ≠ 0 ∧
    ∃ m : Fin G.K, m ≠ p ∧ ∃ ϕStar : ℝ,
      let yStar := G.tangentPt p ϕStar
      let ωStar := ϕStar + Real.pi / 2
      |G.rhoProj m yStar ωStar| = G.r ∧
        0 < G.sigmaProj m yStar ωStar ∧
        fVec m ≠ 0 ∧
        (∀ q : Fin G.K, q ≠ p → q ≠ m → |G.rhoProj q yStar ωStar| ≠ G.r) ∧
        (∀ q ∈ G.crossedRods yStar ωStar,
          G.entryParam q yStar ωStar + G.chordLength q yStar ωStar <
            G.sigmaProj m yStar ωStar)

/-- Unfolding of `RodGeometry.EssentialNonCancel`. -/
@[simp, grind =]
theorem essentialNonCancel_iff (a₀ : ℝ) (aVec fVec : Fin G.K → ℝ) (p : Fin G.K) :
    G.EssentialNonCancel a₀ aVec fVec p ↔
      aVec p - a₀ ≠ 0 ∧
        ∃ m : Fin G.K, m ≠ p ∧ ∃ ϕStar : ℝ,
          let yStar := G.tangentPt p ϕStar
          let ωStar := ϕStar + Real.pi / 2
          |G.rhoProj m yStar ωStar| = G.r ∧
            0 < G.sigmaProj m yStar ωStar ∧
            fVec m ≠ 0 ∧
            (∀ q : Fin G.K, q ≠ p → q ≠ m → |G.rhoProj q yStar ωStar| ≠ G.r) ∧
            (∀ q ∈ G.crossedRods yStar ωStar,
              G.entryParam q yStar ωStar + G.chordLength q yStar ωStar <
                G.sigmaProj m yStar ωStar) := by rfl

/-- Along $y(\phi) = c_p + r\theta(\phi)$, $\omega(\phi) = \phi + \pi/2$,
$\rho_q(y(\phi), \omega(\phi)) = r - \langle \theta(\phi), c_q - c_p \rangle$ and
$\sigma_q(y(\phi), \omega(\phi)) = -\langle \theta^\perp(\phi), c_q - c_p \rangle$. -/
theorem rhoProj_and_sigmaProj_tangentPt (p q : Fin G.K) (ϕ : ℝ) :
    G.rhoProj q (G.tangentPt p ϕ) (ϕ + Real.pi / 2) =
      G.r - ⟪dirVec ϕ, G.centers q - G.centers p⟫_ℝ ∧
    G.sigmaProj q (G.tangentPt p ϕ) (ϕ + Real.pi / 2) =
      -⟪perpVec ϕ, G.centers q - G.centers p⟫_ℝ := by
  have hsub : G.centers q - G.tangentPt p ϕ = (G.centers q - G.centers p) - G.r • dirVec ϕ := by
    rw [tangentPt_apply]; abel
  refine ⟨?_, ?_⟩
  · rw [G.rhoProj_apply, perpVec_add_pi_div_two, hsub, inner_neg_left, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_dirVec, one_pow, mul_one]
    ring
  · rw [G.sigmaProj_apply, dirVec_add_pi_div_two, hsub, inner_sub_right, inner_smul_right,
      inner_perpVec_dirVec, mul_zero, sub_zero]

/-- Exact $\phi$-derivative $\frac{d}{d\phi}\rho_q(y(\phi), \phi + \pi/2) =
\sigma_q(y(\phi), \phi + \pi/2)$ (`Article.tex:1258`). -/
theorem hasDerivAt_rhoProj_tangentPt (p q : Fin G.K) (ϕ : ℝ) :
    HasDerivAt (fun ϕ' ↦ G.rhoProj q (G.tangentPt p ϕ') (ϕ' + Real.pi / 2))
      (G.sigmaProj q (G.tangentPt p ϕ) (ϕ + Real.pi / 2)) ϕ := by
  have heq : (fun ϕ' ↦ G.rhoProj q (G.tangentPt p ϕ') (ϕ' + Real.pi / 2)) =
      fun ϕ' ↦ G.r - ⟪dirVec ϕ', G.centers q - G.centers p⟫_ℝ :=
    funext fun ϕ' ↦ (G.rhoProj_and_sigmaProj_tangentPt p q ϕ').1
  rw [heq, (G.rhoProj_and_sigmaProj_tangentPt p q ϕ).2]
  have hd := (hasDerivAt_dirVec ϕ).inner ℝ (hasDerivAt_const ϕ (G.centers q - G.centers p))
  exact ((hasDerivAt_const ϕ G.r).fun_sub hd).congr_deriv (by simp)

/-- Exact $\phi$-derivative $\frac{d}{d\phi}\sigma_q(y(\phi), \phi + \pi/2) =
\langle \theta(\phi), c_q - c_p \rangle$. -/
theorem hasDerivAt_sigmaProj_tangentPt (p q : Fin G.K) (ϕ : ℝ) :
    HasDerivAt (fun ϕ' ↦ G.sigmaProj q (G.tangentPt p ϕ') (ϕ' + Real.pi / 2))
      ⟪dirVec ϕ, G.centers q - G.centers p⟫_ℝ ϕ := by
  have heq : (fun ϕ' ↦ G.sigmaProj q (G.tangentPt p ϕ') (ϕ' + Real.pi / 2)) =
      fun ϕ' ↦ -⟪perpVec ϕ', G.centers q - G.centers p⟫_ℝ :=
    funext fun ϕ' ↦ (G.rhoProj_and_sigmaProj_tangentPt p q ϕ').2
  rw [heq]
  have hd := (hasDerivAt_perpVec ϕ).inner ℝ (hasDerivAt_const ϕ (G.centers q - G.centers p))
  simpa [inner_neg_left] using hd.fun_neg

private lemma differentiableAt_finset_sum {ι : Type*} (T : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ T, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun t ↦ ∑ i ∈ T, f i t) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact differentiableAt_const 0
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i T)).fun_add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_sum {ι : Type*} (T : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ T, ContinuousAt (f i) x) :
    ContinuousAt (fun t ↦ ∑ i ∈ T, f i t) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i T)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Real-angle version of Lemma `\label{lm:noncancellation}` (`Article.tex:1242-1385`): under
Assumption `\ref{ass:essential_noncancel}` for rod $B_p$, there exist $\phi_1 \in \mathbb{R}$ and
$\eta_0 > 0$ such that for all $|\phi' - \phi_1| < \eta_0$, $(\psi(\phi'), \phi' + \pi/2)$ is a
simple non-cancelling tangency of $B_p$. -/
theorem exists_real_nonCancelling_of_essentialNonCancel (X : ParameterBox G)
    {aVec fVec : Fin G.K → ℝ} (hpX : (aVec, fVec) ∈ X.coeffSet) {p : Fin G.K}
    (hass : G.EssentialNonCancel X.a₀ aVec fVec p) :
    ∃ ϕ₁ : ℝ, ∃ η₀ > 0, ∀ ϕ' : ℝ, |ϕ' - ϕ₁| < η₀ →
      G.IsNonCancelling X.a₀ aVec fVec p (G.tangentPsiReal p ϕ') (ϕ' + Real.pi / 2) := by
  classical
  obtain ⟨ha_jump, m, hmp, ϕStar, hρm_abs, hσm_pos, hfm_ne, hnot_tan, hlast⟩ := hass
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := G.tangentPt p
  let ω : ℝ → ℝ := fun ϕ ↦ ϕ + Real.pi / 2
  let ρ : Fin G.K → ℝ → ℝ := fun q ϕ ↦ G.rhoProj q (y ϕ) (ω ϕ)
  let σ : Fin G.K → ℝ → ℝ := fun q ϕ ↦ G.sigmaProj q (y ϕ) (ω ϕ)
  let d : Fin G.K → ℝ → ℝ := fun q ϕ ↦ G.entryParam q (y ϕ) (ω ϕ)
  let ℓ : Fin G.K → ℝ → ℝ := fun q ϕ ↦ G.chordLength q (y ϕ) (ω ϕ)
  have hρ_diff : ∀ q ϕ, HasDerivAt (ρ q) (σ q ϕ) ϕ := G.hasDerivAt_rhoProj_tangentPt p
  have hσ_diff : ∀ q ϕ, DifferentiableAt ℝ (σ q) ϕ :=
    fun q ϕ ↦ (G.hasDerivAt_sigmaProj_tangentPt p q ϕ).differentiableAt
  let sm : ℝ := if 0 ≤ ρ m ϕStar then 1 else -1
  have hsm_sq : sm ^ 2 = 1 := by dsimp [sm]; split_ifs <;> norm_num
  have hρm_val : ρ m ϕStar = sm * G.r := by
    dsimp [sm]; split_ifs with hnn
    · rw [one_mul, ← hρm_abs, abs_of_nonneg hnn]
    · push Not at hnn; rw [neg_one_mul, ← hρm_abs, abs_of_neg hnn, neg_neg]
  let ε : ℝ := -sm
  have hε_abs : |ε| = 1 := by dsimp [ε, sm]; split_ifs <;> norm_num
  have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; rw [neg_sq, hsm_sq]
  let ϕ : ℝ → ℝ := fun t ↦ ϕStar + ε * t
  have hϕ0 : ϕ 0 = ϕStar := by simp [ϕ]
  have hϕ_deriv : ∀ t, HasDerivAt ϕ ε t := fun t ↦
    ((((hasDerivAt_id t).const_mul ε).const_add ϕStar).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one ε)
  let g : ℝ → ℝ := fun t ↦ G.r ^ 2 - ρ m (ϕ t) ^ 2
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [hϕ0, hρm_val, mul_pow, hsm_sq, one_mul, sub_self]
  have hg_deriv0 : HasDerivAt g (2 * G.r * σ m ϕStar) 0 := by
    have h1 : HasDerivAt (fun t ↦ ρ m (ϕ t)) (σ m ϕStar * ε) 0 := by
      have hc := (hρ_diff m (ϕ 0)).comp 0 (hϕ_deriv 0)
      rwa [hϕ0] at hc
    have h2 : HasDerivAt (fun t ↦ ρ m (ϕ t) ^ 2) (-2 * G.r * σ m ϕStar) 0 := by
      refine (h1.pow 2).congr_deriv ?_
      rw [hϕ0, hρm_val]; dsimp [ε]
      linear_combination -(2 * G.r * σ m ϕStar) * hsm_sq
    exact ((hasDerivAt_const (0 : ℝ) (G.r ^ 2)).fun_sub h2).congr_deriv (by ring)
  have hg_pos_lim : 0 < 2 * G.r * σ m ϕStar := mul_pos (mul_pos two_pos G.r_pos) hσm_pos
  have hg_slope : Tendsto (fun t ↦ g t / t) (𝓝[>] (0 : ℝ)) (𝓝 (2 * G.r * σ m ϕStar)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hg_deriv0).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ht.ne'))
    refine h.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    simp [slope, hg0, div_eq_inv_mul]
  let S₀ : Finset (Fin G.K) := G.crossedRodsFinset (y ϕStar) (ω ϕStar)
  have hp_not_S₀ : p ∉ S₀ := fun hpS ↦ by
    have h := (G.mem_crossedRods_iff _ _ p).mp ((G.mem_crossedRodsFinset_iff _ _ p).mp hpS)
    have hnorm : ‖G.centers p - y ϕStar‖ = G.r := by
      dsimp [y]; rw [tangentPt_apply, show G.centers p - (G.centers p + G.r • dirVec ϕStar) =
        -(G.r • dirVec ϕStar) by abel, norm_neg, norm_smul, norm_dirVec, mul_one,
        Real.norm_of_nonneg G.r_pos.le]
    exact h.1.ne hnorm.symm
  have hm_not_S₀ : m ∉ S₀ := fun hmS ↦ by
    have h := (G.mem_crossedRods_iff _ _ m).mp ((G.mem_crossedRodsFinset_iff _ _ m).mp hmS)
    exact h.2.1.ne hρm_abs
  have hdℓ_diff_S₀ : ∀ q ∈ S₀, ∀ t₀ : ℝ, |ρ q (ϕ t₀)| < G.r →
      DifferentiableAt ℝ (fun t ↦ d q (ϕ t)) t₀ ∧
        DifferentiableAt ℝ (fun t ↦ ℓ q (ϕ t)) t₀ := by
    intro q _ t₀ hρq
    have hpos : 0 < G.r ^ 2 - ρ q (ϕ t₀) ^ 2 := by
      rw [← sq_abs (ρ q (ϕ t₀))]
      exact sub_pos.mpr ((sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mpr hρq)
    have hρc : DifferentiableAt ℝ (fun t ↦ ρ q (ϕ t)) t₀ :=
      ((hρ_diff q (ϕ t₀)).comp t₀ (hϕ_deriv t₀)).differentiableAt
    have hσc : DifferentiableAt ℝ (fun t ↦ σ q (ϕ t)) t₀ :=
      (hσ_diff q (ϕ t₀)).comp t₀ (hϕ_deriv t₀).differentiableAt
    have hsq : DifferentiableAt ℝ (fun t ↦ G.r ^ 2 - ρ q (ϕ t) ^ 2) t₀ :=
      (differentiableAt_const _).fun_sub (hρc.pow 2)
    have hsqrt : DifferentiableAt ℝ (fun t ↦ Real.sqrt (G.r ^ 2 - ρ q (ϕ t) ^ 2)) t₀ :=
      (Real.hasDerivAt_sqrt hpos.ne').differentiableAt.comp t₀ hsq
    have hd_fun : (fun t ↦ d q (ϕ t)) = fun t ↦ σ q (ϕ t) - Real.sqrt (G.r ^ 2 - ρ q (ϕ t) ^ 2) :=
      funext fun t ↦ G.entryParam_apply q (y (ϕ t)) (ω (ϕ t))
    have hℓ_fun : (fun t ↦ ℓ q (ϕ t)) = fun t ↦ 2 * Real.sqrt (G.r ^ 2 - ρ q (ϕ t) ^ 2) :=
      funext fun t ↦ G.chordLength_apply q (y (ϕ t)) (ω (ϕ t))
    rw [hd_fun, hℓ_fun]
    exact ⟨hσc.fun_sub hsqrt, (differentiableAt_const 2).fun_mul hsqrt⟩
  have hS₀_ρ : ∀ q ∈ S₀, |ρ q ϕStar| < G.r := fun q hq ↦
    ((G.mem_crossedRods_iff _ _ q).mp ((G.mem_crossedRodsFinset_iff _ _ q).mp hq)).2.1
  have hother_ev : ∀ q : Fin G.K, q ≠ p → q ≠ m → ∀ᶠ t in 𝓝 (0 : ℝ),
      |ρ q (ϕ t)| ≠ G.r ∧ (q ∈ G.crossedRods (y (ϕ t)) (ω (ϕ t)) ↔ q ∈ S₀) := by
    intro q hqp hqm
    have hdist_all : ∀ t, G.r < ‖G.centers q - y (ϕ t)‖ := fun t ↦
      G.r_lt_norm_center_sub_of_mem_sphere hqp (G.tangentPt_mem_sphere p (ϕ t))
    have hρ_cont : ContinuousAt (fun t ↦ |ρ q (ϕ t)|) 0 :=
      (((hρ_diff q (ϕ 0)).comp 0 (hϕ_deriv 0)).continuousAt).abs
    have hσ_cont : ContinuousAt (fun t ↦ σ q (ϕ t)) 0 :=
      ((hσ_diff q (ϕ 0)).comp 0 (hϕ_deriv 0).differentiableAt).continuousAt
    have hne0 : |ρ q (ϕ 0)| ≠ G.r := by rw [hϕ0]; exact hnot_tan q hqp hqm
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hσ_ne : σ q (ϕ 0) ≠ 0 := G.sigmaProj_ne_zero_of_mem_transverseSet q
        (p := (y (ϕ 0), ω (ϕ 0))) ((G.mem_transverseSet_iff q _).mpr ⟨hdist_all 0, hlt⟩)
      rcases lt_or_gt_of_ne hσ_ne with hσ_neg | hσ_pos
      · have hnot0 : q ∉ S₀ := fun hqS ↦ by
          have hc := (G.mem_crossedRods_iff _ _ q).mp ((G.mem_crossedRodsFinset_iff _ _ q).mp hqS)
          rw [hϕ0] at hσ_neg; exact hσ_neg.not_gt hc.2.2
        filter_upwards [hρ_cont.eventually (isOpen_Iio.mem_nhds hlt),
          hσ_cont.eventually (isOpen_Iio.mem_nhds hσ_neg)] with t hρt hσt
        exact ⟨hρt.ne, iff_of_false
          (fun hc ↦ hσt.not_gt ((G.mem_crossedRods_iff _ _ q).mp hc).2.2) hnot0⟩
      · have hin0 : q ∈ S₀ := by
          rw [G.mem_crossedRodsFinset_iff, G.mem_crossedRods_iff]
          rw [hϕ0] at hlt hσ_pos
          exact ⟨G.r_lt_norm_center_sub_of_mem_sphere hqp (G.tangentPt_mem_sphere p ϕStar),
            hlt, hσ_pos⟩
        filter_upwards [hρ_cont.eventually (isOpen_Iio.mem_nhds hlt),
          hσ_cont.eventually (isOpen_Ioi.mem_nhds hσ_pos)] with t hρt hσt
        exact ⟨hρt.ne, iff_of_true
          ((G.mem_crossedRods_iff _ _ q).mpr ⟨hdist_all t, hρt, hσt⟩) hin0⟩
    · have hnot0 : q ∉ S₀ := fun hqS ↦ by
        have hc := (G.mem_crossedRods_iff _ _ q).mp ((G.mem_crossedRodsFinset_iff _ _ q).mp hqS)
        rw [hϕ0] at hgt; exact hgt.not_gt hc.2.1
      filter_upwards [hρ_cont.eventually (isOpen_Ioi.mem_nhds hgt)] with t hρt
      exact ⟨hρt.ne', iff_of_false
        (fun hc ↦ hρt.not_gt ((G.mem_crossedRods_iff _ _ q).mp hc).2.1) hnot0⟩
  have hord_ev : ∀ q₁ q₂ : Fin G.K, ∀ᶠ t in 𝓝 (0 : ℝ),
      q₁ ∈ S₀ → q₂ ∈ S₀ → (d q₁ (ϕ t) < d q₂ (ϕ t) ↔ d q₁ ϕStar < d q₂ ϕStar) := by
    intro q₁ q₂
    by_cases h12 : q₁ ∈ S₀ ∧ q₂ ∈ S₀ ∧ q₁ ≠ q₂
    · obtain ⟨hq₁, hq₂, hne⟩ := h12
      have hd₁ : ContinuousAt (fun t ↦ d q₁ (ϕ t)) 0 :=
        (hdℓ_diff_S₀ q₁ hq₁ 0 (by rw [hϕ0]; exact hS₀_ρ q₁ hq₁)).1.continuousAt
      have hd₂ : ContinuousAt (fun t ↦ d q₂ (ϕ t)) 0 :=
        (hdℓ_diff_S₀ q₂ hq₂ 0 (by rw [hϕ0]; exact hS₀_ρ q₂ hq₂)).1.continuousAt
      have hne_d : d q₁ ϕStar ≠ d q₂ ϕStar := G.entryParam_ne_of_ne hne
        ((G.mem_crossedRodsFinset_iff _ _ q₁).mp hq₁)
        ((G.mem_crossedRodsFinset_iff _ _ q₂).mp hq₂)
      rcases lt_or_gt_of_ne hne_d with hlt | hgt
      · have hsub0 : 0 < d q₂ (ϕ 0) - d q₁ (ϕ 0) := by rw [hϕ0]; linarith
        filter_upwards [(hd₂.sub hd₁).eventually (isOpen_Ioi.mem_nhds hsub0)] with t ht _ _
        exact iff_of_true (sub_pos.mp ht) hlt
      · have hsub0 : 0 < d q₁ (ϕ 0) - d q₂ (ϕ 0) := by rw [hϕ0]; linarith
        filter_upwards [(hd₁.sub hd₂).eventually (isOpen_Ioi.mem_nhds hsub0)] with t ht _ _
        exact iff_of_false (sub_pos.mp ht).not_gt hgt.not_gt
    · exact Filter.Eventually.of_forall fun _ hq₁ hq₂ ↦ by
        have heq : q₁ = q₂ := by by_contra hne; exact h12 ⟨hq₁, hq₂, hne⟩
        subst heq; simp
  have hdm_tend : Tendsto (fun t ↦ d m (ϕ t)) (𝓝 (0 : ℝ)) (𝓝 (σ m ϕStar)) := by
    have hσc : ContinuousAt (fun t ↦ σ m (ϕ t)) 0 :=
      ((hσ_diff m (ϕ 0)).comp 0 (hϕ_deriv 0).differentiableAt).continuousAt
    have hgc : ContinuousAt (fun t ↦ Real.sqrt (g t)) 0 :=
      (((hρ_diff m (ϕ 0)).comp 0 (hϕ_deriv 0)).continuousAt.pow 2 |>
        continuousAt_const.sub).sqrt
    have hdm_eq : (fun t ↦ d m (ϕ t)) = fun t ↦ σ m (ϕ t) - Real.sqrt (g t) :=
      funext fun t ↦ G.entryParam_apply m (y (ϕ t)) (ω (ϕ t))
    have h0 : σ m (ϕ 0) - Real.sqrt (g 0) = σ m ϕStar := by
      rw [hϕ0, hg0, Real.sqrt_zero, sub_zero]
    rw [hdm_eq]
    exact h0 ▸ (hσc.sub hgc).tendsto
  have hlast_ev : ∀ q : Fin G.K, ∀ᶠ t in 𝓝 (0 : ℝ),
      q ∈ S₀ → d q (ϕ t) < d m (ϕ t) := by
    intro q
    by_cases hq : q ∈ S₀
    · have hqC := (G.mem_crossedRodsFinset_iff _ _ q).mp hq
      have hlt0 : d q (ϕ 0) < σ m ϕStar := by
        rw [hϕ0]
        linarith [hlast q hqC, G.chordLength_pos q (hS₀_ρ q hq)]
      have hdq : ContinuousAt (fun t ↦ d q (ϕ t)) 0 :=
        (hdℓ_diff_S₀ q hq 0 (by rw [hϕ0]; exact hS₀_ρ q hq)).1.continuousAt
      filter_upwards [(hdm_tend.sub hdq.tendsto).eventually
        (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt0))] with t ht _
      exact sub_pos.mp ht
    · exact Filter.Eventually.of_forall fun _ hq' ↦ absurd hq' hq
  have hσm_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < σ m (ϕ t) := by
    have hσc : ContinuousAt (fun t ↦ σ m (ϕ t)) 0 :=
      ((hσ_diff m (ϕ 0)).comp 0 (hϕ_deriv 0).differentiableAt).continuousAt
    exact hσc.eventually (isOpen_Ioi.mem_nhds (show 0 < σ m (ϕ 0) by rwa [hϕ0]))
  have hS₀_rho_ev : ∀ q : Fin G.K, ∀ᶠ t in 𝓝 (0 : ℝ), q ∈ S₀ → |ρ q (ϕ t)| < G.r := by
    intro q
    by_cases hq : q ∈ S₀
    · have hc : ContinuousAt (fun t ↦ |ρ q (ϕ t)|) 0 :=
        (((hρ_diff q (ϕ 0)).comp 0 (hϕ_deriv 0)).continuousAt).abs
      filter_upwards [hc.eventually
        (isOpen_Iio.mem_nhds (show |ρ q (ϕ 0)| < G.r by rw [hϕ0]; exact hS₀_ρ q hq))]
        with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hq
  have hnhds_all : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < σ m (ϕ t) ∧
      (∀ q : Fin G.K, q ≠ p → q ≠ m →
        |ρ q (ϕ t)| ≠ G.r ∧ (q ∈ G.crossedRods (y (ϕ t)) (ω (ϕ t)) ↔ q ∈ S₀)) ∧
      (∀ q₁ q₂ : Fin G.K, q₁ ∈ S₀ → q₂ ∈ S₀ →
        (d q₁ (ϕ t) < d q₂ (ϕ t) ↔ d q₁ ϕStar < d q₂ ϕStar)) ∧
      (∀ q ∈ S₀, d q (ϕ t) < d m (ϕ t) ∧ |ρ q (ϕ t)| < G.r) := by
    have hoth' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q : Fin G.K, q ≠ p → q ≠ m →
        |ρ q (ϕ t)| ≠ G.r ∧ (q ∈ G.crossedRods (y (ϕ t)) (ω (ϕ t)) ↔ q ∈ S₀) := by
      rw [Filter.eventually_all]; intro q
      by_cases hqp : q = p
      · exact Filter.Eventually.of_forall fun _ h _ ↦ absurd hqp h
      · by_cases hqm : q = m
        · exact Filter.Eventually.of_forall fun _ _ h ↦ absurd hqm h
        · filter_upwards [hother_ev q hqp hqm] with t ht _ _; exact ht
    filter_upwards [hσm_ev, hoth',
      Filter.eventually_all.mpr fun q₁ ↦ Filter.eventually_all.mpr (hord_ev q₁),
      Filter.eventually_all.mpr hlast_ev, Filter.eventually_all.mpr hS₀_rho_ev]
      with t h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, fun q hq ↦ ⟨h4 q hq, h5 q hq⟩⟩
  have hgt_pos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    filter_upwards [hg_slope.eventually (isOpen_Ioi.mem_nhds hg_pos_lim),
      self_mem_nhdsWithin] with t hdiv ht
    exact (div_pos_iff_of_pos_right ht).mp hdiv
  obtain ⟨δ, hδ_pos, hIoo⟩ : ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      0 < g t ∧ 0 < σ m (ϕ t) ∧
      (∀ q : Fin G.K, q ≠ p → q ≠ m →
        |ρ q (ϕ t)| ≠ G.r ∧ (q ∈ G.crossedRods (y (ϕ t)) (ω (ϕ t)) ↔ q ∈ S₀)) ∧
      (∀ q₁ q₂ : Fin G.K, q₁ ∈ S₀ → q₂ ∈ S₀ →
        (d q₁ (ϕ t) < d q₂ (ϕ t) ↔ d q₁ ϕStar < d q₂ ϕStar)) ∧
      (∀ q ∈ S₀, d q (ϕ t) < d m (ϕ t) ∧ |ρ q (ϕ t)| < G.r) := by
    have hcomb : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ :=
      hgt_pos_ev.and (nhdsWithin_le_nhds hnhds_all)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hcomb
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hm_ball : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2), ht.1⟩
    obtain ⟨hg_t, hrest⟩ := hball hm_ball
    exact ⟨hg_t, hrest⟩
  let Wq : Fin G.K → ℝ → ℝ := fun q t ↦
    fVec q * (1 - Real.exp (-aVec q * ℓ q (ϕ t))) / aVec q
  let Bq : Fin G.K → ℝ → ℝ := fun q t ↦
    X.a₀ * d q (ϕ t) +
      ∑ j ∈ S₀.filter (fun j ↦ d j ϕStar < d q ϕStar), (aVec j - X.a₀) * ℓ j (ϕ t)
  let Ubg : ℝ → ℝ := fun t ↦ ∑ q ∈ S₀, Wq q t * Real.exp (-Bq q t)
  let βm : ℝ → ℝ := fun t ↦
    X.a₀ * d m (ϕ t) + ∑ j ∈ S₀, (aVec j - X.a₀) * ℓ j (ϕ t)
  let Mterm : ℝ → ℝ := fun t ↦
    (fVec m * (1 - Real.exp (-aVec m * ℓ m (ϕ t))) / aVec m) * Real.exp (-βm t)
  let utan : ℝ → ℝ := fun t ↦
    G.tangentialTrace X.a₀ aVec fVec p (G.tangentPsiReal p (ϕ t)) (ω (ϕ t))
  have hρm_lt_Ioo : ∀ t ∈ Set.Ioo 0 δ, |ρ m (ϕ t)| < G.r := fun t ht ↦ by
    have hg_t := (hIoo t ht).1
    dsimp [g] at hg_t
    exact (sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mp (by rw [sq_abs]; linarith)
  have hsimple_Ioo : ∀ t ∈ Set.Ioo 0 δ,
      ((G.tangentPsiReal p (ϕ t) : AddCircle (2 * Real.pi)),
        ((ω (ϕ t) : ℝ) : AddCircle (2 * Real.pi))) ∈ G.simpleTangencySet p := by
    intro t ht
    rw [G.coe_mem_simpleTangencySet_iff_not_tangent]
    refine ⟨(G.coe_tangentParamReal_mem_and_singSide p (ϕ t)).1, fun q hqp ↦ ?_⟩
    have hρ_eq : G.nProjReal q (G.tangentPsiReal p (ϕ t)) (ω (ϕ t)) = ρ q (ϕ t) := by
      rw [← G.rhoProj_tangencyPoint_eq_nProjReal q p (G.tangentPsiReal p (ϕ t)) (ω (ϕ t)),
        (G.tangencyPoint_tangentPsiReal p (ϕ t)).1]
    rw [hρ_eq]
    by_cases hqm : q = m
    · subst hqm; exact (hρm_lt_Ioo t ht).ne
    · exact ((hIoo t ht).2.2.1 q hqp hqm).1
  have hutan_eq_Ioo : ∀ t ∈ Set.Ioo 0 δ, utan t = Ubg t + Mterm t := by
    intro t ht
    obtain ⟨_, hσm_t, hoth_t, hord_t, hlast_t⟩ := hIoo t ht
    have hyt_eq : G.tangencyPoint p (G.tangentPsiReal p (ϕ t)) (ω (ϕ t)) = y (ϕ t) :=
      (G.tangencyPoint_tangentPsiReal p (ϕ t)).1
    have hnp_r : |G.nProjReal p (G.tangentPsiReal p (ϕ t)) (ω (ϕ t))| = G.r := by
      rw [(G.proj_tangentPsiReal p (ϕ t)).2, abs_of_pos G.r_pos]
    have hcross_eq : G.crossedRodsFinset (y (ϕ t)) (ω (ϕ t)) = insert m S₀ := by
      ext q
      simp only [G.mem_crossedRodsFinset_iff, Finset.mem_insert]
      by_cases hqp : q = p
      · rw [hqp]
        have hp_not : p ∉ G.crossedRods (y (ϕ t)) (ω (ϕ t)) := fun hc ↦ by
          have h1 := (G.mem_crossedRods_iff _ _ p).mp hc
          have hn : ‖G.centers p - y (ϕ t)‖ = G.r := by
            dsimp [y]; rw [tangentPt_apply,
              show G.centers p - (G.centers p + G.r • dirVec (ϕ t)) = -(G.r • dirVec (ϕ t)) by abel,
              norm_neg, norm_smul, norm_dirVec, mul_one, Real.norm_of_nonneg G.r_pos.le]
          exact h1.1.ne hn.symm
        exact iff_of_false hp_not (fun h ↦ h.elim (fun hpm ↦ hmp hpm.symm) hp_not_S₀)
      · by_cases hqm : q = m
        · rw [hqm]
          have hm_in : m ∈ G.crossedRods (y (ϕ t)) (ω (ϕ t)) :=
            (G.mem_crossedRods_iff _ _ m).mpr
              ⟨G.r_lt_norm_center_sub_of_mem_sphere hmp (G.tangentPt_mem_sphere p (ϕ t)),
                hρm_lt_Ioo t ht, hσm_t⟩
          exact iff_of_true hm_in (Or.inl rfl)
        · exact ((hoth_t q hqp hqm).2).trans
            ⟨Or.inr, fun h ↦ h.elim (fun h' ↦ absurd h' hqm) id⟩
    have hσp_le : G.sigmaProj p (y (ϕ t)) (ω (ϕ t)) ≤ 0 := by
      rw [← hyt_eq, G.sigmaProj_tangencyPoint_self]
    have hyp_sph : y (ϕ t) ∈ Metric.sphere (G.centers p) G.r := G.tangentPt_mem_sphere p (ϕ t)
    dsimp [utan]
    rw [G.tangentialTrace_eq_sum X hpX hnp_r]
    simp only [G.chordWeight_apply, G.chordWeightFrom_apply, G.accumAtten_apply, hyt_eq]
    rw [hcross_eq, Finset.sum_insert hm_not_S₀, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun q hqS ↦ ?_
      have hq_in : q ∈ G.crossedRods (y (ϕ t)) (ω (ϕ t)) := by
        rw [← G.mem_crossedRodsFinset_iff, hcross_eq]
        exact Finset.mem_insert_of_mem hqS
      rw [G.accumAttenFrom_eq_moderator_add_rods_of_sigmaProj_nonpos X.a₀ aVec hyp_sph hσp_le hq_in,
        hcross_eq]
      congr 1; congr 1; congr 1
      have hfilt : (insert m S₀).filter (fun j ↦ d j (ϕ t) < d q (ϕ t)) =
          S₀.filter (fun j ↦ d j ϕStar < d q ϕStar) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hjm | hjS, hlt⟩
          · rw [hjm] at hlt
            exact absurd hlt (hlast_t q hqS).1.not_gt
          · exact ⟨hjS, (hord_t j q hjS hqS).mp hlt⟩
        · rintro ⟨hjS, hlt⟩
          exact ⟨Or.inr hjS, (hord_t j q hjS hqS).mpr hlt⟩
      dsimp only [Bq, d, ℓ] at hfilt ⊢
      rw [hfilt]
    · have hm_in : m ∈ G.crossedRods (y (ϕ t)) (ω (ϕ t)) := by
        rw [← G.mem_crossedRodsFinset_iff, hcross_eq]
        exact Finset.mem_insert_self m S₀
      rw [G.accumAttenFrom_eq_moderator_add_rods_of_sigmaProj_nonpos X.a₀ aVec hyp_sph hσp_le hm_in,
        hcross_eq]
      congr 1; congr 1; congr 1
      have hfilt_m : (insert m S₀).filter (fun j ↦ d j (ϕ t) < d m (ϕ t)) = S₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hjm | hjS, hlt⟩
          · rw [hjm] at hlt; exact absurd hlt (lt_irrefl _)
          · exact hjS
        · intro hjS
          exact ⟨Or.inr hjS, (hlast_t j hjS).1⟩
      dsimp only [βm, d, ℓ] at hfilt_m ⊢
      rw [hfilt_m]
  have hUbg_diff0 : DifferentiableAt ℝ Ubg 0 := by
    refine differentiableAt_finset_sum S₀ fun q hq ↦ ?_
    have hρq0 : |ρ q (ϕ 0)| < G.r := by rw [hϕ0]; exact hS₀_ρ q hq
    obtain ⟨hd0, hℓ0⟩ := hdℓ_diff_S₀ q hq 0 hρq0
    have hWq : DifferentiableAt ℝ (Wq q) 0 :=
      ((differentiableAt_const (fVec q)).fun_mul
        ((differentiableAt_const 1).fun_sub
          (((differentiableAt_const (-aVec q)).fun_mul hℓ0).exp))).div_const (aVec q)
    have hBq_sum : DifferentiableAt ℝ
        (fun t ↦ ∑ j ∈ S₀.filter (fun j ↦ d j ϕStar < d q ϕStar),
          (aVec j - X.a₀) * ℓ j (ϕ t)) 0 :=
      differentiableAt_finset_sum _ fun j hj ↦ by
        have hjS := (Finset.mem_filter.mp hj).1
        have hρj0 : |ρ j (ϕ 0)| < G.r := by rw [hϕ0]; exact hS₀_ρ j hjS
        exact (differentiableAt_const _).fun_mul (hdℓ_diff_S₀ j hjS 0 hρj0).2
    have hBq : DifferentiableAt ℝ (Bq q) 0 :=
      ((differentiableAt_const X.a₀).fun_mul hd0).fun_add hBq_sum
    exact hWq.fun_mul hBq.fun_neg.exp
  have hUbg_div_sqrt : Tendsto (fun t ↦ (Ubg t - Ubg 0) / Real.sqrt t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hslope : Tendsto (fun t ↦ (Ubg t - Ubg 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv Ubg 0)) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hUbg_diff0.hasDerivAt).mono_left
        (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ht.ne'))
      refine h.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      simp [slope, div_eq_inv_mul]
    have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hprod := hsqrt0.mul hslope
    rw [zero_mul] at hprod
    refine hprod.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    have hsq := Real.mul_self_sqrt ht.le
    have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [ht.ne', hne]
    linear_combination (Ubg t - Ubg 0) * hsq
  let βStar : ℝ := X.a₀ * σ m ϕStar + ∑ j ∈ S₀, (aVec j - X.a₀) * ℓ j ϕStar
  have hβm_tend : Tendsto βm (𝓝 (0 : ℝ)) (𝓝 βStar) := by
    have hsum_c : ContinuousAt (fun t ↦ ∑ j ∈ S₀, (aVec j - X.a₀) * ℓ j (ϕ t)) 0 :=
      continuousAt_finset_sum S₀ fun j hj ↦ continuousAt_const.mul
        (hdℓ_diff_S₀ j hj 0 (by rw [hϕ0]; exact hS₀_ρ j hj)).2.continuousAt
    have hsum_t : Tendsto (fun t ↦ ∑ j ∈ S₀, (aVec j - X.a₀) * ℓ j (ϕ t)) (𝓝 0)
        (𝓝 (∑ j ∈ S₀, (aVec j - X.a₀) * ℓ j ϕStar)) := by
      simpa [hϕ0] using hsum_c.tendsto
    exact (hdm_tend.const_mul X.a₀).add hsum_t
  let L_lim : ℝ := 2 * fVec m * Real.sqrt (2 * G.r * σ m ϕStar) * Real.exp (-βStar)
  have hL_lim_ne : L_lim ≠ 0 := by
    dsimp [L_lim]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hfm_ne)
      (Real.sqrt_pos.mpr hg_pos_lim).ne') (Real.exp_pos _).ne'
  have hM_div_sqrt : Tendsto (fun t ↦ Mterm t / Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 L_lim) := by
    have hℓm_eq : ∀ t, ℓ m (ϕ t) = 2 * Real.sqrt (g t) :=
      fun t ↦ G.chordLength_apply m (y (ϕ t)) (ω (ϕ t))
    have hℓm_tend0 : Tendsto (fun t ↦ ℓ m (ϕ t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hρm_c : Continuous (fun t ↦ ρ m (ϕ t)) :=
        continuous_iff_continuousAt.mpr fun t ↦
          ((hρ_diff m (ϕ t)).comp t (hϕ_deriv t)).continuousAt
      have hc : Continuous (fun t ↦ 2 * Real.sqrt (g t)) :=
        continuous_const.mul ((continuous_const.sub (hρm_c.pow 2)).sqrt)
      have h0 : 2 * Real.sqrt (g 0) = 0 := by rw [hg0, Real.sqrt_zero, mul_zero]
      have ht0 : Tendsto (fun t ↦ 2 * Real.sqrt (g t))
          (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt (g 0))) :=
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rw [h0] at ht0
      rwa [funext hℓm_eq]
    have hℓm_nhdsWithin : Tendsto (fun t ↦ ℓ m (ϕ t)) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hℓm_tend0, ?_⟩
      filter_upwards [hgt_pos_ev] with t hgt
      rw [Set.mem_compl_singleton_iff, hℓm_eq]
      exact (mul_pos two_pos (Real.sqrt_pos.mpr hgt)).ne'
    have hexp_deriv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-aVec m * u)) (aVec m) 0 := by
      have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (-aVec m)).exp).const_sub 1
      simpa using hd
    have hexp_quot : Tendsto (fun t ↦ (1 - Real.exp (-aVec m * ℓ m (ϕ t))) / ℓ m (ϕ t))
        (𝓝[>] (0 : ℝ)) (𝓝 (aVec m)) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hexp_deriv).comp hℓm_nhdsWithin
      refine h.congr' (Filter.Eventually.mono hgt_pos_ev fun t _ ↦ ?_)
      simp [Function.comp_apply, slope, div_eq_inv_mul]
    have hsqrt_quot : Tendsto (fun t ↦ 2 * Real.sqrt (g t / t)) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * Real.sqrt (2 * G.r * σ m ϕStar))) :=
      (hg_slope.sqrt).const_mul 2
    have hexp_β : Tendsto (fun t ↦ Real.exp (-βm t)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-βStar))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp hβm_tend.neg).mono_left nhdsWithin_le_nhds
    have hprod := (((tendsto_const_nhds (x := fVec m / aVec m)).mul hexp_quot).mul
      hsqrt_quot).mul hexp_β
    have hval : (fVec m / aVec m) * aVec m * (2 * Real.sqrt (2 * G.r * σ m ϕStar)) *
        Real.exp (-βStar) = L_lim := by
      have ham_ne : aVec m ≠ 0 := X.aVec_ne_zero hpX m
      dsimp [L_lim]
      field_simp [ham_ne]
    rw [hval] at hprod
    refine hprod.congr' (Filter.Eventually.mono
      (hgt_pos_ev.and self_mem_nhdsWithin) fun t ⟨hgt, ht⟩ ↦ ?_)
    have hℓ_pos : 0 < ℓ m (ϕ t) := by rw [hℓm_eq]; exact mul_pos two_pos (Real.sqrt_pos.mpr hgt)
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hdiv_rt : ℓ m (ϕ t) / Real.sqrt t = 2 * Real.sqrt (g t / t) := by
      rw [hℓm_eq, mul_div_assoc, Real.sqrt_div hgt.le]
    dsimp [Mterm]
    rw [← hdiv_rt]
    field_simp [hℓ_pos.ne', hrt_pos.ne', (X.aVec_ne_zero hpX m)]
  have hutan_lim0 : Tendsto utan (𝓝[>] (0 : ℝ)) (𝓝 (Ubg 0)) := by
    have h1 : Tendsto Ubg (𝓝[>] (0 : ℝ)) (𝓝 (Ubg 0)) :=
      hUbg_diff0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hM0 : Tendsto Mterm (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hp := hM_div_sqrt.mul hsqrt0
      rw [mul_zero] at hp
      refine hp.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
      exact div_mul_cancel₀ (Mterm t) (Real.sqrt_pos.mpr ht).ne'
    have hsum := h1.add hM0
    rw [add_zero] at hsum
    have hev_Ioo : Set.Ioo 0 δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    exact hsum.congr' (Filter.Eventually.mono hev_Ioo fun t ht ↦ (hutan_eq_Ioo t ht).symm)
  have hexists_t₁ : ∃ t₁ ∈ Set.Ioo 0 δ,
      G.nonCancelCoeff X.a₀ aVec fVec p (G.tangentPsiReal p (ϕ t₁)) (ω (ϕ t₁)) ≠ 0 := by
    by_contra h_all_zero
    push Not at h_all_zero
    have hutan_const : ∀ t ∈ Set.Ioo 0 δ, utan t = fVec p / (aVec p - X.a₀) := fun t ht ↦ by
      have hz := h_all_zero t ht
      rw [G.nonCancelCoeff_apply, sub_eq_zero] at hz
      rw [eq_div_iff ha_jump, mul_comm]
      exact hz.symm
    have hev_Ioo : Set.Ioo 0 δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
    have hlim_c : Tendsto utan (𝓝[>] (0 : ℝ)) (𝓝 (fVec p / (aVec p - X.a₀))) :=
      tendsto_const_nhds.congr'
        (Filter.Eventually.mono hev_Ioo fun t ht ↦ (hutan_const t ht).symm)
    have hc_eq : Ubg 0 = fVec p / (aVec p - X.a₀) := tendsto_nhds_unique hutan_lim0 hlim_c
    have hquot_zero :
        Tendsto (fun t ↦ (utan t - Ubg 0) / Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' (Filter.Eventually.mono hev_Ioo fun t ht ↦ ?_)
      dsimp only
      rw [hutan_const t ht, hc_eq, sub_self, zero_div]
    have hquot_L :
        Tendsto (fun t ↦ (utan t - Ubg 0) / Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 L_lim) := by
      have hs := hUbg_div_sqrt.add hM_div_sqrt
      rw [zero_add] at hs
      refine hs.congr' (Filter.Eventually.mono hev_Ioo fun t ht ↦ ?_)
      dsimp only
      rw [hutan_eq_Ioo t ht]
      ring
    exact hL_lim_ne (tendsto_nhds_unique hquot_L hquot_zero)
  obtain ⟨t₁, ht₁_Ioo, ht₁_ne⟩ := hexists_t₁
  have hutan_cont_t₁ : ContinuousAt utan t₁ := by
    have hIoo_nhds : Set.Ioo 0 δ ∈ 𝓝 t₁ := isOpen_Ioo.mem_nhds ht₁_Ioo
    have hUbg_c : ContinuousAt Ubg t₁ := by
      refine continuousAt_finset_sum S₀ fun q hq ↦ ?_
      have hρq_t₁ : |ρ q (ϕ t₁)| < G.r := ((hIoo t₁ ht₁_Ioo).2.2.2.2 q hq).2
      obtain ⟨hd1, hℓ1⟩ := hdℓ_diff_S₀ q hq t₁ hρq_t₁
      have hW1 : ContinuousAt (Wq q) t₁ :=
        (continuousAt_const.mul (continuousAt_const.sub
          (Real.continuous_exp.continuousAt.comp
            (continuousAt_const.mul hℓ1.continuousAt)))).div_const (aVec q)
      have hB1 : ContinuousAt (Bq q) t₁ :=
        (continuousAt_const.mul hd1.continuousAt).add
          (continuousAt_finset_sum _ fun j hj ↦ by
            have hjS := (Finset.mem_filter.mp hj).1
            exact continuousAt_const.mul
              (hdℓ_diff_S₀ j hjS t₁ ((hIoo t₁ ht₁_Ioo).2.2.2.2 j hjS).2).2.continuousAt)
      exact hW1.mul (Real.continuous_exp.continuousAt.comp hB1.neg)
    have hM_c : ContinuousAt Mterm t₁ := by
      obtain ⟨hd_m, hℓ_m⟩ : ContinuousAt (fun t ↦ d m (ϕ t)) t₁ ∧
          ContinuousAt (fun t ↦ ℓ m (ϕ t)) t₁ := by
        have hρ_c : ContinuousAt (fun t ↦ ρ m (ϕ t)) t₁ :=
          ((hρ_diff m (ϕ t₁)).comp t₁ (hϕ_deriv t₁)).continuousAt
        have hσ_c : ContinuousAt (fun t ↦ σ m (ϕ t)) t₁ :=
          ((hσ_diff m (ϕ t₁)).comp t₁ (hϕ_deriv t₁).differentiableAt).continuousAt
        have hsq_c : ContinuousAt (fun t ↦ Real.sqrt (G.r ^ 2 - ρ m (ϕ t) ^ 2)) t₁ :=
          (continuousAt_const.sub (hρ_c.pow 2)).sqrt
        have hd_fun : (fun t ↦ d m (ϕ t)) =
            fun t ↦ σ m (ϕ t) - Real.sqrt (G.r ^ 2 - ρ m (ϕ t) ^ 2) :=
          funext fun t ↦ G.entryParam_apply m (y (ϕ t)) (ω (ϕ t))
        have hℓ_fun : (fun t ↦ ℓ m (ϕ t)) =
            fun t ↦ 2 * Real.sqrt (G.r ^ 2 - ρ m (ϕ t) ^ 2) :=
          funext fun t ↦ G.chordLength_apply m (y (ϕ t)) (ω (ϕ t))
        rw [hd_fun, hℓ_fun]
        exact ⟨hσ_c.sub hsq_c, continuousAt_const.mul hsq_c⟩
      have hβ_c : ContinuousAt βm t₁ :=
        (continuousAt_const.mul hd_m).add (continuousAt_finset_sum S₀ fun j hj ↦
          continuousAt_const.mul
            (hdℓ_diff_S₀ j hj t₁ ((hIoo t₁ ht₁_Ioo).2.2.2.2 j hj).2).2.continuousAt)
      exact ((continuousAt_const.mul (continuousAt_const.sub
        (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul hℓ_m)))).div_const (aVec m)).mul
        (Real.continuous_exp.continuousAt.comp hβ_c.neg)
    exact (hUbg_c.add hM_c).congr (Filter.Eventually.mono hIoo_nhds fun t ht ↦
      (hutan_eq_Ioo t ht).symm)
  have hF_cont_t₁ : ContinuousAt
      (fun t ↦ G.nonCancelCoeff X.a₀ aVec fVec p (G.tangentPsiReal p (ϕ t)) (ω (ϕ t))) t₁ := by
    simp only [G.nonCancelCoeff_apply]
    exact continuousAt_const.sub (continuousAt_const.mul hutan_cont_t₁)
  have hev_nz : ∀ᶠ t in 𝓝 t₁, t ∈ Set.Ioo 0 δ ∧
      G.nonCancelCoeff X.a₀ aVec fVec p (G.tangentPsiReal p (ϕ t)) (ω (ϕ t)) ≠ 0 :=
    Filter.eventually_and.mpr ⟨isOpen_Ioo.mem_nhds ht₁_Ioo, hF_cont_t₁.eventually_ne ht₁_ne⟩
  obtain ⟨η₀, hη₀_pos, hball_η₀⟩ := Metric.mem_nhds_iff.mp hev_nz
  refine ⟨ϕ t₁, η₀, hη₀_pos, fun ϕ' hϕ' ↦ ?_⟩
  let t := t₁ + ε * (ϕ' - ϕ t₁)
  have hϕt_eq : ϕ t = ϕ' := by
    dsimp [ϕ, t]
    linear_combination (ϕ' - (ϕStar + ε * t₁)) * hε_sq
  have ht_dist : |t - t₁| < η₀ := by
    dsimp [t]
    rw [add_sub_cancel_left, abs_mul, hε_abs, one_mul]
    exact hϕ'
  obtain ⟨ht_Ioo, ht_nz⟩ := hball_η₀ (Metric.mem_ball.mpr (by rwa [Real.dist_eq]))
  rw [← hϕt_eq]
  exact ⟨hsimple_Ioo t ht_Ioo, ht_nz⟩

/-- Lemma `\label{lm:noncancellation}` (`Article.tex:1242-1385`): if $(a, f) \in X$ and
Assumption `\ref{ass:essential_noncancel}` holds for rod $B_p$, then $\mathcal{T}_p$ contains a
nonempty relatively open subset $W \cap \mathcal{T}_p \subseteq \mathcal{S}_p$ of simple tangencies
at every point of which the non-cancellation condition holds. -/
theorem exists_relOpen_nonCancelling (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hpX : (aVec, fVec) ∈ X.coeffSet) {p : Fin G.K}
    (hass : G.EssentialNonCancel X.a₀ aVec fVec p) :
    ∃ W : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)),
      IsOpen W ∧ (W ∩ G.tangencySet p).Nonempty ∧
        W ∩ G.tangencySet p ⊆ G.simpleTangencySet p ∧
        ∀ τ ∈ W ∩ G.tangencySet p, G.IsCircleNonCancelling X.a₀ aVec fVec p τ := by
  obtain ⟨ϕ₁, η₀, hη₀_pos, hreal⟩ := G.exists_real_nonCancelling_of_essentialNonCancel X hpX hass
  let η := min η₀ (Real.pi / 4)
  have hη_pos : 0 < η := lt_min hη₀_pos (by positivity)
  have hη_lt_pi : η < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  let ω₁ := ϕ₁ + Real.pi / 2
  let W : Set (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
    {τ | 0 < G.nProj p τ.1 τ.2 ∧ Real.cos η < ⟪circleDir τ.2, dirVec ω₁⟫_ℝ}
  have hW_open : IsOpen W := by
    have hc1 := G.continuous_nProj p
    have hc2 : Continuous (fun τ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        ⟪circleDir τ.2, dirVec ω₁⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ) (continuous_circleDir.comp continuous_snd) continuous_const
    exact (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
  let τ₁ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) :=
    ((G.tangentPsiReal p ϕ₁ : AddCircle (2 * Real.pi)), ((ω₁ : ℝ) : AddCircle (2 * Real.pi)))
  have hτ₁_mem : τ₁ ∈ W ∩ G.tangencySet p := by
    refine ⟨⟨?_, ?_⟩, (G.coe_tangentParamReal_mem_and_singSide p ϕ₁).1⟩
    · simp only [τ₁, G.nProj_coe, ω₁, (G.proj_tangentPsiReal p ϕ₁).2]
      exact G.r_pos
    · simp only [τ₁, circleDir_coe, real_inner_self_eq_norm_sq, norm_dirVec, one_pow]
      simpa using Real.strictAntiOn_cos
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨hη_pos.le, by linarith [hη_lt_pi]⟩ hη_pos
  have hV_prop : ∀ τ ∈ W ∩ G.tangencySet p,
      τ ∈ G.simpleTangencySet p ∧ G.IsCircleNonCancelling X.a₀ aVec fVec p τ := by
    rintro ⟨ψc, ωc⟩ ⟨⟨hn_pos, hcos_gt⟩, hτ_tan⟩
    obtain ⟨ωr, rfl, hωr_le⟩ := exists_rep_abs_sub_le_pi ωc ω₁
    have hinner_cos : ⟪circleDir (ωr : AddCircle (2 * Real.pi)), dirVec ω₁⟫_ℝ =
        Real.cos (ωr - ω₁) := by
      rw [circleDir_coe, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [dirVec_ofLp_zero, dirVec_ofLp_one, RCLike.inner_apply, conj_trivial,
        Real.cos_sub]
      ring
    rw [hinner_cos, ← Real.cos_abs (ωr - ω₁)] at hcos_gt
    have habs_lt_η : |ωr - ω₁| < η := by
      by_contra hge
      push Not at hge
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨hη_pos.le, by linarith [hη_lt_pi]⟩ ⟨abs_nonneg _, hωr_le⟩ hge
      exact hcos_gt.not_ge hanti
    let ϕ' := ωr - Real.pi / 2
    have hϕ'_ω : ϕ' + Real.pi / 2 = ωr := sub_add_cancel _ _
    have hϕ'_dist : |ϕ' - ϕ₁| < η₀ := by
      have heq : ϕ' - ϕ₁ = ωr - ω₁ := by dsimp [ϕ', ω₁]; ring
      exact (heq ▸ habs_lt_η).trans_le (min_le_left _ _)
    have hnonc := hreal ϕ' hϕ'_dist
    have hside_τ : G.circleSingSide p ψc (ωr : AddCircle (2 * Real.pi)) = 1 := by
      rw [G.circleSingSide_def]; dsimp only
      exact ite_eq_left_iff.mpr fun h ↦ absurd hn_pos.le h
    have huniq := (Classical.choose_spec (G.existsUnique_tangency_of_singSide_omega p
      (Or.inl rfl) (ωr : AddCircle (2 * Real.pi)))).2
    have hψ_eq : ψc = (G.tangentPsiReal p ϕ' : AddCircle (2 * Real.pi)) := by
      have h1 := huniq ψc ⟨hτ_tan, hside_τ⟩
      have h2 := huniq (G.tangentPsiReal p ϕ' : AddCircle (2 * Real.pi)) (by
        rw [← hϕ'_ω]
        obtain ⟨hm_t, hs_t⟩ := G.coe_tangentParamReal_mem_and_singSide p ϕ'
        exact ⟨hm_t, by rw [G.circleSingSide_coe]; exact hs_t⟩)
      exact h1.trans h2.symm
    subst hψ_eq
    rw [← hϕ'_ω]
    exact ⟨hnonc.1, (G.isCircleNonCancelling_coe X.a₀ aVec fVec p _ _).mpr hnonc⟩
  exact ⟨W, hW_open, ⟨τ₁, hτ₁_mem⟩, fun τ hτ ↦ (hV_prop τ hτ).1,
    fun τ hτ ↦ (hV_prop τ hτ).2⟩

/-- Remark `\label{rm:noncancel_sufficient}`(a) (`Article.tex:1388-1391`): if no rod crossed by
$\mathcal{R}(y_\tau, \omega_0)$ emits ($f_q = 0$ for all $q \in \mathcal{C}(y_\tau, \omega_0)$),
then $u_{\mathrm{tan}}[a, f](y_\tau, \theta_\tau) = 0$ and $F_p^{(a,f)}(\tau) = f_p$. -/
theorem nonCancelCoeff_eq_of_no_emitting_crossed (X : ParameterBox G) {aVec fVec : Fin G.K → ℝ}
    (hpX : (aVec, fVec) ∈ X.coeffSet) {p : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈ G.tangencySet p)
    (hno_emit : ∀ q ∈ G.crossedRods (G.tangencyPoint p ψ ω₀) ω₀, fVec q = 0) :
    G.tangentialTrace X.a₀ aVec fVec p ψ ω₀ = 0 ∧
      G.nonCancelCoeff X.a₀ aVec fVec p ψ ω₀ = fVec p := by
  have hn := ((G.coe_mem_tangencySet_iff p ψ ω₀).mp hτ).1
  have hut : G.tangentialTrace X.a₀ aVec fVec p ψ ω₀ = 0 := by
    rw [G.tangentialTrace_eq_sum X hpX hn]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hfq := hno_emit q ((G.mem_crossedRodsFinset_iff _ _ q).mp hq)
    simp [hfq]
  exact ⟨hut, by rw [G.nonCancelCoeff_apply, hut, mul_zero, sub_zero]⟩

/-- Remark `\label{rm:noncancel_sufficient}`(c) (`Article.tex:1393`): if $a_p = a_0$ and
$f_p = 0$, then $\Phi_D[H] = \Phi_N[H] = 0$ at every simple tangency $\tau \in \mathcal{S}_p$. -/
theorem phiD_eq_zero_and_phiN_eq_zero_of_moderator_match (X : ParameterBox G)
    {aVec fVec : Fin G.K → ℝ} (hpX : (aVec, fVec) ∈ X.coeffSet) {p : Fin G.K} {ψ ω₀ : ℝ}
    (hτ : ((ψ : AddCircle (2 * Real.pi)), (ω₀ : AddCircle (2 * Real.pi))) ∈
      G.simpleTangencySet p)
    (ha_eq : aVec p = X.a₀) (hf_eq : fVec p = 0) :
    G.phiD p ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) = 0 ∧
      G.phiN p ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) = 0 := by
  obtain ⟨_, hD, hN, _⟩ := G.prop_HR X hpX hτ
  have hF0 : G.nonCancelCoeff X.a₀ aVec fVec p ψ ω₀ = 0 := by
    rw [G.nonCancelCoeff_apply, ha_eq, hf_eq, sub_self, zero_mul, sub_self]
  have hD0 : G.phiD p ψ ω₀ (G.rayTransform X.a₀ aVec fVec ψ) = 0 := by
    rw [hD, hF0, mul_zero, zero_mul]
  exact ⟨hD0, by rw [hN, hD0, mul_zero]⟩

end RodGeometry
end EssentialNonCancellation

end Papers.arxiv_2610_26276
