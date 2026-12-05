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

public import Papers.arxiv_2610_26276.Geometry

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Chords Along a Backward Ray

Formalizes backward rays $\mathcal{R}(y, \omega)$, backward/normal coordinates
$\sigma_q(y, \omega)$ and $\rho_q(y, \omega)$, rod entry parameters $d_q(y, \omega)$,
chord lengths $\ell_q(y, \omega)$, crossed rod sets $\mathcal{C}(y, \omega)$, real-analyticity
on the transverse domain, and strict ordering of crossed rods along $\mathcal{R}(y, \omega)$
from `arXiv:2610.26276` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26276.backwardRay`
- `Papers.arxiv_2610_26276.RodGeometry.sigmaProj`, `Papers.arxiv_2610_26276.RodGeometry.rhoProj`
- `Papers.arxiv_2610_26276.RodGeometry.entryParam`
- `Papers.arxiv_2610_26276.RodGeometry.chordLength`
- `Papers.arxiv_2610_26276.RodGeometry.crossedRods`

## Source correspondence

- `Article.tex:537-619` (`\eqref{eq:backward_ray}`, `\eqref{eq:sigma_rho}`,
  `\eqref{eq:chord_d_ell}`, `\eqref{eq:crossed_rods}`): `backwardRay`, `sigmaProj`, `rhoProj`,
  `entryParam`, `chordLength`, `crossedRods`, `crossedRodsFinset`,
  `entryParam_add_chordLength_lt_or`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26276

open InnerProductSpace MeasureTheory Real

section BackwardRaysAndProjections

/-- Backward ray $\mathcal{R}(y, \omega) = \{y - s\,\theta(\omega) : s \ge 0\}$. -/
noncomputable def backwardRay (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ s : ℝ, 0 ≤ s ∧ z = y - s • dirVec ω}
/-- Definitional unfolding of `backwardRay`. -/
theorem backwardRay_def (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    backwardRay y ω = {z | ∃ s : ℝ, 0 ≤ s ∧ z = y - s • dirVec ω} := by rfl
/-- Membership characterization for `backwardRay`. -/
@[simp, grind =] theorem mem_backwardRay_iff (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ backwardRay y ω ↔ ∃ s : ℝ, 0 ≤ s ∧ z = y - s • dirVec ω := by
  rw [backwardRay_def, Set.mem_ofPred_eq]
/-- Periodicity $\mathcal{R}(y, \omega + 2\pi) = \mathcal{R}(y, \omega)$. -/
theorem backwardRay_add_two_pi (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    backwardRay y (ω + 2 * Real.pi) = backwardRay y ω := by
  simp [backwardRay_def, dirVec_add_two_pi]
/-- Every backward ray is contained in the corresponding directed line. -/
theorem backwardRay_subset_directedLine (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    backwardRay y ω ⊆ directedLine y (dirVec ω) := by
  intro z hz; rw [mem_backwardRay_iff] at hz; obtain ⟨s, _, rfl⟩ := hz
  rw [mem_directedLine_iff]; exact ⟨-s, by rw [neg_smul, sub_eq_add_neg]⟩

private noncomputable def e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
private lemma inner_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma inner_e₀ (v : EuclideanSpace ℝ (Fin 2)) : ⟪e₀, v⟫_ℝ = v.ofLp 0 := by
  rw [inner_two]; simp [e₀]
private lemma inner_e₁ (v : EuclideanSpace ℝ (Fin 2)) : ⟪e₁, v⟫_ℝ = v.ofLp 1 := by
  rw [inner_two]; simp [e₁]
private lemma analyticAt_inner_center_sub (c v : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ⟪v, c - z.1⟫_ℝ) p := by
  have hfst : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1) p :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).analyticAt p
  exact ((innerSL ℝ v).analyticAt (c - p.1)).comp_of_eq
    ((analyticAt_const (x := p)).fun_sub hfst) rfl

namespace RodGeometry
variable (G : RodGeometry)

/-- Backward coordinate $\sigma_q(y, \omega) = -\langle \theta(\omega), c_q - y \rangle$. -/
noncomputable def sigmaProj (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ :=
  -⟪dirVec ω, G.centers q - y⟫_ℝ
/-- Pointwise evaluation of `RodGeometry.sigmaProj`. -/
theorem sigmaProj_apply (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.sigmaProj q y ω = -⟪dirVec ω, G.centers q - y⟫_ℝ := by rfl
/-- Normal coordinate $\rho_q(y, \omega) = \langle \theta^\perp(\omega), c_q - y \rangle$. -/
noncomputable def rhoProj (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ :=
  ⟪perpVec ω, G.centers q - y⟫_ℝ
/-- Pointwise evaluation of `RodGeometry.rhoProj`. -/
theorem rhoProj_apply (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.rhoProj q y ω = ⟪perpVec ω, G.centers q - y⟫_ℝ := by rfl
/-- Periodicity $\sigma_q(y, \omega + 2\pi) = \sigma_q(y, \omega)$. -/
theorem sigmaProj_add_two_pi (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.sigmaProj q y (ω + 2 * Real.pi) = G.sigmaProj q y ω := by
  rw [sigmaProj_apply, sigmaProj_apply, dirVec_add_two_pi]
/-- Periodicity $\rho_q(y, \omega + 2\pi) = \rho_q(y, \omega)$. -/
theorem rhoProj_add_two_pi (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.rhoProj q y (ω + 2 * Real.pi) = G.rhoProj q y ω := by
  rw [rhoProj_apply, rhoProj_apply, perpVec_add_two_pi]
/-- Orthonormal frame decomposition
$c_q - y = -\sigma_q(y, \omega)\theta(\omega) + \rho_q(y, \omega)\theta^\perp(\omega)$. -/
theorem centers_sub_eq_sigmaProj_rhoProj (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.centers q - y = (-G.sigmaProj q y ω) • dirVec ω + G.rhoProj q y ω • perpVec ω := by
  rw [sigmaProj_apply, neg_neg, rhoProj_apply]
  exact eq_inner_dirVec_smul_add_inner_perpVec_smul ω (G.centers q - y)
/-- Parseval identity $\sigma_q(y, \omega)^2 + \rho_q(y, \omega)^2 = \|c_q - y\|^2$. -/
theorem sq_sigmaProj_add_sq_rhoProj (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.sigmaProj q y ω ^ 2 + G.rhoProj q y ω ^ 2 = ‖G.centers q - y‖ ^ 2 := by
  rw [sigmaProj_apply, neg_sq, rhoProj_apply]
  exact inner_dirVec_sq_add_inner_perpVec_sq ω (G.centers q - y)
/-- Squared distance along the backward ray:
$\|y - s\theta(\omega) - c_q\|^2 = (s - \sigma_q(y, \omega))^2 + \rho_q(y, \omega)^2$. -/
theorem norm_sq_sub_smul_sub_center (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω s : ℝ) :
    ‖y - s • dirVec ω - G.centers q‖ ^ 2 =
      (s - G.sigmaProj q y ω) ^ 2 + G.rhoProj q y ω ^ 2 := by
  have hdiff : y - s • dirVec ω - G.centers q =
      (-(s - G.sigmaProj q y ω)) • dirVec ω + (-G.rhoProj q y ω) • perpVec ω := by
    rw [show y - s • dirVec ω - G.centers q = -(s • dirVec ω) - (G.centers q - y) by abel,
      G.centers_sub_eq_sigmaProj_rhoProj q y ω]; module
  rw [hdiff, norm_add_sq_real]
  simp only [norm_smul, norm_dirVec, norm_perpVec, mul_one, Real.norm_eq_abs, sq_abs, neg_sq,
    inner_smul_left, inner_smul_right, inner_dirVec_perpVec, mul_zero, add_zero]
private lemma norm_sub_sigmaProj_smul_sub_center (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2))
    (ω : ℝ) : ‖y - G.sigmaProj q y ω • dirVec ω - G.centers q‖ = |G.rhoProj q y ω| := by
  have hsq := G.norm_sq_sub_smul_sub_center q y ω (G.sigmaProj q y ω)
  rw [sub_self, zero_pow two_ne_zero, zero_add, ← sq_abs (G.rhoProj q y ω)] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
/-- Along a boundary line $y \in L(\psi, \omega)$, $\rho_q(y, \omega) = n_q(\psi, \omega)$. -/
theorem rhoProj_eq_nProjReal_of_mem_boundaryLine (q : Fin G.K) {ψ ω : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ G.boundaryLine ψ ω) :
    G.rhoProj q y ω = G.nProjReal q ψ ω := by
  rw [G.mem_boundaryLine_iff] at hy; obtain ⟨t, rfl⟩ := hy
  rw [rhoProj_apply, G.nProjReal_apply,
    show G.centers q - (G.outerPt ψ + t • dirVec ω) =
      (G.centers q - G.outerPt ψ) - t • dirVec ω by abel,
    inner_sub_right, inner_smul_right, inner_perpVec_dirVec, mul_zero, sub_zero]
/-- At a tangency point $y_\tau$ for rod $m$, $\rho_q(y_\tau, \omega) = n_q(\psi, \omega)$. -/
theorem rhoProj_tangencyPoint_eq_nProjReal (q m : Fin G.K) (ψ ω : ℝ) :
    G.rhoProj q (G.tangencyPoint m ψ ω) ω = G.nProjReal q ψ ω :=
  G.rhoProj_eq_nProjReal_of_mem_boundaryLine q
    ((G.mem_boundaryLine_iff ψ ω _).mpr ⟨G.tProjReal m ψ ω, G.tangencyPoint_apply m ψ ω⟩)
/-- At a tangency point $y_\tau$ for rod $m$, $\rho_m(y_\tau, \omega) = n_m(\psi, \omega)$. -/
theorem rhoProj_tangencyPoint_self (m : Fin G.K) (ψ ω : ℝ) :
    G.rhoProj m (G.tangencyPoint m ψ ω) ω = G.nProjReal m ψ ω :=
  G.rhoProj_tangencyPoint_eq_nProjReal m m ψ ω
/-- At a tangency point $y_\tau$ for rod $m$,
$\sigma_q(y_\tau, \omega) = t_m(\psi, \omega) - t_q(\psi, \omega)$. -/
theorem sigmaProj_tangencyPoint_eq (q m : Fin G.K) (ψ ω : ℝ) :
    G.sigmaProj q (G.tangencyPoint m ψ ω) ω = G.tProjReal m ψ ω - G.tProjReal q ψ ω := by
  rw [sigmaProj_apply, G.tangencyPoint_apply, G.tProjReal_apply, G.tProjReal_apply,
    show G.centers q - (G.outerPt ψ + ⟪dirVec ω, G.centers m - G.outerPt ψ⟫_ℝ • dirVec ω) =
      (G.centers q - G.outerPt ψ) - ⟪dirVec ω, G.centers m - G.outerPt ψ⟫_ℝ • dirVec ω by abel,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_dirVec, one_pow, mul_one]
  ring
/-- At a tangency point $y_\tau$ for rod $m$, $\sigma_m(y_\tau, \omega) = 0$. -/
theorem sigmaProj_tangencyPoint_self (m : Fin G.K) (ψ ω : ℝ) :
    G.sigmaProj m (G.tangencyPoint m ψ ω) ω = 0 := by
  rw [G.sigmaProj_tangencyPoint_eq, sub_self]
/-- Angular derivative $\partial_\omega \sigma_q(y, \omega) = -\rho_q(y, \omega)$. -/
theorem hasDerivAt_sigmaProj_omega (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    HasDerivAt (fun ω' ↦ G.sigmaProj q y ω') (-G.rhoProj q y ω) ω := by
  have hd : HasDerivAt (fun ω' ↦ ⟪dirVec ω', G.centers q - y⟫_ℝ) (G.rhoProj q y ω) ω := by
    simpa [rhoProj_apply] using
      (hasDerivAt_dirVec ω).inner ℝ (hasDerivAt_const ω (G.centers q - y))
  simpa only [sigmaProj_apply] using hd.fun_neg
/-- Angular derivative $\partial_\omega \rho_q(y, \omega) = \sigma_q(y, \omega)$. -/
theorem hasDerivAt_rhoProj_omega (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    HasDerivAt (fun ω' ↦ G.rhoProj q y ω') (G.sigmaProj q y ω) ω := by
  simpa [rhoProj_apply, sigmaProj_apply, inner_neg_left] using
    (hasDerivAt_perpVec ω).inner ℝ (hasDerivAt_const ω (G.centers q - y))
/-- Joint real-analyticity of $(y, \omega) \mapsto \sigma_q(y, \omega)$. -/
theorem analyticAt_sigmaProj (q : Fin G.K) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G.sigmaProj q z.1 z.2) p := by
  have hsnd : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) p :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).analyticAt p
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G.sigmaProj q z.1 z.2) =
      fun z ↦ -(Real.cos z.2 * ⟪e₀, G.centers q - z.1⟫_ℝ +
        Real.sin z.2 * ⟪e₁, G.centers q - z.1⟫_ℝ) := by
    ext z; rw [sigmaProj_apply, inner_two, dirVec_ofLp_zero, dirVec_ofLp_one, inner_e₀, inner_e₁]
  rw [heq]
  exact (((Real.analyticAt_cos.comp hsnd).fun_mul (analyticAt_inner_center_sub _ e₀ p)).fun_add
    ((Real.analyticAt_sin.comp hsnd).fun_mul (analyticAt_inner_center_sub _ e₁ p))).fun_neg
/-- Joint real-analyticity of $(y, \omega) \mapsto \rho_q(y, \omega)$. -/
theorem analyticAt_rhoProj (q : Fin G.K) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G.rhoProj q z.1 z.2) p := by
  have hsnd : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) p :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).analyticAt p
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G.rhoProj q z.1 z.2) =
      fun z ↦ (-Real.sin z.2) * ⟪e₀, G.centers q - z.1⟫_ℝ +
        Real.cos z.2 * ⟪e₁, G.centers q - z.1⟫_ℝ := by
    ext z; rw [rhoProj_apply, inner_two, perpVec_ofLp_zero, perpVec_ofLp_one, inner_e₀, inner_e₁]
  rw [heq]
  exact ((Real.analyticAt_sin.comp hsnd).fun_neg.fun_mul
    (analyticAt_inner_center_sub _ e₀ p)).fun_add
    ((Real.analyticAt_cos.comp hsnd).fun_mul (analyticAt_inner_center_sub _ e₁ p))

end RodGeometry
end BackwardRaysAndProjections

section EntryChordAndCrossedRods

namespace RodGeometry
variable (G : RodGeometry)

/-- Entry parameter $d_q(y, \omega) = \sigma_q(y, \omega) - \sqrt{r^2 - \rho_q(y, \omega)^2}$. -/
noncomputable def entryParam (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ :=
  G.sigmaProj q y ω - Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2)
/-- Pointwise evaluation of `RodGeometry.entryParam`. -/
theorem entryParam_apply (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.entryParam q y ω = G.sigmaProj q y ω - Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2) := by rfl
/-- Chord length $\ell_q(y, \omega) = 2\sqrt{r^2 - \rho_q(y, \omega)^2}$. -/
noncomputable def chordLength (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ :=
  2 * Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2)
/-- Pointwise evaluation of `RodGeometry.chordLength`. -/
theorem chordLength_apply (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.chordLength q y ω = 2 * Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2) := by rfl
/-- Exit parameter $s_+ = \sigma_q(y, \omega) + \sqrt{r^2 - \rho_q(y, \omega)^2}$. -/
noncomputable def exitParam (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ :=
  G.sigmaProj q y ω + Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2)
/-- Pointwise evaluation of `RodGeometry.exitParam`. -/
theorem exitParam_apply (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.exitParam q y ω = G.sigmaProj q y ω + Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2) := by rfl
/-- Relationship $s_+ = d_q(y, \omega) + \ell_q(y, \omega)$. -/
theorem exitParam_eq_entryParam_add_chordLength (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2))
    (ω : ℝ) : G.exitParam q y ω = G.entryParam q y ω + G.chordLength q y ω := by
  rw [exitParam_apply, entryParam_apply, chordLength_apply]; ring
/-- Periodicity of `entryParam` in $\omega$. -/
theorem entryParam_add_two_pi (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.entryParam q y (ω + 2 * Real.pi) = G.entryParam q y ω := by
  rw [entryParam_apply, entryParam_apply, G.sigmaProj_add_two_pi, G.rhoProj_add_two_pi]
/-- Periodicity of `chordLength` in $\omega$. -/
theorem chordLength_add_two_pi (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.chordLength q y (ω + 2 * Real.pi) = G.chordLength q y ω := by
  rw [chordLength_apply, chordLength_apply, G.rhoProj_add_two_pi]
/-- Periodicity of `exitParam` in $\omega$. -/
theorem exitParam_add_two_pi (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.exitParam q y (ω + 2 * Real.pi) = G.exitParam q y ω := by
  rw [exitParam_apply, exitParam_apply, G.sigmaProj_add_two_pi, G.rhoProj_add_two_pi]
/-- Nonnegativity of `chordLength`. -/
theorem chordLength_nonneg (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    0 ≤ G.chordLength q y ω := by rw [chordLength_apply]; positivity
/-- Set $\mathcal{C}(y, \omega)$ of rods whose closed disks exclude $y$ and whose interiors
are crossed by $\mathcal{R}(y, \omega)$. -/
noncomputable def crossedRods (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : Set (Fin G.K) :=
  {q | G.r < ‖G.centers q - y‖ ∧ |G.rhoProj q y ω| < G.r ∧ 0 < G.sigmaProj q y ω}
/-- Definitional unfolding of `RodGeometry.crossedRods`. -/
theorem crossedRods_def (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.crossedRods y ω =
      {q | G.r < ‖G.centers q - y‖ ∧ |G.rhoProj q y ω| < G.r ∧ 0 < G.sigmaProj q y ω} := by rfl
/-- Membership characterization for `RodGeometry.crossedRods`. -/
@[simp, grind =] theorem mem_crossedRods_iff (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (q : Fin G.K) :
    q ∈ G.crossedRods y ω ↔
      G.r < ‖G.centers q - y‖ ∧ |G.rhoProj q y ω| < G.r ∧ 0 < G.sigmaProj q y ω := by
  rw [crossedRods_def, Set.mem_ofPred_eq]
/-- Finite set representation of $\mathcal{C}(y, \omega)$. -/
noncomputable def crossedRodsFinset (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : Finset (Fin G.K) :=
  by classical exact Finset.univ.filter (fun q ↦ q ∈ G.crossedRods y ω)
/-- Definitional unfolding of `RodGeometry.crossedRodsFinset`. -/
theorem crossedRodsFinset_def (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    (G.crossedRodsFinset y ω : Set (Fin G.K)) = G.crossedRods y ω := by
  ext q
  simp only [crossedRodsFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
/-- Membership characterization for `RodGeometry.crossedRodsFinset`. -/
@[simp, grind =] theorem mem_crossedRodsFinset_iff (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (q : Fin G.K) : q ∈ G.crossedRodsFinset y ω ↔ q ∈ G.crossedRods y ω := by
  have h := Set.ext_iff.mp (G.crossedRodsFinset_def y ω) q; simpa using h
/-- Periodicity of `crossedRods` in $\omega$. -/
theorem crossedRods_add_two_pi (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    G.crossedRods y (ω + 2 * Real.pi) = G.crossedRods y ω := by
  ext q; simp only [mem_crossedRods_iff, rhoProj_add_two_pi, sigmaProj_add_two_pi]

private lemma rhoProj_sq_le_of_abs_le {q : Fin G.K} {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hρ : |G.rhoProj q y ω| ≤ G.r) : G.rhoProj q y ω ^ 2 ≤ G.r ^ 2 := by
  rw [← sq_abs (G.rhoProj q y ω)]; exact (sq_le_sq₀ (abs_nonneg _) G.r_pos.le).mpr hρ
private lemma rhoProj_sq_lt_of_abs_lt {q : Fin G.K} {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hρ : |G.rhoProj q y ω| < G.r) : G.rhoProj q y ω ^ 2 < G.r ^ 2 := by
  rw [← sq_abs (G.rhoProj q y ω)]; exact (sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mpr hρ

/-- Line $L(y, \theta(\omega))$ meets $\partial B_q$ iff $|\rho_q(y, \omega)| \le r$. -/
theorem directedLine_inter_sphere_nonempty_iff (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2))
    (ω : ℝ) :
    (directedLine y (dirVec ω) ∩ Metric.sphere (G.centers q) G.r).Nonempty ↔
      |G.rhoProj q y ω| ≤ G.r := by
  constructor
  · rintro ⟨z, hzL, hzS⟩; rw [mem_directedLine_iff] at hzL; obtain ⟨t, rfl⟩ := hzL
    rw [Metric.mem_sphere, dist_eq_norm] at hzS
    have hsq := G.norm_sq_sub_smul_sub_center q y ω (-t)
    rw [neg_smul, sub_neg_eq_add, hzS] at hsq
    exact (sq_le_sq₀ (abs_nonneg _) G.r_pos.le).mp
      (by rw [sq_abs]; nlinarith [sq_nonneg (-t - G.sigmaProj q y ω)])
  · intro hρ; have hnsq := G.rhoProj_sq_le_of_abs_le hρ
    let s := G.sigmaProj q y ω + Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2)
    refine ⟨y - s • dirVec ω,
      (mem_directedLine_iff _ _ _).mpr ⟨-s, by rw [neg_smul, sub_eq_add_neg]⟩, ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm]; refine (sq_eq_sq₀ (norm_nonneg _) G.r_pos.le).mp ?_
    rw [G.norm_sq_sub_smul_sub_center, show s - G.sigmaProj q y ω =
      Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2) by dsimp [s]; ring,
      Real.sq_sqrt (sub_nonneg.mpr hnsq)]; ring
/-- Line $L(y, \theta(\omega))$ is tangent to $\partial B_q$ iff $|\rho_q(y, \omega)| = r$. -/
theorem directedLine_tangent_sphere_iff (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    (∃! z, z ∈ directedLine y (dirVec ω) ∩ Metric.sphere (G.centers q) G.r) ↔
      |G.rhoProj q y ω| = G.r := by
  constructor
  · rintro ⟨z, ⟨hzL, hzS⟩, huniq⟩
    have hle := (G.directedLine_inter_sphere_nonempty_iff q y ω).mp ⟨z, hzL, hzS⟩
    by_contra hne; have hnsq := G.rhoProj_sq_lt_of_abs_lt (lt_of_le_of_ne hle hne)
    let u := Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2)
    have hu : 0 < u := Real.sqrt_pos.mpr (sub_pos.mpr hnsq)
    have hu2 : u ^ 2 = G.r ^ 2 - G.rhoProj q y ω ^ 2 := Real.sq_sqrt (sub_pos.mpr hnsq).le
    let f (ε : ℝ) := y - (G.sigmaProj q y ω + ε * u) • dirVec ω
    have hmem (ε : ℝ) (hε : ε ^ 2 = 1) :
        f ε ∈ directedLine y (dirVec ω) ∩ Metric.sphere (G.centers q) G.r := by
      refine ⟨(mem_directedLine_iff _ _ _).mpr
        ⟨-(G.sigmaProj q y ω + ε * u), by dsimp [f]; rw [neg_smul, sub_eq_add_neg]⟩, ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm]; refine (sq_eq_sq₀ (norm_nonneg _) G.r_pos.le).mp ?_
      dsimp [f]; rw [G.norm_sq_sub_smul_sub_center]; linear_combination u ^ 2 * hε + hu2
    have heq := (huniq (f 1) (hmem 1 (by norm_num))).trans
      (huniq (f (-1)) (hmem (-1) (by norm_num))).symm
    have hnorm := congrArg norm (show (2 * u) • dirVec ω = 0 by
      rw [← show f (-1) - f 1 = (2 * u) • dirVec ω by dsimp [f]; module, heq, sub_self])
    rw [norm_smul, norm_dirVec, mul_one, norm_zero, Real.norm_eq_abs, abs_of_pos (by linarith)]
      at hnorm; linarith
  · intro heq; have hnsq : G.rhoProj q y ω ^ 2 = G.r ^ 2 := by rw [← sq_abs, heq]
    refine ⟨y - G.sigmaProj q y ω • dirVec ω,
      ⟨(mem_directedLine_iff _ _ _).mpr ⟨-G.sigmaProj q y ω, by rw [neg_smul, sub_eq_add_neg]⟩,
        by rw [Metric.mem_sphere, dist_eq_norm, G.norm_sub_sigmaProj_smul_sub_center, heq]⟩, ?_⟩
    rintro z ⟨hzL, hzS⟩; rw [mem_directedLine_iff] at hzL; obtain ⟨t, rfl⟩ := hzL
    rw [Metric.mem_sphere, dist_eq_norm] at hzS
    have hsq := G.norm_sq_sub_smul_sub_center q y ω (-t)
    rw [neg_smul, sub_neg_eq_add, hzS, hnsq] at hsq
    have ht : -t = G.sigmaProj q y ω := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    rw [← ht, neg_smul, sub_neg_eq_add]
/-- Positivity of the chord length when $|\rho_q(y, \omega)| < r$. -/
theorem chordLength_pos (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hρ : |G.rhoProj q y ω| < G.r) : 0 < G.chordLength q y ω := by
  rw [chordLength_apply]
  exact mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr (G.rhoProj_sq_lt_of_abs_lt hρ)))
/-- Positivity of the entry parameter when $\|c_q - y\| > r$, $|\rho_q(y, \omega)| \le r$,
and $\sigma_q(y, \omega) > 0$. -/
theorem entryParam_pos (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hy : G.r < ‖G.centers q - y‖) (hρ : |G.rhoProj q y ω| ≤ G.r)
    (hσ : 0 < G.sigmaProj q y ω) : 0 < G.entryParam q y ω := by
  have hnsq := G.rhoProj_sq_le_of_abs_le hρ
  have hysq : G.r ^ 2 < ‖G.centers q - y‖ ^ 2 := (sq_lt_sq₀ G.r_pos.le (norm_nonneg _)).mpr hy
  rw [← G.sq_sigmaProj_add_sq_rhoProj q y ω] at hysq
  have hlt : Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2) < G.sigmaProj q y ω :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) hσ.le).mp
      (by rw [Real.sq_sqrt (sub_nonneg.mpr hnsq)]; linarith)
  rw [entryParam_apply]; linarith
/-- Characterization of $y - s\theta(\omega) \in B_q$ as
$s \in (d_q(y, \omega), d_q(y, \omega) + \ell_q(y, \omega))$ when $|\rho_q(y, \omega)| \le r$. -/
theorem sub_smul_mem_rodBall_iff (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω s : ℝ}
    (hρ : |G.rhoProj q y ω| ≤ G.r) :
    y - s • dirVec ω ∈ G.rodBall q ↔
      s ∈ Set.Ioo (G.entryParam q y ω) (G.entryParam q y ω + G.chordLength q y ω) := by
  have hu2 := Real.sq_sqrt (sub_nonneg.mpr (G.rhoProj_sq_le_of_abs_le hρ))
  rw [G.mem_rodBall_iff, Set.mem_Ioo, ← G.exitParam_eq_entryParam_add_chordLength,
    entryParam_apply, exitParam_apply]
  have hsq : ‖y - s • dirVec ω - G.centers q‖ < G.r ↔
      |s - G.sigmaProj q y ω| < Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2) := by
    rw [← sq_lt_sq₀ (norm_nonneg _) G.r_pos.le, ← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),
      G.norm_sq_sub_smul_sub_center, sq_abs, hu2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsq, abs_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Characterization of $y - s\theta(\omega) \in \overline{B_q}$ as
$s \in [d_q(y, \omega), d_q(y, \omega) + \ell_q(y, \omega)]$ when $|\rho_q(y, \omega)| \le r$. -/
theorem sub_smul_mem_rodClosedBall_iff (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω s : ℝ}
    (hρ : |G.rhoProj q y ω| ≤ G.r) :
    y - s • dirVec ω ∈ G.rodClosedBall q ↔
      s ∈ Set.Icc (G.entryParam q y ω) (G.entryParam q y ω + G.chordLength q y ω) := by
  have hu2 := Real.sq_sqrt (sub_nonneg.mpr (G.rhoProj_sq_le_of_abs_le hρ))
  rw [G.mem_rodClosedBall_iff, Set.mem_Icc, ← G.exitParam_eq_entryParam_add_chordLength,
    entryParam_apply, exitParam_apply]
  have hsq : ‖y - s • dirVec ω - G.centers q‖ ≤ G.r ↔
      |s - G.sigmaProj q y ω| ≤ Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2) := by
    rw [← sq_le_sq₀ (norm_nonneg _) G.r_pos.le, ← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),
      G.norm_sq_sub_smul_sub_center, sq_abs, hu2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Backward ray $\mathcal{R}(y, \omega)$ intersects $B_q$ iff
$|\rho_q(y, \omega)| < r$ and $\sigma_q(y, \omega) > 0$, assuming $\|c_q - y\| > r$. -/
theorem backwardRay_inter_rodBall_nonempty_iff (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)}
    {ω : ℝ} (hy : G.r < ‖G.centers q - y‖) :
    (backwardRay y ω ∩ G.rodBall q).Nonempty ↔
      |G.rhoProj q y ω| < G.r ∧ 0 < G.sigmaProj q y ω := by
  constructor
  · rintro ⟨z, hzR, hzB⟩; rw [mem_backwardRay_iff] at hzR; obtain ⟨s, hs0, rfl⟩ := hzR
    rw [G.mem_rodBall_iff] at hzB
    have hlt := pow_lt_pow_left₀ hzB (norm_nonneg _) two_ne_zero
    rw [G.norm_sq_sub_smul_sub_center] at hlt
    have hρ : |G.rhoProj q y ω| < G.r := (sq_lt_sq₀ (abs_nonneg _) G.r_pos.le).mp
      (by rw [sq_abs]; nlinarith [sq_nonneg (s - G.sigmaProj q y ω)])
    refine ⟨hρ, by_contra fun hσle ↦ ?_⟩; push Not at hσle
    have h1 : G.sigmaProj q y ω ^ 2 ≤ (s - G.sigmaProj q y ω) ^ 2 := by
      nlinarith [mul_nonneg hs0 (neg_nonneg.mpr hσle)]
    have hysq : G.r ^ 2 < ‖G.centers q - y‖ ^ 2 := (sq_lt_sq₀ G.r_pos.le (norm_nonneg _)).mpr hy
    rw [← G.sq_sigmaProj_add_sq_rhoProj q y ω] at hysq; linarith
  · rintro ⟨hρ, hσ⟩
    have hd := G.entryParam_pos q hy hρ.le hσ; have hℓ := G.chordLength_pos q hρ
    let s := G.entryParam q y ω + G.chordLength q y ω / 2
    exact ⟨y - s • dirVec ω, ⟨s, by dsimp [s]; linarith, rfl⟩,
      (G.sub_smul_mem_rodBall_iff q hρ.le).mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩⟩
/-- Backward ray $\mathcal{R}(y, \omega)$ intersects $B_q$ iff $q \in \mathcal{C}(y, \omega)$,
assuming $\|c_q - y\| > r$. -/
theorem backwardRay_inter_rodBall_nonempty_iff_mem_crossedRods (q : Fin G.K)
    {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ} (hy : G.r < ‖G.centers q - y‖) :
    (backwardRay y ω ∩ G.rodBall q).Nonempty ↔ q ∈ G.crossedRods y ω := by
  rw [G.backwardRay_inter_rodBall_nonempty_iff q hy, mem_crossedRods_iff]
  exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
/-- Minimality of $d_q(y, \omega)$ among $s \ge 0$ with $y - s\theta(\omega) \in \partial B_q$. -/
theorem isLeast_entryParam (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hy : G.r < ‖G.centers q - y‖) (hρ : |G.rhoProj q y ω| ≤ G.r)
    (hσ : 0 < G.sigmaProj q y ω) :
    IsLeast {s : ℝ | 0 ≤ s ∧ y - s • dirVec ω ∈ Metric.sphere (G.centers q) G.r}
      (G.entryParam q y ω) := by
  have hd := G.entryParam_pos q hy hρ hσ
  have hu2 := Real.sq_sqrt (sub_nonneg.mpr (G.rhoProj_sq_le_of_abs_le hρ))
  refine ⟨⟨hd.le, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_eq_norm]; refine (sq_eq_sq₀ (norm_nonneg _) G.r_pos.le).mp ?_
    rw [G.norm_sq_sub_smul_sub_center, entryParam_apply]; linear_combination hu2
  · rintro s ⟨_, hsS⟩; rw [Metric.mem_sphere, dist_eq_norm] at hsS
    exact ((G.sub_smul_mem_rodClosedBall_iff q hρ).mp
      (by rw [G.mem_rodClosedBall_iff, hsS])).1
/-- One-dimensional Lebesgue measure of the chord parameter set equals $\ell_q(y, \omega)$. -/
theorem volume_backward_chord (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hy : G.r < ‖G.centers q - y‖) (hρ : |G.rhoProj q y ω| ≤ G.r)
    (hσ : 0 < G.sigmaProj q y ω) :
    volume {s : ℝ | 0 ≤ s ∧ y - s • dirVec ω ∈ G.rodBall q} =
      ENNReal.ofReal (G.chordLength q y ω) := by
  have hd := G.entryParam_pos q hy hρ hσ
  have hset : {s : ℝ | 0 ≤ s ∧ y - s • dirVec ω ∈ G.rodBall q} =
      Set.Ioo (G.entryParam q y ω) (G.entryParam q y ω + G.chordLength q y ω) := by
    ext s; rw [Set.mem_ofPred_eq, G.sub_smul_mem_rodBall_iff q hρ]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(hd.trans h.1).le, h⟩⟩
  rw [hset, Real.volume_Ioo, add_sub_cancel_left]
/-- Every point along the closed chord lies in $\Omega$. -/
theorem chord_mem_omegaBall (q : Fin G.K) (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (hρ : |G.rhoProj q y ω| ≤ G.r) {s : ℝ}
    (hs : s ∈ Set.Icc (G.entryParam q y ω) (G.entryParam q y ω + G.chordLength q y ω)) :
    y - s • dirVec ω ∈ G.omegaBall :=
  G.mem_omegaBall_of_mem_rodClosedBall q ((G.sub_smul_mem_rodClosedBall_iff q hρ).mpr hs)
/-- If $\|c_q - y\| > r$ and either $|\rho_q(y, \omega)| > r$ or $\sigma_q(y, \omega) \le 0$,
then $\mathcal{R}(y, \omega)$ is disjoint from $\overline{B_q}$. -/
theorem backwardRay_disjoint_rodClosedBall_of_notMem (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)}
    {ω : ℝ} (hy : G.r < ‖G.centers q - y‖)
    (hnot : G.r < |G.rhoProj q y ω| ∨ G.sigmaProj q y ω ≤ 0) :
    Disjoint (backwardRay y ω) (G.rodClosedBall q) := by
  refine Set.disjoint_left.mpr fun z hzR hzB ↦ ?_
  rw [mem_backwardRay_iff] at hzR; obtain ⟨s, hs0, rfl⟩ := hzR
  rw [G.mem_rodClosedBall_iff] at hzB
  have hle := pow_le_pow_left₀ (norm_nonneg _) hzB 2
  rw [G.norm_sq_sub_smul_sub_center] at hle
  rcases hnot with hρ | hσ
  · have hnsq : G.r ^ 2 < G.rhoProj q y ω ^ 2 := by
      rw [← sq_abs (G.rhoProj q y ω)]; exact (sq_lt_sq₀ G.r_pos.le (abs_nonneg _)).mpr hρ
    nlinarith [sq_nonneg (s - G.sigmaProj q y ω)]
  · have h1 : G.sigmaProj q y ω ^ 2 ≤ (s - G.sigmaProj q y ω) ^ 2 := by
      nlinarith [mul_nonneg hs0 (neg_nonneg.mpr hσ)]
    have hysq : G.r ^ 2 < ‖G.centers q - y‖ ^ 2 := (sq_lt_sq₀ G.r_pos.le (norm_nonneg _)).mpr hy
    rw [← G.sq_sigmaProj_add_sq_rhoProj q y ω] at hysq; linarith
/-- If $\|c_q - y\| > r$ and $q \notin \mathcal{C}(y, \omega)$, then $\mathcal{R}(y, \omega)$
is disjoint from $B_q$. -/
theorem backwardRay_disjoint_rodBall_of_notMem (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)}
    {ω : ℝ} (hy : G.r < ‖G.centers q - y‖) (hnot : q ∉ G.crossedRods y ω) :
    Disjoint (backwardRay y ω) (G.rodBall q) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  exact fun z hz ↦
    hnot ((G.backwardRay_inter_rodBall_nonempty_iff_mem_crossedRods q hy).mp ⟨z, hz⟩)
/-- Self-rod intersection characterization at a boundary point $y \in \partial B_m$:
$s \ge 0$ and $y - s\theta(\omega) \in B_m$ iff $\sigma_m(y, \omega) > 0$ and
$s \in (0, 2\sigma_m(y, \omega))$. -/
theorem sub_smul_mem_rodBall_self_iff (m : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω s : ℝ}
    (hy : ‖G.centers m - y‖ = G.r) :
    (0 ≤ s ∧ y - s • dirVec ω ∈ G.rodBall m) ↔
      0 < G.sigmaProj m y ω ∧ s ∈ Set.Ioo 0 (2 * G.sigmaProj m y ω) := by
  have hsum : G.sigmaProj m y ω ^ 2 + G.rhoProj m y ω ^ 2 = G.r ^ 2 := by
    rw [G.sq_sigmaProj_add_sq_rhoProj, hy]
  have hnorm : ‖y - s • dirVec ω - G.centers m‖ ^ 2 =
      s * (s - 2 * G.sigmaProj m y ω) + G.r ^ 2 := by
    rw [G.norm_sq_sub_smul_sub_center]; linear_combination hsum
  rw [G.mem_rodBall_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hs0, hyB⟩; have hlt := pow_lt_pow_left₀ hyB (norm_nonneg _) two_ne_zero
    rw [hnorm] at hlt
    have hprod : s * (s - 2 * G.sigmaProj m y ω) < 0 := by linarith
    have hspos : 0 < s := lt_of_le_of_ne hs0 fun h ↦ by
      rw [← h, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have hlt2 : s < 2 * G.sigmaProj m y ω := by_contra fun hle ↦ by
      push Not at hle; linarith [mul_nonneg hs0 (sub_nonneg.mpr hle)]
    exact ⟨by linarith, hspos, hlt2⟩
  · rintro ⟨_, hs0, hs2⟩; refine ⟨hs0.le, (sq_lt_sq₀ (norm_nonneg _) G.r_pos.le).mp ?_⟩
    rw [hnorm]; linarith [mul_neg_of_pos_of_neg hs0 (sub_neg.mpr hs2)]
/-- Self-rod intersection characterization when $\sigma_m(y, \omega) > 0$ at a boundary point
$y \in \partial B_m$. -/
theorem sub_smul_mem_rodBall_self_iff_of_pos (m : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)}
    {ω s : ℝ} (hy : ‖G.centers m - y‖ = G.r) (hσ : 0 < G.sigmaProj m y ω) :
    y - s • dirVec ω ∈ G.rodBall m ↔ s ∈ Set.Ioo 0 (2 * G.sigmaProj m y ω) := by
  refine ⟨fun hmem ↦ ?_, fun hs ↦ ((G.sub_smul_mem_rodBall_self_iff m hy).mpr ⟨hσ, hs⟩).2⟩
  by_cases hs0 : 0 ≤ s
  · exact ((G.sub_smul_mem_rodBall_self_iff m hy).mp ⟨hs0, hmem⟩).2
  · push Not at hs0
    have hsum : G.sigmaProj m y ω ^ 2 + G.rhoProj m y ω ^ 2 = G.r ^ 2 := by
      rw [G.sq_sigmaProj_add_sq_rhoProj, hy]
    rw [G.mem_rodBall_iff] at hmem
    have hlt := pow_lt_pow_left₀ hmem (norm_nonneg _) two_ne_zero
    rw [G.norm_sq_sub_smul_sub_center] at hlt
    nlinarith [mul_pos_of_neg_of_neg hs0 (show s - 2 * G.sigmaProj m y ω < 0 by linarith)]

end RodGeometry
end EntryChordAndCrossedRods

section TransverseAnalyticityAndDerivatives

private lemma analyticAt_sqrt_of_pos {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ Real.sqrt a := by
  let g : ℝ → ℝ := fun x ↦ Real.sqrt a * (1 + (x / a - 1)) ^ (1 / 2 : ℝ)
  have hlin : AnalyticAt ℝ (fun x : ℝ ↦ x / a - 1) a :=
    (analyticAt_id.div_const).fun_sub analyticAt_const
  have hpow : AnalyticAt ℝ (fun t : ℝ ↦ (1 + t) ^ (1 / 2 : ℝ)) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (1 / 2 : ℝ))).analyticAt
  have hg : AnalyticAt ℝ g a :=
    analyticAt_const.fun_mul (hpow.comp_of_eq hlin (by rw [div_self ha.ne', sub_self]))
  refine hg.congr (Filter.Eventually.mono (isOpen_Ioi.eventually_mem ha) fun x hx ↦ ?_)
  have hx0 : 0 < x := hx
  have hquot : 0 ≤ 1 + (x / a - 1) := by
    rw [show 1 + (x / a - 1) = x / a by ring]; exact div_nonneg hx0.le ha.le
  dsimp [g]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.mul_rpow ha.le hquot,
    show a * (1 + (x / a - 1)) = x by field_simp [ha.ne']; ring]

namespace RodGeometry
variable (G : RodGeometry)

/-- Transverse domain $\{(y, \omega) \in \mathbb{R}^2 \times \mathbb{R} :
\|c_q - y\| > r,\, |\rho_q(y, \omega)| < r\}$. -/
noncomputable def transverseSet (q : Fin G.K) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | G.r < ‖G.centers q - p.1‖ ∧ |G.rhoProj q p.1 p.2| < G.r}
/-- Definitional unfolding of `RodGeometry.transverseSet`. -/
theorem transverseSet_def (q : Fin G.K) :
    G.transverseSet q = {p | G.r < ‖G.centers q - p.1‖ ∧ |G.rhoProj q p.1 p.2| < G.r} := by rfl
/-- Membership characterization for `RodGeometry.transverseSet`. -/
@[simp, grind =] theorem mem_transverseSet_iff (q : Fin G.K)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    p ∈ G.transverseSet q ↔ G.r < ‖G.centers q - p.1‖ ∧ |G.rhoProj q p.1 p.2| < G.r := by
  rw [transverseSet_def, Set.mem_ofPred_eq]
/-- The transverse domain is open in $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem isOpen_transverseSet (q : Fin G.K) : IsOpen (G.transverseSet q) := by
  have hcont1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖G.centers q - p.1‖) :=
    (continuous_const.sub continuous_fst).norm
  have hcont2 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ |G.rhoProj q p.1 p.2|) :=
    (continuous_iff_continuousAt.mpr fun p ↦ (G.analyticAt_rhoProj q p).continuousAt).abs
  simpa [transverseSet_def, Set.ofPred_and] using
    (isOpen_lt continuous_const hcont1).inter (isOpen_lt hcont2 continuous_const)
/-- Nonvanishing $\sigma_q(y, \omega) \ne 0$ throughout the transverse domain. -/
theorem sigmaProj_ne_zero_of_mem_transverseSet (q : Fin G.K)
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ G.transverseSet q) :
    G.sigmaProj q p.1 p.2 ≠ 0 := by
  rw [G.mem_transverseSet_iff] at hp; have hnsq := G.rhoProj_sq_lt_of_abs_lt hp.2
  have hysq : G.r ^ 2 < ‖G.centers q - p.1‖ ^ 2 := (sq_lt_sq₀ G.r_pos.le (norm_nonneg _)).mpr hp.1
  rw [← G.sq_sigmaProj_add_sq_rhoProj q p.1 p.2] at hysq
  intro hz; rw [hz, zero_pow two_ne_zero, zero_add] at hysq; linarith
private lemma analyticAt_sqrt_sub_rhoProj_sq (q : Fin G.K) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : |G.rhoProj q p.1 p.2| < G.r) :
    AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.sqrt (G.r ^ 2 - G.rhoProj q z.1 z.2 ^ 2)) p := by
  have hpos : 0 < G.r ^ 2 - G.rhoProj q p.1 p.2 ^ 2 := sub_pos.mpr (G.rhoProj_sq_lt_of_abs_lt hp)
  have hsq : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      G.r ^ 2 - G.rhoProj q z.1 z.2 ^ 2) p :=
    analyticAt_const.fun_sub ((G.analyticAt_rhoProj q p).fun_pow 2)
  exact (analyticAt_sqrt_of_pos hpos).comp_of_eq hsq rfl
/-- Joint real-analyticity of $d_q$ at every point of the transverse domain. -/
theorem analyticAt_entryParam (q : Fin G.K) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ G.transverseSet q) :
    AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G.entryParam q z.1 z.2) p := by
  rw [G.mem_transverseSet_iff] at hp
  simpa only [entryParam_apply] using
    (G.analyticAt_sigmaProj q p).fun_sub (G.analyticAt_sqrt_sub_rhoProj_sq q hp.2)
/-- Joint real-analyticity of $d_q$ on the transverse domain. -/
theorem analyticOnNhd_entryParam (q : Fin G.K) :
    AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G.entryParam q z.1 z.2)
      (G.transverseSet q) :=
  fun _ hp ↦ G.analyticAt_entryParam q hp
/-- Joint real-analyticity of $\ell_q$ at every point of the transverse domain. -/
theorem analyticAt_chordLength (q : Fin G.K) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ G.transverseSet q) :
    AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G.chordLength q z.1 z.2) p := by
  rw [G.mem_transverseSet_iff] at hp
  simpa only [chordLength_apply] using
    analyticAt_const.fun_mul (G.analyticAt_sqrt_sub_rhoProj_sq q hp.2)
/-- Joint real-analyticity of $\ell_q$ on the transverse domain. -/
theorem analyticOnNhd_chordLength (q : Fin G.K) :
    AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ G.chordLength q z.1 z.2)
      (G.transverseSet q) :=
  fun _ hp ↦ G.analyticAt_chordLength q hp
private lemma hasDerivAt_sqrt_r_sq_sub_rhoProj_sq (q : Fin G.K)
    {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ} (hρ : |G.rhoProj q y ω| < G.r) :
    HasDerivAt (fun ω' ↦ Real.sqrt (G.r ^ 2 - G.rhoProj q y ω' ^ 2))
      ((-2 * G.rhoProj q y ω * G.sigmaProj q y ω) /
        (2 * Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2))) ω := by
  have hpos : 0 < G.r ^ 2 - G.rhoProj q y ω ^ 2 := sub_pos.mpr (G.rhoProj_sq_lt_of_abs_lt hρ)
  have hpow : HasDerivAt (fun ω' ↦ G.r ^ 2 - G.rhoProj q y ω' ^ 2)
      (-2 * G.rhoProj q y ω * G.sigmaProj q y ω) ω := by
    have hp := ((G.hasDerivAt_rhoProj_omega q y ω).pow 2).const_sub (G.r ^ 2)
    simpa [show -((2 : ℕ) * G.rhoProj q y ω ^ (2 - 1) * G.sigmaProj q y ω) =
      -2 * G.rhoProj q y ω * G.sigmaProj q y ω by ring] using hp
  exact hpow.sqrt hpos.ne'
/-- Angular derivative $\partial_\omega \ell_q(y, \omega) =
-2 \rho_q(y, \omega)\sigma_q(y, \omega) / \sqrt{r^2 - \rho_q(y, \omega)^2}$. -/
theorem hasDerivAt_chordLength_omega (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hρ : |G.rhoProj q y ω| < G.r) :
    HasDerivAt (fun ω' ↦ G.chordLength q y ω')
      (-2 * G.rhoProj q y ω * G.sigmaProj q y ω /
        Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2)) ω := by
  have hsqrt_pos := Real.sqrt_pos.mpr (sub_pos.mpr (G.rhoProj_sq_lt_of_abs_lt hρ))
  simp_rw [chordLength_apply]
  convert (G.hasDerivAt_sqrt_r_sq_sub_rhoProj_sq q hρ).const_mul 2 using 1
  field_simp [hsqrt_pos.ne']
/-- Angular derivative $\partial_\omega d_q(y, \omega) =
\rho_q(y, \omega)\, d_q(y, \omega) / \sqrt{r^2 - \rho_q(y, \omega)^2}$. -/
theorem hasDerivAt_entryParam_omega (q : Fin G.K) {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hρ : |G.rhoProj q y ω| < G.r) :
    HasDerivAt (fun ω' ↦ G.entryParam q y ω')
      (G.rhoProj q y ω * G.entryParam q y ω /
        Real.sqrt (G.r ^ 2 - G.rhoProj q y ω ^ 2)) ω := by
  have hsqrt_pos := Real.sqrt_pos.mpr (sub_pos.mpr (G.rhoProj_sq_lt_of_abs_lt hρ))
  simp_rw [entryParam_apply]
  convert (G.hasDerivAt_sigmaProj_omega q y ω).fun_sub
    (G.hasDerivAt_sqrt_r_sq_sub_rhoProj_sq q hρ) using 1
  field_simp [hsqrt_pos.ne']; ring

end RodGeometry
end TransverseAnalyticityAndDerivatives

section TangencySeparationAndOrdering

namespace RodGeometry
variable (G : RodGeometry)

/-- Any point $y \in \partial B_m$ satisfies $\|c_p - y\| > r$ for every $p \ne m$. -/
theorem r_lt_norm_center_sub_of_mem_sphere {p m : Fin G.K} (hpm : p ≠ m)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.sphere (G.centers m) G.r) :
    G.r < ‖G.centers p - y‖ := by
  have hdisj := G.centers_pairwise_disjoint p m hpm
  have htri : ‖G.centers p - G.centers m‖ ≤ ‖G.centers p - y‖ + ‖y - G.centers m‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (G.centers p) y (G.centers m)
  rw [Metric.mem_sphere, dist_eq_norm] at hy; linarith
/-- Any tangency point $y_\tau \in \partial B_m$ satisfies $\|c_p - y_\tau\| > r$
for $p \ne m$. -/
theorem r_lt_norm_center_sub_tangencyPoint {p m : Fin G.K} (hpm : p ≠ m) {ψ ω : ℝ}
    (hn : |G.nProjReal m ψ ω| = G.r) :
    G.r < ‖G.centers p - G.tangencyPoint m ψ ω‖ :=
  G.r_lt_norm_center_sub_of_mem_sphere hpm (G.tangencyPoint_mem_sphere m hn)
/-- Chord intervals $[d_p, d_p + \ell_p]$ and $[d_q, d_q + \ell_q]$ of distinct crossed rods
are disjoint. -/
theorem disjoint_chord_intervals {p q : Fin G.K} (hpq : p ≠ q)
    {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hp : p ∈ G.crossedRods y ω) (hq : q ∈ G.crossedRods y ω) :
    Disjoint (Set.Icc (G.entryParam p y ω) (G.exitParam p y ω))
      (Set.Icc (G.entryParam q y ω) (G.exitParam q y ω)) := by
  rw [G.mem_crossedRods_iff] at hp hq
  refine Set.disjoint_left.mpr fun s hsp hsq ↦ ?_
  rw [G.exitParam_eq_entryParam_add_chordLength] at hsp hsq
  exact (Set.disjoint_left.mp (G.disjoint_rodClosedBall hpq)
    ((G.sub_smul_mem_rodClosedBall_iff p hp.2.1.le).mpr hsp))
    ((G.sub_smul_mem_rodClosedBall_iff q hq.2.1.le).mpr hsq)
/-- Distinct crossed rods satisfy $s_+(p) < d_q$ or $s_+(q) < d_p$. -/
theorem exitParam_lt_entryParam_or {p q : Fin G.K} (hpq : p ≠ q)
    {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hp : p ∈ G.crossedRods y ω) (hq : q ∈ G.crossedRods y ω) :
    G.exitParam p y ω < G.entryParam q y ω ∨ G.exitParam q y ω < G.entryParam p y ω := by
  have hp' := hp; have hq' := hq; rw [G.mem_crossedRods_iff] at hp' hq'
  have hep : G.entryParam p y ω ≤ G.exitParam p y ω := by
    rw [G.exitParam_eq_entryParam_add_chordLength]; linarith [G.chordLength_pos p hp'.2.1]
  have heq : G.entryParam q y ω ≤ G.exitParam q y ω := by
    rw [G.exitParam_eq_entryParam_add_chordLength]; linarith [G.chordLength_pos q hq'.2.1]
  by_contra hnot; push Not at hnot
  exact Set.disjoint_left.mp (G.disjoint_chord_intervals hpq hp hq)
    ⟨le_max_left _ _, max_le hep hnot.1⟩ ⟨le_max_right _ _, max_le hnot.2 heq⟩
/-- Distinct crossed rods have distinct entry parameters $d_p(y, \omega) \ne d_q(y, \omega)$. -/
theorem entryParam_ne_of_ne {p q : Fin G.K} (hpq : p ≠ q)
    {y : EuclideanSpace ℝ (Fin 2)} {ω : ℝ}
    (hp : p ∈ G.crossedRods y ω) (hq : q ∈ G.crossedRods y ω) :
    G.entryParam p y ω ≠ G.entryParam q y ω := by
  have hp' := hp; have hq' := hq; rw [G.mem_crossedRods_iff] at hp' hq'
  have hℓp := G.chordLength_pos p hp'.2.1; have hℓq := G.chordLength_pos q hq'.2.1
  rcases G.exitParam_lt_entryParam_or hpq hp hq with h | h <;>
    rw [G.exitParam_eq_entryParam_add_chordLength] at h <;> linarith

private def chordRel (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) (p q : Fin G.K) : Prop :=
  G.entryParam p y ω < G.entryParam q y ω ∨ (G.entryParam p y ω = G.entryParam q y ω ∧ p ≤ q)
private lemma chordRel_trans (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    IsTrans (Fin G.K) (G.chordRel y ω) := ⟨fun _ _ _ hab hbc ↦ by
  rcases hab with hab | ⟨hab, hle1⟩ <;> rcases hbc with hbc | ⟨hbc, hle2⟩
  · exact Or.inl (hab.trans hbc)
  · exact Or.inl (hbc ▸ hab)
  · exact Or.inl (hab ▸ hbc)
  · exact Or.inr ⟨hab.trans hbc, le_trans hle1 hle2⟩⟩
private lemma chordRel_antisymm (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    Std.Antisymm (G.chordRel y ω) := ⟨fun _ _ hab hba ↦ by
  rcases hab with hab | ⟨hab_eq, hle1⟩ <;> rcases hba with hba | ⟨hba_eq, hle2⟩
  · exact (lt_asymm hab hba).elim
  · exact (hab.ne hba_eq.symm).elim
  · exact (hba.ne hab_eq.symm).elim
  · exact le_antisymm hle1 hle2⟩
private lemma chordRel_total (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    Std.Total (G.chordRel y ω) := ⟨fun a b ↦ by
  rcases lt_trichotomy (G.entryParam a y ω) (G.entryParam b y ω) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a b with hle | hle
    · exact Or.inl (Or.inr ⟨h, hle⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
  · exact Or.inr (Or.inl h)⟩

/-- Canonical ordered list of rods in $\mathcal{C}(y, \omega)$, sorted by entry parameter
along the backward ray $\mathcal{R}(y, \omega)$. -/
noncomputable def orderedCrossedRods (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : List (Fin G.K) :=
  @Finset.sort (Fin G.K) (G.crossedRodsFinset y ω) (G.chordRel y ω) (Classical.decRel _)
    (G.chordRel_trans y ω) (G.chordRel_antisymm y ω) (G.chordRel_total y ω)
/-- Membership in `orderedCrossedRods` equals membership in `crossedRods`. -/
@[simp, grind =] theorem mem_orderedCrossedRods_iff (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ)
    (q : Fin G.K) : q ∈ G.orderedCrossedRods y ω ↔ q ∈ G.crossedRods y ω := by
  rw [orderedCrossedRods, @Finset.mem_sort _ _ _ (Classical.decRel _) (G.chordRel_trans y ω)
    (G.chordRel_antisymm y ω) (G.chordRel_total y ω), G.mem_crossedRodsFinset_iff]
/-- The ordered list of crossed rods has no duplicates. -/
theorem nodup_orderedCrossedRods (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    (G.orderedCrossedRods y ω).Nodup := by
  rw [orderedCrossedRods]
  exact @Finset.sort_nodup _ _ _ (Classical.decRel _) (G.chordRel_trans y ω)
    (G.chordRel_antisymm y ω) (G.chordRel_total y ω)
/-- Length of `orderedCrossedRods` equals the cardinality of `crossedRodsFinset`. -/
theorem length_orderedCrossedRods (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    (G.orderedCrossedRods y ω).length = (G.crossedRodsFinset y ω).card := by
  rw [orderedCrossedRods]
  exact @Finset.length_sort _ _ _ (Classical.decRel _) (G.chordRel_trans y ω)
    (G.chordRel_antisymm y ω) (G.chordRel_total y ω)
/-- Strict disjoint-interval ordering along the backward ray: for $i < j$ in
`orderedCrossedRods`, $d_{q_i}(y, \omega) + \ell_{q_i}(y, \omega) < d_{q_j}(y, \omega)$. -/
theorem pairwise_orderedCrossedRods_lt (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    (G.orderedCrossedRods y ω).Pairwise (fun p q ↦ G.exitParam p y ω < G.entryParam q y ω) := by
  have hmem : ∀ q ∈ G.orderedCrossedRods y ω, q ∈ G.crossedRods y ω :=
    fun q hq ↦ (G.mem_orderedCrossedRods_iff y ω q).mp hq
  have hnd := G.nodup_orderedCrossedRods y ω
  have hpw : (G.orderedCrossedRods y ω).Pairwise (G.chordRel y ω) := by
    rw [orderedCrossedRods]
    exact @Finset.pairwise_sort _ _ _ (Classical.decRel _) (G.chordRel_trans y ω)
      (G.chordRel_antisymm y ω) (G.chordRel_total y ω)
  generalize G.orderedCrossedRods y ω = l at hmem hnd hpw ⊢
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hpw ⊢
    refine ⟨fun b hb ↦ ?_, ih (fun q hq ↦ hmem q (by simp [hq])) hnd.2 hpw.2⟩
    have hab : a ≠ b := fun heq ↦ hnd.1 (heq ▸ hb)
    have haC := hmem a (by simp); have hbC := hmem b (by simp [hb])
    have hbC' := hbC; rw [G.mem_crossedRods_iff] at hbC'
    have hℓb := G.chordLength_pos b hbC'.2.1
    have hle : G.entryParam a y ω ≤ G.entryParam b y ω := by
      rcases hpw.1 b hb with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]
    rcases G.exitParam_lt_entryParam_or hab haC hbC with h | h
    · exact h
    · rw [G.exitParam_eq_entryParam_add_chordLength] at h; linarith
/-- Strict entry-parameter ordering along `orderedCrossedRods`:
$d_{q_i}(y, \omega) < d_{q_j}(y, \omega)$ for $i < j$. -/
theorem pairwise_orderedCrossedRods_entryParam_lt (y : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    (G.orderedCrossedRods y ω).Pairwise (fun p q ↦ G.entryParam p y ω < G.entryParam q y ω) := by
  refine (G.pairwise_orderedCrossedRods_lt y ω).imp_of_mem fun {p _} hp _ hpq ↦ ?_
  rw [G.mem_orderedCrossedRods_iff, G.mem_crossedRods_iff] at hp
  have hℓ := G.chordLength_pos p hp.2.1
  rw [G.exitParam_eq_entryParam_add_chordLength] at hpq; linarith

end RodGeometry
end TangencySeparationAndOrdering

end Papers.arxiv_2610_26276
