module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Sheng, "A density-functional
   perspective on force fields", arXiv:2604.25215 (v3), https://arxiv.org/abs/2604.25215.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2604_25215.Configuration
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# First-, Second-, and Higher-Order Derivative Hierarchy of Born–Oppenheimer Force Fields

Formalizes Sections 5–7 (`main.tex:251-393`, Eqs. `(16)`–`(22)`) of `arXiv:2604.25215v3`,
establishing how the Born–Oppenheimer energy surface
$E_{\mathrm{BO}} = \Phi^* E + V_{\mathrm{nn}}$ pulls back the external-potential derivative
hierarchy of density functional theory (energy, ground-state density $\rho_v$, density–density
response operator $\chi_v$, and higher-order response tensors $\delta^k E[v]/\delta v^k$) to
nuclear configuration space (energy, nuclear forces, nuclear Hessian, and higher-order anharmonic
force-field derivatives).

## Main declarations

* `pullbackObservable`: pullback $A_R := A_{\Phi(R)}$ of a potential-space observable along
  $\Phi : \mathcal{R} \to \mathcal{V}$ (`main.tex:251`).
* `hasFDerivAt_bornOppenheimerEnergy`, `fderiv_bornOppenheimerEnergy`: Fréchet chain rule for
  $E_{\mathrm{BO}} = \Phi^* E + V_{\mathrm{nn}}$.
* `partial_bornOppenheimerEnergy_eq`, `nuclearForce_bornOppenheimerEnergy_eq`,
  `nuclearForce_bornOppenheimerEnergy_coulomb_eq`: first-order coordinate derivative and
  Hellmann–Feynman force formulas (`eq:Eprime`, `eq:force_final`).
* `responseOperator`, `responseOperator_eq_curry_iteratedFDeriv`, `responseOperator_symm`:
  density–density response operator $\chi_v = \delta^2 E[v] / \delta v^2$ (`eq:chi`) and its
  symmetry on twice continuously differentiable potentials.
* `fderiv_pullback_grad_eq`, `fderiv_pullback_density_eq`,
  `iteratedFDeriv_two_bornOppenheimerEnergy_apply`,
  `nuclearHessian_bornOppenheimerEnergy_step1`,
  `nuclearHessian_bornOppenheimerEnergy_eq_operator`,
  `nuclearHessian_bornOppenheimerEnergy_eq_integral`: second-order pullback chain rules and
  nuclear Hessian decompositions (`eq:hessian_step1`, `eq:density_chain`, `eq:hessian_final`).
* `higherResponseTensor`, `contDiffAt_bornOppenheimerEnergy`,
  `iteratedFDeriv_bornOppenheimerEnergy_eq`, `iteratedFDeriv_pullbackObservable_eq_taylorComp`,
  `iteratedFDeriv_pullbackObservable_congr_of_jet_eq`: higher-order smoothness transfer,
  Faà di Bruno pullback formula, and invariance under the two-ingredient derivative tower
  (`main.tex:377-393`, Eq. `(22)`).

## Source correspondence

Corresponds to `main.tex` (v3):
* Section 4 (`main.tex:251`): pullback convention $A_R := A_{v_R}$.
* Section 5 (`main.tex:272-307`): Eqs. `(16)`–`(17)` (`eq:Eprime`, `eq:force_final`).
* Section 6 (`main.tex:308-376`): Eqs. `(18)`–`(21)` (`eq:chi`, `eq:hessian_step1`,
  `eq:density_chain`, `eq:hessian_final`).
* Section 7 (`main.tex:377-393`): Eq. `(22)` and the two-ingredient derivative tower.
-/

public section

namespace Papers.arxiv_2604_25215

open ContinuousLinearMap Filter MeasureTheory Topology
open scoped ContDiff

/-! ### Pullback notation and first-order structure (Section 5) -/

/-- Pullback of an external-potential-space observable $A : \mathcal{V} \to \alpha$ along the
potential map $\Phi : \mathcal{R} \to \mathcal{V}$, writing $A_R := A_{v_R}$ (`main.tex:251`). -/
@[expose] def pullbackObservable {Config V α : Type*} (Φ : Config → V) (A : V → α) :
    Config → α :=
  A ∘ Φ

@[simp]
theorem pullbackObservable_apply {Config V α : Type*} (Φ : Config → V) (A : V → α) (R : Config) :
    pullbackObservable Φ A R = A (Φ R) :=
  rfl

/-- Fréchet chain rule for a pulled-back potential-space observable $\Phi^* A = A \circ \Phi$. -/
theorem hasFDerivAt_pullbackObservable {Config V W : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : V → W} {Φ : Config → V} {dA : V →L[ℝ] W} {dΦ : Config →L[ℝ] V} {R : Config}
    (hA : HasFDerivAt A dA (Φ R)) (hΦ : HasFDerivAt Φ dΦ R) :
    HasFDerivAt (pullbackObservable Φ A) (dA.comp dΦ) R :=
  hA.comp R hΦ

/-- Fréchet derivative of a pulled-back potential-space observable $\Phi^* A = A \circ \Phi$. -/
theorem fderiv_pullbackObservable {Config V W : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : V → W} {Φ : Config → V} {R : Config}
    (hA : DifferentiableAt ℝ A (Φ R)) (hΦ : DifferentiableAt ℝ Φ R) :
    fderiv ℝ (pullbackObservable Φ A) R = (fderiv ℝ A (Φ R)).comp (fderiv ℝ Φ R) :=
  (hasFDerivAt_pullbackObservable hA.hasFDerivAt hΦ.hasFDerivAt).fderiv

/-- Fréchet derivative witness for the Born–Oppenheimer energy surface
$E_{\mathrm{BO}}(R) = E[\Phi(R)] + V_{\mathrm{nn}}(R)$. -/
theorem hasFDerivAt_bornOppenheimerEnergy {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : V → ℝ} {Φ : Config → V} {Vnn : Config → ℝ}
    {dE : V →L[ℝ] ℝ} {dΦ : Config →L[ℝ] V} {dVnn : Config →L[ℝ] ℝ} {R : Config}
    (hE : HasFDerivAt E dE (Φ R)) (hΦ : HasFDerivAt Φ dΦ R) (hVnn : HasFDerivAt Vnn dVnn R) :
    HasFDerivAt (bornOppenheimerEnergy E Φ Vnn) (dE.comp dΦ + dVnn) R :=
  (hE.comp R hΦ).add hVnn

/-- Fréchet derivative of the Born–Oppenheimer energy surface:
$$DE_{\mathrm{BO}}(R) = DE(\Phi(R)) \circ D\Phi(R) + DV_{\mathrm{nn}}(R).$$ -/
theorem fderiv_bornOppenheimerEnergy {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : V → ℝ} {Φ : Config → V} {Vnn : Config → ℝ} {R : Config}
    (hE : DifferentiableAt ℝ E (Φ R)) (hΦ : DifferentiableAt ℝ Φ R)
    (hVnn : DifferentiableAt ℝ Vnn R) :
    fderiv ℝ (bornOppenheimerEnergy E Φ Vnn) R =
      (fderiv ℝ E (Φ R)).comp (fderiv ℝ Φ R) + fderiv ℝ Vnn R :=
  (hasFDerivAt_bornOppenheimerEnergy hE.hasFDerivAt hΦ.hasFDerivAt hVnn.hasFDerivAt).fderiv

/-- Pointwise spatial evaluation of the directional derivative $D\Phi(R)(h)$ equals the
directional derivative of the scalar potential $Q \mapsto v_Q(\mathbf{r})$. -/
theorem fderiv_pointEval_pullback {Config V Ω : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (eval : Ω → V →L[ℝ] ℝ) {Φ : Config → V} {R : Config}
    (hΦ : DifferentiableAt ℝ Φ R) (r : Ω) (h : Config) :
    fderiv ℝ (fun Q ↦ eval r (Φ Q)) R h = eval r (fderiv ℝ Φ R h) := by
  have hComp : HasFDerivAt (fun Q ↦ eval r (Φ Q)) ((eval r).comp (fderiv ℝ Φ R)) R :=
    (eval r).hasFDerivAt.comp R hΦ.hasFDerivAt
  rw [hComp.fderiv, ContinuousLinearMap.comp_apply]

/-- First-order coordinate derivative of the Born–Oppenheimer energy surface (`eq:Eprime`):
$$\frac{\partial E_{\mathrm{BO}}(R)}{\partial R_{I,\alpha}}
  = \int \rho_R(\mathbf{r})\,\frac{\partial v_R(\mathbf{r})}{\partial R_{I,\alpha}}
      \,d\mu(\mathbf{r})
    + \frac{\partial V_{\mathrm{nn}}(R)}{\partial R_{I,\alpha}}.$$ -/
theorem partial_bornOppenheimerEnergy_eq {M : ℕ} {V Ω : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Ω]
    {μ : Measure Ω} {E : V → ℝ} {Φ : NuclearConfig M → V} {Vnn : NuclearConfig M → ℝ}
    {ρ : V → Ω → ℝ} {eval : Ω → V →L[ℝ] ℝ} {R : NuclearConfig M}
    (hE : DifferentiableAt ℝ E (Φ R)) (hΦ : DifferentiableAt ℝ Φ R)
    (hVnn : DifferentiableAt ℝ Vnn R)
    (hDensity : ∀ w : V, fderiv ℝ E (Φ R) w = ∫ r, pullbackObservable Φ ρ R r * eval r w ∂μ)
    (I : Fin M) (α : Fin 3) :
    fderiv ℝ (bornOppenheimerEnergy E Φ Vnn) R (nuclearBasisVec I α) =
      (∫ r, pullbackObservable Φ ρ R r *
        fderiv ℝ (fun Q ↦ eval r (Φ Q)) R (nuclearBasisVec I α) ∂μ) +
      fderiv ℝ Vnn R (nuclearBasisVec I α) := by
  rw [fderiv_bornOppenheimerEnergy hE hΦ hVnn, add_apply,
    ContinuousLinearMap.comp_apply, hDensity]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [fderiv_pointEval_pullback eval hΦ r (nuclearBasisVec I α)]

/-- Hellmann–Feynman nuclear force formula (`eq:force_final`):
$$F_{I,\alpha}(R)
  = -\int \rho_R(\mathbf{r})\,\frac{\partial v_R(\mathbf{r})}{\partial R_{I,\alpha}}
      \,d\mu(\mathbf{r})
    - \frac{\partial V_{\mathrm{nn}}(R)}{\partial R_{I,\alpha}}.$$ -/
theorem nuclearForce_bornOppenheimerEnergy_eq {M : ℕ} {V Ω : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Ω]
    {μ : Measure Ω} {E : V → ℝ} {Φ : NuclearConfig M → V} {Vnn : NuclearConfig M → ℝ}
    {ρ : V → Ω → ℝ} {eval : Ω → V →L[ℝ] ℝ} {R : NuclearConfig M}
    (hE : DifferentiableAt ℝ E (Φ R)) (hΦ : DifferentiableAt ℝ Φ R)
    (hVnn : DifferentiableAt ℝ Vnn R)
    (hDensity : ∀ w : V, fderiv ℝ E (Φ R) w = ∫ r, pullbackObservable Φ ρ R r * eval r w ∂μ)
    (I : Fin M) (α : Fin 3) :
    nuclearForce (bornOppenheimerEnergy E Φ Vnn) R I α =
      -(∫ r, pullbackObservable Φ ρ R r *
        fderiv ℝ (fun Q ↦ eval r (Φ Q)) R (nuclearBasisVec I α) ∂μ) -
      fderiv ℝ Vnn R (nuclearBasisVec I α) := by
  rw [nuclearForce_def, partial_bornOppenheimerEnergy_eq hE hΦ hVnn hDensity I α]
  ring

/-- Explicit point-nuclear Coulomb Hellmann–Feynman force formula obtained by combining
`nuclearForce_bornOppenheimerEnergy_eq` (`eq:force_final`) with the coordinate derivatives of the
Coulomb potential `coulombPotential` (`eq:vR`) and nuclear repulsion `nuclearRepulsion`
(`eq:Vnn`) at a collision-free configuration $R$. -/
theorem nuclearForce_bornOppenheimerEnergy_coulomb_eq {M : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure Position3} {Z : Fin M → ℝ} {E : V → ℝ} {Φ : NuclearConfig M → V}
    {ρ : V → Position3 → ℝ} {eval : Position3 → V →L[ℝ] ℝ} {R : NuclearConfig M}
    (hR : IsCollisionFree R)
    (hE : DifferentiableAt ℝ E (Φ R)) (hΦ : DifferentiableAt ℝ Φ R)
    (hDensity : ∀ w : V, fderiv ℝ E (Φ R) w = ∫ r, pullbackObservable Φ ρ R r * eval r w ∂μ)
    (hCoulomb : ∀ r : Position3, (∀ K : Fin M, r ≠ R K) →
      fderiv ℝ (fun Q ↦ eval r (Φ Q)) R = fderiv ℝ (fun Q ↦ coulombPotential Z Q r) R)
    (hAe : ∀ᵐ r ∂μ, ∀ K : Fin M, r ≠ R K)
    (I : Fin M) (α : Fin 3) :
    nuclearForce (bornOppenheimerEnergy E Φ (nuclearRepulsion Z)) R I α =
      -(∫ r, pullbackObservable Φ ρ R r *
        (-Z I * (r α - R I α) / ‖r - R I‖ ^ 3) ∂μ) -
      (-∑ J ∈ Finset.univ.erase I, Z I * Z J * (R I α - R J α) / ‖R I - R J‖ ^ 3) := by
  have hVnn : DifferentiableAt ℝ (nuclearRepulsion Z) R :=
    (hasFDerivAt_nuclearRepulsion Z hR).differentiableAt
  rw [nuclearForce_bornOppenheimerEnergy_eq hE hΦ hVnn hDensity I α,
    partial_nuclearRepulsion_eq Z hR I α]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hAe] with r hr
  rw [hCoulomb r hr, partial_coulombPotential_eq Z r hr I α]

/-! ### Second-order structure: density–density response and nuclear Hessian (Section 6) -/

/-- Density–density response operator $\chi_v = \delta^2 E[v] / \delta v^2$ in external-potential
space (`eq:chi`), realized as the second Fréchet derivative `fderiv ℝ (fderiv ℝ E) v`. -/
@[expose] noncomputable def responseOperator {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : V → ℝ) (v : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ E) v

/-- Unfolding lemma for `responseOperator`. -/
theorem responseOperator_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : V → ℝ) (v : V) :
    responseOperator E v = fderiv ℝ (fderiv ℝ E) v :=
  rfl

/-- Identification of the curried response operator $\chi_v$ with the second multilinear
Fréchet derivative `iteratedFDeriv ℝ 2 E v`. -/
theorem responseOperator_eq_curry_iteratedFDeriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (E : V → ℝ) (v : V) :
    responseOperator E v =
      TauCeti.continuousMultilinearCurryFin2 ℝ V ℝ (iteratedFDeriv ℝ 2 E v) :=
  (TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two E v).symm

/-- Bilinear application identity $\chi_v(w_1, w_2) = D^2 E(v)[w_1, w_2]$. -/
theorem responseOperator_apply_eq_iteratedFDeriv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (E : V → ℝ) (v w₁ w₂ : V) :
    responseOperator E v w₁ w₂ = iteratedFDeriv ℝ 2 E v ![w₁, w₂] := by
  rw [responseOperator_eq_curry_iteratedFDeriv, TauCeti.continuousMultilinearCurryFin2_apply]

/-- Symmetry of the density–density response operator $\chi_v(w_1, w_2) = \chi_v(w_2, w_1)$
when $E$ is twice continuously Fréchet differentiable at $v$ (`ContDiffAt ℝ 2 E v`). -/
theorem responseOperator_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : V → ℝ} {v : V} (hE : ContDiffAt ℝ 2 E v) (w₁ w₂ : V) :
    responseOperator E v w₁ w₂ = responseOperator E v w₂ w₁ := by
  rw [responseOperator_apply_eq_iteratedFDeriv, responseOperator_apply_eq_iteratedFDeriv]
  exact (hE.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons

/-- Differentiating the pulled-back potential-space gradient $Q \mapsto DE(\Phi(Q))$ along $h$
gives the action of the response operator $\chi_{\Phi(R)}$ on $D\Phi(R)(h)$. -/
theorem fderiv_pullback_grad_eq {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : V → ℝ} {Φ : Config → V} {R : Config}
    (hE : ContDiffAt ℝ 2 E (Φ R)) (hΦ : DifferentiableAt ℝ Φ R) (h : Config) :
    fderiv ℝ (fun Q ↦ fderiv ℝ E (Φ Q)) R h = responseOperator E (Φ R) (fderiv ℝ Φ R h) := by
  have hDiffGrad : DifferentiableAt ℝ (fderiv ℝ E) (Φ R) :=
    (hE.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  change fderiv ℝ (pullbackObservable Φ (fderiv ℝ E)) R h = _
  rw [fderiv_pullbackObservable hDiffGrad hΦ, ContinuousLinearMap.comp_apply,
    responseOperator_def]

/-- General Banach-space second-order Fréchet chain rule for
$E_{\mathrm{BO}}(R) = E[\Phi(R)] + V_{\mathrm{nn}}(R)$:
$$D^2 E_{\mathrm{BO}}(R)[u, w]
  = \chi_{\Phi(R)}\bigl(D\Phi(R)u, D\Phi(R)w\bigr)
    + DE(\Phi(R))\bigl(D^2\Phi(R)[u, w]\bigr)
    + D^2 V_{\mathrm{nn}}(R)[u, w].$$ -/
theorem iteratedFDeriv_two_bornOppenheimerEnergy_apply {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : V → ℝ} {Φ : Config → V} {Vnn : Config → ℝ} {R : Config}
    (hE : ContDiffAt ℝ 2 E (Φ R)) (hΦ : ContDiffAt ℝ 2 Φ R) (hVnn : ContDiffAt ℝ 2 Vnn R)
    (u w : Config) :
    iteratedFDeriv ℝ 2 (bornOppenheimerEnergy E Φ Vnn) R ![u, w] =
      responseOperator E (Φ R) (fderiv ℝ Φ R u) (fderiv ℝ Φ R w) +
        fderiv ℝ E (Φ R) (iteratedFDeriv ℝ 2 Φ R ![u, w]) +
        iteratedFDeriv ℝ 2 Vnn R ![u, w] := by
  have hTwoNe : (2 : ℕ∞ω) ≠ 0 := by norm_num
  have hEvE : ∀ᶠ v in 𝓝 (Φ R), DifferentiableAt ℝ E v :=
    (hE.eventually (by norm_num)).mono fun _ hv ↦ hv.differentiableAt hTwoNe
  have hEvΦ : ∀ᶠ Q in 𝓝 R, DifferentiableAt ℝ Φ Q :=
    (hΦ.eventually (by norm_num)).mono fun _ hQ ↦ hQ.differentiableAt hTwoNe
  have hEvVnn : ∀ᶠ Q in 𝓝 R, DifferentiableAt ℝ Vnn Q :=
    (hVnn.eventually (by norm_num)).mono fun _ hQ ↦ hQ.differentiableAt hTwoNe
  have hEvFDeriv : fderiv ℝ (bornOppenheimerEnergy E Φ Vnn) =ᶠ[𝓝 R]
      fun Q ↦ (fderiv ℝ E (Φ Q)).comp (fderiv ℝ Φ Q) + fderiv ℝ Vnn Q := by
    filter_upwards [hΦ.continuousAt.eventually hEvE, hEvΦ, hEvVnn] with Q hEQ hΦQ hVnnQ
    exact fderiv_bornOppenheimerEnergy hEQ hΦQ hVnnQ
  have hc : HasFDerivAt (fun Q ↦ fderiv ℝ E (Φ Q))
      ((responseOperator E (Φ R)).comp (fderiv ℝ Φ R)) R := by
    have hGradDiff : DifferentiableAt ℝ (fderiv ℝ E) (Φ R) :=
      (hE.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact hGradDiff.hasFDerivAt.comp R (hΦ.differentiableAt hTwoNe).hasFDerivAt
  have hd : HasFDerivAt (fun Q ↦ fderiv ℝ Φ Q) (fderiv ℝ (fderiv ℝ Φ) R) R :=
    ((hΦ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hVnn2 : HasFDerivAt (fun Q ↦ fderiv ℝ Vnn Q) (fderiv ℝ (fderiv ℝ Vnn) R) R :=
    ((hVnn.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hSum : HasFDerivAt (fun Q ↦ (fderiv ℝ E (Φ Q)).comp (fderiv ℝ Φ Q) + fderiv ℝ Vnn Q)
      (((compL ℝ Config V ℝ (fderiv ℝ E (Φ R))).comp (fderiv ℝ (fderiv ℝ Φ) R) +
        ((compL ℝ Config V ℝ).flip (fderiv ℝ Φ R)).comp
          ((responseOperator E (Φ R)).comp (fderiv ℝ Φ R))) +
        fderiv ℝ (fderiv ℝ Vnn) R) R :=
    (hc.clm_comp hd).add hVnn2
  rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hEvFDeriv.fderiv_eq, hSum.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, compL_apply,
    ContinuousLinearMap.flip_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Density response chain rule (`eq:density_chain`):
$$\frac{\partial \rho_R(\mathbf{r})}{\partial R_{J,\beta}}
  = \int \chi_R(\mathbf{r}, \mathbf{r}')\,
    \frac{\partial v_R(\mathbf{r}')}{\partial R_{J,\beta}}\,d\mu'(\mathbf{r}').$$ -/
theorem fderiv_pullback_density_eq {M : ℕ} {V Ω Ω' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Ω']
    {μ' : Measure Ω'} {Φ : NuclearConfig M → V} {ρ : V → Ω → ℝ}
    {χ : V → Ω → Ω' → ℝ} {eval : Ω' → V →L[ℝ] ℝ} {R : NuclearConfig M} {r : Ω}
    (hρ : DifferentiableAt ℝ (fun u ↦ ρ u r) (Φ R)) (hΦ : DifferentiableAt ℝ Φ R)
    (hChi : ∀ w : V,
      fderiv ℝ (fun u ↦ ρ u r) (Φ R) w = ∫ r', pullbackObservable Φ χ R r r' * eval r' w ∂μ')
    (J : Fin M) (β : Fin 3) :
    fderiv ℝ (fun Q ↦ pullbackObservable Φ ρ Q r) R (nuclearBasisVec J β) =
      ∫ r', pullbackObservable Φ χ R r r' *
        fderiv ℝ (fun Q ↦ eval r' (Φ Q)) R (nuclearBasisVec J β) ∂μ' := by
  change fderiv ℝ (pullbackObservable Φ (fun u ↦ ρ u r)) R (nuclearBasisVec J β) = _
  rw [fderiv_pullbackObservable hρ hΦ, ContinuousLinearMap.comp_apply, hChi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r' ↦ ?_)
  dsimp only
  rw [fderiv_pointEval_pullback eval hΦ r' (nuclearBasisVec J β)]

/-- Pointwise spatial evaluation of $D^2\Phi(R)[u, w]$ equals the second directional derivative
of $Q \mapsto v_Q(\mathbf{r})$. -/
theorem iteratedFDeriv_two_pointEval_pullback {Config V Ω : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (eval : Ω → V →L[ℝ] ℝ) {Φ : Config → V} {R : Config}
    (hΦ : ContDiffAt ℝ 2 Φ R) (r : Ω) (u w : Config) :
    eval r (iteratedFDeriv ℝ 2 Φ R ![u, w]) =
      iteratedFDeriv ℝ 2 (fun Q ↦ eval r (Φ Q)) R ![u, w] := by
  change eval r (iteratedFDeriv ℝ 2 Φ R ![u, w]) =
    iteratedFDeriv ℝ 2 ((eval r) ∘ Φ) R ![u, w]
  rw [(eval r).iteratedFDeriv_comp_left hΦ le_rfl]
  rfl

/-- Intermediate nuclear Hessian identity (`eq:hessian_step1`) obtained by differentiating
Eq. `(16)` once more before substituting the density–density response kernel $\chi_R$:
$$\frac{\partial^2 E_{\mathrm{BO}}(R)}{\partial R_{I,\alpha}\,\partial R_{J,\beta}}
  = \int \frac{\partial \rho_R(\mathbf{r})}{\partial R_{J,\beta}}\,
      \frac{\partial v_R(\mathbf{r})}{\partial R_{I,\alpha}}\,d\mu(\mathbf{r})
    + \int \rho_R(\mathbf{r})\,
      \frac{\partial^2 v_R(\mathbf{r})}{\partial R_{I,\alpha}\,\partial R_{J,\beta}}
      \,d\mu(\mathbf{r})
    + \frac{\partial^2 V_{\mathrm{nn}}(R)}{\partial R_{I,\alpha}\,\partial R_{J,\beta}}.$$ -/
theorem nuclearHessian_bornOppenheimerEnergy_step1 {M : ℕ} {V Ω : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Ω]
    {μ : Measure Ω} {E : V → ℝ} {Φ : NuclearConfig M → V} {Vnn : NuclearConfig M → ℝ}
    {ρ : V → Ω → ℝ} {eval : Ω → V →L[ℝ] ℝ} {R : NuclearConfig M}
    (hE : ContDiffAt ℝ 2 E (Φ R)) (hΦ : ContDiffAt ℝ 2 Φ R) (hVnn : ContDiffAt ℝ 2 Vnn R)
    (hDensity : ∀ w : V, fderiv ℝ E (Φ R) w = ∫ r, pullbackObservable Φ ρ R r * eval r w ∂μ)
    (I J : Fin M) (α β : Fin 3)
    (hGradDensity : ∀ w : V,
      fderiv ℝ (fun Q ↦ fderiv ℝ E (Φ Q)) R (nuclearBasisVec J β) w =
        ∫ r, fderiv ℝ (fun Q ↦ pullbackObservable Φ ρ Q r) R (nuclearBasisVec J β) *
          eval r w ∂μ) :
    nuclearHessian (bornOppenheimerEnergy E Φ Vnn) R I J α β =
      (∫ r, fderiv ℝ (fun Q ↦ pullbackObservable Φ ρ Q r) R (nuclearBasisVec J β) *
        fderiv ℝ (fun Q ↦ eval r (Φ Q)) R (nuclearBasisVec I α) ∂μ) +
      (∫ r, pullbackObservable Φ ρ R r *
        iteratedFDeriv ℝ 2 (fun Q ↦ eval r (Φ Q)) R
          ![nuclearBasisVec I α, nuclearBasisVec J β] ∂μ) +
      nuclearHessian Vnn R I J α β := by
  have hΦDiff : DifferentiableAt ℝ Φ R := hΦ.differentiableAt (by norm_num)
  rw [nuclearHessian_def, iteratedFDeriv_two_bornOppenheimerEnergy_apply hE hΦ hVnn,
    responseOperator_symm hE, ← fderiv_pullback_grad_eq hE hΦDiff, hGradDensity, hDensity,
    nuclearHessian_def]
  congr 1
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [fderiv_pointEval_pullback eval hΦDiff r (nuclearBasisVec I α)]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [iteratedFDeriv_two_pointEval_pullback eval hΦ r]

/-- Operator form of the nuclear Hessian decomposition (`eq:hessian_final`):
$$H_{(I,\alpha),(J,\beta)}(R)
  = \chi_{\Phi(R)}\!\left(\frac{\partial v_R}{\partial R_{I,\alpha}},
      \frac{\partial v_R}{\partial R_{J,\beta}}\right)
    + \left\langle \frac{\delta E[v_R]}{\delta v},
      \frac{\partial^2 v_R}{\partial R_{I,\alpha}\,\partial R_{J,\beta}}\right\rangle
    + H^{\mathrm{nn}}_{(I,\alpha),(J,\beta)}(R).$$ -/
theorem nuclearHessian_bornOppenheimerEnergy_eq_operator {M : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : V → ℝ} {Φ : NuclearConfig M → V} {Vnn : NuclearConfig M → ℝ} {R : NuclearConfig M}
    (hE : ContDiffAt ℝ 2 E (Φ R)) (hΦ : ContDiffAt ℝ 2 Φ R) (hVnn : ContDiffAt ℝ 2 Vnn R)
    (I J : Fin M) (α β : Fin 3) :
    nuclearHessian (bornOppenheimerEnergy E Φ Vnn) R I J α β =
      responseOperator E (Φ R) (fderiv ℝ Φ R (nuclearBasisVec I α))
        (fderiv ℝ Φ R (nuclearBasisVec J β)) +
      fderiv ℝ E (Φ R) (iteratedFDeriv ℝ 2 Φ R ![nuclearBasisVec I α, nuclearBasisVec J β]) +
      nuclearHessian Vnn R I J α β :=
  iteratedFDeriv_two_bornOppenheimerEnergy_apply hE hΦ hVnn
    (nuclearBasisVec I α) (nuclearBasisVec J β)

/-- Double-integral kernel form of the nuclear Hessian decomposition (`eq:hessian_final`),
obtained by substituting the density response chain rule (`eq:density_chain`) into
Eq. `(19)` (`eq:hessian_step1`):
$$\frac{\partial^2 E_{\mathrm{BO}}(R)}{\partial R_{I,\alpha}\,\partial R_{J,\beta}}
  = \iint \chi_R(\mathbf{r}, \mathbf{r}')\,
      \frac{\partial v_R(\mathbf{r})}{\partial R_{I,\alpha}}\,
      \frac{\partial v_R(\mathbf{r}')}{\partial R_{J,\beta}}\,d\mu'(\mathbf{r}')\,d\mu(\mathbf{r})
    + \int \rho_R(\mathbf{r})\,
      \frac{\partial^2 v_R(\mathbf{r})}{\partial R_{I,\alpha}\,\partial R_{J,\beta}}
      \,d\mu(\mathbf{r})
    + \frac{\partial^2 V_{\mathrm{nn}}(R)}{\partial R_{I,\alpha}\,\partial R_{J,\beta}}.$$ -/
theorem nuclearHessian_bornOppenheimerEnergy_eq_integral {M : ℕ} {V Ω : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Ω]
    {μ μ' : Measure Ω} {E : V → ℝ} {Φ : NuclearConfig M → V} {Vnn : NuclearConfig M → ℝ}
    {ρ : V → Ω → ℝ} {χ : V → Ω → Ω → ℝ} {eval : Ω → V →L[ℝ] ℝ} {R : NuclearConfig M}
    (hE : ContDiffAt ℝ 2 E (Φ R)) (hΦ : ContDiffAt ℝ 2 Φ R) (hVnn : ContDiffAt ℝ 2 Vnn R)
    (hDensity : ∀ w : V, fderiv ℝ E (Φ R) w = ∫ r, pullbackObservable Φ ρ R r * eval r w ∂μ)
    (hρ : ∀ r : Ω, DifferentiableAt ℝ (fun u ↦ ρ u r) (Φ R))
    (hChi : ∀ (r : Ω) (w : V),
      fderiv ℝ (fun u ↦ ρ u r) (Φ R) w = ∫ r', pullbackObservable Φ χ R r r' * eval r' w ∂μ')
    (I J : Fin M) (α β : Fin 3)
    (hGradDensity : ∀ w : V,
      fderiv ℝ (fun Q ↦ fderiv ℝ E (Φ Q)) R (nuclearBasisVec J β) w =
        ∫ r, fderiv ℝ (fun Q ↦ pullbackObservable Φ ρ Q r) R (nuclearBasisVec J β) *
          eval r w ∂μ) :
    nuclearHessian (bornOppenheimerEnergy E Φ Vnn) R I J α β =
      (∫ r, ∫ r', pullbackObservable Φ χ R r r' *
        fderiv ℝ (fun Q ↦ eval r (Φ Q)) R (nuclearBasisVec I α) *
        fderiv ℝ (fun Q ↦ eval r' (Φ Q)) R (nuclearBasisVec J β) ∂μ' ∂μ) +
      (∫ r, pullbackObservable Φ ρ R r *
        iteratedFDeriv ℝ 2 (fun Q ↦ eval r (Φ Q)) R
          ![nuclearBasisVec I α, nuclearBasisVec J β] ∂μ) +
      nuclearHessian Vnn R I J α β := by
  have hΦDiff : DifferentiableAt ℝ Φ R := hΦ.differentiableAt (by norm_num)
  rw [nuclearHessian_bornOppenheimerEnergy_step1 hE hΦ hVnn hDensity I J α β hGradDensity]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [fderiv_pullback_density_eq (hρ r) hΦDiff (hChi r) J β, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r' ↦ ?_)
  dsimp only
  ring

/-! ### Higher-order derivative hierarchy and jet invariance (Section 7) -/

/-- Higher-order potential-space response tensor $\delta^k E[v] / \delta v^k$ (`main.tex:379`),
realized as the $k$-th multilinear Fréchet derivative `iteratedFDeriv ℝ k E v`. -/
@[expose] noncomputable def higherResponseTensor {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (k : ℕ) (E : V → ℝ) (v : V) : V [×k]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ k E v

/-- Unfolding lemma for `higherResponseTensor`. -/
theorem higherResponseTensor_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (E : V → ℝ) (v : V) :
    higherResponseTensor k E v = iteratedFDeriv ℝ k E v :=
  rfl

/-- Level $k = 1$ of the potential-space derivative hierarchy recovers the first Fréchet
derivative $DE(v)$ (`eq:duality_differential_pair`). -/
theorem higherResponseTensor_one_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : V → ℝ) (v w : V) :
    higherResponseTensor 1 E v ![w] = fderiv ℝ E v w := by
  simp [higherResponseTensor_def, iteratedFDeriv_one_apply]

/-- Level $k = 2$ of the potential-space derivative hierarchy recovers the density–density
response operator $\chi_v$ (`eq:chi`). -/
theorem higherResponseTensor_two_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : V → ℝ) (v w₁ w₂ : V) :
    higherResponseTensor 2 E v ![w₁, w₂] = responseOperator E v w₁ w₂ :=
  (responseOperator_apply_eq_iteratedFDeriv E v w₁ w₂).symm

/-- Regularity transfer along the pullback $E_{\mathrm{BO}} = \Phi^* E + V_{\mathrm{nn}}$:
if $E$ is $C^n$ at $\Phi(R)$ and $\Phi, V_{\mathrm{nn}}$ are $C^n$ at $R$, then
$E_{\mathrm{BO}}$ is $C^n$ at $R$ (`main.tex:379-384`). -/
theorem contDiffAt_bornOppenheimerEnergy {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : WithTop ℕ∞} {E : V → ℝ} {Φ : Config → V} {Vnn : Config → ℝ} {R : Config}
    (hE : ContDiffAt ℝ n E (Φ R)) (hΦ : ContDiffAt ℝ n Φ R) (hVnn : ContDiffAt ℝ n Vnn R) :
    ContDiffAt ℝ n (bornOppenheimerEnergy E Φ Vnn) R :=
  (hE.comp R hΦ).add hVnn

/-- Decomposition of the $k$-th nuclear derivative tensor of $E_{\mathrm{BO}}$ into the pullback
contribution $D^k(\Phi^* E)(R)$ and the explicit nuclear–nuclear repulsion term
$D^k V_{\mathrm{nn}}(R)$ (`main.tex:380-384`, Eq. `(22)`). -/
theorem iteratedFDeriv_bornOppenheimerEnergy_eq {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : WithTop ℕ∞} {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n)
    {E : V → ℝ} {Φ : Config → V} {Vnn : Config → ℝ} {R : Config}
    (hE : ContDiffAt ℝ n E (Φ R)) (hΦ : ContDiffAt ℝ n Φ R) (hVnn : ContDiffAt ℝ n Vnn R) :
    iteratedFDeriv ℝ k (bornOppenheimerEnergy E Φ Vnn) R =
      iteratedFDeriv ℝ k (pullbackObservable Φ E) R + iteratedFDeriv ℝ k Vnn R :=
  iteratedFDeriv_add_apply ((hE.comp R hΦ).of_le hk) (hVnn.of_le hk)

/-- Faà di Bruno expansion of the $k$-th derivative of $\Phi^* E = E \circ \Phi$ in terms of the
formal Taylor series of $E$ at $\Phi(R)$ and $\Phi$ at $R$ (`main.tex:383-389`). -/
theorem iteratedFDeriv_pullbackObservable_eq_taylorComp {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : WithTop ℕ∞} {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n)
    {E : V → ℝ} {Φ : Config → V} {R : Config}
    (hE : ContDiffAt ℝ n E (Φ R)) (hΦ : ContDiffAt ℝ n Φ R) :
    iteratedFDeriv ℝ k (pullbackObservable Φ E) R =
      (ftaylorSeries ℝ E (Φ R)).taylorComp (ftaylorSeries ℝ Φ R) k :=
  iteratedFDeriv_comp hE hΦ hk

private lemma orderedFinpartition_length_pos {k : ℕ} (hk : 1 ≤ k) (c : OrderedFinpartition k) :
    1 ≤ c.length := by
  obtain ⟨m, _⟩ := c.cover ⟨0, hk⟩
  have hm := m.isLt
  omega

/-- Two-ingredient derivative-tower invariance (`main.tex:385-390`): for every order $k \ge 1$,
the $k$-th derivative tensor $D^k(\Phi^* E)(R)$ is completely determined by
1. the potential-space response tower $\{ \delta^m E[v_R] / \delta v^m \}_{1 \le m \le k}$, and
2. the higher-order geometry $\{ D^m \Phi(R) \}_{1 \le m \le k}$ of $\Phi : R \mapsto v_R$. -/
theorem iteratedFDeriv_pullbackObservable_congr_of_jet_eq {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : WithTop ℕ∞} {k : ℕ} (hk1 : 1 ≤ k) (hk : (k : WithTop ℕ∞) ≤ n)
    {E₁ E₂ : V → ℝ} {Φ₁ Φ₂ : Config → V} {R : Config}
    (hE₁ : ContDiffAt ℝ n E₁ (Φ₁ R)) (hE₂ : ContDiffAt ℝ n E₂ (Φ₂ R))
    (hΦ₁ : ContDiffAt ℝ n Φ₁ R) (hΦ₂ : ContDiffAt ℝ n Φ₂ R)
    (hResp : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      higherResponseTensor m E₁ (Φ₁ R) = higherResponseTensor m E₂ (Φ₂ R))
    (hGeom : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      iteratedFDeriv ℝ m Φ₁ R = iteratedFDeriv ℝ m Φ₂ R) :
    iteratedFDeriv ℝ k (pullbackObservable Φ₁ E₁) R =
      iteratedFDeriv ℝ k (pullbackObservable Φ₂ E₂) R := by
  rw [iteratedFDeriv_pullbackObservable_eq_taylorComp hk hE₁ hΦ₁,
    iteratedFDeriv_pullbackObservable_eq_taylorComp hk hE₂ hΦ₂]
  simp only [FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.compAlongOrderedFinpartition]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hLen1 : 1 ≤ c.length := orderedFinpartition_length_pos hk1 c
  have hLenK : c.length ≤ k := c.length_le
  have hq : ftaylorSeries ℝ E₁ (Φ₁ R) c.length = ftaylorSeries ℝ E₂ (Φ₂ R) c.length :=
    hResp c.length hLen1 hLenK
  have hSeries1 : ftaylorSeries ℝ Φ₁ R = fun j ↦ iteratedFDeriv ℝ j Φ₁ R := rfl
  have hSeries2 : ftaylorSeries ℝ Φ₂ R = fun j ↦ iteratedFDeriv ℝ j Φ₂ R := rfl
  rw [hSeries1, hSeries2]
  have hp : (fun m : Fin c.length ↦ iteratedFDeriv ℝ (c.partSize m) Φ₁ R) =
      (fun m : Fin c.length ↦ iteratedFDeriv ℝ (c.partSize m) Φ₂ R) := by
    funext m
    exact hGeom (c.partSize m) (c.partSize_pos m) (c.partSize_le m)
  rw [hq, hp]

/-- Combined jet-invariance for the $k$-th derivative tensor of the full Born–Oppenheimer energy
surface $E_{\mathrm{BO}} = \Phi^* E + V_{\mathrm{nn}}$ at order $k \ge 1$. -/
theorem iteratedFDeriv_bornOppenheimerEnergy_congr_of_jet_eq {Config V : Type*}
    [NormedAddCommGroup Config] [NormedSpace ℝ Config]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : WithTop ℕ∞} {k : ℕ} (hk1 : 1 ≤ k) (hk : (k : WithTop ℕ∞) ≤ n)
    {E₁ E₂ : V → ℝ} {Φ₁ Φ₂ : Config → V} {Vnn₁ Vnn₂ : Config → ℝ} {R : Config}
    (hE₁ : ContDiffAt ℝ n E₁ (Φ₁ R)) (hE₂ : ContDiffAt ℝ n E₂ (Φ₂ R))
    (hΦ₁ : ContDiffAt ℝ n Φ₁ R) (hΦ₂ : ContDiffAt ℝ n Φ₂ R)
    (hVnn₁ : ContDiffAt ℝ n Vnn₁ R) (hVnn₂ : ContDiffAt ℝ n Vnn₂ R)
    (hResp : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      higherResponseTensor m E₁ (Φ₁ R) = higherResponseTensor m E₂ (Φ₂ R))
    (hGeom : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      iteratedFDeriv ℝ m Φ₁ R = iteratedFDeriv ℝ m Φ₂ R)
    (hRep : iteratedFDeriv ℝ k Vnn₁ R = iteratedFDeriv ℝ k Vnn₂ R) :
    iteratedFDeriv ℝ k (bornOppenheimerEnergy E₁ Φ₁ Vnn₁) R =
      iteratedFDeriv ℝ k (bornOppenheimerEnergy E₂ Φ₂ Vnn₂) R := by
  rw [iteratedFDeriv_bornOppenheimerEnergy_eq hk hE₁ hΦ₁ hVnn₁,
    iteratedFDeriv_bornOppenheimerEnergy_eq hk hE₂ hΦ₂ hVnn₂,
    iteratedFDeriv_pullbackObservable_congr_of_jet_eq hk1 hk hE₁ hE₂ hΦ₁ hΦ₂ hResp hGeom, hRep]

end Papers.arxiv_2604_25215
