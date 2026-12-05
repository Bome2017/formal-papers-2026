module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Vedral, Dmitri Kuzmin, "Cell-vertex
   WENO schemes with shock-capturing quadrature for high-order finite element discretizations of
   hyperbolic problems", arXiv:2601.16911, https://arxiv.org/abs/2601.16911. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16911.CellVertexWENO
public import Papers.arxiv_2601_16911.StabilizedGalerkin

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shock-Capturing WENO Quadrature and End-to-End CV-WENO-SC Properties

Formalization in Lean with standard Lean axioms of Section 4 (`\label{sec:sc-quad}`,
lines 359–433) and the CV-WENO-SC coupling of Joshua Vedral and Dmitri Kuzmin, *Cell-vertex WENO
schemes with shock-capturing quadrature for high-order finite element discretizations of hyperbolic
problems* (`arXiv:2601.16911v1`):

1. **Elementwise dissipation rates $D_e^{\text{DG}}$ and $D_e^{\text{CG}}$** (Eqs. (29)–(30)):
   `dgDissipationRate` and `cgDissipationRate`, with equivalence to
   `blendedStabElem K_e ν_e γ_e P_h u_h u_h` in the DG and CG settings.
2. **Quadrature dissipation rate $D_e^{\text{orig}}$ and quadrature stabilization forms**
   (Eq. (31)): `dgQuadDensity`, `cgQuadDensity`, `origQuadDissipation`, `dgQuadStabElem`, and
   `cgQuadStabElem`, with exactness bridges to $D_e^{\text{DG}}$ and $D_e^{\text{CG}}$.
3. **Shock-capturing WENO quadrature scaling factors $\tilde{\alpha}_q, \alpha_q$**
   (Eqs. (32)–(36)): `scQuadPrelimWeight`, `scQuadScalingFactor`, `scaledQuadDissipation`,
   `dgScaledQuadStabElem`, and `cgScaledQuadStabElem`, with exact dissipation preservation
   (`scaledQuadDissipation_eq_origQuadDissipation`), discrete conservation on constants and nodal
   partitions of unity (`dgScaledQuadStabElem_const_right`, `cgScaledQuadStabElem_const_right`),
   nonnegativity, strict monotonicity in $\|u_h\|_{\mathbf{x}_q}$, and constant-shift invariance.
4. **Cutoff activation rule** (lines 413 and 443): `scQuadIsActive`, `scQuadActiveFactor`, and
   `activeQuadDissipation`, preserving $D_e^{\text{orig}}$ unconditionally across active and
   inactive regimes.
5. **Linear finite element ($p = 1$) invariance and Remark 6 discrepancy** (lines 415–425):
   `scQuadPrelimWeight_one_affine` ($\tilde{\alpha}_q = h_e^{d/2} / |K_e|^{1/2}$),
   `scQuadScalingFactor_one_affine_eq_one` ($\alpha_q = 1$, confirming no redistribution for
   $p = 1$), and the concrete interval witness
   `scQuadPrelimWeight_one_halfInterval_erratum_witness` showing $\tilde{\alpha}_q = 1 \ne 2 =
   1/|K_e|$ on $K_e = [0, 1/2]$.
6. **End-to-end CV-WENO-SC non-vacuity** (`cvWenoSc_end_to_end_nonvacuity`): concrete two-stage
   cell-vertex reconstruction coupled with shock-capturing quadrature on a quadratic ($p = 2$)
   state, exhibiting strictly nonuniform scaling factors ($\alpha_0 < \alpha_1$), exact dissipation
   preservation, and discrete conservation.

## Main declarations

* Dissipation rates: `Papers.arxiv_2601_16911.dgDissipationRate`,
  `Papers.arxiv_2601_16911.cgDissipationRate`,
  `Papers.arxiv_2601_16911.blendedStabElem_self_dg_eq_dgDissipationRate`,
  `Papers.arxiv_2601_16911.blendedStabElem_self_eq_cgDissipationRate`.
* Quadrature dissipation & operators: `Papers.arxiv_2601_16911.dgQuadDensity`,
  `Papers.arxiv_2601_16911.cgQuadDensity`, `Papers.arxiv_2601_16911.origQuadDissipation`,
  `Papers.arxiv_2601_16911.dgQuadStabElem`, `Papers.arxiv_2601_16911.cgQuadStabElem`.
* WENO quadrature scaling: `Papers.arxiv_2601_16911.scQuadPrelimWeight`,
  `Papers.arxiv_2601_16911.scQuadScalingFactor`,
  `Papers.arxiv_2601_16911.scaledQuadDissipation`,
  `Papers.arxiv_2601_16911.dgScaledQuadStabElem`,
  `Papers.arxiv_2601_16911.cgScaledQuadStabElem`,
  `Papers.arxiv_2601_16911.scaledQuadDissipation_eq_origQuadDissipation`,
  `Papers.arxiv_2601_16911.dgScaledQuadStabElem_const_right`,
  `Papers.arxiv_2601_16911.cgScaledQuadStabElem_const_right`,
  `Papers.arxiv_2601_16911.scQuadScalingFactor_le_iff_pointwiseSeminorm_le`.
* Activation & $p = 1$ / Erratum 2: `Papers.arxiv_2601_16911.scQuadIsActive`,
  `Papers.arxiv_2601_16911.activeQuadDissipation_eq_origQuadDissipation`,
  `Papers.arxiv_2601_16911.scQuadPrelimWeight_one_affine`,
  `Papers.arxiv_2601_16911.scQuadScalingFactor_one_affine_eq_one`,
  `Papers.arxiv_2601_16911.scQuadPrelimWeight_one_halfInterval_erratum_witness`.
* End-to-end non-vacuity: `Papers.arxiv_2601_16911.cvWenoSc_end_to_end_nonvacuity`.

## Source correspondence

* `cell_vertex_weno_arxiv.tex`:
  Eqs. (29)–(36), Remark 6 (lines 366–425), and Section 5 parameter $C_{\gamma_e} = 0.9$
  (line 443).

## Formalization Notes

* In `arXiv:2601.16911v1`, Section 4, Remark 6 (line 417), for $p = 1$ linear elements the
  preliminary weights Eq. (34) are indeed equal across all quadrature points, namely
  $\tilde{\alpha}_q = h_e^{d/2} / |K_e|^{1/2}$ (`scQuadPrelimWeight_one_affine`), so
  $\alpha_q = 1$ (`scQuadScalingFactor_one_affine_eq_one`), rather than $\tilde{\alpha}_q = 1/|K_e|$
  when $h_e^d |K_e| \ne 1$ (`scQuadPrelimWeight_one_halfInterval_erratum_witness`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_16911

open MeasureTheory

/-! ### 1. Elementwise Dissipation Rates $D_e^{\text{DG}}$ and $D_e^{\text{CG}}$ -/

section DissipationRates

variable {d : ℕ}

/-- Elementwise dissipation rate in the discontinuous Galerkin (DG) setting,
$D_e^{\text{DG}} = (1 - \gamma_e)\nu_e \int_{K_e} |\nabla u_h|^2 \, \mathrm{d}\mathbf{x}$
(Eq. (29) of `arXiv:2601.16911v1`). -/
noncomputable def dgDissipationRate (K_e : Set (ESpace d)) (ν_e γ_e : ℝ)
    (u_h : ESpace d → ℝ) : ℝ :=
  (1 - γ_e) * ν_e * ∫ x in K_e, ‖euclidGrad u_h x‖ ^ 2

theorem dgDissipationRate_def (K_e : Set (ESpace d)) (ν_e γ_e : ℝ) (u_h : ESpace d → ℝ) :
    dgDissipationRate K_e ν_e γ_e u_h =
      (1 - γ_e) * ν_e * ∫ x in K_e, ‖euclidGrad u_h x‖ ^ 2 := rfl

/-- Expanded form $D_e^{\text{DG}} =
\nu_e \int_{K_e} (|\nabla u_h|^2 - \gamma_e |\nabla u_h|^2) \, \mathrm{d}\mathbf{x}$
(second equality of Eq. (29)). -/
theorem dgDissipationRate_eq_sub (K_e : Set (ESpace d)) (ν_e γ_e : ℝ) {u_h : ESpace d → ℝ}
    (hint : IntegrableOn (fun x ↦ ‖euclidGrad u_h x‖ ^ 2) K_e volume) :
    dgDissipationRate K_e ν_e γ_e u_h =
      ν_e * ∫ x in K_e, (‖euclidGrad u_h x‖ ^ 2 - γ_e * ‖euclidGrad u_h x‖ ^ 2) := by
  rw [dgDissipationRate_def, integral_sub hint (hint.const_mul γ_e), integral_const_mul]
  ring

/-- Nonnegativity of $D_e^{\text{DG}}$ when $0 \le \nu_e$ and $\gamma_e \le 1$. -/
theorem dgDissipationRate_nonneg (K_e : Set (ESpace d)) {ν_e γ_e : ℝ} (hν : 0 ≤ ν_e)
    (hγ : γ_e ≤ 1) (u_h : ESpace d → ℝ) :
    0 ≤ dgDissipationRate K_e ν_e γ_e u_h := by
  rw [dgDissipationRate_def]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ) hν) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- In the DG setting ($P_h \nabla u_h = \nabla u_h$ on $K_e$), the blended stabilization
dissipation $s_h^e(u_h, u_h)$ equals $D_e^{\text{DG}}$. -/
theorem blendedStabElem_self_dg_eq_dgDissipationRate {K_e : Set (ESpace d)}
    (hK : MeasurableSet K_e) (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) {u_h : ESpace d → ℝ}
    (hproj : ∀ x ∈ K_e, P_h (euclidGrad u_h) x = euclidGrad u_h x) :
    blendedStabElem K_e ν_e γ_e P_h u_h u_h = dgDissipationRate K_e ν_e γ_e u_h := by
  rw [blendedStabElem_dg_eq hK ν_e γ_e P_h hproj u_h, lowOrderStabElem_self_eq,
    dgDissipationRate_def]
  ring

/-- Elementwise dissipation rate in the continuous Galerkin (CG) setting,
$D_e^{\text{CG}} =
\nu_e \int_{K_e} (|\nabla u_h|^2 - \gamma_e \nabla u_h \cdot P_h \nabla u_h) \,
\mathrm{d}\mathbf{x}$ (Eq. (30) of `arXiv:2601.16911v1`). -/
noncomputable def cgDissipationRate (K_e : Set (ESpace d)) (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u_h : ESpace d → ℝ) : ℝ :=
  ν_e * ∫ x in K_e,
    (‖euclidGrad u_h x‖ ^ 2 - γ_e * inner ℝ (euclidGrad u_h x) (P_h (euclidGrad u_h) x))

theorem cgDissipationRate_def (K_e : Set (ESpace d)) (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) (u_h : ESpace d → ℝ) :
    cgDissipationRate K_e ν_e γ_e P_h u_h =
      ν_e * ∫ x in K_e,
        (‖euclidGrad u_h x‖ ^ 2 - γ_e * inner ℝ (euclidGrad u_h x) (P_h (euclidGrad u_h) x)) :=
  rfl

/-- In the CG setting, the blended stabilization dissipation $s_h^e(u_h, u_h)$ equals
$D_e^{\text{CG}}$ (Eq. (30)). -/
theorem blendedStabElem_self_eq_cgDissipationRate {K_e : Set (ESpace d)} (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d)) {u_h : ESpace d → ℝ}
    (hint_grad : IntegrableOn (fun x ↦ inner ℝ (euclidGrad u_h x) (euclidGrad u_h x)) K_e volume)
    (hint_proj : IntegrableOn
      (fun x ↦ inner ℝ (euclidGrad u_h x) (P_h (euclidGrad u_h) x)) K_e volume) :
    blendedStabElem K_e ν_e γ_e P_h u_h u_h = cgDissipationRate K_e ν_e γ_e P_h u_h := by
  rw [blendedStabElem_eq_simplified ν_e γ_e P_h hint_grad hint_proj, cgDissipationRate_def]
  congr 2; ext x
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]

end DissipationRates

/-! ### 2. Quadrature Dissipation Rate $D_e^{\text{orig}}$ and Quadrature Operators -/

section QuadratureDissipation

variable {d N_q : ℕ}

/-- Pointwise DG quadrature integrand $f_q = (1 - \gamma_e) |\nabla u_h(\mathbf{x}_q)|^2$
(Eq. (31) of `arXiv:2601.16911v1`). -/
noncomputable def dgQuadDensity (γ_e : ℝ) (u_h : ESpace d → ℝ) (x_q : ESpace d) : ℝ :=
  (1 - γ_e) * ‖euclidGrad u_h x_q‖ ^ 2

theorem dgQuadDensity_def (γ_e : ℝ) (u_h : ESpace d → ℝ) (x_q : ESpace d) :
    dgQuadDensity γ_e u_h x_q = (1 - γ_e) * ‖euclidGrad u_h x_q‖ ^ 2 := rfl

theorem dgQuadDensity_nonneg {γ_e : ℝ} (hγ : γ_e ≤ 1) (u_h : ESpace d → ℝ) (x_q : ESpace d) :
    0 ≤ dgQuadDensity γ_e u_h x_q :=
  mul_nonneg (sub_nonneg.mpr hγ) (sq_nonneg _)

/-- Pointwise CG quadrature integrand
$f_q = |\nabla u_h(\mathbf{x}_q)|^2 - \gamma_e \nabla u_h(\mathbf{x}_q) \cdot
(P_h \nabla u_h)(\mathbf{x}_q)$ (Eq. (31) of `arXiv:2601.16911v1`). -/
noncomputable def cgQuadDensity (γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ESpace d → ℝ) (x_q : ESpace d) : ℝ :=
  ‖euclidGrad u_h x_q‖ ^ 2 - γ_e * inner ℝ (euclidGrad u_h x_q) (P_h (euclidGrad u_h) x_q)

theorem cgQuadDensity_def (γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ESpace d → ℝ) (x_q : ESpace d) :
    cgQuadDensity γ_e P_h u_h x_q =
      ‖euclidGrad u_h x_q‖ ^ 2 - γ_e * inner ℝ (euclidGrad u_h x_q) (P_h (euclidGrad u_h) x_q) :=
  rfl

/-- Unscaled elementwise quadrature dissipation rate
$D_e^{\text{orig}} = \nu_e \sum_{q=1}^{N_q} \omega_q f_q$ (Eq. (31) of `arXiv:2601.16911v1`). -/
def origQuadDissipation (ν_e : ℝ) (ω f : Fin N_q → ℝ) : ℝ :=
  ν_e * ∑ q : Fin N_q, ω q * f q

theorem origQuadDissipation_def (ν_e : ℝ) (ω f : Fin N_q → ℝ) :
    origQuadDissipation ν_e ω f = ν_e * ∑ q : Fin N_q, ω q * f q := rfl

theorem origQuadDissipation_nonneg {ν_e : ℝ} (hν : 0 ≤ ν_e) {ω f : Fin N_q → ℝ}
    (hω : ∀ q : Fin N_q, 0 ≤ ω q) (hf : ∀ q : Fin N_q, 0 ≤ f q) :
    0 ≤ origQuadDissipation ν_e ω f :=
  mul_nonneg hν (Finset.sum_nonneg fun q _ ↦ mul_nonneg (hω q) (hf q))

/-- When the quadrature rule $(\omega_q, \mathbf{x}_q)$ integrates $|\nabla u_h|^2$ exactly on
$K_e$, $D_e^{\text{orig}}$ equals $D_e^{\text{DG}}$. -/
theorem origQuadDissipation_dg_eq_dgDissipationRate (K_e : Set (ESpace d)) (ν_e γ_e : ℝ)
    (u_h : ESpace d → ℝ) (ω : Fin N_q → ℝ) (x_q : Fin N_q → ESpace d)
    (hexact : (∑ q : Fin N_q, ω q * ‖euclidGrad u_h (x_q q)‖ ^ 2) =
      ∫ x in K_e, ‖euclidGrad u_h x‖ ^ 2) :
    origQuadDissipation ν_e ω (fun q ↦ dgQuadDensity γ_e u_h (x_q q)) =
      dgDissipationRate K_e ν_e γ_e u_h := by
  have hsum : (∑ q : Fin N_q, ω q * dgQuadDensity γ_e u_h (x_q q)) =
      (1 - γ_e) * ∑ q : Fin N_q, ω q * ‖euclidGrad u_h (x_q q)‖ ^ 2 := by
    simp only [dgQuadDensity_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [origQuadDissipation_def, hsum, hexact, dgDissipationRate_def]
  ring

/-- When the quadrature rule $(\omega_q, \mathbf{x}_q)$ integrates
$|\nabla u_h|^2 - \gamma_e \nabla u_h \cdot P_h \nabla u_h$ exactly on $K_e$,
$D_e^{\text{orig}}$ equals $D_e^{\text{CG}}$. -/
theorem origQuadDissipation_cg_eq_cgDissipationRate (K_e : Set (ESpace d)) (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (u_h : ESpace d → ℝ) (ω : Fin N_q → ℝ) (x_q : Fin N_q → ESpace d)
    (hexact : (∑ q : Fin N_q, ω q * cgQuadDensity γ_e P_h u_h (x_q q)) =
      ∫ x in K_e,
        (‖euclidGrad u_h x‖ ^ 2 - γ_e * inner ℝ (euclidGrad u_h x) (P_h (euclidGrad u_h) x))) :
    origQuadDissipation ν_e ω (fun q ↦ cgQuadDensity γ_e P_h u_h (x_q q)) =
      cgDissipationRate K_e ν_e γ_e P_h u_h := by
  rw [origQuadDissipation_def, cgDissipationRate_def, hexact]

/-- Unscaled DG quadrature stabilization bilinear form
$s_h^{e,\text{quad,DG}}(u_h, v_h) =
(1 - \gamma_e)\nu_e \sum_{q=1}^{N_q} \omega_q \nabla v_h(\mathbf{x}_q) \cdot
\nabla u_h(\mathbf{x}_q)$. -/
noncomputable def dgQuadStabElem (ν_e γ_e : ℝ) (ω : Fin N_q → ℝ) (x_q : Fin N_q → ESpace d)
    (u_h v_h : ESpace d → ℝ) : ℝ :=
  (1 - γ_e) * ν_e * ∑ q : Fin N_q, ω q * inner ℝ (euclidGrad v_h (x_q q)) (euclidGrad u_h (x_q q))

/-- Unscaled CG quadrature stabilization bilinear form
$s_h^{e,\text{quad,CG}}(u_h, v_h) =
\nu_e \sum_{q=1}^{N_q} \omega_q \nabla v_h(\mathbf{x}_q) \cdot
(\nabla u_h(\mathbf{x}_q) - \gamma_e (P_h \nabla u_h)(\mathbf{x}_q))$. -/
noncomputable def cgQuadStabElem (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (ω : Fin N_q → ℝ) (x_q : Fin N_q → ESpace d) (u_h v_h : ESpace d → ℝ) : ℝ :=
  ν_e * ∑ q : Fin N_q,
    ω q * inner ℝ (euclidGrad v_h (x_q q))
      (euclidGrad u_h (x_q q) - γ_e • P_h (euclidGrad u_h) (x_q q))

theorem dgQuadStabElem_self_eq_origQuadDissipation (ν_e γ_e : ℝ) (ω : Fin N_q → ℝ)
    (x_q : Fin N_q → ESpace d) (u_h : ESpace d → ℝ) :
    dgQuadStabElem ν_e γ_e ω x_q u_h u_h =
      origQuadDissipation ν_e ω (fun q ↦ dgQuadDensity γ_e u_h (x_q q)) := by
  have hsum : (∑ q : Fin N_q, ω q * dgQuadDensity γ_e u_h (x_q q)) =
      (1 - γ_e) * ∑ q : Fin N_q, ω q * ‖euclidGrad u_h (x_q q)‖ ^ 2 := by
    simp only [dgQuadDensity_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [dgQuadStabElem, origQuadDissipation_def, hsum]
  simp only [real_inner_self_eq_norm_sq]
  ring

theorem cgQuadStabElem_self_eq_origQuadDissipation (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (ω : Fin N_q → ℝ) (x_q : Fin N_q → ESpace d) (u_h : ESpace d → ℝ) :
    cgQuadStabElem ν_e γ_e P_h ω x_q u_h u_h =
      origQuadDissipation ν_e ω (fun q ↦ cgQuadDensity γ_e P_h u_h (x_q q)) := by
  simp only [cgQuadStabElem, origQuadDissipation_def, cgQuadDensity_def, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_smul_right]

end QuadratureDissipation

/-! ### 3. Shock-Capturing WENO Quadrature Scaling Factors and Conservation -/

section ShockCapturingScaling

variable {d N_q : ℕ}

private lemma euclidGrad_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ESpace d → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (x : ESpace d) :
    euclidGrad (∑ i ∈ s, f i) x = ∑ i ∈ s, euclidGrad (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (euclidGrad_const 0) x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Differentiable ℝ (∑ i ∈ s, f i) :=
      Differentiable.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [euclidGrad_add_apply (hfa x) (hfs x), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Preliminary WENO quadrature weight
$\tilde{\alpha}_q := \|u_h\|_{\mathbf{x}_q} / \|u_h\|_e$ (Eq. (34) of `arXiv:2601.16911v1`). -/
noncomputable def scQuadPrelimWeight (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d))
    (u_h : ESpace d → ℝ) (x_q : ESpace d) : ℝ :=
  pointwiseSeminorm p h_e x_q u_h / scaledElemSeminorm p h_e K_e u_h

theorem scQuadPrelimWeight_def (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d))
    (u_h : ESpace d → ℝ) (x_q : ESpace d) :
    scQuadPrelimWeight p h_e K_e u_h x_q =
      pointwiseSeminorm p h_e x_q u_h / scaledElemSeminorm p h_e K_e u_h := rfl

theorem scQuadPrelimWeight_nonneg (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d))
    (u_h : ESpace d → ℝ) (x_q : ESpace d) :
    0 ≤ scQuadPrelimWeight p h_e K_e u_h x_q :=
  div_nonneg (pointwiseSeminorm_nonneg p h_e x_q u_h) (scaledElemSeminorm_nonneg p h_e K_e u_h)

/-- Constant-shift invariance of $\tilde{\alpha}_q$. -/
theorem scQuadPrelimWeight_add_const (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d))
    (u_h : ESpace d → ℝ) (c : ℝ) (x_q : ESpace d) :
    scQuadPrelimWeight p h_e K_e (u_h + fun _ ↦ c) x_q =
      scQuadPrelimWeight p h_e K_e u_h x_q := by
  rw [scQuadPrelimWeight_def, scQuadPrelimWeight_def, pointwiseSeminorm_add_const,
    scaledElemSeminorm_add_const]

/-- Nonlinear quadrature redistribution scaling factor
$\alpha_q := \frac{\tilde{\alpha}_q \sum_{r=1}^{N_q} \omega_r f_r}
{\sum_{r=1}^{N_q} \omega_r \tilde{\alpha}_r f_r}$ (Eq. (33) of `arXiv:2601.16911v1`). -/
noncomputable def scQuadScalingFactor (ω f α_tilde : Fin N_q → ℝ) (q : Fin N_q) : ℝ :=
  α_tilde q * (∑ r : Fin N_q, ω r * f r) / ∑ r : Fin N_q, ω r * α_tilde r * f r

theorem scQuadScalingFactor_def (ω f α_tilde : Fin N_q → ℝ) (q : Fin N_q) :
    scQuadScalingFactor ω f α_tilde q =
      α_tilde q * (∑ r : Fin N_q, ω r * f r) / ∑ r : Fin N_q, ω r * α_tilde r * f r := rfl

/-- Scaled elementwise quadrature dissipation rate
$D_e^{\text{scaled}} = \nu_e \sum_{q=1}^{N_q} \omega_q \alpha_q f_q$
(Eq. (32) of `arXiv:2601.16911v1`). -/
noncomputable def scaledQuadDissipation (ν_e : ℝ) (ω f α_tilde : Fin N_q → ℝ) : ℝ :=
  ν_e * ∑ q : Fin N_q, ω q * scQuadScalingFactor ω f α_tilde q * f q

theorem scaledQuadDissipation_def (ν_e : ℝ) (ω f α_tilde : Fin N_q → ℝ) :
    scaledQuadDissipation ν_e ω f α_tilde =
      ν_e * ∑ q : Fin N_q, ω q * scQuadScalingFactor ω f α_tilde q * f q := rfl

/-- **Exact dissipation rate preservation** (Eqs. (35)–(36) of `arXiv:2601.16911v1`):
whenever $\sum_{r=1}^{N_q} \omega_r \tilde{\alpha}_r f_r \ne 0$, replacing $\omega_q$ by
$\alpha_q \omega_q$ leaves the total element dissipation unchanged:
$D_e^{\text{scaled}} = D_e^{\text{orig}}$. -/
theorem scaledQuadDissipation_eq_origQuadDissipation (ν_e : ℝ) {ω f α_tilde : Fin N_q → ℝ}
    (hden : (∑ r : Fin N_q, ω r * α_tilde r * f r) ≠ 0) :
    scaledQuadDissipation ν_e ω f α_tilde = origQuadDissipation ν_e ω f := by
  rw [scaledQuadDissipation_def, origQuadDissipation_def]
  congr 1
  have hterm : ∀ q : Fin N_q,
      ω q * scQuadScalingFactor ω f α_tilde q * f q =
        ((∑ r : Fin N_q, ω r * f r) / ∑ r : Fin N_q, ω r * α_tilde r * f r) *
          (ω q * α_tilde q * f q) := fun q ↦ by
    rw [scQuadScalingFactor_def]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact div_mul_cancel₀ _ hden

/-- Shock-capturing quadrature-scaled DG stabilization bilinear form
$s_h^{e,\text{SC,DG}}(u_h, v_h)$ using rescaled weights $\alpha_q \omega_q$. -/
noncomputable def dgScaledQuadStabElem (ν_e γ_e : ℝ) (ω f α_tilde : Fin N_q → ℝ)
    (x_q : Fin N_q → ESpace d) (u_h v_h : ESpace d → ℝ) : ℝ :=
  dgQuadStabElem ν_e γ_e (fun q ↦ scQuadScalingFactor ω f α_tilde q * ω q) x_q u_h v_h

/-- Shock-capturing quadrature-scaled CG stabilization bilinear form
$s_h^{e,\text{SC,CG}}(u_h, v_h)$ using rescaled weights $\alpha_q \omega_q$. -/
noncomputable def cgScaledQuadStabElem (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (ω f α_tilde : Fin N_q → ℝ) (x_q : Fin N_q → ESpace d) (u_h v_h : ESpace d → ℝ) : ℝ :=
  cgQuadStabElem ν_e γ_e P_h (fun q ↦ scQuadScalingFactor ω f α_tilde q * ω q) x_q u_h v_h

/-- Testing the scaled DG quadrature operator against $u_h$ preserves $D_e^{\text{orig}}$. -/
theorem dgScaledQuadStabElem_self_eq_origQuadDissipation (ν_e γ_e : ℝ) {ω α_tilde : Fin N_q → ℝ}
    (x_q : Fin N_q → ESpace d) (u_h : ESpace d → ℝ)
    (hden : (∑ r : Fin N_q, ω r * α_tilde r * dgQuadDensity γ_e u_h (x_q r)) ≠ 0) :
    dgScaledQuadStabElem ν_e γ_e ω (fun q ↦ dgQuadDensity γ_e u_h (x_q q)) α_tilde x_q u_h u_h =
      origQuadDissipation ν_e ω (fun q ↦ dgQuadDensity γ_e u_h (x_q q)) := by
  let f : Fin N_q → ℝ := fun q ↦ dgQuadDensity γ_e u_h (x_q q)
  have h1 : dgScaledQuadStabElem ν_e γ_e ω f α_tilde x_q u_h u_h =
      scaledQuadDissipation ν_e ω f α_tilde := by
    rw [dgScaledQuadStabElem, dgQuadStabElem_self_eq_origQuadDissipation,
      origQuadDissipation_def, scaledQuadDissipation_def]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h1, scaledQuadDissipation_eq_origQuadDissipation ν_e hden]

/-- Testing the scaled CG quadrature operator against $u_h$ preserves $D_e^{\text{orig}}$. -/
theorem cgScaledQuadStabElem_self_eq_origQuadDissipation (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    {ω α_tilde : Fin N_q → ℝ} (x_q : Fin N_q → ESpace d) (u_h : ESpace d → ℝ)
    (hden : (∑ r : Fin N_q, ω r * α_tilde r * cgQuadDensity γ_e P_h u_h (x_q r)) ≠ 0) :
    cgScaledQuadStabElem ν_e γ_e P_h ω
        (fun q ↦ cgQuadDensity γ_e P_h u_h (x_q q)) α_tilde x_q u_h u_h =
      origQuadDissipation ν_e ω (fun q ↦ cgQuadDensity γ_e P_h u_h (x_q q)) := by
  let f : Fin N_q → ℝ := fun q ↦ cgQuadDensity γ_e P_h u_h (x_q q)
  have h1 : cgScaledQuadStabElem ν_e γ_e P_h ω f α_tilde x_q u_h u_h =
      scaledQuadDissipation ν_e ω f α_tilde := by
    rw [cgScaledQuadStabElem, cgQuadStabElem_self_eq_origQuadDissipation,
      origQuadDissipation_def, scaledQuadDissipation_def]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h1, scaledQuadDissipation_eq_origQuadDissipation ν_e hden]

/-- **Discrete conservation of scaled DG quadrature stabilization** (line 410 of
`arXiv:2601.16911v1`): testing against any constant function $c$ (in particular $1$) gives
$s_h^{e,\text{SC,DG}}(u_h, c) = 0$. -/
theorem dgScaledQuadStabElem_const_right (ν_e γ_e : ℝ) (ω f α_tilde : Fin N_q → ℝ)
    (x_q : Fin N_q → ESpace d) (u_h : ESpace d → ℝ) (c : ℝ) :
    dgScaledQuadStabElem ν_e γ_e ω f α_tilde x_q u_h (fun _ ↦ c) = 0 := by
  rw [dgScaledQuadStabElem, dgQuadStabElem, euclidGrad_const]
  simp

/-- **Discrete conservation of scaled CG quadrature stabilization** (line 410 of
`arXiv:2601.16911v1`): testing against any constant function $c$ (in particular $1$) gives
$s_h^{e,\text{SC,CG}}(u_h, c) = 0$. -/
theorem cgScaledQuadStabElem_const_right (ν_e γ_e : ℝ)
    (P_h : (ESpace d → ESpace d) → (ESpace d → ESpace d))
    (ω f α_tilde : Fin N_q → ℝ) (x_q : Fin N_q → ESpace d) (u_h : ESpace d → ℝ) (c : ℝ) :
    cgScaledQuadStabElem ν_e γ_e P_h ω f α_tilde x_q u_h (fun _ ↦ c) = 0 := by
  rw [cgScaledQuadStabElem, cgQuadStabElem, euclidGrad_const]
  simp

/-- Zero-sum property across any family of basis functions $(\varphi_i)_{i=1}^{N_h}$ forming a
partition of unity on $K_e$: $\sum_{i=1}^{N_h} s_h^{e,\text{SC,DG}}(u_h, \varphi_i) = 0$. -/
theorem dgScaledQuadStabElem_sum_partition_unity {N_h : ℕ} (ν_e γ_e : ℝ)
    (ω f α_tilde : Fin N_q → ℝ) (x_q : Fin N_q → ESpace d) (u_h : ESpace d → ℝ)
    (φ : Fin N_h → ESpace d → ℝ) (hφ_diff : ∀ i : Fin N_h, Differentiable ℝ (φ i))
    (hpart : (∑ i : Fin N_h, φ i) = fun _ ↦ 1) :
    (∑ i : Fin N_h, dgScaledQuadStabElem ν_e γ_e ω f α_tilde x_q u_h (φ i)) = 0 := by
  have hgrad : ∀ q : Fin N_q,
      (∑ i : Fin N_h, euclidGrad (φ i) (x_q q)) = 0 := fun q ↦ by
    rw [← euclidGrad_sum_finset Finset.univ φ (fun i _ ↦ hφ_diff i) (x_q q), hpart,
      euclidGrad_const]
    rfl
  dsimp only [dgScaledQuadStabElem, dgQuadStabElem]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner0 : ∀ q : Fin N_q,
      (∑ i : Fin N_h, scQuadScalingFactor ω f α_tilde q * ω q *
        inner ℝ (euclidGrad (φ i) (x_q q)) (euclidGrad u_h (x_q q))) = 0 := fun q ↦ by
    simp only [← Finset.mul_sum, ← sum_inner, hgrad q, inner_zero_left, mul_zero]
  simp_rw [hinner0, Finset.sum_const_zero, mul_zero]

/-- Nonnegativity of $\alpha_q$ when $\omega_r \ge 0$, $f_r \ge 0$, $\tilde{\alpha}_r \ge 0$, and
the denominator is strictly positive. -/
theorem scQuadScalingFactor_nonneg {ω f α_tilde : Fin N_q → ℝ}
    (hω : ∀ r : Fin N_q, 0 ≤ ω r) (hf : ∀ r : Fin N_q, 0 ≤ f r)
    (hα : ∀ r : Fin N_q, 0 ≤ α_tilde r)
    (hden : 0 < ∑ r : Fin N_q, ω r * α_tilde r * f r) (q : Fin N_q) :
    0 ≤ scQuadScalingFactor ω f α_tilde q := by
  rw [scQuadScalingFactor_def]
  exact div_nonneg
    (mul_nonneg (hα q) (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hω r) (hf r)))
    hden.le

/-- Monotonicity of $\alpha_q$ in $\tilde{\alpha}_q$: when $\sum_r \omega_r f_r > 0$ and
$\sum_r \omega_r \tilde{\alpha}_r f_r > 0$, $\alpha_{q_1} \le \alpha_{q_2}$ iff
$\tilde{\alpha}_{q_1} \le \tilde{\alpha}_{q_2}$. -/
theorem scQuadScalingFactor_le_iff {ω f α_tilde : Fin N_q → ℝ}
    (hnum : 0 < ∑ r : Fin N_q, ω r * f r)
    (hden : 0 < ∑ r : Fin N_q, ω r * α_tilde r * f r) (q₁ q₂ : Fin N_q) :
    scQuadScalingFactor ω f α_tilde q₁ ≤ scQuadScalingFactor ω f α_tilde q₂ ↔
      α_tilde q₁ ≤ α_tilde q₂ := by
  rw [scQuadScalingFactor_def, scQuadScalingFactor_def, div_le_div_iff_of_pos_right hden,
    mul_le_mul_iff_of_pos_right hnum]

/-- **Sensor localization monotonicity** (lines 398 and 421–424 of `arXiv:2601.16911v1`):
quadrature points with larger pointwise derivative sensor $\|u_h\|_{\mathbf{x}_q}$ receive
larger WENO scaling factors $\alpha_q$. -/
theorem scQuadScalingFactor_le_iff_pointwiseSeminorm_le (p : ℕ) (h_e : ℝ) (K_e : Set (ESpace d))
    (u_h : ESpace d → ℝ) (hu_pos : 0 < scaledElemSeminorm p h_e K_e u_h)
    {ω f : Fin N_q → ℝ} (x_q : Fin N_q → ESpace d)
    (hnum : 0 < ∑ r : Fin N_q, ω r * f r)
    (hden : 0 < ∑ r : Fin N_q, ω r * scQuadPrelimWeight p h_e K_e u_h (x_q r) * f r)
    (q₁ q₂ : Fin N_q) :
    scQuadScalingFactor ω f (fun r ↦ scQuadPrelimWeight p h_e K_e u_h (x_q r)) q₁ ≤
      scQuadScalingFactor ω f (fun r ↦ scQuadPrelimWeight p h_e K_e u_h (x_q r)) q₂ ↔
      pointwiseSeminorm p h_e (x_q q₁) u_h ≤ pointwiseSeminorm p h_e (x_q q₂) u_h := by
  rw [scQuadScalingFactor_le_iff hnum hden, scQuadPrelimWeight_def, scQuadPrelimWeight_def,
    div_le_div_iff_of_pos_right hu_pos]

/-- Whenever all preliminary weights share a common nonzero value $c_0 \ne 0$ and
$\sum_{r=1}^{N_q} \omega_r f_r \ne 0$, every scaling factor equals unity ($\alpha_q = 1$). -/
theorem scQuadScalingFactor_of_const_prelim {ω f α_tilde : Fin N_q → ℝ} {c₀ : ℝ}
    (hc₀ : c₀ ≠ 0) (hconst : ∀ r : Fin N_q, α_tilde r = c₀)
    (hsum : (∑ r : Fin N_q, ω r * f r) ≠ 0) (q : Fin N_q) :
    scQuadScalingFactor ω f α_tilde q = 1 := by
  rw [scQuadScalingFactor_def, hconst q]
  have hden : (∑ r : Fin N_q, ω r * α_tilde r * f r) = c₀ * ∑ r : Fin N_q, ω r * f r := by
    have hterm : ∀ r : Fin N_q, ω r * α_tilde r * f r = c₀ * (ω r * f r) := fun r ↦ by
      rw [hconst r]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hden, div_self (mul_ne_zero hc₀ hsum)]

end ShockCapturingScaling

/-! ### 4. Cutoff Activation Rule (Lines 413 and 443) -/

section CutoffActivation

variable {N_q : ℕ}

/-- Activation predicate for shock-capturing WENO quadrature:
$D_e^{\text{orig}} > C_{D_e^{\text{orig}}}$ or $\gamma_e < C_{\gamma_e}$
(line 413 of `arXiv:2601.16911v1`). -/
def scQuadIsActive (D_orig γ_e C_D C_γ : ℝ) : Prop :=
  C_D < D_orig ∨ γ_e < C_γ

theorem scQuadIsActive_iff (D_orig γ_e C_D C_γ : ℝ) :
    scQuadIsActive D_orig γ_e C_D C_γ ↔ C_D < D_orig ∨ γ_e < C_γ := Iff.rfl

/-- Under the Section 5 default threshold $C_{\gamma_e} = 0.9$ (line 443), any troubled cell with
$\gamma_e < 0.9$ activates the shock-capturing quadrature scaling. -/
theorem scQuadIsActive_of_sensor_lt_nine_tenths {D_orig γ_e C_D : ℝ} (hγ : γ_e < (9 : ℝ) / 10) :
    scQuadIsActive D_orig γ_e C_D ((9 : ℝ) / 10) :=
  Or.inr hγ

/-- Switched scaling factor $\alpha_q^{\text{act}}$: equals $\alpha_q$ when `scQuadIsActive` holds,
and $1$ (no redistribution) otherwise. -/
noncomputable def scQuadActiveFactor (D_orig γ_e C_D C_γ : ℝ) (ω f α_tilde : Fin N_q → ℝ)
    (q : Fin N_q) : ℝ := by
  classical
  exact if scQuadIsActive D_orig γ_e C_D C_γ then scQuadScalingFactor ω f α_tilde q else 1

/-- Switched elementwise dissipation rate $D_e^{\text{act}}$ using $\alpha_q^{\text{act}}$. -/
noncomputable def activeQuadDissipation (ν_e γ_e C_D C_γ : ℝ) (ω f α_tilde : Fin N_q → ℝ) : ℝ :=
  let D_orig := origQuadDissipation ν_e ω f
  ν_e * ∑ q : Fin N_q, ω q * scQuadActiveFactor D_orig γ_e C_D C_γ ω f α_tilde q * f q

/-- **Unconditional dissipation preservation across cutoff switching**: whether
`scQuadIsActive` holds or not, $D_e^{\text{act}} = D_e^{\text{orig}}$. -/
theorem activeQuadDissipation_eq_origQuadDissipation (ν_e γ_e C_D C_γ : ℝ)
    {ω f α_tilde : Fin N_q → ℝ}
    (hden : (∑ r : Fin N_q, ω r * α_tilde r * f r) ≠ 0) :
    activeQuadDissipation ν_e γ_e C_D C_γ ω f α_tilde = origQuadDissipation ν_e ω f := by
  classical
  dsimp only [activeQuadDissipation, scQuadActiveFactor]
  split_ifs with hact
  · exact scaledQuadDissipation_eq_origQuadDissipation ν_e hden
  · simp [origQuadDissipation_def]

end CutoffActivation

/-! ### 5. Remark 6 ($p = 1$ Linear Finite Elements) and Source Erratum 2 Witness -/

section LinearElementRemark

variable {d N_q : ℕ}

/-- **Exact $p = 1$ formula for preliminary quadrature weights $\tilde{\alpha}_q$** (Remark 6,
lines 415–425 of `arXiv:2601.16911v1`): for $p = 1$, $h_e > 0$, $0 < |K_e| < \infty$, and any
non-constant affine function $u_h(\mathbf{x}) = c_0 + \langle \mathbf{g}, \mathbf{x} \rangle$ with
$\mathbf{g} \ne \mathbf{0}$, every quadrature point $\mathbf{x}_q$ has the same preliminary weight
$$\tilde{\alpha}_q = \frac{h_e^{d/2}}{|K_e|^{1/2}} = \frac{1}{\sqrt{|K_e| / h_e^d}}.$$ -/
theorem scQuadPrelimWeight_one_affine {h_e : ℝ} (hh : 0 < h_e) {K_e : Set (ESpace d)}
    (hK_pos : 0 < volume K_e) (hK_top : volume K_e ≠ ⊤) (c₀ : ℝ) {g : ESpace d}
    (hg : g ≠ 0) (x_q : ESpace d) :
    scQuadPrelimWeight 1 h_e K_e (fun x ↦ c₀ + inner ℝ g x) x_q =
      1 / Real.sqrt ((volume K_e).toReal / h_e ^ d) := by
  have hvol_pos : 0 < (volume K_e).toReal := ENNReal.toReal_pos hK_pos.ne' hK_top
  have hgrad : euclidGrad (fun x : ESpace d ↦ c₀ + inner ℝ g x) x_q = g := by
    ext i
    rw [euclidGrad_apply, WithLp.ofLp_toLp]
    have hfd : HasFDerivAt (fun y : ESpace d ↦ c₀ + inner ℝ g y) (innerSL ℝ g) x_q :=
      (innerSL ℝ g).hasFDerivAt.const_add c₀
    rw [coordPartial_apply, hfd.fderiv]
    simp [EuclideanSpace.inner_single_right]
  have hnum : pointwiseSeminorm 1 h_e x_q (fun x ↦ c₀ + inner ℝ g x) = h_e * ‖g‖ := by
    rw [pointwiseSeminorm_one hh.le, hgrad]
  have hden := scaledElemSeminorm_one_affine_of_pos hh K_e c₀ g
  have hhg_ne : h_e * ‖g‖ ≠ 0 := mul_ne_zero hh.ne' (norm_ne_zero_iff.mpr hg)
  rw [scQuadPrelimWeight_def, hnum, hden]
  calc (h_e * ‖g‖) / (h_e * ‖g‖ * Real.sqrt ((volume K_e).toReal / h_e ^ d))
      = (h_e * ‖g‖ * 1) / (h_e * ‖g‖ * Real.sqrt ((volume K_e).toReal / h_e ^ d)) := by ring
    _ = 1 / Real.sqrt ((volume K_e).toReal / h_e ^ d) := mul_div_mul_left _ _ hhg_ne

/-- **No redistribution for $p = 1$ linear finite elements** (Remark 6, line 418): for $p = 1$ and
any non-constant affine function $u_h(\mathbf{x}) = c_0 + \langle \mathbf{g}, \mathbf{x} \rangle$
with $\sum_{r=1}^{N_q} \omega_r f_r \ne 0$, the WENO quadrature scaling factors satisfy
$\alpha_q = 1$ for every $q = 1, \dots, N_q$. -/
theorem scQuadScalingFactor_one_affine_eq_one {h_e : ℝ} (hh : 0 < h_e) {K_e : Set (ESpace d)}
    (hK_pos : 0 < volume K_e) (hK_top : volume K_e ≠ ⊤) (c₀ : ℝ) {g : ESpace d}
    (hg : g ≠ 0) {ω f : Fin N_q → ℝ} (x_q : Fin N_q → ESpace d)
    (hsum : (∑ r : Fin N_q, ω r * f r) ≠ 0) (q : Fin N_q) :
    scQuadScalingFactor ω f
        (fun r ↦ scQuadPrelimWeight 1 h_e K_e (fun x ↦ c₀ + inner ℝ g x) (x_q r)) q = 1 := by
  have hvol_pos : 0 < (volume K_e).toReal := ENNReal.toReal_pos hK_pos.ne' hK_top
  have hc₀_pos : 0 < 1 / Real.sqrt ((volume K_e).toReal / h_e ^ d) := by positivity
  exact scQuadScalingFactor_of_const_prelim hc₀_pos.ne'
    (fun r ↦ scQuadPrelimWeight_one_affine hh hK_pos hK_top c₀ hg (x_q r)) hsum q

/-- Characterization of when $1 / \sqrt{|K_e| / h_e^d} = 1 / |K_e|$: holds iff
$h_e^d \cdot |K_e| = 1$. -/
theorem one_div_sqrt_vol_div_pow_eq_inv_vol_iff {h_e V : ℝ} (hh : 0 < h_e) (hV : 0 < V) :
    1 / Real.sqrt (V / h_e ^ d) = 1 / V ↔ h_e ^ d * V = 1 := by
  have hhd : 0 < h_e ^ d := pow_pos hh d
  have hs : 0 < Real.sqrt (V / h_e ^ d) := Real.sqrt_pos.mpr (div_pos hV hhd)
  rw [div_eq_div_iff hs.ne' hV.ne', one_mul, one_mul]
  constructor
  · intro h
    have hsq : (Real.sqrt (V / h_e ^ d)) ^ 2 = V ^ 2 := congrArg (· ^ 2) h.symm
    rw [Real.sq_sqrt (div_nonneg hV.le hhd.le), div_eq_iff hhd.ne'] at hsq
    have hcancel : V * (h_e ^ d * V) = V * 1 := by
      linarith [show V * (h_e ^ d * V) = V ^ 2 * h_e ^ d by ring]
    exact mul_left_cancel₀ hV.ne' hcancel
  · intro hmul
    have hdiv : V / h_e ^ d = V ^ 2 := by
      rw [div_eq_iff hhd.ne']
      calc V = V * 1 := (mul_one V).symm
        _ = V * (h_e ^ d * V) := by rw [hmul]
        _ = V ^ 2 * h_e ^ d := by ring
    rw [hdiv, Real.sqrt_sq hV.le]

/-- **Source Erratum 2 witness (Section 4, Remark 6, line 417)**: on the 1D interval
$K_e = [0, 1/2] \subseteq \mathbb{R}^1$ ($d = 1$, $h_e = 1/2$, $|K_e| = 1/2$) with $p = 1$ and
affine state $u_h(x) = x$, every quadrature point has preliminary weight $\tilde{\alpha}_q = 1$
and final scaling factor $\alpha_q = 1$, whereas $1 / |K_e| = 2 \ne 1$. -/
theorem scQuadPrelimWeight_one_halfInterval_erratum_witness (x_q : ESpace 1) :
    let K_e : Set (ESpace 1) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) (1 / 2)}
    let u_h : ESpace 1 → ℝ := fun x ↦ x.ofLp 0
    (volume K_e).toReal = 1 / 2 ∧
      scQuadPrelimWeight 1 (1 / 2) K_e u_h x_q = 1 ∧
      1 / (volume K_e).toReal = 2 ∧
      scQuadPrelimWeight 1 (1 / 2) K_e u_h x_q ≠ 1 / (volume K_e).toReal := by
  intro K_e u_h
  have hvol : volume K_e = ENNReal.ofReal (1 / 2) := by
    let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
    have hmp : MeasurePreserving e volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
    have hpre : e ⁻¹' (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (1 / 2)) = K_e := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one,
        K_e, Set.mem_ofPred_eq]
      rfl
    rw [← hpre, hmp.measure_preimage_equiv]
    simp [Real.volume_Icc_pi]
  have hvol_real : (volume K_e).toReal = 1 / 2 := by
    rw [hvol, ENNReal.toReal_ofReal (by norm_num)]
  have hK_pos : 0 < volume K_e := by rw [hvol]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hK_top : volume K_e ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hu_eq : u_h = fun x : ESpace 1 ↦ 0 + inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) x := by
    ext x; simp [u_h, EuclideanSpace.inner_single_left]
  have hg_ne : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : ESpace 1 ↦ v.ofLp 0) h0
    simp at hval
  have hprelim : scQuadPrelimWeight 1 (1 / 2) K_e u_h x_q = 1 := by
    rw [hu_eq, scQuadPrelimWeight_one_affine (by norm_num) hK_pos hK_top 0 hg_ne x_q, hvol_real]
    norm_num
  refine ⟨hvol_real, hprelim, ?_, ?_⟩
  · rw [hvol_real]; norm_num
  · rw [hprelim, hvol_real]; norm_num

end LinearElementRemark

/-! ### 6. End-to-End CV-WENO-SC Joint Non-Vacuity Witness -/

section EndToEndNonVacuity

private theorem grad_sq_coord_1d (x : ESpace 1) :
    euclidGrad (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2) x =
      EuclideanSpace.single 0 (2 * x.ofLp 0) := by
  ext i
  fin_cases i
  rw [euclidGrad_apply, WithLp.ofLp_toLp]
  let L := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcoord : HasFDerivAt (fun y : ESpace 1 ↦ y.ofLp 0) L x := by
    have heq : (fun y : ESpace 1 ↦ y.ofLp 0) = fun y : ESpace 1 ↦ L y := by
      ext y; simp [L, EuclideanSpace.inner_single_left]
    rw [heq]
    exact L.hasFDerivAt
  have hfun : (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2) =
      (fun y : ESpace 1 ↦ y.ofLp 0) * (fun y : ESpace 1 ↦ y.ofLp 0) := by
    ext y; simp [Pi.mul_apply, sq]
  have hsq : HasFDerivAt (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2) (x.ofLp 0 • L + x.ofLp 0 • L) x := by
    rw [hfun]; exact hcoord.mul hcoord
  rw [coordPartial_apply, hsq.fderiv]
  simp [L]
  ring

private theorem pointwiseSeminorm_two_sq_coord (x : ESpace 1) :
    pointwiseSeminorm 2 1 x (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2) =
      Real.sqrt ((2 * x.ofLp 0) ^ 2 + 4) := by
  rw [pointwiseSeminorm_def, pointwiseSeminormSq_def]
  have hset : multiIndexSet 1 2 = {![1], ![2]} := by
    decide
  rw [hset, Finset.sum_pair (by decide)]
  have h1 : multiPartial ![1] (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2) x = 2 * x.ofLp 0 := by
    have heq : (![1] : Fin 1 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i; rfl
    rw [heq, multiPartial_single]
    have h0 := congrArg (fun v : ESpace 1 ↦ v.ofLp 0) (grad_sq_coord_1d x)
    simpa [euclidGrad_apply] using h0
  have h2 : multiPartial ![2] (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2) x = 2 := by
    have hdef2 : multiPartial ![2] (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2) =
        coordPartial 0 (coordPartial 0 (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2)) := rfl
    have hfirst : coordPartial 0 (fun y : ESpace 1 ↦ (y.ofLp 0) ^ 2) =
        fun y : ESpace 1 ↦ 2 * y.ofLp 0 := by
      ext y
      have h0 := congrArg (fun v : ESpace 1 ↦ v.ofLp 0) (grad_sq_coord_1d y)
      simpa [euclidGrad_apply] using h0
    rw [hdef2, hfirst]
    have hlin : (fun y : ESpace 1 ↦ 2 * y.ofLp 0) =
        fun y : ESpace 1 ↦ inner ℝ (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) y := by
      ext y; simp [EuclideanSpace.inner_single_left]
    rw [hlin]
    have hfd : HasFDerivAt
        (fun y : ESpace 1 ↦ inner ℝ (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) y)
        (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (2 : ℝ))) x :=
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (2 : ℝ))).hasFDerivAt
    rw [coordPartial_apply, hfd.fderiv]
    simp [EuclideanSpace.inner_single_left]
  rw [h1, h2]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_pow, one_mul]
  norm_num

/-- **End-to-end CV-WENO-SC joint non-vacuity witness**: on the 1D quadratic element
$K_e = [0, 1] \subseteq \mathbb{R}^1$ ($d = 1$, $p = 2$, $h_e = 1$, $v_e = 2$ vertices) with
$u_h^e(x) = x^2$, smooth neighbor states, and midpoint quadrature nodes $x_0 = 1/4$, $x_1 = 3/4$
with weights $\omega_0 = \omega_1 = 1/2$:
1. Stage 1 vertex-patch weights are strictly positive and sum to $1$,
2. Stage 2 cell-vertex weights are strictly positive and sum to $1$, with $u_h^{e,\ast} \in
   \mathbb{P}_2(\mathbb{R}^1)$,
3. the smoothness sensor satisfies $\gamma_e \in [0, 1]$,
4. the shock-capturing quadrature scaling factors satisfy $0 < \alpha_0 < \alpha_1$ (strictly
   concentrating dissipation toward the steeper region $x_1 = 3/4$),
5. exact dissipation preservation $D_e^{\text{scaled}} = D_e^{\text{orig}} > 0$ and discrete
   conservation $s_h^{e,\text{SC,DG}}(u_h, 1) = 0$ hold jointly. -/
theorem cvWenoSc_end_to_end_nonvacuity :
    let K_e : Set (ESpace 1) := unitCube 1
    let u_e : ESpace 1 → ℝ := fun x ↦ (x.ofLp 0) ^ 2
    let uPatch : Fin 2 → Fin 2 → ESpace 1 → ℝ :=
      fun j e' ↦ if e' = 0 then u_e else fun x ↦ (j.val + 1 : ℝ) * x.ofLp 0
    let x_vert : Fin 2 → ESpace 1 :=
      fun j ↦ EuclideanSpace.single 0 (j.val : ℝ)
    let uCand : Fin 3 → ESpace 1 → ℝ :=
      Fin.cons u_e fun j ↦ vertexWenoPoly 2 2 1 (1e-6) 1 (x_vert j) (uPatch j)
    let u_star : ESpace 1 → ℝ := cvWenoRecon 2 2 1 (1e-6) 1 K_e uCand
    let γ_e : ℝ := smoothnessSensor 2 1 1 K_e u_e u_star
    let ω : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x_q : Fin 2 → ESpace 1 :=
      fun q ↦ if q = 0 then EuclideanSpace.single 0 (1 / 4) else EuclideanSpace.single 0 (3 / 4)
    let f : Fin 2 → ℝ := fun q ↦ dgQuadDensity γ_e u_e (x_q q)
    let α_tilde : Fin 2 → ℝ := fun q ↦ scQuadPrelimWeight 2 1 K_e u_e (x_q q)
    (∀ j : Fin 2, ∑ e' : Fin 2, vertexPatchWeight 2 2 1 (1e-6) 1 (x_vert j) (uPatch j) e' = 1) ∧
      (∑ l : Fin 3, cvWenoWeight 2 2 1 (1e-6) 1 K_e uCand l = 1) ∧
      (u_star ∈ Module.polyFunSubmodule (ESpace 1) 2) ∧
      (γ_e ∈ Set.Icc 0 1) ∧
      (0 < scQuadScalingFactor ω f α_tilde 0) ∧
      (scQuadScalingFactor ω f α_tilde 0 < scQuadScalingFactor ω f α_tilde 1) ∧
      (scaledQuadDissipation 1 ω f α_tilde = origQuadDissipation 1 ω f) ∧
      (dgScaledQuadStabElem 1 γ_e ω f α_tilde x_q u_e (fun _ ↦ 1) = 0) := by
  intro K_e u_e uPatch x_vert uCand u_star γ_e ω x_q f α_tilde
  have hε : (0 : ℝ) < 1e-6 := by norm_num
  have hstage1 : ∀ j : Fin 2,
      ∑ e' : Fin 2, vertexPatchWeight 2 2 1 (1e-6) 1 (x_vert j) (uPatch j) e' = 1 :=
    fun j ↦ sum_vertexPatchWeight_eq_one 2 2 1 hε 1 (x_vert j) (uPatch j)
  have hstage2_sum : ∑ l : Fin 3, cvWenoWeight 2 2 1 (1e-6) 1 K_e uCand l = 1 :=
    sum_cvWenoWeight_eq_one (by omega) 2 2 1 hε 1 K_e uCand
  have hu_e_mem : u_e ∈ Module.polyFunSubmodule (ESpace 1) 2 := by
    rw [Module.mem_polyFunSubmodule_euclidean_iff]
    refine ⟨(MvPolynomial.X 0) ^ 2, ?_, fun x ↦ by simp [u_e]⟩
    rw [MvPolynomial.mem_restrictTotalDegree]
    calc ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2).totalDegree
        ≤ 2 * (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree :=
          MvPolynomial.totalDegree_pow _ 2
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (MvPolynomial.totalDegree_X (0 : Fin 1)).le
      _ = 2 := by norm_num
  have huPatch_mem : ∀ (j e' : Fin 2), uPatch j e' ∈ Module.polyFunSubmodule (ESpace 1) 2 := by
    intro j e'
    dsimp only [uPatch]
    split_ifs with he'
    · exact hu_e_mem
    · rw [Module.mem_polyFunSubmodule_euclidean_iff]
      refine ⟨MvPolynomial.C (j.val + 1 : ℝ) * MvPolynomial.X 0, ?_, fun x ↦ by simp⟩
      rw [MvPolynomial.mem_restrictTotalDegree]
      calc (MvPolynomial.C (j.val + 1 : ℝ) * MvPolynomial.X (0 : Fin 1)).totalDegree
          ≤ (MvPolynomial.C (j.val + 1 : ℝ)).totalDegree +
              (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := Nat.add_le_add (MvPolynomial.totalDegree_C _).le
            (MvPolynomial.totalDegree_X (0 : Fin 1)).le
        _ ≤ 2 := by norm_num
  have huCand_mem : ∀ l : Fin 3, uCand l ∈ Module.polyFunSubmodule (ESpace 1) 2 :=
    Fin.cases hu_e_mem fun j ↦
      vertexWenoPoly_mem_polyFunSubmodule 2 2 1 (1e-6) 1 (x_vert j) (huPatch_mem j)
  have hu_star_mem : u_star ∈ Module.polyFunSubmodule (ESpace 1) 2 :=
    cvWenoRecon_mem_polyFunSubmodule 2 2 1 (1e-6) 1 K_e huCand_mem
  have hγ_mem : γ_e ∈ Set.Icc 0 1 :=
    smoothnessSensor_mem_Icc 2 zero_lt_one 1 K_e u_e u_star
  -- Concrete values at the two quadrature nodes x_0 = 1/4 and x_1 = 3/4
  have hx0 : x_q 0 = EuclideanSpace.single 0 (1 / 4) := rfl
  have hx1 : x_q 1 = EuclideanSpace.single 0 (3 / 4) := rfl
  have hpt0 : pointwiseSeminorm 2 1 (x_q 0) u_e = Real.sqrt (17 / 4) := by
    rw [hx0, pointwiseSeminorm_two_sq_coord]
    simp only [PiLp.single_apply, ↓reduceIte]
    norm_num
  have hpt1 : pointwiseSeminorm 2 1 (x_q 1) u_e = Real.sqrt (25 / 4) := by
    rw [hx1, pointwiseSeminorm_two_sq_coord]
    simp only [PiLp.single_apply, ↓reduceIte]
    norm_num
  have hpt_lt : pointwiseSeminorm 2 1 (x_q 0) u_e < pointwiseSeminorm 2 1 (x_q 1) u_e := by
    rw [hpt0, hpt1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpt0_pos : 0 < pointwiseSeminorm 2 1 (x_q 0) u_e := by
    rw [hpt0]; positivity
  -- Strictly positive scaled element seminorm on K_e = [0, 1]
  have hK_comp : IsCompact K_e := isCompact_unitCube 1
  have hK_int : (interior K_e).Nonempty := interior_unitCube_nonempty 1
  have hu_not_const : ¬ ∃ c : ℝ, u_e = fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have h0 := congrFun hc (EuclideanSpace.single 0 0)
    have h1 := congrFun hc (EuclideanSpace.single 0 1)
    simp [u_e] at h0 h1
    linarith
  have helem_pos : 0 < scaledElemSeminorm 2 1 K_e u_e := by
    have hne : scaledElemSeminorm 2 1 K_e u_e ≠ 0 :=
      mt (scaledElemSeminorm_eq_zero_iff_const zero_lt_one hK_comp hK_int hu_e_mem).mp hu_not_const
    exact lt_of_le_of_ne (scaledElemSeminorm_nonneg 2 1 K_e u_e) hne.symm
  -- Distinctness of uCand 1 and u_e forces γ_e < 1, hence f 0 > 0 and f 1 > 0
  have hγ_lt_one : γ_e < 1 := by
    have hdiff_ne : u_e - u_star ≠ 0 := by
      intro h0
      have heq : u_star = u_e := (sub_eq_zero.mp h0).symm
      have hhalf_val : u_star (EuclideanSpace.single 0 (1 / 2)) =
          u_e (EuclideanSpace.single 0 (1 / 2)) := congrFun heq _
      have hu_e_half : u_e (EuclideanSpace.single 0 (1 / 2)) = 1 / 4 := by
        simp [u_e]; norm_num
      have hcand0_half : uCand 0 (EuclideanSpace.single 0 (1 / 2)) = 1 / 4 := hu_e_half
      have hcand1_half : 1 / 4 < uCand 1 (EuclideanSpace.single 0 (1 / 2)) := by
        have hw_sum := sum_vertexPatchWeight_eq_one 2 2 1 hε 1 (x_vert 0) (uPatch 0)
        have hw1_pos := vertexPatchWeight_pos 2 2 1 hε 1 (x_vert 0) (uPatch 0) 1
        have hw0_nn := vertexPatchWeight_nonneg 2 2 1 hε 1 (x_vert 0) (uPatch 0) 0
        have hp0 : uPatch 0 0 (EuclideanSpace.single 0 (1 / 2)) = 1 / 4 := by
          simp [uPatch, u_e]; norm_num
        have hp1 : uPatch 0 1 (EuclideanSpace.single 0 (1 / 2)) = 1 / 2 := by
          simp [uPatch]
        have heval : uCand 1 (EuclideanSpace.single 0 (1 / 2)) =
            vertexPatchWeight 2 2 1 (1e-6) 1 (x_vert 0) (uPatch 0) 0 * (1 / 4) +
              vertexPatchWeight 2 2 1 (1e-6) 1 (x_vert 0) (uPatch 0) 1 * (1 / 2) := by
          dsimp only [uCand]
          change vertexWenoPoly 2 2 1 (1e-6) 1 (x_vert 0) (uPatch 0)
              (EuclideanSpace.single 0 (1 / 2)) = _
          rw [vertexWenoPoly_apply, Fin.sum_univ_two, hp0, hp1]
        rw [Fin.sum_univ_two] at hw_sum
        rw [heval]
        nlinarith
      have hcand2_half : 1 / 4 < uCand 2 (EuclideanSpace.single 0 (1 / 2)) := by
        have hw_sum := sum_vertexPatchWeight_eq_one 2 2 1 hε 1 (x_vert 1) (uPatch 1)
        have hw1_pos := vertexPatchWeight_pos 2 2 1 hε 1 (x_vert 1) (uPatch 1) 1
        have hw0_nn := vertexPatchWeight_nonneg 2 2 1 hε 1 (x_vert 1) (uPatch 1) 0
        have hp0 : uPatch 1 0 (EuclideanSpace.single 0 (1 / 2)) = 1 / 4 := by
          simp [uPatch, u_e]; norm_num
        have hp1 : uPatch 1 1 (EuclideanSpace.single 0 (1 / 2)) = 1 := by
          simp [uPatch]; norm_num
        have heval : uCand 2 (EuclideanSpace.single 0 (1 / 2)) =
            vertexPatchWeight 2 2 1 (1e-6) 1 (x_vert 1) (uPatch 1) 0 * (1 / 4) +
              vertexPatchWeight 2 2 1 (1e-6) 1 (x_vert 1) (uPatch 1) 1 * 1 := by
          dsimp only [uCand]
          change vertexWenoPoly 2 2 1 (1e-6) 1 (x_vert 1) (uPatch 1)
              (EuclideanSpace.single 0 (1 / 2)) = _
          rw [vertexWenoPoly_apply, Fin.sum_univ_two, hp0, hp1]
        rw [Fin.sum_univ_two] at hw_sum
        rw [heval]
        nlinarith
      have hW_sum := hstage2_sum
      have hW0_nn := cvWenoWeight_nonneg (by omega) 2 2 1 hε 1 K_e uCand 0
      have hW1_pos := cvWenoWeight_pos (by omega) 2 2 1 hε 1 K_e uCand 1
      have hW2_nn := cvWenoWeight_nonneg (by omega) 2 2 1 hε 1 K_e uCand 2
      have hstar_eval : u_star (EuclideanSpace.single 0 (1 / 2)) =
          cvWenoWeight 2 2 1 (1e-6) 1 K_e uCand 0 * uCand 0 (EuclideanSpace.single 0 (1 / 2)) +
          cvWenoWeight 2 2 1 (1e-6) 1 K_e uCand 1 * uCand 1 (EuclideanSpace.single 0 (1 / 2)) +
          cvWenoWeight 2 2 1 (1e-6) 1 K_e uCand 2 * uCand 2 (EuclideanSpace.single 0 (1 / 2)) := by
        dsimp only [u_star]
        rw [cvWenoRecon_apply, Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hW_sum
      rw [hstar_eval, hcand0_half] at hhalf_val
      nlinarith
    have hdiff_pos : 0 < scaledElemSeminorm 2 1 K_e (u_e - u_star) := by
      have hdiff_mem : u_e - u_star ∈ Module.polyFunSubmodule (ESpace 1) 2 :=
        Submodule.sub_mem _ hu_e_mem hu_star_mem
      have hnot_const : ¬ ∃ c : ℝ, u_e - u_star = fun _ ↦ c := by
        rintro ⟨c, hc⟩
        have hc0 : (u_e - u_star) (EuclideanSpace.single 0 0) = 0 := by
          have hp_zero : ∀ j e' : Fin 2, uPatch j e' (EuclideanSpace.single 0 0) = 0 := by
            intro j e'; dsimp only [uPatch]; split_ifs <;> simp [u_e]
          have hcand_zero : ∀ l : Fin 3, uCand l (EuclideanSpace.single 0 0) = 0 := by
            intro l
            fin_cases l
            · simp [uCand, u_e]
            · change vertexWenoPoly 2 2 1 (1e-6) 1 (x_vert 0) (uPatch 0)
                  (EuclideanSpace.single 0 0) = 0
              rw [vertexWenoPoly_apply]
              simp [hp_zero]
            · change vertexWenoPoly 2 2 1 (1e-6) 1 (x_vert 1) (uPatch 1)
                  (EuclideanSpace.single 0 0) = 0
              rw [vertexWenoPoly_apply]
              simp [hp_zero]
          dsimp only [u_star]
          rw [Pi.sub_apply, cvWenoRecon_apply]
          simp [u_e, hcand_zero]
        have h0val := congrFun hc (EuclideanSpace.single 0 0)
        rw [hc0] at h0val
        have hc_zero : c = 0 := h0val.symm
        rw [hc_zero] at hc
        exact hdiff_ne hc
      have hne : scaledElemSeminorm 2 1 K_e (u_e - u_star) ≠ 0 :=
        mt (scaledElemSeminorm_eq_zero_iff_const zero_lt_one hK_comp hK_int hdiff_mem).mp hnot_const
      exact lt_of_le_of_ne (scaledElemSeminorm_nonneg 2 1 K_e (u_e - u_star)) hne.symm
    dsimp only [γ_e]
    rw [smoothnessSensor_def]
    have hmin_pos :
        0 < min 1 (scaledElemSeminorm 2 1 K_e (u_e - u_star) / scaledElemSeminorm 2 1 K_e u_e) :=
      lt_min zero_lt_one (div_pos hdiff_pos helem_pos)
    rw [Real.rpow_one]
    linarith
  have hf0_pos : 0 < f 0 := by
    dsimp only [f, dgQuadDensity]
    rw [hx0, grad_sq_coord_1d, PiLp.norm_single]
    have hnorm : ‖(2 * (EuclideanSpace.single (0 : Fin 1) (1 / 4 : ℝ)).ofLp 0 : ℝ)‖ = 1 / 2 := by
      simp only [PiLp.single_apply, ↓reduceIte, Real.norm_eq_abs]
      norm_num
    rw [hnorm]
    have h1γ : 0 < 1 - γ_e := sub_pos.mpr hγ_lt_one
    positivity
  have hf1_pos : 0 < f 1 := by
    dsimp only [f, dgQuadDensity]
    rw [hx1, grad_sq_coord_1d, PiLp.norm_single]
    have hnorm : ‖(2 * (EuclideanSpace.single (0 : Fin 1) (3 / 4 : ℝ)).ofLp 0 : ℝ)‖ = 3 / 2 := by
      simp only [PiLp.single_apply, ↓reduceIte, Real.norm_eq_abs]
      norm_num
    rw [hnorm]
    have h1γ : 0 < 1 - γ_e := sub_pos.mpr hγ_lt_one
    positivity
  have hα0_pos : 0 < α_tilde 0 := div_pos hpt0_pos helem_pos
  have hα1_pos : 0 < α_tilde 1 := div_pos (hpt0_pos.trans hpt_lt) helem_pos
  have hnum_pos : 0 < ∑ r : Fin 2, ω r * f r := by
    rw [Fin.sum_univ_two]
    dsimp only [ω]
    linarith
  have hden_pos : 0 < ∑ r : Fin 2, ω r * α_tilde r * f r := by
    rw [Fin.sum_univ_two]
    dsimp only [ω]
    have ht0 : 0 < 1 / 2 * α_tilde 0 * f 0 := by positivity
    have ht1 : 0 < 1 / 2 * α_tilde 1 * f 1 := by positivity
    linarith
  have hsc0_pos : 0 < scQuadScalingFactor ω f α_tilde 0 := by
    rw [scQuadScalingFactor_def]
    exact div_pos (mul_pos hα0_pos hnum_pos) hden_pos
  have hsc_lt : scQuadScalingFactor ω f α_tilde 0 < scQuadScalingFactor ω f α_tilde 1 := by
    dsimp only [α_tilde]
    rw [scQuadScalingFactor_def, scQuadScalingFactor_def, div_lt_div_iff_of_pos_right hden_pos,
      mul_lt_mul_iff_of_pos_right hnum_pos, scQuadPrelimWeight_def, scQuadPrelimWeight_def,
      div_lt_div_iff_of_pos_right helem_pos]
    exact hpt_lt
  exact ⟨hstage1, hstage2_sum, hu_star_mem, hγ_mem, hsc0_pos, hsc_lt,
    scaledQuadDissipation_eq_origQuadDissipation 1 hden_pos.ne',
    dgScaledQuadStabElem_const_right 1 γ_e ω f α_tilde x_q u_e 1⟩

end EndToEndNonVacuity

end Papers.arxiv_2601_16911
