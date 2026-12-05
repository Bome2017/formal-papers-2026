module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Muolo, Hiroya Nakao, Christian
   Bick, "Physical and emergent nonpairwise interactions in oscillator networks: from
   higher-order phase reduction to coupling design", arXiv:2609.20632,
   https://arxiv.org/abs/2609.20632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20632.Defs
public import Papers.arxiv_2609_20632.Parametrization

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Pairwise Phase Reduction and Emergent Nonpairwise Motifs

First- and second-order invariant-torus phase reductions for linearly coupled supercritical
Stuart–Landau oscillator networks, general-$(c, d)$ projections of $\eta^{(2)} = U + V + W$,
counterexamples and sharp repairs for non-isochronous projection formulas, and explicit
three-oscillator emergent motif harmonics $C$ and $D$, formalizing Riccardo Muolo, Hiroya Nakao,
and Christian Bick, *Physical and emergent nonpairwise interactions in oscillator networks: from
higher-order phase reduction to coupling design* (`arXiv:2609.20632`).

## Main declarations

- `isFloquetSplitting_stuartLandauNetwork`, `conjugacyResidual_stuartLandauNetwork_eq_zero`:
  diagonal $n$-oscillator `IsFloquetSplitting` instantiation on `stuartLandauTorus`.
- `linearSLCoupling`, `slLinearPhase1`, `slHTilde`, `slNormalCoord1`, `slLinearEmbedding1`,
  `homologicalLHS_stuartLandau_linear1`, `isBigO_conjugacyResidual_stuartLandau_linear1`:
  first-order Kuramoto–Sakaguchi phase reduction, torus deformation, homological equation, and
  $O(\varepsilon^2)$ conjugacy residual.
- `slLinearProjU_apply`, `slLinearProjV_apply`, `slLinearProjW_apply`, `allToAllUnitWeights`,
  `not_slLinearProjV_eq_paperKFormula`, `not_slLinearProjW_eq_paperFormula`: general-$(c, d)$
  projections and counterexamples.
- `slMotifDiagC`, `slMotifPathC`, `slMotifDiagD`, `slMotifSymD`, `slLinearPhase2`,
  `slNormalCoord2`, `slLinearEmbedding2`, `homologicalLHS_stuartLandau_linear2`,
  `isBigO_conjugacyResidual_stuartLandau_linear2`: three-oscillator emergent motifs, second-order
  phase reduction, and $O(\varepsilon^3)$ conjugacy residual bound.

## Source correspondence

- `main.tex` `\label{sec:Param}`,
  `\label{eq:e1_AppB}`: `isFloquetSplitting_stuartLandauNetwork`, `linearSLCoupling`,
  `slLinearPhase1`, `slHTilde`, `slNormalCoord1`, `slLinearEmbedding1`,
  `homologicalLHS_stuartLandau_linear1`, `isBigO_conjugacyResidual_stuartLandau_linear1`.
- `main.tex` `\label{eq:InhomMain}`, `\label{eq:explicit_W_first_component}`:
  `inhomU_linearSLCoupling_apply`, `inhomV_slLinearEmbedding1_apply`,
  `inhomW_stuartLandau_linear_apply`, `slLinearProjU_apply`, `slLinearProjV_apply`,
  `slLinearProjW_apply`.
- `main.tex` `\label{eq:lin_second_C}`,
  `\label{eq:explicit_phase_dynamics_first_component}`: `slMotifDiagC`, `slMotifPathC`,
  `slMotifDiagD`, `slMotifSymD`, `slLinearPhase2`, `slLinearPhase2_zero`,
  `slLinearProjU_fin3_zero`, `slLinearProjV_fin3_zero`,
  `slNetworkTangentInv_proj_inhomogeneity2_eq_slLinearPhase2`, `slNormalCoord2`,
  `slLinearEmbedding2`, `homologicalLHS_stuartLandau_linear2`,
  `isBigO_conjugacyResidual_stuartLandau_linear2`.

## Formalization Notes

- Non-isochronous prefactor in `\label{eq:finalT3_AppB}`: `\paragraph{Second term V}` inserts an
  extraneous factor $K = \sqrt{1 + d^2 / c^2}$ before $\vec{f}^{(1)}$
  (`not_slLinearProjV_eq_paperKFormula`). `slLinearProjV_apply` proves the exact projection without
  $K$ (`slLinearProjV_eq_paperKFormula_of_d_eq_zero` at $d = 0$).
- Non-isochronous prefactor in `\label{eq:finalT2_AppB}`: `\paragraph{Third term W}` drops the
  outer $(c + i d)$ factor, replaces $4 a^2 c^2$ by $2 a^2 c^2$, and mis-evaluates $\Pi(0)$
  (`not_slLinearProjW_eq_paperFormula`). `slLinearProjW_apply` proves the exact projection
  $\frac{d(c^2 + d^2)}{2}\left(\frac{R}{a c}\right)^2 \tilde{h}_{1j}^2$.
- Typographical label in `\label{eq:lin_second_D}`: writes $w_{13}^2 \mathcal{C}_{1313}$ for
  $w_{13}^2 D_{1313}$.
-/

@[expose] public section

namespace Papers.arxiv_2609_20632

open scoped BigOperators
open Filter Topology Asymptotics

/-! ### 1. Floquet Splitting on the $n$-Oscillator Stuart–Landau Network -/

/-- Diagonal $n$-oscillator instantiation of `Dynamics.IsFloquetSplitting` on
`Dynamics.stuartLandauTorus`. -/
theorem isFloquetSplitting_stuartLandauNetwork (n : ℕ) (p : StuartLandauOscillator) :
    IsFloquetSplitting (stuartLandauNetworkField n p) (stuartLandauTorus n p)
      (fun _ ↦ p.limitCycleFreq) (slNetworkTangent n p) (slNetworkNormal n p)
      (slNetworkFloquet n p) (slNetworkProj n p) (slNetworkTangentInv n p)
      (slNetworkNormalInv n p) := by
  rw [isFloquetSplitting_def]; intro θ
  exact ⟨hasFDerivAt_stuartLandauTorus n p θ, slNetworkTangent_omega n p θ,
    slNetworkProj_slNetworkTangent n p θ, slNetworkProj_slNetworkNormal n p θ,
    slNetworkTangentInv_slNetworkTangent n p θ, slNetworkNormalInv_slNetworkNormal n p θ,
    slNetworkTangent_slNetworkNormal_decomp n p θ,
    ⟨differentiableAt_slNetworkTangent n p θ, fderiv_slNetworkTangent_omega n p θ⟩,
    ⟨differentiableAt_slNetworkNormal n p θ, fderiv_slNetworkNormal_omega n p θ⟩⟩
/-- Zeroth-order conjugacy residual vanishes identically on `Dynamics.stuartLandauTorus`. -/
theorem conjugacyResidual_stuartLandauNetwork_eq_zero (n : ℕ) (p : StuartLandauOscillator)
    (θ : Fin n → ℝ) : conjugacyResidual (stuartLandauNetworkField n p) (stuartLandauTorus n p)
      (fun _ _ ↦ p.limitCycleFreq) θ = 0 :=
  (isFloquetSplitting_stuartLandauNetwork n p).isConjugateParametrization θ

private lemma cexp_neg_mul_cexp_self (α : ℝ) :
    Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) = 1 := by
  rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
private lemma cexp_neg_mul_cexp_add (α β : ℝ) :
    Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) =
      (Real.cos (β - α) : ℂ) + (Real.sin (β - α) : ℂ) * Complex.I := by
  rw [← Complex.exp_add, show -Complex.I * (α : ℂ) + Complex.I * (β : ℂ) =
    ((β - α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
private lemma add_mul_I_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
private lemma add_mul_I_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]
private lemma ofReal_mul_add_mul_I_im (r x y : ℝ) :
    ((r : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).im = r * y := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, add_mul_I_im]
private lemma im_sub_div_re_c_add_d_I_mul (p : StuartLandauOscillator) (z : ℂ) :
    (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * z).im -
        (p.d / p.c) * (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * z).re =
      ((p.c ^ 2 + p.d ^ 2) / p.c) * z.im := by
  simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add]
  field_simp [p.c_ne_zero]; ring
private lemma fderiv_const_of_shift_invariant {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : (Fin n → ℝ) → F} {θ : Fin n → ℝ} (hdiff : DifferentiableAt ℝ φ θ)
    (hshift : ∀ α : ℝ, φ (fun k ↦ θ k + α) = φ θ) (ω₀ : ℝ) : fderiv ℝ φ θ (fun _ ↦ ω₀) = 0 := by
  let v : Fin n → ℝ := fun _ ↦ ω₀
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hF0 : HasFDerivAt φ (fderiv ℝ φ θ) (θ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hconst : HasDerivAt (fun s : ℝ ↦ φ (θ + s • v)) 0 0 := by
    rw [show (fun s : ℝ ↦ φ (θ + s • v)) = fun _ ↦ φ θ from funext fun s ↦ hshift (s * ω₀)]
    exact hasDerivAt_const 0 (φ θ)
  exact (hF0.comp_hasDerivAt 0 hline).unique hconst

/-! ### 2. Linear Pairwise Coupling and First-Order Phase Reduction -/

section LinearCoupling
variable {n : ℕ} (p : StuartLandauOscillator) (w : Fin n → Fin n → ℝ) (ρ : ℝ)

/-- Linear pairwise physical coupling $G^{\mathrm{lin}}_j(z) = e^{i \rho} \sum_k w_{jk} z_k$. -/
noncomputable def linearSLCoupling (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (Complex.I * (ρ : ℂ)) * ∑ k, (w j k : ℂ) * z k
lemma linearSLCoupling_def (z : Fin n → ℂ) : linearSLCoupling w ρ z =
    fun j ↦ Complex.exp (Complex.I * (ρ : ℂ)) * ∑ k, (w j k : ℂ) * z k := rfl
@[simp, grind =] lemma linearSLCoupling_apply (z : Fin n → ℂ) (j : Fin n) :
    linearSLCoupling w ρ z j = Complex.exp (Complex.I * (ρ : ℂ)) * ∑ k, (w j k : ℂ) * z k := rfl
private noncomputable def linearSLCouplingCLM : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j ↦
    (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Complex.I * (ρ : ℂ)))).comp
      (∑ k : Fin n, (ContinuousLinearMap.mul ℝ ℂ (w j k : ℂ)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k))
private lemma linearSLCoupling_eq_clm : linearSLCoupling w ρ = linearSLCouplingCLM w ρ := by
  ext z j; simp [linearSLCouplingCLM, Finset.mul_sum]
/-- Global $\mathrm{U}(1)$ phase-rotation equivariance of `Dynamics.linearSLCoupling`. -/
theorem linearSLCoupling_exp_mul (α : ℝ) (z : Fin n → ℂ) :
    linearSLCoupling w ρ (fun k ↦ Complex.exp (Complex.I * (α : ℂ)) * z k) =
      fun j ↦ Complex.exp (Complex.I * (α : ℂ)) * linearSLCoupling w ρ z j := by
  ext j; simp only [linearSLCoupling_apply]
  rw [show (∑ k, (w j k : ℂ) * (Complex.exp (Complex.I * (α : ℂ)) * z k)) =
    Complex.exp (Complex.I * (α : ℂ)) * ∑ k, (w j k : ℂ) * z k by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]; ring
/-- `Dynamics.linearSLCoupling` is smooth ($C^\infty$) over $\mathbb{R}$. -/
theorem contDiff_linearSLCoupling : ContDiff ℝ ⊤ (linearSLCoupling w ρ) :=
  linearSLCoupling_eq_clm w ρ ▸ (linearSLCouplingCLM w ρ).contDiff
/-- Exact Fréchet derivative of `Dynamics.linearSLCoupling`, which equals itself by linearity. -/
theorem hasFDerivAt_linearSLCoupling (z : Fin n → ℂ) : HasFDerivAt (linearSLCoupling w ρ)
      (ContinuousLinearMap.pi fun j ↦
        (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (Complex.I * (ρ : ℂ)))).comp
          (∑ k : Fin n, (ContinuousLinearMap.mul ℝ ℂ (w j k : ℂ)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k))) z :=
  linearSLCoupling_eq_clm w ρ ▸ (linearSLCouplingCLM w ρ).hasFDerivAt
/-- Evaluating the Fréchet derivative of `Dynamics.linearSLCoupling` at $z$ on $v$. -/
@[simp] theorem fderiv_linearSLCoupling_apply (z v : Fin n → ℂ) :
    fderiv ℝ (linearSLCoupling w ρ) z v = linearSLCoupling w ρ v := by
  rw [(hasFDerivAt_linearSLCoupling w ρ z).fderiv, linearSLCoupling_eq_clm]; rfl
/-- Evaluation of `Dynamics.linearSLCoupling` on the unperturbed Stuart–Landau torus. -/
theorem linearSLCoupling_stuartLandauTorus_apply (θ : Fin n → ℝ) (j : Fin n) :
    linearSLCoupling w ρ (stuartLandauTorus n p θ) j = ∑ k, (w j k : ℂ) * (p.limitCycleRadius : ℂ) *
        Complex.exp (Complex.I * ((ρ + θ k : ℝ) : ℂ)) := by
  rw [linearSLCoupling_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stuartLandauTorus_apply, stuartLandauCircle_def]
  have hexp : Complex.exp (Complex.I * (ρ : ℂ)) * Complex.exp (Complex.I * (θ k : ℂ)) =
      Complex.exp (Complex.I * ((ρ + θ k : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (w j k : ℂ) * (p.limitCycleRadius : ℂ) * hexp

/-- First-order reduced phase velocity $f^{(1)}$ of a linearly coupled Stuart–Landau network. -/
noncomputable def slLinearPhase1 (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (∑ k, w j k * Real.sin (ρ + θ k - θ j)) -
    (p.d / p.c) * ∑ k, w j k * Real.cos (ρ + θ k - θ j)
lemma slLinearPhase1_def (θ : Fin n → ℝ) : slLinearPhase1 p w ρ θ =
    fun j ↦ (∑ k, w j k * Real.sin (ρ + θ k - θ j)) -
      (p.d / p.c) * ∑ k, w j k * Real.cos (ρ + θ k - θ j) := rfl
@[simp, grind =] lemma slLinearPhase1_apply (θ : Fin n → ℝ) (j : Fin n) :
    slLinearPhase1 p w ρ θ j = (∑ k, w j k * Real.sin (ρ + θ k - θ j)) -
      (p.d / p.c) * ∑ k, w j k * Real.cos (ρ + θ k - θ j) := rfl
private lemma cexp_neg_mul_linearSLCoupling_torus (θ : Fin n → ℝ) (j : Fin n) :
    Complex.exp (-Complex.I * (θ j : ℂ)) * linearSLCoupling w ρ (stuartLandauTorus n p θ) j =
      ((p.limitCycleRadius * ∑ k, w j k * Real.cos (ρ + θ k - θ j) : ℝ) : ℂ) +
        ((p.limitCycleRadius * ∑ k, w j k * Real.sin (ρ + θ k - θ j) : ℝ) : ℂ) * Complex.I := by
  rw [linearSLCoupling_stuartLandauTorus_apply, Finset.mul_sum, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination (w j k : ℂ) * (p.limitCycleRadius : ℂ) * cexp_neg_mul_cexp_add (θ j) (ρ + θ k)
/-- Applying $T^+(\theta) \circ \Pi(\theta)$ to $G^{\mathrm{lin}}(e^{(0)}(\theta))$ yields
`Dynamics.slLinearPhase1`. -/
theorem slNetworkTangentInv_proj_linearSLCoupling (θ : Fin n → ℝ) : slNetworkTangentInv n p θ
      (slNetworkProj n p θ (linearSLCoupling w ρ (stuartLandauTorus n p θ))) =
      slLinearPhase1 p w ρ θ := by
  ext j; rw [slNetworkTangentInv_apply, slNetworkProj_apply, slTangentInv_slProj_apply,
    cexp_neg_mul_linearSLCoupling_torus, add_mul_I_re, add_mul_I_im, slLinearPhase1_apply]
  field_simp [limitCycleRadius_ne_zero p]
/-- Kuramoto–Sakaguchi normal form
$f^{(1)}_j(\theta) = K \sum_k w_{jk} \sin(\theta_k - \theta_j + C)$. -/
theorem slLinearPhase1_eq_kuramotoSakaguchi (θ : Fin n → ℝ) (j : Fin n) : slLinearPhase1 p w ρ θ j =
      p.phaseGain * ∑ k, w j k * Real.sin (θ k - θ j + p.phaseShift ρ) := by
  rw [slLinearPhase1_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hks := sin_sub_div_mul_cos_eq_phaseGain_mul_sin p ρ (θ k - θ j)
  rw [show ρ + (θ k - θ j) = ρ + θ k - θ j by ring] at hks; linear_combination w j k * hks
/-- Co-rotating uniform phase-shift invariance of `Dynamics.slLinearPhase1`. -/
theorem slLinearPhase1_add_const (θ : Fin n → ℝ) (α : ℝ) :
    slLinearPhase1 p w ρ (fun k ↦ θ k + α) = slLinearPhase1 p w ρ θ := by
  ext j; simp only [slLinearPhase1_apply]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by
      rw [show ρ + (θ k + α) - (θ j + α) = ρ + θ k - θ j by ring])
    (congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
      rw [show ρ + (θ k + α) - (θ j + α) = ρ + θ k - θ j by ring]))
/-- `Dynamics.slLinearPhase1` is smooth ($C^\infty$) over $\mathbb{R}$. -/
theorem contDiff_slLinearPhase1 : ContDiff ℝ ⊤ (slLinearPhase1 p w ρ) := by
  rw [contDiff_pi]; intro j
  let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have harg (k : Fin n) : ContDiff ℝ ⊤ (fun θ : Fin n → ℝ ↦ ρ + θ k - θ j) := (contDiff_const.add
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff).sub pj.contDiff
  exact (ContDiff.sum fun k _ ↦ contDiff_const.mul (Real.contDiff_sin.comp (harg k))).sub
    (contDiff_const.mul
      (ContDiff.sum fun k _ ↦ contDiff_const.mul (Real.contDiff_cos.comp (harg k))))
/-- Directional derivative of `Dynamics.slLinearPhase1` along any uniform rotation vanishes. -/
theorem fderiv_slLinearPhase1_const (θ : Fin n → ℝ) (ω₀ : ℝ) :
    fderiv ℝ (slLinearPhase1 p w ρ) θ (fun _ ↦ ω₀) = 0 :=
  fderiv_const_of_shift_invariant ((contDiff_slLinearPhase1 p w ρ).differentiable (by simp) θ)
    (slLinearPhase1_add_const p w ρ θ) ω₀
end LinearCoupling

/-- For straight isochrons ($d = 0$), `Dynamics.slLinearPhase1` simplifies to pure sine coupling. -/
theorem slLinearPhase1_of_d_eq_zero {n : ℕ} {p : StuartLandauOscillator} (hd : p.d = 0)
    (w : Fin n → Fin n → ℝ) (ρ : ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    slLinearPhase1 p w ρ θ j = ∑ k, w j k * Real.sin (ρ + θ k - θ j) := by simp [hd]

/-! ### 3. First-Order Torus Deformation and Exact Homological Solution -/

section FirstOrderDeformation
variable {n : ℕ} (p : StuartLandauOscillator) (w : Fin n → Fin n → ℝ) (ρ : ℝ)

/-- Auxiliary resonant cosine sum
$\tilde{h}_{1j}(\theta) = \sum_k w_{jk} \cos(\rho + \theta_k - \theta_j)$. -/
noncomputable def slHTilde (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ ∑ k, w j k * Real.cos (ρ + θ k - θ j)
lemma slHTilde_def (θ : Fin n → ℝ) :
    slHTilde w ρ θ = fun j ↦ ∑ k, w j k * Real.cos (ρ + θ k - θ j) := rfl
@[simp, grind =] lemma slHTilde_apply (θ : Fin n → ℝ) (j : Fin n) :
    slHTilde w ρ θ j = ∑ k, w j k * Real.cos (ρ + θ k - θ j) := rfl
/-- Co-rotating uniform phase-shift invariance of `Dynamics.slHTilde`. -/
theorem slHTilde_add_const (θ : Fin n → ℝ) (α : ℝ) :
    slHTilde w ρ (fun k ↦ θ k + α) = slHTilde w ρ θ := by
  ext j; simp only [slHTilde_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show ρ + (θ k + α) - (θ j + α) = ρ + θ k - θ j by ring]
/-- `Dynamics.slHTilde` is smooth ($C^\infty$) over $\mathbb{R}$. -/
theorem contDiff_slHTilde : ContDiff ℝ ⊤ (slHTilde w ρ) := by
  rw [contDiff_pi]; intro j
  refine ContDiff.sum fun k _ ↦ contDiff_const.mul (Real.contDiff_cos.comp ?_)
  exact (contDiff_const.add
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff).sub
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff
/-- Directional derivative of `Dynamics.slHTilde` along any uniform rotation vector vanishes. -/
theorem fderiv_slHTilde_const (θ : Fin n → ℝ) (ω₀ : ℝ) :
    fderiv ℝ (slHTilde w ρ) θ (fun _ ↦ ω₀) = 0 :=
  fderiv_const_of_shift_invariant ((contDiff_slHTilde w ρ).differentiable (by simp) θ)
    (slHTilde_add_const w ρ θ) ω₀
private lemma hasFDerivAt_slHTilde_coord (θ : Fin n → ℝ) (j : Fin n) :
    HasFDerivAt (fun ϑ : Fin n → ℝ ↦ slHTilde w ρ ϑ j)
      (∑ k : Fin n, (w j k * Real.sin (ρ + θ k - θ j)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k)) θ := by
  rw [show (fun ϑ : Fin n → ℝ ↦ slHTilde w ρ ϑ j) =
      ∑ k : Fin n, fun ϑ : Fin n → ℝ ↦ w j k * Real.cos (ρ + ϑ k - ϑ j) by
    ext ϑ; simp [Finset.sum_apply]]
  refine HasFDerivAt.sum fun k _ ↦ ?_
  let pk := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have harg : HasFDerivAt (fun ϑ : Fin n → ℝ ↦ ρ + ϑ k - ϑ j) (pk - pj) θ :=
    ((pk.hasFDerivAt.sub pj.hasFDerivAt).const_add ρ).congr_of_eventuallyEq
      (Eventually.of_forall fun ϑ ↦ by dsimp [pk, pj]; ring)
  have hcos : HasFDerivAt (Real.cos ∘ fun ϑ : Fin n → ℝ ↦ ρ + ϑ k - ϑ j)
      ((-Real.sin (ρ + θ k - θ j)) • (pk - pj)) θ :=
    (Real.hasDerivAt_cos (ρ + θ k - θ j)).comp_hasFDerivAt θ harg
  have hcos' : HasFDerivAt (fun ϑ : Fin n → ℝ ↦ Real.cos (ρ + ϑ k - ϑ j))
      ((-Real.sin (ρ + θ k - θ j)) • (pk - pj)) θ := hcos
  refine (hcos'.const_mul (w j k)).congr_fderiv ?_
  ext u
  simp only [smul_apply, sub_apply, pk, pj, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
/-- Explicit directional derivative of `Dynamics.slHTilde`:
$\mathrm{d}\tilde{h}_1(\theta)[u]_j = \sum_k w_{jk} \sin(\rho + \theta_k - \theta_j)(u_j - u_k)$. -/
theorem fderiv_slHTilde_apply (θ u : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (slHTilde w ρ) θ u j = ∑ k, w j k * Real.sin (ρ + θ k - θ j) * (u j - u k) := by
  rw [(hasFDerivAt_pi.mpr (hasFDerivAt_slHTilde_coord w ρ θ)).fderiv]; simp [smul_eq_mul]

/-- First-order Floquet-normal coordinate
$h^{(1)}_j(\theta) = \frac{R}{2 a c}\tilde{h}_{1j}(\theta)$. -/
noncomputable def slNormalCoord1 (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (p.limitCycleRadius / (2 * p.a * p.c)) * slHTilde w ρ θ j
lemma slNormalCoord1_def (θ : Fin n → ℝ) : slNormalCoord1 p w ρ θ =
    fun j ↦ (p.limitCycleRadius / (2 * p.a * p.c)) * slHTilde w ρ θ j := rfl
@[simp, grind =] lemma slNormalCoord1_apply (θ : Fin n → ℝ) (j : Fin n) :
    slNormalCoord1 p w ρ θ j = (p.limitCycleRadius / (2 * p.a * p.c)) * slHTilde w ρ θ j := rfl
private lemma contDiff_slNormalCoord1 : ContDiff ℝ ⊤ (slNormalCoord1 p w ρ) := by
  rw [show slNormalCoord1 p w ρ = (p.limitCycleRadius / (2 * p.a * p.c)) • slHTilde w ρ by
    ext θ j; simp [Pi.smul_apply, smul_eq_mul]]
  exact contDiff_const.smul (contDiff_slHTilde w ρ)

/-- First-order invariant-torus embedding deformation
$e^{(1)}_j(\theta) = \frac{(c + i d) R}{2 a c} e^{i \theta_j} \tilde{h}_{1j}(\theta)$. -/
noncomputable def slLinearEmbedding1 (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) / (2 * p.a * p.c : ℂ)) *
    Complex.exp (Complex.I * (θ j : ℂ)) * (slHTilde w ρ θ j : ℂ)
lemma slLinearEmbedding1_def (θ : Fin n → ℝ) : slLinearEmbedding1 p w ρ θ =
    fun j ↦ (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) /
      (2 * p.a * p.c : ℂ)) * Complex.exp (Complex.I * (θ j : ℂ)) * (slHTilde w ρ θ j : ℂ) := rfl
@[simp, grind =] lemma slLinearEmbedding1_apply (θ : Fin n → ℝ) (j : Fin n) :
    slLinearEmbedding1 p w ρ θ j =
      (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) / (2 * p.a * p.c : ℂ)) *
        Complex.exp (Complex.I * (θ j : ℂ)) * (slHTilde w ρ θ j : ℂ) := rfl
/-- Evaluating `Dynamics.splitEmbedding` with $g^{(1)} = 0$ and `Dynamics.slNormalCoord1` yields
`Dynamics.slLinearEmbedding1`. -/
theorem splitEmbedding_zero_slNormalCoord1 (θ : Fin n → ℝ) :
    splitEmbedding (slNetworkTangent n p) (slNetworkNormal n p) 0 (slNormalCoord1 p w ρ) θ =
      slLinearEmbedding1 p w ρ θ := by
  ext j; rw [splitEmbedding_zero_left, slNetworkNormal_apply, slNormal_apply, slNormalCoord1_apply,
    slLinearEmbedding1_apply, Complex.real_smul, slHTilde_apply]; push_cast; ring
/-- `Dynamics.slLinearEmbedding1` is smooth ($C^\infty$) over $\mathbb{R}$. -/
theorem contDiff_slLinearEmbedding1 : ContDiff ℝ ⊤ (slLinearEmbedding1 p w ρ) := by
  rw [contDiff_pi]; intro j
  let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  exact (contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp pj.contDiff)))).mul
    (Complex.ofRealCLM.contDiff.comp (pj.contDiff.comp (contDiff_slHTilde w ρ)))
/-- Exact first-order homological equation
$\mathcal{L}(e^{(1)}, f^{(1)})(\theta) = \eta^{(1)}(\theta)$. -/
theorem homologicalLHS_stuartLandau_linear1 (θ : Fin n → ℝ) :
    homologicalLHS (stuartLandauNetworkField n p) (stuartLandauTorus n p)
        (fun _ _ ↦ p.limitCycleFreq) (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ =
      inhomogeneity1 (linearSLCoupling w ρ) (stuartLandauTorus n p) θ := by
  rw [show slLinearEmbedding1 p w ρ =
      splitEmbedding (slNetworkTangent n p) (slNetworkNormal n p) 0 (slNormalCoord1 p w ρ) from
    funext fun ϑ ↦ (splitEmbedding_zero_slNormalCoord1 p w ρ ϑ).symm]
  have hh_diff := (contDiff_slNormalCoord1 p w ρ).differentiable (by simp) θ
  rw [homologicalLHS_splitEmbedding_zero_tangential_iff
    (isFloquetSplitting_stuartLandauNetwork n p) (slLinearPhase1 p w ρ)
    (inhomogeneity1 (linearSLCoupling w ρ) (stuartLandauTorus n p)) hh_diff]
  refine ⟨by rw [inhomogeneity1_apply, slNetworkTangentInv_proj_linearSLCoupling], ?_⟩
  have hshift (α : ℝ) : slNormalCoord1 p w ρ (fun k ↦ θ k + α) = slNormalCoord1 p w ρ θ := by
    ext j; rw [slNormalCoord1_apply, slNormalCoord1_apply]
    exact congrArg _ (congrFun (slHTilde_add_const w ρ θ α) j)
  rw [fderiv_const_of_shift_invariant hh_diff hshift p.limitCycleFreq, zero_sub]; ext j
  rw [Pi.neg_apply, slNetworkFloquet_apply, floquetExp_def, slNormalCoord1_apply,
    slNetworkNormalInv_apply, Pi.sub_apply, slNetworkProj_apply, slNormalInv_sub_slProj_apply,
    inhomogeneity1_apply, cexp_neg_mul_linearSLCoupling_torus, add_mul_I_re, slHTilde_apply]
  field_simp [p.a_pos.ne', p.c_ne_zero]
/-- First-order conjugacy residual theorem: truncating at $e^{(0)} + \varepsilon e^{(1)}$ and
$\omega + \varepsilon f^{(1)}$ leaves an $O(\varepsilon^2)$ residual as $\varepsilon \to 0$. -/
theorem isBigO_conjugacyResidual_stuartLandau_linear1 (θ : Fin n → ℝ) : (fun ε : ℝ ↦
      conjugacyResidual (coupledOscillatorField (stuartLandauField p) (linearSLCoupling w ρ) ε)
        (truncSeries1 (stuartLandauTorus n p) (slLinearEmbedding1 p w ρ) ε)
        (truncSeries1 (fun _ _ ↦ p.limitCycleFreq) (slLinearPhase1 p w ρ) ε) θ)
      =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by
  have hfield (ε : ℝ) : coupledOscillatorField (stuartLandauField p) (linearSLCoupling w ρ) ε =
      fun x ↦ stuartLandauNetworkField n p x + ε • linearSLCoupling w ρ x := by ext; simp
  simp_rw [hfield]
  exact (isBigO_conjugacyResidual_truncSeries1_iff
    ((contDiff_stuartLandauNetworkField n p).of_le (by simp))
    ((contDiff_linearSLCoupling w ρ).of_le (by simp))
    (hasFDerivAt_stuartLandauTorus n p θ).differentiableAt
    ((contDiff_slLinearEmbedding1 p w ρ).differentiable (by simp) θ)
    (conjugacyResidual_stuartLandauNetwork_eq_zero n p θ)).mpr
    (homologicalLHS_stuartLandau_linear1 p w ρ θ)
end FirstOrderDeformation

/-! ### 4. Second-Order Inhomogeneity Terms $U$, $V$, $W$ and General-$(c, d)$ Projections -/

section SecondOrderProjections
variable {n : ℕ} (p : StuartLandauOscillator) (w : Fin n → Fin n → ℝ) (ρ : ℝ)

/-- Explicit coordinate formula for
$U(\theta)_j = \mathrm{d}G^{\mathrm{lin}}(e^{(0)}(\theta))[e^{(1)}(\theta)]_j$. -/
theorem inhomU_linearSLCoupling_apply (θ : Fin n → ℝ) (j : Fin n) :
    inhomU (linearSLCoupling w ρ) (stuartLandauTorus n p) (slLinearEmbedding1 p w ρ) θ j =
      (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) / (2 * p.a * p.c : ℂ)) *
        ∑ k, (w j k : ℂ) * (slHTilde w ρ θ k : ℂ) *
          Complex.exp (Complex.I * ((ρ + θ k : ℝ) : ℂ)) := by
  rw [inhomU_apply, fderiv_linearSLCoupling_apply, linearSLCoupling_apply, Finset.mul_sum,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [slLinearEmbedding1_apply]
  have hexp : Complex.exp (Complex.I * (ρ : ℂ)) * Complex.exp (Complex.I * (θ k : ℂ)) =
      Complex.exp (Complex.I * ((ρ + θ k : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) /
    (2 * p.a * p.c : ℂ)) * (w j k : ℂ) * (slHTilde w ρ θ k : ℂ) * hexp
private lemma cexp_neg_mul_inhomU_apply (θ : Fin n → ℝ) (j : Fin n) :
    Complex.exp (-Complex.I * (θ j : ℂ)) *
        inhomU (linearSLCoupling w ρ) (stuartLandauTorus n p) (slLinearEmbedding1 p w ρ) θ j =
      ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (((p.limitCycleRadius / (2 * p.a * p.c) : ℝ) : ℂ) *
          ∑ k, ((w j k * slHTilde w ρ θ k : ℝ) : ℂ) *
            ((Real.cos (θ k - θ j + ρ) : ℂ) + (Real.sin (θ k - θ j + ρ) : ℂ) * Complex.I)) := by
  rw [inhomU_linearSLCoupling_apply]
  have hsum : Complex.exp (-Complex.I * (θ j : ℂ)) * (∑ k, (w j k : ℂ) * (slHTilde w ρ θ k : ℂ) *
        Complex.exp (Complex.I * ((ρ + θ k : ℝ) : ℂ))) =
      ∑ k, ((w j k * slHTilde w ρ θ k : ℝ) : ℂ) *
        ((Real.cos (θ k - θ j + ρ) : ℂ) + (Real.sin (θ k - θ j + ρ) : ℂ) * Complex.I) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he := cexp_neg_mul_cexp_add (θ j) (ρ + θ k)
    rw [show ρ + θ k - θ j = θ k - θ j + ρ by ring] at he
    rw [Complex.ofReal_mul]; linear_combination (w j k : ℂ) * (slHTilde w ρ θ k : ℂ) * he
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) /
    (2 * p.a * p.c : ℂ)) * hsum
/-- General-$(c, d)$ tangential projection of $U(\theta)$. -/
theorem slLinearProjU_apply (θ : Fin n → ℝ) (j : Fin n) : slNetworkTangentInv n p θ
        (slNetworkProj n p θ
          (inhomU (linearSLCoupling w ρ) (stuartLandauTorus n p) (slLinearEmbedding1 p w ρ) θ)) j =
      (1 / (2 * p.a)) * (1 + p.d ^ 2 / p.c ^ 2) *
        ∑ k, w j k * slHTilde w ρ θ k * Real.sin (θ k - θ j + ρ) := by
  rw [slNetworkTangentInv_apply, slNetworkProj_apply, slTangentInv_slProj_apply,
    cexp_neg_mul_inhomU_apply, im_sub_div_re_c_add_d_I_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, ← Complex.imCLM_apply, map_sum]
  simp only [Complex.imCLM_apply, ofReal_mul_add_mul_I_im]
  field_simp [p.a_pos.ne', p.c_ne_zero, limitCycleRadius_ne_zero p]
/-- Specialization of `Dynamics.slLinearProjU_apply` when $w_{jj} = 0$. -/
theorem slLinearProjU_apply_of_diag_zero (θ : Fin n → ℝ) {j : Fin n} (hw : w j j = 0) :
    slNetworkTangentInv n p θ (slNetworkProj n p θ
          (inhomU (linearSLCoupling w ρ) (stuartLandauTorus n p) (slLinearEmbedding1 p w ρ) θ)) j =
      (1 / (2 * p.a)) * (1 + p.d ^ 2 / p.c ^ 2) *
        ∑ k ∈ Finset.univ.erase j, w j k * slHTilde w ρ θ k * Real.sin (θ k - θ j + ρ) := by
  rw [slLinearProjU_apply]; congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hw, zero_mul, zero_mul, zero_add]

private lemma fderiv_slLinearEmbedding1_apply (θ u : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (slLinearEmbedding1 p w ρ) θ u j =
      (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) / (2 * p.a * p.c : ℂ)) *
        Complex.exp (Complex.I * (θ j : ℂ)) *
        (Complex.I * (slHTilde w ρ θ j : ℂ) * (u j : ℂ) + (fderiv ℝ (slHTilde w ρ) θ u j : ℂ)) := by
  let A : ℂ := ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) / (2 * p.a * p.c : ℂ)
  let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  let pjC := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ j : ℂ))) (θ j) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I (θ j) := by
      simpa only [Complex.ofReal_one, mul_one] using
        ((hasDerivAt_id' (θ j)).ofReal_comp).const_mul Complex.I
    simpa only [mul_comm] using hlin.cexp
  have hexp := hexp_d.hasFDerivAt.comp θ pj.hasFDerivAt
  have hh_diff := (contDiff_slHTilde w ρ).differentiable (by simp) θ
  have hh := Complex.ofRealCLM.hasFDerivAt.comp θ (pj.hasFDerivAt.comp θ hh_diff.hasFDerivAt)
  have h1 : HasFDerivAt (fun ϑ ↦ slLinearEmbedding1 p w ρ ϑ j) _ θ :=
    ((hexp.mul hh).const_mul A).congr_of_eventuallyEq
      (Eventually.of_forall fun ϑ ↦ by dsimp [pj, A]; ring)
  have he1_diff := (contDiff_slLinearEmbedding1 p w ρ).differentiable (by simp) θ
  have h2 := pjC.hasFDerivAt.comp θ he1_diff.hasFDerivAt
  have heq := DFunLike.congr_fun (h2.unique h1) u
  simp only [ContinuousLinearMap.comp_apply, pjC, ContinuousLinearMap.proj_apply, smul_apply,
    add_apply, ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, pj, Complex.real_smul, A] at heq
  linear_combination heq
/-- Explicit coordinate formula for
$V(\theta)_j = -\mathrm{d}e^{(1)}(\theta)[f^{(1)}(\theta)]_j$. -/
theorem inhomV_slLinearEmbedding1_apply (θ : Fin n → ℝ) (j : Fin n) :
    inhomV (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ j =
      -((((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) / (2 * p.a * p.c : ℂ)) *
        Complex.exp (Complex.I * (θ j : ℂ)) *
        (Complex.I * (slHTilde w ρ θ j : ℂ) * (slLinearPhase1 p w ρ θ j : ℂ) +
          (fderiv ℝ (slHTilde w ρ) θ (slLinearPhase1 p w ρ θ) j : ℂ))) := by
  rw [inhomV_apply, Pi.neg_apply, fderiv_slLinearEmbedding1_apply]
private lemma cexp_neg_mul_inhomV_apply (θ : Fin n → ℝ) (j : Fin n) :
    Complex.exp (-Complex.I * (θ j : ℂ)) *
        inhomV (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ j =
      ((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (-(((p.limitCycleRadius / (2 * p.a * p.c) : ℝ) : ℂ) *
          (((fderiv ℝ (slHTilde w ρ) θ (slLinearPhase1 p w ρ θ) j : ℝ) : ℂ) +
            ((slHTilde w ρ θ j * slLinearPhase1 p w ρ θ j : ℝ) : ℂ) * Complex.I))) := by
  rw [inhomV_slLinearEmbedding1_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_mul]
  linear_combination -((((p.c : ℂ) + (p.d : ℂ) * Complex.I) * (p.limitCycleRadius : ℂ) /
    (2 * p.a * p.c : ℂ)) * (Complex.I * (slHTilde w ρ θ j : ℂ) * (slLinearPhase1 p w ρ θ j : ℂ) +
      (fderiv ℝ (slHTilde w ρ) θ (slLinearPhase1 p w ρ θ) j : ℂ))) * cexp_neg_mul_cexp_self (θ j)
/-- Repaired general-$(c, d)$ tangential projection of $V(\theta)$. -/
theorem slLinearProjV_apply (θ : Fin n → ℝ) (j : Fin n) : slNetworkTangentInv n p θ
        (slNetworkProj n p θ (inhomV (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ)) j =
      -(1 / (2 * p.a * p.c)) * (p.c + p.d ^ 2 / p.c) *
        slHTilde w ρ θ j * slLinearPhase1 p w ρ θ j := by
  rw [slNetworkTangentInv_apply, slNetworkProj_apply, slTangentInv_slProj_apply,
    cexp_neg_mul_inhomV_apply, im_sub_div_re_c_add_d_I_mul, Complex.neg_im, ofReal_mul_add_mul_I_im]
  field_simp [p.a_pos.ne', p.c_ne_zero, limitCycleRadius_ne_zero p]
/-- Equivalent simplified form of `Dynamics.slLinearProjV_apply`. -/
theorem slLinearProjV_apply' (θ : Fin n → ℝ) (j : Fin n) : slNetworkTangentInv n p θ
        (slNetworkProj n p θ (inhomV (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ)) j =
      -(1 / (2 * p.a)) * (1 + p.d ^ 2 / p.c ^ 2) * slHTilde w ρ θ j * slLinearPhase1 p w ρ θ j := by
  rw [slLinearProjV_apply]; field_simp [p.a_pos.ne', p.c_ne_zero]

/-- Explicit coordinate formula for
$W(\theta)_j = \frac{1}{2}\mathrm{d}^2F(e^{(0)}(\theta))[e^{(1)}(\theta), e^{(1)}(\theta)]_j$. -/
theorem inhomW_stuartLandau_linear_apply (θ : Fin n → ℝ) (j : Fin n) :
    inhomW (stuartLandauNetworkField n p) (stuartLandauTorus n p) (slLinearEmbedding1 p w ρ) θ j =
      ((p.c : ℂ) + (p.d : ℂ) * Complex.I) *
        (((3 * p.c ^ 2 + p.d ^ 2 : ℝ) : ℂ) + ((2 * p.c * p.d : ℝ) : ℂ) * Complex.I) *
        ((p.limitCycleRadius ^ 3 / (4 * p.a ^ 2 * p.c ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ j : ℂ)) * ((slHTilde w ρ θ j ^ 2 : ℝ) : ℂ) := by
  rw [inhomW_apply, Pi.smul_apply, fderiv_fderiv_stuartLandauNetworkField_diag_apply,
    fderiv_fderiv_stuartLandauField_diag, stuartLandauTorus_apply, stuartLandauCircle_def,
    slLinearEmbedding1_apply, Complex.real_smul]
  let β : ℂ := (p.c : ℂ) + (p.d : ℂ) * Complex.I
  have hstar_z : star ((p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))) =
      (p.limitCycleRadius : ℂ) * Complex.exp (-Complex.I * (θ j : ℂ)) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
  have hnorm_β : ‖β‖ ^ 2 = p.c ^ 2 + p.d ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [β, Complex.normSq_apply, sq]
  have hnorm_exp : ‖Complex.exp (Complex.I * (θ j : ℂ))‖ = 1 :=
    mul_comm Complex.I (θ j : ℂ) ▸ Complex.norm_exp_ofReal_mul_I (θ j)
  have hnorm_v : ‖(β * (p.limitCycleRadius : ℂ) / (2 * p.a * p.c : ℂ)) *
        Complex.exp (Complex.I * (θ j : ℂ)) * (slHTilde w ρ θ j : ℂ)‖ ^ 2 =
      (p.c ^ 2 + p.d ^ 2) * p.limitCycleRadius ^ 2 / (4 * p.a ^ 2 * p.c ^ 2) *
        slHTilde w ρ θ j ^ 2 := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, hnorm_exp, mul_one, mul_pow, div_pow, mul_pow,
      hnorm_β, show (2 * p.a * p.c : ℂ) = ((2 * p.a * p.c : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]; ring
  rw [hstar_z, hnorm_v]
  have hexp_cancel : Complex.exp (-Complex.I * (θ j : ℂ)) *
      Complex.exp (Complex.I * (θ j : ℂ)) ^ 2 = Complex.exp (Complex.I * (θ j : ℂ)) := by
    rw [sq, ← mul_assoc, cexp_neg_mul_cexp_self, one_mul]
  have hterm1 : 2 * β * ((p.limitCycleRadius : ℂ) * Complex.exp (-Complex.I * (θ j : ℂ))) *
      ((β * (p.limitCycleRadius : ℂ) / (2 * p.a * p.c : ℂ)) *
        Complex.exp (Complex.I * (θ j : ℂ)) * (slHTilde w ρ θ j : ℂ)) ^ 2 =
      2 * β * β ^ 2 * ((p.limitCycleRadius : ℂ) ^ 3 / (4 * (p.a : ℂ) ^ 2 * (p.c : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (θ j : ℂ)) * (slHTilde w ρ θ j : ℂ) ^ 2 := by
    linear_combination 2 * β * β ^ 2 * ((p.limitCycleRadius : ℂ) ^ 3 /
      (4 * (p.a : ℂ) ^ 2 * (p.c : ℂ) ^ 2)) * (slHTilde w ρ θ j : ℂ) ^ 2 * hexp_cancel
  rw [hterm1]; simp only [β]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p.a_pos.ne', Complex.ofReal_ne_zero.mpr p.c_ne_zero]
  ring_nf; rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul],
    Complex.I_sq]; ring
private lemma cexp_neg_mul_inhomW_apply (θ : Fin n → ℝ) (j : Fin n) :
    Complex.exp (-Complex.I * (θ j : ℂ)) * inhomW (stuartLandauNetworkField n p)
      (stuartLandauTorus n p) (slLinearEmbedding1 p w ρ) θ j = ((p.c : ℂ) + (p.d : ℂ) * Complex.I) *
      (((p.limitCycleRadius ^ 3 / (4 * p.a ^ 2 * p.c ^ 2) * slHTilde w ρ θ j ^ 2 : ℝ) : ℂ) *
        (((3 * p.c ^ 2 + p.d ^ 2 : ℝ) : ℂ) + ((2 * p.c * p.d : ℝ) : ℂ) * Complex.I)) := by
  rw [inhomW_stuartLandau_linear_apply,
    Complex.ofReal_mul (p.limitCycleRadius ^ 3 / (4 * p.a ^ 2 * p.c ^ 2)) (slHTilde w ρ θ j ^ 2)]
  linear_combination ((p.c : ℂ) + (p.d : ℂ) * Complex.I) *
    (((3 * p.c ^ 2 + p.d ^ 2 : ℝ) : ℂ) + ((2 * p.c * p.d : ℝ) : ℂ) * Complex.I) *
    ((p.limitCycleRadius ^ 3 / (4 * p.a ^ 2 * p.c ^ 2) : ℝ) : ℂ) *
    ((slHTilde w ρ θ j ^ 2 : ℝ) : ℂ) * cexp_neg_mul_cexp_self (θ j)
/-- Repaired general-$(c, d)$ tangential projection of $W(\theta)$. -/
theorem slLinearProjW_apply (θ : Fin n → ℝ) (j : Fin n) : slNetworkTangentInv n p θ
        (slNetworkProj n p θ (inhomW (stuartLandauNetworkField n p) (stuartLandauTorus n p)
            (slLinearEmbedding1 p w ρ) θ)) j =
      (p.d * (p.c ^ 2 + p.d ^ 2) / 2) * (p.limitCycleRadius / (p.a * p.c)) ^ 2 *
        (slHTilde w ρ θ j) ^ 2 := by
  rw [slNetworkTangentInv_apply, slNetworkProj_apply, slTangentInv_slProj_apply,
    cexp_neg_mul_inhomW_apply, im_sub_div_re_c_add_d_I_mul, ofReal_mul_add_mul_I_im]
  field_simp [p.a_pos.ne', p.c_ne_zero, limitCycleRadius_ne_zero p]; ring
end SecondOrderProjections

section SecondOrderCounterexamples
/-- Symmetric all-to-all unit coupling weights with zero self-coupling on `Fin 3`. -/
def allToAllUnitWeights : Fin 3 → Fin 3 → ℝ := fun j k ↦ if j = k then 0 else 1
lemma allToAllUnitWeights_def (j k : Fin 3) :
    allToAllUnitWeights j k = if j = k then 0 else 1 := rfl
@[simp, grind =] lemma allToAllUnitWeights_apply (j k : Fin 3) :
    allToAllUnitWeights j k = if j = k then 0 else 1 := rfl
private lemma allToAllUnitWeights_diag (j : Fin 3) : allToAllUnitWeights j j = 0 := by simp
/-- For straight isochrons ($d = 0$, $K = 1$), `\label{eq:finalT3_AppB}` matches
`Dynamics.slLinearProjV_apply`. -/
theorem slLinearProjV_eq_paperKFormula_of_d_eq_zero {n : ℕ} {p : StuartLandauOscillator}
    (hd : p.d = 0) (w : Fin n → Fin n → ℝ) (ρ : ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    slNetworkTangentInv n p θ
        (slNetworkProj n p θ (inhomV (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ)) j =
      -(p.phaseGain / (2 * p.a * p.c)) * (p.c + p.d ^ 2 / p.c) *
        slHTilde w ρ θ j * slLinearPhase1 p w ρ θ j := by
  rw [slLinearProjV_apply, phaseGain_of_d_eq_zero hd]
/-- Counterexample to the literal non-isochronous prefactor in `\label{eq:finalT3_AppB}` on
`Dynamics.shearedStuartLandau` with `Dynamics.allToAllUnitWeights` at
$\theta = (0, \pi / 4, \pi / 2)$. -/
theorem not_slLinearProjV_eq_paperKFormula : let θ : Fin 3 → ℝ := ![0, Real.pi / 4, Real.pi / 2]
    slNetworkTangentInv 3 shearedStuartLandau θ (slNetworkProj 3 shearedStuartLandau θ
          (inhomV (slLinearEmbedding1 shearedStuartLandau allToAllUnitWeights 0)
            (slLinearPhase1 shearedStuartLandau allToAllUnitWeights 0) θ)) 0 ≠
      -(shearedStuartLandau.phaseGain / (2 * shearedStuartLandau.a * shearedStuartLandau.c)) *
        (shearedStuartLandau.c + shearedStuartLandau.d ^ 2 / shearedStuartLandau.c) *
        slHTilde allToAllUnitWeights 0 θ 0 *
        slLinearPhase1 shearedStuartLandau allToAllUnitWeights 0 θ 0 := by
  intro θ heq; rw [slLinearProjV_apply] at heq
  have h0 : θ 0 = 0 := rfl; have h1 : θ 1 = Real.pi / 4 := rfl; have h2 : θ 2 = Real.pi / 2 := rfl
  have hw01 : allToAllUnitWeights 0 1 = 1 := rfl; have hw02 : allToAllUnitWeights 0 2 = 1 := rfl
  have hh_pos : 0 < slHTilde allToAllUnitWeights 0 θ 0 := by
    rw [slHTilde_apply, Fin.sum_univ_three, h0, h1, h2, allToAllUnitWeights_diag, hw01, hw02]
    norm_num [Real.cos_pi_div_four, Real.cos_pi_div_two]
  have hf_pos : 0 < slLinearPhase1 shearedStuartLandau allToAllUnitWeights 0 θ 0 := by
    rw [slLinearPhase1_apply, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2,
      allToAllUnitWeights_diag, hw01, hw02, shearedStuartLandau_d, shearedStuartLandau_c]
    norm_num [Real.sin_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.cos_pi_div_two]
    linarith [Real.sqrt_pos.mpr zero_lt_two]
  have hK_ne : shearedStuartLandau.phaseGain ≠ 1 := by
    rw [Ne, phaseGain_eq_one_iff, shearedStuartLandau_d]; exact one_ne_zero
  have hc1 : -(1 / (2 * shearedStuartLandau.a * shearedStuartLandau.c)) *
      (shearedStuartLandau.c + shearedStuartLandau.d ^ 2 / shearedStuartLandau.c) = -1 := by
    norm_num [shearedStuartLandau_a, shearedStuartLandau_c, shearedStuartLandau_d]
  have hc2 : -(shearedStuartLandau.phaseGain /
        (2 * shearedStuartLandau.a * shearedStuartLandau.c)) *
      (shearedStuartLandau.c + shearedStuartLandau.d ^ 2 / shearedStuartLandau.c) =
      -shearedStuartLandau.phaseGain := by
    rw [shearedStuartLandau_a, shearedStuartLandau_c, shearedStuartLandau_d]; ring
  rw [hc1, hc2] at heq; have hprod_pos := mul_pos hh_pos hf_pos; exact hK_ne (by nlinarith)
/-- For straight isochrons ($d = 0$), the tangential projection of $W(\theta)$ vanishes
identically. -/
theorem slLinearProjW_eq_zero_of_d_eq_zero {n : ℕ} {p : StuartLandauOscillator} (hd : p.d = 0)
    (w : Fin n → Fin n → ℝ) (ρ : ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    slNetworkTangentInv n p θ (slNetworkProj n p θ
        (inhomW (stuartLandauNetworkField n p) (stuartLandauTorus n p)
          (slLinearEmbedding1 p w ρ) θ)) j = 0 := by rw [slLinearProjW_apply, hd]; ring
/-- Counterexample to the literal non-isochronous prefactor in `\label{eq:finalT2_AppB}` on
`Dynamics.shearedStuartLandau` with `Dynamics.allToAllUnitWeights` at `θ = 0, ρ = 0`. -/
theorem not_slLinearProjW_eq_paperFormula : slNetworkTangentInv 3 shearedStuartLandau 0
        (slNetworkProj 3 shearedStuartLandau 0
          (inhomW (stuartLandauNetworkField 3 shearedStuartLandau)
            (stuartLandauTorus 3 shearedStuartLandau)
            (slLinearEmbedding1 shearedStuartLandau allToAllUnitWeights 0) 0)) 0 ≠
      -shearedStuartLandau.d *
        (5 * shearedStuartLandau.c - shearedStuartLandau.d ^ 2 / shearedStuartLandau.c) *
        (shearedStuartLandau.limitCycleRadius /
          (shearedStuartLandau.a * shearedStuartLandau.c)) ^ 2 *
        (slHTilde allToAllUnitWeights 0 0 0) ^ 2 := by
  rw [slLinearProjW_apply]
  have hh : slHTilde allToAllUnitWeights 0 0 0 = 2 := by
    rw [slHTilde_apply, Fin.sum_univ_three]; norm_num [allToAllUnitWeights_apply]
  rw [hh, limitCycleRadius_shearedStuartLandau]
  norm_num [shearedStuartLandau_a, shearedStuartLandau_c, shearedStuartLandau_d]
end SecondOrderCounterexamples

/-! ### 5. Three-Oscillator Emergent Motifs $C$, $D$ and Second-Order Phase Reduction -/

section ThreeOscillatorMotifs
/-- Emergent indirect-pairwise motif
$\mathcal{C}_{jkjk} = \sin(2\rho) + \sin(2(\theta_k - \theta_j))$. -/
noncomputable def slMotifDiagC (ρ θ_j θ_k : ℝ) : ℝ := Real.sin (2 * ρ) + Real.sin (2 * (θ_k - θ_j))
lemma slMotifDiagC_def (ρ θ_j θ_k : ℝ) :
    slMotifDiagC ρ θ_j θ_k = Real.sin (2 * ρ) + Real.sin (2 * (θ_k - θ_j)) := rfl
/-- Emergent length-two path nonpairwise motif
$\mathcal{C}_{jkkl} = \sin(\theta_l - \theta_j + 2\rho) + \sin(2\theta_k - \theta_l - \theta_j)$. -/
noncomputable def slMotifPathC (ρ θ_j θ_k θ_l : ℝ) : ℝ :=
  Real.sin (θ_l - θ_j + 2 * ρ) + Real.sin (2 * θ_k - θ_l - θ_j)
lemma slMotifPathC_def (ρ θ_j θ_k θ_l : ℝ) : slMotifPathC ρ θ_j θ_k θ_l =
    Real.sin (θ_l - θ_j + 2 * ρ) + Real.sin (2 * θ_k - θ_l - θ_j) := rfl
/-- Emergent second-harmonic pairwise motif
$\mathcal{D}_{jkjk} = \sin(2(\theta_k - \theta_j) + 2\rho)$. -/
noncomputable def slMotifDiagD (ρ θ_j θ_k : ℝ) : ℝ := Real.sin (2 * (θ_k - θ_j) + 2 * ρ)
lemma slMotifDiagD_def (ρ θ_j θ_k : ℝ) :
    slMotifDiagD ρ θ_j θ_k = Real.sin (2 * (θ_k - θ_j) + 2 * ρ) := rfl
/-- Emergent symmetric $(1, 1, -2)$ nonpairwise motif
$\mathcal{D}_{jkjl} = \sin(\theta_k + \theta_l - 2\theta_j + 2\rho)$. -/
noncomputable def slMotifSymD (ρ θ_j θ_k θ_l : ℝ) : ℝ := Real.sin (θ_k + θ_l - 2 * θ_j + 2 * ρ)
lemma slMotifSymD_def (ρ θ_j θ_k θ_l : ℝ) :
    slMotifSymD ρ θ_j θ_k θ_l = Real.sin (θ_k + θ_l - 2 * θ_j + 2 * ρ) := rfl
private lemma slMotifSymD_comm (ρ θ_j θ_k θ_l : ℝ) :
    slMotifSymD ρ θ_j θ_l θ_k = slMotifSymD ρ θ_j θ_k θ_l := by
  rw [slMotifSymD_def, slMotifSymD_def]; congr 1; ring
private lemma two_cos_diagC (ρ a b : ℝ) :
    2 * Real.cos (ρ + a - b) * Real.sin (b - a + ρ) = slMotifDiagC ρ a b := by
  rw [slMotifDiagC_def, show 2 * ρ = (b - a + ρ) + (ρ + a - b) by ring,
    show 2 * (b - a) = (b - a + ρ) - (ρ + a - b) by ring,
    Real.sin_add (b - a + ρ) (ρ + a - b), Real.sin_sub (b - a + ρ) (ρ + a - b)]; ring
private lemma two_cos_pathC (ρ a b c : ℝ) :
    2 * Real.cos (ρ + c - b) * Real.sin (b - a + ρ) = slMotifPathC ρ a b c := by
  rw [slMotifPathC_def, show c - a + 2 * ρ = (b - a + ρ) + (ρ + c - b) by ring,
    show 2 * b - c - a = (b - a + ρ) - (ρ + c - b) by ring,
    Real.sin_add (b - a + ρ) (ρ + c - b), Real.sin_sub (b - a + ρ) (ρ + c - b)]; ring
private lemma two_cos_diagD (ρ a b : ℝ) :
    2 * Real.cos (ρ + b - a) * Real.sin (ρ + b - a) = slMotifDiagD ρ a b := by
  rw [slMotifDiagD_def, show 2 * (b - a) + 2 * ρ = 2 * (ρ + b - a) by ring, Real.sin_two_mul]; ring

section Phase2AndEmbedding2
variable (p : StuartLandauOscillator) (w : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (θ : Fin 3 → ℝ)

/-- Second-order reduced phase velocity $f^{(2)}$ for a three-oscillator straight-isochron
Stuart–Landau network without self-coupling, decomposed into emergent $C$ and $D$ motifs. -/
noncomputable def slLinearPhase2 : Fin 3 → ℝ := fun j ↦ (1 / (4 * p.a)) *
  ((∑ k ∈ Finset.univ.erase j, w j k * w k j * slMotifDiagC ρ (θ j) (θ k)) +
    (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
      w j k * w k l * slMotifPathC ρ (θ j) (θ k) (θ l)) -
    (∑ k ∈ Finset.univ.erase j, w j k ^ 2 * slMotifDiagD ρ (θ j) (θ k)) -
    (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
      w j k * w j l * slMotifSymD ρ (θ j) (θ k) (θ l)))
lemma slLinearPhase2_def : slLinearPhase2 p w ρ θ = fun j ↦ (1 / (4 * p.a)) *
    ((∑ k ∈ Finset.univ.erase j, w j k * w k j * slMotifDiagC ρ (θ j) (θ k)) +
      (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        w j k * w k l * slMotifPathC ρ (θ j) (θ k) (θ l)) -
      (∑ k ∈ Finset.univ.erase j, w j k ^ 2 * slMotifDiagD ρ (θ j) (θ k)) -
      (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
        w j k * w j l * slMotifSymD ρ (θ j) (θ k) (θ l))) := rfl
@[simp, grind =] lemma slLinearPhase2_apply (j : Fin 3) :
    slLinearPhase2 p w ρ θ j = (1 / (4 * p.a)) *
      ((∑ k ∈ Finset.univ.erase j, w j k * w k j * slMotifDiagC ρ (θ j) (θ k)) +
        (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          w j k * w k l * slMotifPathC ρ (θ j) (θ k) (θ l)) -
        (∑ k ∈ Finset.univ.erase j, w j k ^ 2 * slMotifDiagD ρ (θ j) (θ k)) -
        (∑ k ∈ Finset.univ.erase j, ∑ l ∈ (Finset.univ.erase j).erase k,
          w j k * w j l * slMotifSymD ρ (θ j) (θ k) (θ l))) := rfl
private lemma slLinearPhase2_triple {i k l : Fin 3} (hkl : k ≠ l)
    (hi : (Finset.univ.erase i : Finset (Fin 3)) = {k, l})
    (hik : ((Finset.univ.erase i).erase k : Finset (Fin 3)) = {l})
    (hil : ((Finset.univ.erase i).erase l : Finset (Fin 3)) = {k}) :
    slLinearPhase2 p w ρ θ i = (1 / (4 * p.a)) * (w i k * w k i * slMotifDiagC ρ (θ i) (θ k) +
      w i k * w k l * slMotifPathC ρ (θ i) (θ k) (θ l) +
      w i l * w l i * slMotifDiagC ρ (θ i) (θ l) +
      w i l * w l k * slMotifPathC ρ (θ i) (θ l) (θ k) - w i k ^ 2 * slMotifDiagD ρ (θ i) (θ k) -
      2 * w i k * w i l * slMotifSymD ρ (θ i) (θ k) (θ l) -
      w i l ^ 2 * slMotifDiagD ρ (θ i) (θ l)) := by
  rw [slLinearPhase2_apply, hi, Finset.sum_pair hkl, Finset.sum_pair hkl, Finset.sum_pair hkl,
    Finset.sum_pair hkl, ← hi, hik, hil, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton, slMotifSymD_comm ρ (θ i) (θ k) (θ l)]; ring
/-- Explicit expansion of `Dynamics.slLinearPhase2` at oscillator `0`, matching
`\label{eq:explicit_f2_first_component}` and `\label{eq:explicit_second_order_first_component}`. -/
theorem slLinearPhase2_zero : slLinearPhase2 p w ρ θ 0 = (1 / (4 * p.a)) *
    (w 0 1 * w 1 0 * slMotifDiagC ρ (θ 0) (θ 1) + w 0 1 * w 1 2 * slMotifPathC ρ (θ 0) (θ 1) (θ 2) +
      w 0 2 * w 2 0 * slMotifDiagC ρ (θ 0) (θ 2) +
      w 0 2 * w 2 1 * slMotifPathC ρ (θ 0) (θ 2) (θ 1) - w 0 1 ^ 2 * slMotifDiagD ρ (θ 0) (θ 1) -
      2 * w 0 1 * w 0 2 * slMotifSymD ρ (θ 0) (θ 1) (θ 2) -
      w 0 2 ^ 2 * slMotifDiagD ρ (θ 0) (θ 2)) :=
  slLinearPhase2_triple p w ρ θ (by decide) (by decide) (by decide) (by decide)

private noncomputable abbrev slInhom2 :=
  inhomogeneity2 (stuartLandauNetworkField 3 p) (linearSLCoupling w ρ) (stuartLandauTorus 3 p)
    (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ)

/-- Second-order Floquet-normal coordinate
$h^{(2)}(\theta) = \frac{1}{2a} N^+(\theta)(I - \Pi(\theta))\eta^{(2)}(\theta)$. -/
noncomputable def slNormalCoord2 : Fin 3 → ℝ :=
  let η₂ := inhomogeneity2 (stuartLandauNetworkField 3 p) (linearSLCoupling w ρ)
    (stuartLandauTorus 3 p) (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ
  (1 / (2 * p.a)) • slNetworkNormalInv 3 p θ (η₂ - slNetworkProj 3 p θ η₂)
lemma slNormalCoord2_def : slNormalCoord2 p w ρ θ =
    let η₂ := inhomogeneity2 (stuartLandauNetworkField 3 p) (linearSLCoupling w ρ)
      (stuartLandauTorus 3 p) (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ
    (1 / (2 * p.a)) • slNetworkNormalInv 3 p θ (η₂ - slNetworkProj 3 p θ η₂) := rfl
/-- Second-order invariant-torus embedding deformation
$e^{(2)} = N \cdot h^{(2)}$ ($g^{(2)} = 0$). -/
noncomputable def slLinearEmbedding2 : Fin 3 → ℂ :=
  splitEmbedding (slNetworkTangent 3 p) (slNetworkNormal 3 p) 0 (slNormalCoord2 p w ρ) θ
lemma slLinearEmbedding2_def : slLinearEmbedding2 p w ρ θ =
    splitEmbedding (slNetworkTangent 3 p) (slNetworkNormal 3 p) 0 (slNormalCoord2 p w ρ) θ := rfl
private lemma slNormalCoord2_eq_re (j : Fin 3) : slNormalCoord2 p w ρ θ j = (1 / (2 * p.a)) *
      ((1 / p.c) * (Complex.exp (-Complex.I * (θ j : ℂ)) * slInhom2 p w ρ θ j).re) := by
  simp only [slNormalCoord2, slInhom2, Pi.smul_apply, smul_eq_mul, slNetworkNormalInv_apply,
    Pi.sub_apply, slNetworkProj_apply, slNormalInv_sub_slProj_apply]
private lemma slNormalCoord2_add_const (α : ℝ) :
    slNormalCoord2 p w ρ (fun k ↦ θ k + α) = slNormalCoord2 p w ρ θ := by
  ext j; let θ' : Fin 3 → ℝ := fun k ↦ θ k + α
  rw [slNormalCoord2_eq_re p w ρ θ' j, slNormalCoord2_eq_re p w ρ θ j]; congr 3
  rw [slInhom2, inhomogeneity2_apply, inhomogeneity2_apply, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, mul_add, mul_add, mul_add, mul_add,
    cexp_neg_mul_inhomU_apply p w ρ θ' j, cexp_neg_mul_inhomU_apply p w ρ θ j,
    cexp_neg_mul_inhomV_apply p w ρ θ' j, cexp_neg_mul_inhomV_apply p w ρ θ j,
    fderiv_slHTilde_apply, fderiv_slHTilde_apply,
    cexp_neg_mul_inhomW_apply p w ρ θ' j, cexp_neg_mul_inhomW_apply p w ρ θ j,
    slHTilde_add_const w ρ θ α, slLinearPhase1_add_const p w ρ θ α]
  have hd1 (k : Fin 3) : θ' k - θ' j + ρ = θ k - θ j + ρ := by dsimp [θ']; ring
  have hd2 (k : Fin 3) : ρ + θ' k - θ' j = ρ + θ k - θ j := by dsimp [θ']; ring
  simp_rw [hd1, hd2]
private lemma contDiff_slNormalCoord2 : ContDiff ℝ ⊤ (slNormalCoord2 p w ρ) := by
  have he₀ : ContDiff ℝ ⊤ (stuartLandauTorus 3 p) := contDiff_pi.mpr fun k ↦ by
    rw [show (fun ϑ : Fin 3 → ℝ ↦ stuartLandauTorus 3 p ϑ k) = fun ϑ ↦
      (p.limitCycleRadius : ℂ) * Complex.exp (Complex.I * (ϑ k : ℂ)) by
      ext ϑ; rw [stuartLandauTorus_apply, stuartLandauCircle_def]]
    exact contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff)))
  have he₁ := contDiff_slLinearEmbedding1 p w ρ; have hf₁ := contDiff_slLinearPhase1 p w ρ
  have hF2 := ((contDiff_stuartLandauNetworkField 3 p).fderiv_right
    (m := (⊤ : WithTop ℕ∞)) (by simp)).fderiv_right (m := (⊤ : WithTop ℕ∞)) (by simp)
  have hη : ContDiff ℝ ⊤ (slInhom2 p w ρ) := by
    rw [show slInhom2 p w ρ = fun ϑ ↦ linearSLCoupling w ρ (slLinearEmbedding1 p w ρ ϑ) +
      -(fderiv ℝ (slLinearEmbedding1 p w ρ) ϑ (slLinearPhase1 p w ρ ϑ)) +
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (stuartLandauNetworkField 3 p)) (stuartLandauTorus 3 p ϑ)
        (slLinearEmbedding1 p w ρ ϑ) (slLinearEmbedding1 p w ρ ϑ) by ext; simp [slInhom2]]
    exact (((contDiff_linearSLCoupling w ρ).comp he₁).add
      (((he₁.fderiv_right (m := (⊤ : WithTop ℕ∞)) (by simp)).clm_apply hf₁).neg)).add
      ((((hF2.comp he₀).clm_apply he₁).clm_apply he₁).const_smul (1 / 2 : ℝ))
  rw [contDiff_pi]; intro j
  rw [show (fun ϑ ↦ slNormalCoord2 p w ρ ϑ j) = fun ϑ ↦ (1 / (2 * p.a)) * ((1 / p.c) *
    Complex.reCLM (Complex.exp (-Complex.I * (ϑ j : ℂ)) * slInhom2 p w ρ ϑ j)) from
    funext fun ϑ ↦ slNormalCoord2_eq_re p w ρ ϑ j]
  let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  let pjC := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j
  exact contDiff_const.mul (contDiff_const.mul (Complex.reCLM.contDiff.comp
    ((Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp pj.contDiff))).mul
      (pjC.contDiff.comp hη))))
/-- `Dynamics.slLinearEmbedding2` is smooth ($C^\infty$) over $\mathbb{R}$. -/
theorem contDiff_slLinearEmbedding2 : ContDiff ℝ ⊤ (slLinearEmbedding2 p w ρ) := by
  rw [contDiff_pi]; intro j; rw [show (fun ϑ : Fin 3 → ℝ ↦ slLinearEmbedding2 p w ρ ϑ j) = fun ϑ ↦
      (slNormalCoord2 p w ρ ϑ j : ℂ) *
        (((p.c : ℂ) + (p.d : ℂ) * Complex.I) * Complex.exp (Complex.I * (ϑ j : ℂ))) by
    ext ϑ; rw [slLinearEmbedding2_def, splitEmbedding_zero_left, slNetworkNormal_apply,
      slNormal_apply, Complex.real_smul]]
  let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
  exact (Complex.ofRealCLM.contDiff.comp (pj.contDiff.comp (contDiff_slNormalCoord2 p w ρ))).mul
    (contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp pj.contDiff))))
end Phase2AndEmbedding2

private lemma slLinearProjU_triple {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) {i k l : Fin 3}
    (hkl : k ≠ l) (hil : i ≠ l) (hik : i ≠ k) (hi : (Finset.univ.erase i : Finset (Fin 3)) = {k, l})
    (hk_er : (Finset.univ.erase k : Finset (Fin 3)) = {i, l})
    (hl_er : (Finset.univ.erase l : Finset (Fin 3)) = {i, k}) :
    slNetworkTangentInv 3 p θ (slNetworkProj 3 p θ
          (inhomU (linearSLCoupling w ρ) (stuartLandauTorus 3 p) (slLinearEmbedding1 p w ρ) θ)) i =
      (1 / (4 * p.a)) * (w i k * w k i * slMotifDiagC ρ (θ i) (θ k) +
        w i k * w k l * slMotifPathC ρ (θ i) (θ k) (θ l) +
        w i l * w l i * slMotifDiagC ρ (θ i) (θ l) +
        w i l * w l k * slMotifPathC ρ (θ i) (θ l) (θ k)) := by
  have hhk : slHTilde w ρ θ k =
      w k i * Real.cos (ρ + θ i - θ k) + w k l * Real.cos (ρ + θ l - θ k) := by
    rw [slHTilde_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hw k, zero_mul, zero_add,
      hk_er, Finset.sum_pair hil]
  have hhl : slHTilde w ρ θ l =
      w l i * Real.cos (ρ + θ i - θ l) + w l k * Real.cos (ρ + θ k - θ l) := by
    rw [slHTilde_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), hw l, zero_mul, zero_add,
      hl_er, Finset.sum_pair hik]
  have hcomb : w i k * slHTilde w ρ θ k * Real.sin (θ k - θ i + ρ) +
      w i l * slHTilde w ρ θ l * Real.sin (θ l - θ i + ρ) = (1 / 2) *
      (w i k * w k i * slMotifDiagC ρ (θ i) (θ k) +
        w i k * w k l * slMotifPathC ρ (θ i) (θ k) (θ l) +
        w i l * w l i * slMotifDiagC ρ (θ i) (θ l) +
        w i l * w l k * slMotifPathC ρ (θ i) (θ l) (θ k)) := by
    rw [hhk, hhl]; linear_combination (1 / 2 : ℝ) *
      (w i k * w k i * two_cos_diagC ρ (θ i) (θ k) +
        w i k * w k l * two_cos_pathC ρ (θ i) (θ k) (θ l) +
        w i l * w l i * two_cos_diagC ρ (θ i) (θ l) +
        w i l * w l k * two_cos_pathC ρ (θ i) (θ l) (θ k))
  rw [slLinearProjU_apply_of_diag_zero p w ρ θ (hw i), hd, hi, Finset.sum_pair hkl, hcomb]
  field_simp [p.a_pos.ne']; ring
/-- Explicit motif expansion of $(T^+(\theta) \circ \Pi(\theta))(U(\theta))_0$ for three
straight-isochron oscillators without self-coupling. -/
theorem slLinearProjU_fin3_zero {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    slNetworkTangentInv 3 p θ (slNetworkProj 3 p θ
          (inhomU (linearSLCoupling w ρ) (stuartLandauTorus 3 p) (slLinearEmbedding1 p w ρ) θ)) 0 =
      (1 / (4 * p.a)) * (w 0 1 * w 1 0 * slMotifDiagC ρ (θ 0) (θ 1) +
        w 0 1 * w 1 2 * slMotifPathC ρ (θ 0) (θ 1) (θ 2) +
        w 0 2 * w 2 0 * slMotifDiagC ρ (θ 0) (θ 2) +
        w 0 2 * w 2 1 * slMotifPathC ρ (θ 0) (θ 2) (θ 1)) :=
  slLinearProjU_triple hd hw ρ θ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
private lemma slLinearProjV_triple {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) {i k l : Fin 3}
    (hkl : k ≠ l) (hi : (Finset.univ.erase i : Finset (Fin 3)) = {k, l}) : slNetworkTangentInv 3 p θ
        (slNetworkProj 3 p θ (inhomV (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ)) i =
      -(1 / (4 * p.a)) * (w i k ^ 2 * slMotifDiagD ρ (θ i) (θ k) +
        2 * w i k * w i l * slMotifSymD ρ (θ i) (θ k) (θ l) +
        w i l ^ 2 * slMotifDiagD ρ (θ i) (θ l)) := by
  have h2 : Real.cos (ρ + θ k - θ i) * Real.sin (ρ + θ l - θ i) +
      Real.cos (ρ + θ l - θ i) * Real.sin (ρ + θ k - θ i) = slMotifSymD ρ (θ i) (θ k) (θ l) := by
    rw [slMotifSymD_def, show θ k + θ l - 2 * θ i + 2 * ρ = (ρ + θ l - θ i) + (ρ + θ k - θ i) by
      ring, Real.sin_add]; ring
  have hhi : slHTilde w ρ θ i =
      w i k * Real.cos (ρ + θ k - θ i) + w i l * Real.cos (ρ + θ l - θ i) := by
    rw [slHTilde_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hw i, zero_mul, zero_add,
      hi, Finset.sum_pair hkl]
  have hfi : (∑ m, w i m * Real.sin (ρ + θ m - θ i)) =
      w i k * Real.sin (ρ + θ k - θ i) + w i l * Real.sin (ρ + θ l - θ i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hw i, zero_mul, zero_add, hi,
      Finset.sum_pair hkl]
  have hcomb : slHTilde w ρ θ i * (∑ m, w i m * Real.sin (ρ + θ m - θ i)) = (1 / 2) *
      (w i k ^ 2 * slMotifDiagD ρ (θ i) (θ k) +
        2 * w i k * w i l * slMotifSymD ρ (θ i) (θ k) (θ l) +
        w i l ^ 2 * slMotifDiagD ρ (θ i) (θ l)) := by
    rw [hhi, hfi]; linear_combination (1 / 2 : ℝ) * (w i k ^ 2 * two_cos_diagD ρ (θ i) (θ k) +
      2 * w i k * w i l * h2 + w i l ^ 2 * two_cos_diagD ρ (θ i) (θ l))
  rw [slLinearProjV_apply', hd, slLinearPhase1_of_d_eq_zero hd, mul_assoc (_ * _), hcomb]
  field_simp [p.a_pos.ne']; ring
/-- Explicit motif expansion of $(T^+(\theta) \circ \Pi(\theta))(V(\theta))_0$ for three
straight-isochron oscillators without self-coupling. -/
theorem slLinearProjV_fin3_zero {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    slNetworkTangentInv 3 p θ
        (slNetworkProj 3 p θ (inhomV (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ)) 0 =
      -(1 / (4 * p.a)) * (w 0 1 ^ 2 * slMotifDiagD ρ (θ 0) (θ 1) +
        2 * w 0 1 * w 0 2 * slMotifSymD ρ (θ 0) (θ 1) (θ 2) +
        w 0 2 ^ 2 * slMotifDiagD ρ (θ 0) (θ 2)) :=
  slLinearProjV_triple hd hw ρ θ (by decide) (by decide)
private lemma slProj_inhom2_triple {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) {i k l : Fin 3}
    (hkl : k ≠ l) (hil : i ≠ l) (hik : i ≠ k) (hi : (Finset.univ.erase i : Finset (Fin 3)) = {k, l})
    (hik' : ((Finset.univ.erase i).erase k : Finset (Fin 3)) = {l})
    (hil' : ((Finset.univ.erase i).erase l : Finset (Fin 3)) = {k})
    (hk_er : (Finset.univ.erase k : Finset (Fin 3)) = {i, l})
    (hl_er : (Finset.univ.erase l : Finset (Fin 3)) = {i, k}) :
    slNetworkTangentInv 3 p θ (slNetworkProj 3 p θ (slInhom2 p w ρ θ)) i =
      slLinearPhase2 p w ρ θ i := by
  rw [slInhom2, inhomogeneity2_apply, map_add, map_add, map_add, map_add, Pi.add_apply,
    Pi.add_apply, slLinearProjU_triple hd hw ρ θ hkl hil hik hi hk_er hl_er,
    slLinearProjV_triple hd hw ρ θ hkl hi, slLinearProjW_eq_zero_of_d_eq_zero hd w ρ θ i,
    slLinearPhase2_triple p w ρ θ hkl hi hik' hil']; ring
/-- For three straight-isochron oscillators without self-coupling, projecting
$\eta^{(2)} = U + V + W$ onto the tangent bundle yields `Dynamics.slLinearPhase2`. -/
theorem slNetworkTangentInv_proj_inhomogeneity2_eq_slLinearPhase2 {p : StuartLandauOscillator}
    (hd : p.d = 0) {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    slNetworkTangentInv 3 p θ (slNetworkProj 3 p θ
          (inhomogeneity2 (stuartLandauNetworkField 3 p) (linearSLCoupling w ρ)
            (stuartLandauTorus 3 p) (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ)) =
      slLinearPhase2 p w ρ θ := by
  ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · exact slProj_inhom2_triple hd hw ρ θ (k := 1) (l := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact slProj_inhom2_triple hd hw ρ θ (k := 0) (l := 2) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [Subsingleton.elim j 0]; exact slProj_inhom2_triple hd hw ρ θ (k := 0) (l := 1) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
/-- Exact second-order homological equation
$\mathcal{L}(e^{(2)}, f^{(2)})(\theta) = \eta^{(2)}(\theta)$ for three straight-isochron
Stuart–Landau oscillators without self-coupling. -/
theorem homologicalLHS_stuartLandau_linear2 {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) :
    homologicalLHS (stuartLandauNetworkField 3 p) (stuartLandauTorus 3 p)
        (fun _ _ ↦ p.limitCycleFreq) (slLinearEmbedding2 p w ρ) (slLinearPhase2 p w ρ) θ =
      inhomogeneity2 (stuartLandauNetworkField 3 p) (linearSLCoupling w ρ)
        (stuartLandauTorus 3 p) (slLinearEmbedding1 p w ρ) (slLinearPhase1 p w ρ) θ := by
  have hh_diff := (contDiff_slNormalCoord2 p w ρ).differentiable (by simp) θ
  rw [funext (slLinearEmbedding2_def p w ρ), homologicalLHS_splitEmbedding_zero_tangential_iff
    (isFloquetSplitting_stuartLandauNetwork 3 p) (slLinearPhase2 p w ρ) _ hh_diff]
  refine ⟨(slNetworkTangentInv_proj_inhomogeneity2_eq_slLinearPhase2 hd hw ρ θ).symm, ?_⟩
  rw [fderiv_const_of_shift_invariant hh_diff (slNormalCoord2_add_const p w ρ θ) p.limitCycleFreq,
    zero_sub]; ext j; simp only [slNormalCoord2_def, Pi.neg_apply, slNetworkFloquet_apply,
    floquetExp_def, Pi.smul_apply, smul_eq_mul]; field_simp [p.a_pos.ne']
/-- Second-order conjugacy residual theorem:
for three straight-isochron Stuart–Landau oscillators without self-coupling, truncating at
$e^{(0)} + \varepsilon e^{(1)} + \varepsilon^2 e^{(2)}$ and
$\omega + \varepsilon f^{(1)} + \varepsilon^2 f^{(2)}$ leaves an $O(\varepsilon^3)$ residual. -/
theorem isBigO_conjugacyResidual_stuartLandau_linear2 {p : StuartLandauOscillator} (hd : p.d = 0)
    {w : Fin 3 → Fin 3 → ℝ} (hw : ∀ j, w j j = 0) (ρ : ℝ) (θ : Fin 3 → ℝ) : (fun ε : ℝ ↦
      conjugacyResidual (coupledOscillatorField (stuartLandauField p) (linearSLCoupling w ρ) ε)
        (truncSeries2 (stuartLandauTorus 3 p) (slLinearEmbedding1 p w ρ)
          (slLinearEmbedding2 p w ρ) ε)
        (truncSeries2 (fun _ _ ↦ p.limitCycleFreq) (slLinearPhase1 p w ρ)
          (slLinearPhase2 p w ρ) ε) θ) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 3) := by
  have hfield (ε : ℝ) : coupledOscillatorField (stuartLandauField p) (linearSLCoupling w ρ) ε =
      fun x ↦ stuartLandauNetworkField 3 p x + ε • linearSLCoupling w ρ x := by ext; simp
  simp_rw [hfield]
  exact (isBigO_conjugacyResidual_truncSeries2_iff
    ((contDiff_stuartLandauNetworkField 3 p).of_le (by simp))
    ((contDiff_linearSLCoupling w ρ).of_le (by simp))
    (hasFDerivAt_stuartLandauTorus 3 p θ).differentiableAt
    ((contDiff_slLinearEmbedding1 p w ρ).differentiable (by simp) θ)
    ((contDiff_slLinearEmbedding2 p w ρ).differentiable (by simp) θ)
    (conjugacyResidual_stuartLandauNetwork_eq_zero 3 p θ)
    (homologicalLHS_stuartLandau_linear1 p w ρ θ)).mpr
    (homologicalLHS_stuartLandau_linear2 hd hw ρ θ)
end ThreeOscillatorMotifs

end Papers.arxiv_2609_20632
