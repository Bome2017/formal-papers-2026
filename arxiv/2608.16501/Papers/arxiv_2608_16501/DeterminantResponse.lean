module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Papers.arxiv_2608_16501.HolonomySpectrum
public import Papers.arxiv_2608_16501.LatticeUnits
public import Papers.arxiv_2608_16501.ThetaProduct
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Normalized Zeta Determinant, Exact Susceptibility Response, and Special Values

This module formalizes Section 3.2 and Remark 2.3 of Michel Planat's paper *Symmetry-Fixed
Holonomies and Spectral
Isolation in Two-Cycle Photonic Geometries: A Square Parent Manifold for a Qubit and a Hexagonal
Qutrit Manifold* (`arXiv:2608.16501v1`).

## Main declarations

- `Papers.arxiv_2608_16501.holonomyZeta`, `Papers.arxiv_2608_16501.zetaDet`,
  `Papers.arxiv_2608_16501.logZetaDet`:
  the holonomy coordinate $\zeta = v - u\tau$, the Kronecker-normalized zeta determinant
  $D_\tau(u,v) = \exp(-2\pi(\Im\zeta)^2/\Im\tau) |\vartheta_1(\zeta \mid \tau)/\eta(\tau)|^2$,
  and its logarithm $L(a) = \log D_\tau(a)$.
- `Papers.arxiv_2608_16501.zetaDet_add_right`, `Papers.arxiv_2608_16501.zetaDet_add_left`,
  `Papers.arxiv_2608_16501.zetaDet_neg`:
  $\mathbb{Z}^2$-periodicity and inversion parity of $D_\tau$ (`rem:convention`).
- `Papers.arxiv_2608_16501.laplacian_log_zetaDet_holonomyZeta`,
  `Papers.arxiv_2608_16501.determinantResponse_square`,
  `Papers.arxiv_2608_16501.determinantResponse_hex_left`,
  `Papers.arxiv_2608_16501.determinantResponse_hex_right`:
  Theorem 3.2 (`thm:response`), proving $\Delta_\zeta \log D_\tau = -4\pi / \Im\tau$ away from
  the theta divisor and $\bm{\mathcal{J}} = 0$, $\mathcal{K} = 2\pi(\Im\tau)G_\tau^{-1}$ at the
  symmetry-fixed deep holes $(\mathrm{i}, (1/2, 1/2))$ and $(\rho, (1/3, 2/3))$,
  $(\rho, (2/3, 1/3))$.
- `Papers.arxiv_2608_16501.zetaDet_squareModulus_half`,
  `Papers.arxiv_2608_16501.zetaDet_hexModulus_deepHoles`:
  Propositions 3.4 and 3.5 (`prop:square-value`, `prop:hex-value`), proving
  $D_{\mathrm{i}}(1/2, 1/2) = 2$ and $D_\rho(1/3, 2/3) = D_\rho(2/3, 1/3) = \sqrt{3}$.
- `Papers.arxiv_2608_16501.zetaDet_hexModulus_threeTorsion_prod`,
  `Papers.arxiv_2608_16501.hessian_logZetaDet_twoI_half_ne`,
  `Papers.arxiv_2608_16501.not_isImaginaryQuadratic_I_mul_pi`,
  `Papers.arxiv_2608_16501.not_isImaginaryQuadratic_I_mul_exp_one`:
  Remarks 3.6, 3.7, and 2.3 (`rem:hex-value`, `rem:not-general`, `rem:not-detectable`).
-/

public section

open Complex Real Filter Topology UpperHalfPlane Matrix
open scoped Real

namespace Papers.arxiv_2608_16501

/-! ### 1. Normalized Zeta Determinant and Torus Periodicity (`eq:determinant`, `rem:convention`) -/

/-- The complex holonomy variable $\zeta = v - u\tau \in \mathbb{C}$ associated to
$(u,v) \in \mathbb{R}^2$ and $\tau \in \mathbb{H}$. -/
@[expose] noncomputable def holonomyZeta (τ : ℍ) (u v : ℝ) : ℂ :=
  (v : ℂ) - (u : ℂ) * (τ : ℂ)

lemma holonomyZeta_def (τ : ℍ) (u v : ℝ) :
    holonomyZeta τ u v = (v : ℂ) - (u : ℂ) * (τ : ℂ) := rfl

@[simp]
lemma holonomyZeta_re (τ : ℍ) (u v : ℝ) :
    (holonomyZeta τ u v).re = v - u * (τ : ℂ).re := by
  simp [holonomyZeta]

@[simp]
lemma holonomyZeta_im (τ : ℍ) (u v : ℝ) :
    (holonomyZeta τ u v).im = -u * τ.im := by
  simp [holonomyZeta]

lemma holonomyZeta_add_right (τ : ℍ) (u v : ℝ) :
    holonomyZeta τ u (v + 1) = holonomyZeta τ u v + 1 := by
  simp only [holonomyZeta, ofReal_add, ofReal_one]
  ring

lemma holonomyZeta_sub_right (τ : ℍ) (u v : ℝ) :
    holonomyZeta τ u (v - 1) = holonomyZeta τ u v - 1 := by
  simp only [holonomyZeta, ofReal_sub, ofReal_one]
  ring

lemma holonomyZeta_add_left (τ : ℍ) (u v : ℝ) :
    holonomyZeta τ (u + 1) v = holonomyZeta τ u v - (τ : ℂ) := by
  simp only [holonomyZeta, ofReal_add, ofReal_one]
  ring

lemma holonomyZeta_sub_left (τ : ℍ) (u v : ℝ) :
    holonomyZeta τ (u - 1) v = holonomyZeta τ u v + (τ : ℂ) := by
  simp only [holonomyZeta, ofReal_sub, ofReal_one]
  ring

lemma holonomyZeta_neg (τ : ℍ) (u v : ℝ) :
    holonomyZeta τ (-u) (-v) = -holonomyZeta τ u v := by
  simp only [holonomyZeta, ofReal_neg]
  ring

/-- **Equation**: The Kronecker-normalized zeta determinant
$$D_\tau(u,v) = \exp\!\left[-\frac{2\pi(\Im\zeta)^2}{\Im\tau}\right]
\left|\frac{\vartheta_1(\zeta \mid \tau)}{\eta(\tau)}\right|^2, \qquad \zeta = v - u\tau.$$ -/
@[expose] noncomputable def zetaDet (τ : ℍ) (u v : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * (holonomyZeta τ u v).im ^ 2 / τ.im) *
    ‖jacobiTheta1 (holonomyZeta τ u v) τ / ModularForm.eta (τ : ℂ)‖ ^ 2

lemma zetaDet_def (τ : ℍ) (u v : ℝ) :
    zetaDet τ u v =
      Real.exp (-2 * Real.pi * (holonomyZeta τ u v).im ^ 2 / τ.im) *
        ‖jacobiTheta1 (holonomyZeta τ u v) τ / ModularForm.eta (τ : ℂ)‖ ^ 2 := rfl

lemma zetaDet_nonneg (τ : ℍ) (u v : ℝ) : 0 ≤ zetaDet τ u v := by
  rw [zetaDet_def]
  positivity

/-- **Remark 3.3 (, Part 1)**: Under $v \mapsto v + 1$,
$\zeta \mapsto \zeta + 1$ and $\vartheta_1(\zeta + 1 \mid \tau) = -\vartheta_1(\zeta \mid \tau)$,
leaving $D_\tau(u,v)$ invariant. -/
theorem zetaDet_add_right (τ : ℍ) (u v : ℝ) :
    zetaDet τ u (v + 1) = zetaDet τ u v := by
  simp only [zetaDet_def, holonomyZeta_add_right, add_im, one_im, add_zero, jacobiTheta1_add_one,
    neg_div, norm_neg]

lemma zetaDet_sub_right (τ : ℍ) (u v : ℝ) :
    zetaDet τ u (v - 1) = zetaDet τ u v := by
  have h := zetaDet_add_right τ u (v - 1)
  rw [sub_add_cancel] at h
  exact h.symm

/-- **Remark 3.3 (, Part 2)**: Under $u \mapsto u + 1$,
$\zeta \mapsto \zeta - \tau$, and the theta quasi-periodicity multiplier cancels the Gaussian
prefactor shift, leaving $D_\tau(u,v)$ invariant. -/
theorem zetaDet_add_left (τ : ℍ) (u v : ℝ) :
    zetaDet τ (u + 1) v = zetaDet τ u v := by
  simp only [zetaDet_def, holonomyZeta_add_left, jacobiTheta1_sub_tau]
  set ζ := holonomyZeta τ u v
  have hnorm_fac :
      ‖-Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * ζ)) * jacobiTheta1 ζ τ /
        ModularForm.eta (τ : ℂ)‖ ^ 2 =
      Real.exp (2 * Real.pi * τ.im * (1 + 2 * u)) *
        ‖jacobiTheta1 ζ τ / ModularForm.eta (τ : ℂ)‖ ^ 2 := by
    rw [mul_div_assoc, norm_mul, mul_pow, norm_neg, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 2
    have hre : (-Real.pi * Complex.I * ((τ : ℂ) - 2 * ζ)).re =
        Real.pi * (τ.im - 2 * ζ.im) := by
      simp [Complex.mul_re, Complex.sub_im]
    have hζim : ζ.im = -u * τ.im := holonomyZeta_im τ u v
    rw [hre, hζim]
    push_cast
    ring
  rw [hnorm_fac, ← mul_assoc, ← Real.exp_add]
  congr 1
  rw [Real.exp_eq_exp]
  have hy : τ.im ≠ 0 := τ.im_pos.ne'
  have him : (ζ - (τ : ℂ)).im = -(u + 1) * τ.im := by
    simp only [sub_im, holonomyZeta_im, UpperHalfPlane.coe_im, ζ]; ring
  have him0 : ζ.im = -u * τ.im := holonomyZeta_im τ u v
  rw [him, him0]
  field_simp
  ring

lemma zetaDet_sub_left (τ : ℍ) (u v : ℝ) :
    zetaDet τ (u - 1) v = zetaDet τ u v := by
  have h := zetaDet_add_left τ (u - 1) v
  rw [sub_add_cancel] at h
  exact h.symm

/-- **Remark 3.3 (, Part 3)**: Inversion $(u, v) \mapsto (-u, -v)$ sends
$\zeta \mapsto -\zeta$ and leaves $D_\tau$ invariant. -/
theorem zetaDet_neg (τ : ℍ) (u v : ℝ) :
    zetaDet τ (-u) (-v) = zetaDet τ u v := by
  simp only [zetaDet_def, holonomyZeta_neg, neg_im, even_two.neg_pow, jacobiTheta1_neg,
    neg_div, norm_neg]

theorem zetaDet_add_int (τ : ℍ) (m n : ℤ) (u v : ℝ) :
    zetaDet τ (u + m) (v + n) = zetaDet τ u v := by
  have hu : ∀ k : ℤ, zetaDet τ (u + k) v = zetaDet τ u v := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, zetaDet_add_left, ih]
    | pred k ih =>
      push_cast at ih ⊢
      rw [← add_sub_assoc, zetaDet_sub_left, ih]
  have hv : ∀ k : ℤ, zetaDet τ (u + m) (v + k) = zetaDet τ (u + m) v := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, zetaDet_add_right, ih]
    | pred k ih =>
      push_cast at ih ⊢
      rw [← add_sub_assoc, zetaDet_sub_right, ih]
  rw [hv n, hu m]

lemma holonomyZeta_not_mem_lattice_iff (τ : ℍ) (u v : ℝ) :
    (∀ m n : ℤ, holonomyZeta τ u v ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) ↔
      ¬ ∃ m n : ℤ, u = m ∧ v = n := by
  constructor
  · intro hlat ⟨m, n, hm, hn⟩
    refine hlat n (-m) ?_
    simp only [holonomyZeta, hm, hn, ofReal_intCast, Int.cast_neg]
    ring
  · intro hnot m n heq
    apply hnot
    have him : (holonomyZeta τ u v).im = ((m : ℂ) + (n : ℂ) * (τ : ℂ)).im :=
      congrArg Complex.im heq
    simp only [holonomyZeta_im, add_im, intCast_im, mul_im, intCast_re, UpperHalfPlane.coe_im,
      zero_mul, add_zero, zero_add] at him
    have hu : u = (-n : ℤ) := by
      rw [Int.cast_neg]
      exact mul_right_cancel₀ τ.im_pos.ne' (by linarith)
    have hre : (holonomyZeta τ u v).re = ((m : ℂ) + (n : ℂ) * (τ : ℂ)).re :=
      congrArg Complex.re heq
    simp only [holonomyZeta_re, add_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero,
      hu, Int.cast_neg] at hre
    exact ⟨-n, m, hu, by linarith⟩

/-- Away from the lattice $\mathbb{Z}^2$ (non-trivial flat line bundles), $D_\tau(u,v) > 0$. -/
theorem zetaDet_pos_of_not_mem_int {τ : ℍ} {u v : ℝ} (huv : ¬ ∃ m n : ℤ, u = m ∧ v = n) :
    0 < zetaDet τ u v := by
  rw [zetaDet_def]
  have hθ : jacobiTheta1 (holonomyZeta τ u v) τ ≠ 0 :=
    jacobiTheta1_ne_zero_of_not_mem_lattice ((holonomyZeta_not_mem_lattice_iff τ u v).mpr huv)
  have hη : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2
  have hdiv : jacobiTheta1 (holonomyZeta τ u v) τ / ModularForm.eta (τ : ℂ) ≠ 0 :=
    div_ne_zero hθ hη
  positivity

/-- The logarithmic determinant $L(a) = \log D_\tau(a_0, a_1)$ on holonomy coordinates
$a = (u, v) \in \mathbb{R}^2$. -/
@[expose] noncomputable def logZetaDet (τ : ℍ) (a : Fin 2 → ℝ) : ℝ :=
  Real.log (zetaDet τ (a 0) (a 1))

lemma logZetaDet_def (τ : ℍ) (a : Fin 2 → ℝ) :
    logZetaDet τ a = Real.log (zetaDet τ (a 0) (a 1)) := rfl

lemma logZetaDet_add_int (τ : ℍ) (k : Fin 2 → ℤ) (a : Fin 2 → ℝ) :
    logZetaDet τ (fun i ↦ a i + (k i : ℝ)) = logZetaDet τ a := by
  simp only [logZetaDet_def, zetaDet_add_int]

lemma logZetaDet_neg (τ : ℍ) (a : Fin 2 → ℝ) :
    logZetaDet τ (-a) = logZetaDet τ a := by
  simp only [logZetaDet_def, Pi.neg_apply, zetaDet_neg]

/-! ### 2. Harmonicity of $\log |\vartheta_1 / \eta|$ and the Laplacian (`thm:response`, Part 1) -/

/-- For an entire complex function $f$ nonvanishing at $\zeta_0$, $\zeta \mapsto \log \|f(\zeta)\|$
is $C^2$ (in fact $C^\infty$) at $\zeta_0$ as a real-valued function on $\mathbb{C}$. -/
lemma contDiffAt_log_norm_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ζ₀ : ℂ}
    (hf₀ : f ζ₀ ≠ 0) :
    ContDiffAt ℝ 2 (fun ζ : ℂ ↦ Real.log ‖f ζ‖) ζ₀ := by
  have hfr : ContDiff ℝ 2 f := hf.contDiff.restrict_scalars ℝ
  have hns : ContDiff ℝ 2 (fun ζ : ℂ ↦ Complex.normSq (f ζ)) := by
    have hre : ContDiff ℝ 2 (fun ζ : ℂ ↦ (f ζ).re) := Complex.reCLM.contDiff.comp hfr
    have him : ContDiff ℝ 2 (fun ζ : ℂ ↦ (f ζ).im) := Complex.imCLM.contDiff.comp hfr
    simpa [Complex.normSq_apply, sq] using (hre.pow 2).add (him.pow 2)
  have hpos : Complex.normSq (f ζ₀) ≠ 0 := Complex.normSq_eq_zero.not.mpr hf₀
  have hlog1 : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ Real.log (Complex.normSq (f ζ))) ζ₀ :=
    ContDiffAt.comp (g := Real.log) ζ₀ ((Real.contDiffAt_log (n := 2)).mpr hpos) hns.contDiffAt
  have hlog : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (f ζ))) ζ₀ :=
    contDiffAt_const.mul hlog1
  refine hlog.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt f ζ₀ := (hf ζ₀).continuousAt
  filter_upwards [hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hf₀)] with ζ hζ
  have hnorm_pos : 0 < ‖f ζ‖ := norm_pos_iff.mpr hζ
  rw [Complex.normSq_eq_norm_sq, Real.log_pow]
  push_cast
  ring

/-- First derivative of $t \mapsto \log \|\gamma(t)\|$ along a differentiable curve
$\gamma : \mathbb{R} \to \mathbb{C}$ away from zeros. -/
lemma hasDerivAt_log_norm_comp {γ : ℝ → ℂ} {γ' : ℂ} {t₀ : ℝ}
    (hγ : HasDerivAt γ γ' t₀) (hγ₀ : γ t₀ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖γ t‖) ((γ' / γ t₀).re) t₀ := by
  have hre : HasDerivAt (fun t : ℝ ↦ (γ t).re) γ'.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have him : HasDerivAt (fun t : ℝ ↦ (γ t).im) γ'.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hns : HasDerivAt (fun t : ℝ ↦ Complex.normSq (γ t))
      (2 * (γ t₀).re * γ'.re + 2 * (γ t₀).im * γ'.im) t₀ := by
    have hsum : HasDerivAt (fun t : ℝ ↦ (γ t).re ^ 2 + (γ t).im ^ 2)
        (2 * (γ t₀).re ^ (2 - 1) * γ'.re + 2 * (γ t₀).im ^ (2 - 1) * γ'.im) t₀ :=
      (hre.pow 2).add (him.pow 2)
    convert hsum using 1
    · ext t; simp [Complex.normSq_apply, sq]
    · ring
  have hns_ne : Complex.normSq (γ t₀) ≠ 0 := Complex.normSq_eq_zero.not.mpr hγ₀
  have hlog : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (γ t)))
      ((1 / 2 : ℝ) * ((2 * (γ t₀).re * γ'.re + 2 * (γ t₀).im * γ'.im) /
        Complex.normSq (γ t₀))) t₀ :=
    (hns.log hns_ne).const_mul (1 / 2 : ℝ)
  have hev : (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq (γ t))) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ Real.log ‖γ t‖ := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hγ₀)] with t ht
    have hp : 0 < ‖γ t‖ := norm_pos_iff.mpr ht
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  refine (hlog.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [Complex.div_re]
  field_simp

/-- **Harmonicity of $\log |f(\zeta)|$**: For any entire function $f : \mathbb{C} \to \mathbb{C}$
nonvanishing at $\zeta = X + i Y$,
$\partial_X^2 \log \|f(X + i Y)\| + \partial_Y^2 \log \|f(X + i Y)\| = 0$. -/
theorem laplacian_log_norm_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (X Y : ℝ)
    (hf₀ : f ((X : ℂ) + (Y : ℂ) * Complex.I) ≠ 0) :
    deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦ Real.log ‖f ((x' : ℂ) + (Y : ℂ) * Complex.I)‖) x) X +
      deriv (fun y : ℝ ↦ deriv (fun y' : ℝ ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y) Y =
      0 := by
  let h : ℂ → ℂ := fun ζ ↦ deriv f ζ / f ζ
  have hh_diff : DifferentiableAt ℂ h ((X : ℂ) + (Y : ℂ) * Complex.I) :=
    (hf.deriv _).div (hf _) hf₀
  have h1_x :
      deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦ Real.log ‖f ((x' : ℂ) + (Y : ℂ) * Complex.I)‖) x) X =
      (deriv h ((X : ℂ) + (Y : ℂ) * Complex.I)).re := by
    have hev :
        (fun x : ℝ ↦ deriv (fun x' : ℝ ↦ Real.log ‖f ((x' : ℂ) + (Y : ℂ) * Complex.I)‖) x) =ᶠ[𝓝 X]
        fun x : ℝ ↦ (h ((x : ℂ) + (Y : ℂ) * Complex.I)).re := by
      have hline_cont : Continuous (fun x : ℝ ↦ (x : ℂ) + (Y : ℂ) * Complex.I) := by fun_prop
      filter_upwards [(hf.continuous.comp hline_cont).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds hf₀)] with x hx
      have hγ : HasDerivAt (fun x' : ℝ ↦ f ((x' : ℂ) + (Y : ℂ) * Complex.I))
          (deriv f ((x : ℂ) + (Y : ℂ) * Complex.I) * 1) x := by
        have hlin : HasDerivAt (fun x' : ℝ ↦ (x' : ℂ) + (Y : ℂ) * Complex.I) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((Y : ℂ) * Complex.I)
        exact ((hf _).hasDerivAt.scomp x hlin).congr_deriv (by simp)
      rw [(hasDerivAt_log_norm_comp hγ hx).deriv]
      simp [h]
    have hcurve : HasDerivAt (fun x : ℝ ↦ (h ((x : ℂ) + (Y : ℂ) * Complex.I)).re)
        ((deriv h ((X : ℂ) + (Y : ℂ) * Complex.I) * 1).re) X := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (Y : ℂ) * Complex.I) 1 X := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := X)).add_const ((Y : ℂ) * Complex.I)
      have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt X (hh_diff.hasDerivAt.scomp X hlin)
      exact hcomp.congr_deriv (by simp)
    rw [hev.deriv_eq, hcurve.deriv, mul_one]
  have h1_y :
      deriv (fun y : ℝ ↦ deriv (fun y' : ℝ ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y) Y =
      -(deriv h ((X : ℂ) + (Y : ℂ) * Complex.I)).re := by
    have hev :
        (fun y : ℝ ↦ deriv (fun y' : ℝ ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y) =ᶠ[𝓝 Y]
        fun y : ℝ ↦ -(h ((X : ℂ) + (y : ℂ) * Complex.I)).im := by
      have hline_cont : Continuous (fun y : ℝ ↦ (X : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      filter_upwards [(hf.continuous.comp hline_cont).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds hf₀)] with y hy
      have hγ : HasDerivAt (fun y' : ℝ ↦ f ((X : ℂ) + (y' : ℂ) * Complex.I))
          (deriv f ((X : ℂ) + (y : ℂ) * Complex.I) * Complex.I) y := by
        have hlin : HasDerivAt (fun y' : ℝ ↦ (X : ℂ) + (y' : ℂ) * Complex.I) Complex.I y := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (X : ℂ)
        exact ((hf _).hasDerivAt.scomp y hlin).congr_deriv (by simp [mul_comm])
      rw [(hasDerivAt_log_norm_comp hγ hy).deriv]
      simp [h, mul_div_right_comm]
    have hcurve : HasDerivAt (fun y : ℝ ↦ -(h ((X : ℂ) + (y : ℂ) * Complex.I)).im)
        (-((deriv h ((X : ℂ) + (Y : ℂ) * Complex.I) * Complex.I).im)) Y := by
      have hlin : HasDerivAt (fun y : ℝ ↦ (X : ℂ) + (y : ℂ) * Complex.I) Complex.I Y := by
        simpa using
          ((Complex.ofRealCLM.hasDerivAt (x := Y)).mul_const Complex.I).const_add (X : ℂ)
      have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt Y (hh_diff.hasDerivAt.scomp Y hlin)
      exact hcomp.neg.congr_deriv (by simp [mul_comm])
    rw [hev.deriv_eq, hcurve.deriv]
    simp
  rw [h1_x, h1_y, add_neg_cancel]

/-- **Theorem 3.2**: Writing
$L(\zeta) = \log D_\tau(\zeta)$ with $\zeta = X + i Y$, away from the period lattice
$\Gamma_\tau = \mathbb{Z} + \tau\mathbb{Z}$,
$$\Delta_\zeta L = \frac{\partial^2 L}{\partial X^2} + \frac{\partial^2 L}{\partial Y^2}
= -\frac{4\pi}{\Im\tau}.$$ -/
theorem laplacian_log_zetaDet_holonomyZeta (τ : ℍ) (X Y : ℝ)
    (hlat : ∀ m n : ℤ, (X : ℂ) + (Y : ℂ) * Complex.I ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) :
    deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦
      Real.log (Real.exp (-2 * Real.pi * ((x' : ℂ) + (Y : ℂ) * Complex.I).im ^ 2 / τ.im) *
        ‖jacobiTheta1 ((x' : ℂ) + (Y : ℂ) * Complex.I) τ / ModularForm.eta (τ : ℂ)‖ ^ 2)) x) X +
      deriv (fun y : ℝ ↦ deriv (fun y' : ℝ ↦
        Real.log (Real.exp (-2 * Real.pi * ((X : ℂ) + (y' : ℂ) * Complex.I).im ^ 2 / τ.im) *
          ‖jacobiTheta1 ((X : ℂ) + (y' : ℂ) * Complex.I) τ / ModularForm.eta (τ : ℂ)‖ ^ 2)) y) Y =
      -4 * Real.pi / τ.im := by
  let f : ℂ → ℂ := fun ζ ↦ jacobiTheta1 ζ τ / ModularForm.eta (τ : ℂ)
  have hf_diff : Differentiable ℂ f :=
    (differentiable_jacobiTheta1 τ).div_const (ModularForm.eta (τ : ℂ))
  have hf₀ : f ((X : ℂ) + (Y : ℂ) * Complex.I) ≠ 0 :=
    div_ne_zero (jacobiTheta1_ne_zero_of_not_mem_lattice hlat) (ModularForm.eta_ne_zero τ.2)
  have hsplit (x y : ℝ) (hxy : f ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
      Real.log (Real.exp (-2 * Real.pi * ((x : ℂ) + (y : ℂ) * Complex.I).im ^ 2 / τ.im) *
        ‖jacobiTheta1 ((x : ℂ) + (y : ℂ) * Complex.I) τ / ModularForm.eta (τ : ℂ)‖ ^ 2) =
      (-2 * Real.pi / τ.im) * y ^ 2 + 2 * Real.log ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have hnorm_pos : 0 < ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hxy
    rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 hnorm_pos.ne'), Real.log_exp,
      Real.log_pow]
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him]
    push_cast
    ring
  have hx_term :
      deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦
        Real.log (Real.exp (-2 * Real.pi * ((x' : ℂ) + (Y : ℂ) * Complex.I).im ^ 2 / τ.im) *
          ‖jacobiTheta1 ((x' : ℂ) + (Y : ℂ) * Complex.I) τ / ModularForm.eta (τ : ℂ)‖ ^ 2)) x) X =
      2 * deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦
        Real.log ‖f ((x' : ℂ) + (Y : ℂ) * Complex.I)‖) x) X := by
    have hline_cont : Continuous (fun x : ℝ ↦ (x : ℂ) + (Y : ℂ) * Complex.I) := by fun_prop
    have hev1 : (fun x : ℝ ↦ deriv (fun x' : ℝ ↦
        Real.log (Real.exp (-2 * Real.pi * ((x' : ℂ) + (Y : ℂ) * Complex.I).im ^ 2 / τ.im) *
          ‖jacobiTheta1 ((x' : ℂ) + (Y : ℂ) * Complex.I) τ /
            ModularForm.eta (τ : ℂ)‖ ^ 2)) x) =ᶠ[𝓝 X]
        fun x : ℝ ↦ 2 * deriv (fun x' : ℝ ↦ Real.log ‖f ((x' : ℂ) + (Y : ℂ) * Complex.I)‖) x := by
      filter_upwards [(hf_diff.continuous.comp hline_cont).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds hf₀)] with x hx
      have hev_inner : (fun x' : ℝ ↦
          Real.log (Real.exp (-2 * Real.pi * ((x' : ℂ) + (Y : ℂ) * Complex.I).im ^ 2 / τ.im) *
            ‖jacobiTheta1 ((x' : ℂ) + (Y : ℂ) * Complex.I) τ /
              ModularForm.eta (τ : ℂ)‖ ^ 2)) =ᶠ[𝓝 x]
          fun x' : ℝ ↦ (-2 * Real.pi / τ.im) * Y ^ 2 +
            2 * Real.log ‖f ((x' : ℂ) + (Y : ℂ) * Complex.I)‖ := by
        filter_upwards [(hf_diff.continuous.comp hline_cont).continuousAt.preimage_mem_nhds
          (isOpen_ne.mem_nhds hx)] with x' hx'
        exact hsplit x' Y hx'
      rw [hev_inner.deriv_eq, deriv_const_add, deriv_const_mul_field]
    rw [hev1.deriv_eq, deriv_const_mul_field]
  have hy_term :
      deriv (fun y : ℝ ↦ deriv (fun y' : ℝ ↦
        Real.log (Real.exp (-2 * Real.pi * ((X : ℂ) + (y' : ℂ) * Complex.I).im ^ 2 / τ.im) *
          ‖jacobiTheta1 ((X : ℂ) + (y' : ℂ) * Complex.I) τ /
            ModularForm.eta (τ : ℂ)‖ ^ 2)) y) Y =
      -4 * Real.pi / τ.im + 2 * deriv (fun y : ℝ ↦ deriv (fun y' : ℝ ↦
        Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y) Y := by
    have hline_cont : Continuous (fun y : ℝ ↦ (X : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    have hev1 : (fun y : ℝ ↦ deriv (fun y' : ℝ ↦
        Real.log (Real.exp (-2 * Real.pi * ((X : ℂ) + (y' : ℂ) * Complex.I).im ^ 2 / τ.im) *
          ‖jacobiTheta1 ((X : ℂ) + (y' : ℂ) * Complex.I) τ /
            ModularForm.eta (τ : ℂ)‖ ^ 2)) y) =ᶠ[𝓝 Y]
        fun y : ℝ ↦ (-4 * Real.pi / τ.im) * y +
          2 * deriv (fun y' : ℝ ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y := by
      filter_upwards [(hf_diff.continuous.comp hline_cont).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds hf₀)] with y hy
      have hev_inner : (fun y' : ℝ ↦
          Real.log (Real.exp (-2 * Real.pi * ((X : ℂ) + (y' : ℂ) * Complex.I).im ^ 2 / τ.im) *
            ‖jacobiTheta1 ((X : ℂ) + (y' : ℂ) * Complex.I) τ /
              ModularForm.eta (τ : ℂ)‖ ^ 2)) =ᶠ[𝓝 y]
          fun y' : ℝ ↦ (-2 * Real.pi / τ.im) * y' ^ 2 +
            2 * Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖ := by
        filter_upwards [(hf_diff.continuous.comp hline_cont).continuousAt.preimage_mem_nhds
          (isOpen_ne.mem_nhds hy)] with y' hy'
        exact hsplit X y' hy'
      have hlog_diff : DifferentiableAt ℝ
          (fun y' : ℝ ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y := by
        have hlin : HasDerivAt (fun y' : ℝ ↦ (X : ℂ) + (y' : ℂ) * Complex.I) Complex.I y := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (X : ℂ)
        have hcomp : HasDerivAt (fun y' : ℝ ↦ f ((X : ℂ) + (y' : ℂ) * Complex.I))
            (deriv f ((X : ℂ) + (y : ℂ) * Complex.I) * Complex.I) y :=
          ((hf_diff _).hasDerivAt.scomp y hlin).congr_deriv (by simp [mul_comm])
        exact (hasDerivAt_log_norm_comp hcomp hy).differentiableAt
      rw [hev_inner.deriv_eq, deriv_fun_add ((differentiableAt_pow 2).const_mul _)
        (hlog_diff.const_mul 2), deriv_const_mul_field, deriv_const_mul_field, deriv_pow_field]
      ring
    have hlog1_diff : DifferentiableAt ℝ
        (fun y : ℝ ↦ deriv (fun y' : ℝ ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y) Y := by
      let φ : ℝ → ℝ := fun y' ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖
      have hlin : ContDiff ℝ 2 (fun y' : ℝ ↦ (X : ℂ) + (y' : ℂ) * Complex.I) :=
        contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
      have hc2 : ContDiffAt ℝ 2 φ Y :=
        ContDiffAt.comp (g := fun ζ : ℂ ↦ Real.log ‖f ζ‖) Y
          (contDiffAt_log_norm_of_differentiable hf_diff hf₀) hlin.contDiffAt
      have hfd_c1 : ContDiffAt ℝ 1 (fun y : ℝ ↦ fderiv ℝ φ y 1) Y :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp Y (hc2.fderiv_right le_rfl)
      have hev_fd : (fun y : ℝ ↦ fderiv ℝ φ y 1) =ᶠ[𝓝 Y] deriv φ := by
        filter_upwards [hc2.eventually (by decide)] with y hy2
        exact (hy2.differentiableAt (by decide)).hasFDerivAt.hasDerivAt.deriv.symm
      exact (hfd_c1.congr_of_eventuallyEq hev_fd).differentiableAt one_ne_zero
    have hsum_deriv : HasDerivAt
        (fun y : ℝ ↦ (-4 * Real.pi / τ.im) * y +
          2 * deriv (fun y' : ℝ ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y)
        ((-4 * Real.pi / τ.im) * 1 +
          2 * deriv (fun y : ℝ ↦
            deriv (fun y' : ℝ ↦ Real.log ‖f ((X : ℂ) + (y' : ℂ) * Complex.I)‖) y) Y) Y :=
      ((hasDerivAt_id Y).const_mul (-4 * Real.pi / τ.im)).add
        (hlog1_diff.hasDerivAt.const_mul 2)
    rw [hev1.deriv_eq, hsum_deriv.deriv]
    ring
  rw [hx_term, hy_term]
  have hharm := laplacian_log_norm_eq_zero hf_diff X Y hf₀
  linear_combination 2 * hharm

/-! ### 3. Modular S-Invariance and Susceptibility at $\mathrm{i}, \rho$ (`thm:response`, Part 2) -/

/-- Upper half-plane modulus $-1 / \tau \in \mathbb{H}$ for $\tau \in \mathbb{H}$. -/
noncomputable def negInvModulus (τ : ℍ) : ℍ :=
  ⟨-1 / (τ : ℂ), by
    rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos τ.2 (Complex.normSq_pos.mpr τ.ne_zero)⟩

@[simp]
lemma coe_negInvModulus (τ : ℍ) : ((negInvModulus τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  simp [negInvModulus]

/-- **Modular $S$-transformation invariance** of the normalized zeta determinant:
$D_{-1/\tau}(-v, u) = D_\tau(u, v)$ for every $\tau \in \mathbb{H}$ and $u, v \in \mathbb{R}$. -/
theorem zetaDet_s_transform (τ : ℍ) (u v : ℝ) :
    zetaDet (negInvModulus τ) (-v) u = zetaDet τ u v := by
  simp only [zetaDet_def]
  set ζ := holonomyZeta τ u v
  set ζ' := holonomyZeta (negInvModulus τ) (-v) u
  have hζ'_eq : ζ' = -ζ / (τ : ℂ) := by
    have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
    simp only [ζ', ζ, holonomyZeta, coe_negInvModulus, ofReal_neg]
    field_simp
    ring
  have hη_norm : ‖ModularForm.eta ((negInvModulus τ : ℍ) : ℂ)‖ ^ 2 =
      ‖(τ : ℂ)‖ * ‖ModularForm.eta (τ : ℂ)‖ ^ 2 := by
    have hsq := TauCeti.ModularForm.eta_neg_one_div_sq τ.2
    rw [coe_negInvModulus]
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hsq
    simp only [norm_pow, norm_mul, norm_neg, norm_I, one_mul] at hnorm
    exact hnorm
  let z := ζ + ((τ : ℂ) + 1) / 2
  let w₀ := ζ' + (((negInvModulus τ : ℍ) : ℂ) + 1) / 2
  have hz_div : z / (τ : ℂ) = -w₀ + 1 := by
    have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
    simp only [z, w₀, hζ'_eq, coe_negInvModulus]
    field_simp
    ring
  have hθ₂_shift : jacobiTheta₂ (z / (τ : ℂ)) (-1 / (τ : ℂ)) =
      jacobiTheta₂ w₀ (-1 / (τ : ℂ)) := by
    rw [hz_div, jacobiTheta₂_add_left, jacobiTheta₂_neg_left]
  have hθ₂_fe := jacobiTheta₂_functional_equation z (τ : ℂ)
  rw [hθ₂_shift] at hθ₂_fe
  have hsqrt_norm : ‖(-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)‖ = ‖(τ : ℂ)‖ ^ (1 / 2 : ℝ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, Complex.norm_cpow_real, norm_mul, norm_neg, norm_I, one_mul]
  have hθ₁_norm : ‖jacobiTheta1 ζ' (negInvModulus τ)‖ ^ 2 =
      ‖(τ : ℂ)‖ *
        Real.exp (2 * Real.pi * ((holonomyZeta (negInvModulus τ) (-v) u).im ^ 2 /
          (negInvModulus τ).im - ζ.im ^ 2 / τ.im)) *
        ‖jacobiTheta1 ζ τ‖ ^ 2 := by
    have hnorm_fe := congrArg (fun c : ℂ ↦ ‖c‖) hθ₂_fe
    simp only [norm_mul, norm_div, norm_one, hsqrt_norm, Complex.norm_exp] at hnorm_fe
    have hτ_norm_pos : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr τ.ne_zero
    have hrpow_sq : (‖(τ : ℂ)‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖(τ : ℂ)‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_norm_pos.le]; norm_num
    have hθ₁_0 : ‖jacobiTheta1 ζ τ‖ =
        Real.exp ((Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)).re) * ‖jacobiTheta₂ z (τ : ℂ)‖ := by
      simp only [jacobiTheta1_def, z, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_exp]
    have hθ₁_1 : ‖jacobiTheta1 ζ' (negInvModulus τ)‖ =
        Real.exp ((Complex.I * Real.pi * (((negInvModulus τ : ℍ) : ℂ) / 4 + ζ')).re) *
          ‖jacobiTheta₂ w₀ (-1 / (τ : ℂ))‖ := by
      simp only [jacobiTheta1_def, w₀, coe_negInvModulus, norm_mul, norm_neg, norm_I, one_mul,
        Complex.norm_exp]
    simp only [hθ₁_0, hθ₁_1, hnorm_fe, mul_pow, ← Real.exp_nat_mul]
    rw [one_div, inv_pow, hrpow_sq]
    have hpow_ne : ‖(τ : ℂ)‖ ≠ 0 := hτ_norm_pos.ne'
    have hre_id :
        (2 : ℕ) * (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)).re +
          (2 : ℕ) * (-Real.pi * Complex.I * z ^ 2 / (τ : ℂ)).re +
          2 * Real.pi * ((holonomyZeta (negInvModulus τ) (-v) u).im ^ 2 /
            (negInvModulus τ).im - ζ.im ^ 2 / τ.im) =
        (2 : ℕ) * (Complex.I * Real.pi * (((negInvModulus τ : ℍ) : ℂ) / 4 + ζ')).re := by
      have hτ_ns : Complex.normSq (τ : ℂ) ≠ 0 := (Complex.normSq_pos.mpr τ.ne_zero).ne'
      have hy : τ.im ≠ 0 := τ.im_pos.ne'
      have h1 : (holonomyZeta (negInvModulus τ) (-v) u).im ^ 2 / (negInvModulus τ).im =
          (ζ.im * (τ : ℂ).re - ζ.re * τ.im) ^ 2 / (τ.im * Complex.normSq (τ : ℂ)) := by
        have him_n : (negInvModulus τ).im = τ.im / Complex.normSq (τ : ℂ) := by
          simp [negInvModulus, div_eq_mul_inv, inv_im]
        have him_z : (holonomyZeta (negInvModulus τ) (-v) u).im =
            -(ζ.im * (τ : ℂ).re - ζ.re * τ.im) / Complex.normSq (τ : ℂ) := by
          change ζ'.im = _
          rw [hζ'_eq, div_eq_mul_inv, mul_im, neg_re, neg_im, inv_re, inv_im,
            UpperHalfPlane.coe_im]
          ring
        rw [him_n, him_z]; field_simp
      have h2 : (-Real.pi * Complex.I * z ^ 2 / (τ : ℂ)).re =
          Real.pi * (2 * z.re * z.im * (τ : ℂ).re - (z.re ^ 2 - z.im ^ 2) * τ.im) /
            Complex.normSq (τ : ℂ) := by
        rw [div_eq_mul_inv, mul_re, inv_re, inv_im]
        have hnum_re : (-Real.pi * Complex.I * z ^ 2).re = 2 * Real.pi * z.re * z.im := by
          simp [sq, Complex.mul_re, Complex.mul_im]; ring
        have hnum_im : (-Real.pi * Complex.I * z ^ 2).im =
            -Real.pi * (z.re ^ 2 - z.im ^ 2) := by
          simp [sq, Complex.mul_re, Complex.mul_im]
        rw [hnum_re, hnum_im, UpperHalfPlane.coe_im]; field_simp
      have h4 : (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)).re = -Real.pi * (τ.im / 4 + ζ.im) := by
        simp [Complex.mul_re]
      have h5 : (Complex.I * Real.pi * (((negInvModulus τ : ℍ) : ℂ) / 4 + ζ')).re =
          -Real.pi * ((negInvModulus τ).im / 4 + ζ'.im) := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im,
          add_re, add_im, div_re, div_im, re_ofNat, im_ofNat, UpperHalfPlane.coe_im]
        norm_num
        ring
      have h6 : (negInvModulus τ).im = τ.im / Complex.normSq (τ : ℂ) := by
        simp [negInvModulus, div_eq_mul_inv, inv_im]
      have h7 : ζ'.im = -(ζ.im * (τ : ℂ).re - ζ.re * τ.im) / Complex.normSq (τ : ℂ) := by
        rw [hζ'_eq, div_eq_mul_inv, mul_im, neg_re, neg_im, inv_re, inv_im,
          UpperHalfPlane.coe_im]
        ring
      have h9 : z.re = ζ.re + ((τ : ℂ).re + 1) / 2 := by simp [z]
      have h10 : z.im = ζ.im + τ.im / 2 := by simp [z]
      have hns_def : Complex.normSq (τ : ℂ) = (τ : ℂ).re ^ 2 + τ.im ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [h1, h2, h4, h5, h6, h7, h9, h10]; field_simp; rw [hns_def]; ring
    calc Real.exp ((2 : ℕ) * (Complex.I * Real.pi * (((negInvModulus τ : ℍ) : ℂ) / 4 + ζ')).re) *
          ‖jacobiTheta₂ w₀ (-1 / (τ : ℂ))‖ ^ 2
      _ = (‖(τ : ℂ)‖⁻¹ * ‖(τ : ℂ)‖) *
            Real.exp ((2 : ℕ) * (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)).re +
              (2 : ℕ) * (-Real.pi * Complex.I * z ^ 2 / (τ : ℂ)).re +
              2 * Real.pi * ((holonomyZeta (negInvModulus τ) (-v) u).im ^ 2 /
                (negInvModulus τ).im - ζ.im ^ 2 / τ.im)) *
            ‖jacobiTheta₂ w₀ (-1 / (τ : ℂ))‖ ^ 2 := by
          rw [inv_mul_cancel₀ hpow_ne, one_mul, hre_id]
      _ = ‖(τ : ℂ)‖ * Real.exp (2 * Real.pi *
            ((holonomyZeta (negInvModulus τ) (-v) u).im ^ 2 /
              (negInvModulus τ).im - ζ.im ^ 2 / τ.im)) *
          (Real.exp ((2 : ℕ) * (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)).re) *
            (‖(τ : ℂ)‖⁻¹ * Real.exp ((2 : ℕ) * (-Real.pi * Complex.I * z ^ 2 / (τ : ℂ)).re) *
              ‖jacobiTheta₂ w₀ (-1 / (τ : ℂ))‖ ^ 2)) := by
          rw [Real.exp_add, Real.exp_add]; ring
  simp only [norm_div, div_pow, hθ₁_norm, hη_norm]
  have hτ_norm_ne : ‖(τ : ℂ)‖ ≠ 0 := (norm_pos_iff.mpr τ.ne_zero).ne'
  rw [mul_assoc ‖(τ : ℂ)‖, mul_div_mul_left _ _ hτ_norm_ne, ← mul_div_assoc, ← mul_div_assoc,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  rw [Real.exp_eq_exp]
  ring

/-- Quarter-turn ($S_4$) invariance of $D_{\mathrm{i}}$ on $\mathbb{R}^2$. -/
theorem zetaDet_rotMat4 (a : Fin 2 → ℝ) :
    zetaDet squareModulus ((sl2Real rotMat4 *ᵥ a) 0) ((sl2Real rotMat4 *ᵥ a) 1) =
      zetaDet squareModulus (a 0) (a 1) := by
  have hmod : negInvModulus squareModulus = squareModulus := by
    apply UpperHalfPlane.ext
    simp only [coe_negInvModulus, squareModulus_def, div_I, neg_mul, one_mul, neg_neg]
  simp only [rotMat4_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs => rw [← hmod]
  exact zetaDet_s_transform squareModulus (a 0) (a 1)

/-- $120^\circ$ ($S_3$) invariance of $D_\rho$ on $\mathbb{R}^2$. -/
theorem zetaDet_rotMat3 (a : Fin 2 → ℝ) :
    zetaDet hexModulus ((sl2Real rotMat3 *ᵥ a) 0) ((sl2Real rotMat3 *ᵥ a) 1) =
      zetaDet hexModulus (a 0) (a 1) := by
  have hmod : ((negInvModulus hexModulus : ℍ) : ℂ) = (hexModulus : ℂ) - 1 := by
    apply Complex.ext
    · simp only [coe_negInvModulus, sub_re, one_re, div_eq_mul_inv, neg_one_mul,
        neg_re, inv_re, hexModulus_normSq, UpperHalfPlane.coe_re, hexModulus_re]
      norm_num
    · simp only [coe_negInvModulus, sub_im, one_im, sub_zero, div_eq_mul_inv,
        neg_one_mul, neg_im, inv_im, hexModulus_normSq, UpperHalfPlane.coe_im, hexModulus_im]
      ring
  have hη_norm : ‖ModularForm.eta ((negInvModulus hexModulus : ℍ) : ℂ)‖ =
      ‖ModularForm.eta (hexModulus : ℂ)‖ := by
    rw [hmod, TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod]
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((hexModulus : ℂ) - 1)) =
        Complex.exp (2 * Real.pi * Complex.I * (hexModulus : ℂ)) := by
      have harg : 2 * Real.pi * Complex.I * ((hexModulus : ℂ) - 1) =
          2 * Real.pi * Complex.I * (hexModulus : ℂ) - (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    simp_rw [hexp_eq]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
  have him_eq : (negInvModulus hexModulus).im = hexModulus.im := by
    rw [← UpperHalfPlane.coe_im, hmod, sub_im, one_im, sub_zero, UpperHalfPlane.coe_im]
  have hθ_norm (ζ : ℂ) : ‖jacobiTheta1 ζ (negInvModulus hexModulus)‖ =
      ‖jacobiTheta1 ζ hexModulus‖ := by
    rw [jacobiTheta1_eq_tprod, jacobiTheta1_eq_tprod]
    have hexp_k (k : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (k + 1) *
          ((negInvModulus hexModulus : ℍ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (hexModulus : ℂ)) := by
      have harg : 2 * Real.pi * Complex.I * (k + 1) *
          ((negInvModulus hexModulus : ℍ) : ℂ) =
          2 * Real.pi * Complex.I * (k + 1) * (hexModulus : ℂ) -
            ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hmod]; push_cast; ring
      rw [harg, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
    have hfac_k (k : ℕ) :
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) *
          ((negInvModulus hexModulus : ℍ) : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) *
          ((negInvModulus hexModulus : ℍ) : ℂ) + 2 * Real.pi * Complex.I * ζ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) *
          ((negInvModulus hexModulus : ℍ) : ℂ) - 2 * Real.pi * Complex.I * ζ)) =
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (hexModulus : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (hexModulus : ℂ) +
          2 * Real.pi * Complex.I * ζ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (hexModulus : ℂ) -
          2 * Real.pi * Complex.I * ζ)) := by
      simp only [Complex.exp_add, Complex.exp_sub, hexp_k]
    simp_rw [hfac_k]
    simp only [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_exp]
    congr 2
    rw [Real.exp_eq_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im,
      add_re, add_im, div_re, div_im, re_ofNat, im_ofNat, UpperHalfPlane.coe_im, him_eq]
    ring
  have hζ_eq : holonomyZeta (negInvModulus hexModulus) (-a 1) (a 0) =
      holonomyZeta hexModulus (-a 1) (a 0 - a 1) := by
    simp only [holonomyZeta, hmod, ofReal_sub, ofReal_neg]
    ring
  simp only [rotMat3_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← zetaDet_s_transform hexModulus (a 0) (a 1)]
  simp only [zetaDet_def, hζ_eq, him_eq, norm_div, hθ_norm, hη_norm]

/-- $60^\circ$ ($S_6$) invariance of $D_\rho$ on $\mathbb{R}^2$. -/
theorem zetaDet_rotMat6 (a : Fin 2 → ℝ) :
    zetaDet hexModulus ((sl2Real rotMat6 *ᵥ a) 0) ((sl2Real rotMat6 *ᵥ a) 1) =
      zetaDet hexModulus (a 0) (a 1) := by
  have hS3 := zetaDet_rotMat3 (sl2Real rotMat6 *ᵥ a)
  have hmat : sl2Real rotMat3 *ᵥ (sl2Real rotMat6 *ᵥ a) = -a := by
    simp only [rotMat6_mulVec, rotMat3_mulVec]
    ext i; fin_cases i <;> simp
  rw [hmat, Pi.neg_apply, Pi.neg_apply, zetaDet_neg] at hS3
  exact hS3.symm

/-- The open complement of $\mathbb{Z}^2$ in $\mathbb{R}^2$, on which $L = \log D_\tau$
is smooth. -/
def nonIntHolonomySet : Set (Fin 2 → ℝ) :=
  {a : Fin 2 → ℝ | ¬ ∃ m n : ℤ, a 0 = m ∧ a 1 = n}

lemma isOpen_nonIntHolonomySet : IsOpen nonIntHolonomySet := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have h1d (x : ℝ) (hx : ∀ m : ℤ, x ≠ m) :
      ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, |y - x| < d → ∀ m : ℤ, y ≠ m := by
    let d := min (x - (⌊x⌋ : ℝ)) (((⌊x⌋ : ℝ) + 1) - x)
    have hfl : (⌊x⌋ : ℝ) < x :=
      lt_of_le_of_ne (Int.floor_le x) (Ne.symm (hx ⌊x⌋))
    have hce : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    refine ⟨d, lt_min (by linarith) (by linarith), fun y hy m hm ↦ ?_⟩
    have h1 : |y - x| < x - (⌊x⌋ : ℝ) := lt_of_lt_of_le hy (min_le_left _ _)
    have h2 : |y - x| < ((⌊x⌋ : ℝ) + 1) - x := lt_of_lt_of_le hy (min_le_right _ _)
    rw [abs_lt] at h1 h2
    rw [hm] at h1 h2
    have hm1 : ⌊x⌋ < m := by exact_mod_cast (by linarith : (⌊x⌋ : ℝ) < (m : ℝ))
    have hm2 : m < ⌊x⌋ + 1 := by exact_mod_cast (by linarith : (m : ℝ) < (⌊x⌋ : ℝ) + 1)
    omega
  by_cases h0 : ∀ m : ℤ, a 0 ≠ m
  · obtain ⟨d, hd, hball⟩ := h1d (a 0) h0
    refine Filter.mem_of_superset
      (isOpen_lt (by fun_prop : Continuous fun b : Fin 2 → ℝ ↦ |b 0 - a 0|)
        continuous_const |>.mem_nhds (by simpa using hd)) fun b hb ⟨m, n, hm, _⟩ ↦ ?_
    exact hball (b 0) hb m hm
  · push Not at h0
    obtain ⟨m₀, hm₀⟩ := h0
    have h1 : ∀ n : ℤ, a 1 ≠ n := fun n hn ↦ ha ⟨m₀, n, hm₀, hn⟩
    obtain ⟨d, hd, hball⟩ := h1d (a 1) h1
    refine Filter.mem_of_superset
      (isOpen_lt (by fun_prop : Continuous fun b : Fin 2 → ℝ ↦ |b 1 - a 1|)
        continuous_const |>.mem_nhds (by simpa using hd)) fun b hb ⟨_, n, _, hn⟩ ↦ ?_
    exact hball (b 1) hb n hn

lemma nonIntHolonomySet_sl2 (S : SpecialLinearGroup (Fin 2) ℤ) {a : Fin 2 → ℝ}
    (ha : a ∈ nonIntHolonomySet) :
    sl2Real S *ᵥ a ∈ nonIntHolonomySet := by
  rintro ⟨m, n, h0, h1⟩
  apply ha
  let k : Fin 2 → ℤ := ![m, n]
  have hvec : sl2Real S *ᵥ a = fun i ↦ (k i : ℝ) := by
    ext i; fin_cases i <;> simp [k, h0, h1]
  have ha_eq : a = sl2Real S⁻¹ *ᵥ (fun i ↦ (k i : ℝ)) := by
    have hinv : sl2Real S⁻¹ * sl2Real S = 1 := by
      ext i j
      have h1 : S⁻¹.1 * S.1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
        congrArg Subtype.val (inv_mul_cancel S)
      have hij : ((S⁻¹.1 * S.1) i j : ℝ) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) :=
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ (M i j : ℝ)) h1
      fin_cases i <;> fin_cases j <;>
        simpa [sl2Real_apply, Matrix.mul_apply, Fin.sum_univ_two] using hij
    calc a = (sl2Real S⁻¹ * sl2Real S) *ᵥ a := by rw [hinv, Matrix.one_mulVec]
      _ = sl2Real S⁻¹ *ᵥ (sl2Real S *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = sl2Real S⁻¹ *ᵥ (fun i ↦ (k i : ℝ)) := by rw [hvec]
  refine ⟨S⁻¹.1 0 0 * m + S⁻¹.1 0 1 * n, S⁻¹.1 1 0 * m + S⁻¹.1 1 1 * n, ?_, ?_⟩
  · have := congrFun ha_eq 0
    simpa [sl2Real_apply, mulVec, dotProduct, Fin.sum_univ_two, k] using this
  · have := congrFun ha_eq 1
    simpa [sl2Real_apply, mulVec, dotProduct, Fin.sum_univ_two, k] using this

lemma nonIntHolonomySet_add_int (k : Fin 2 → ℤ) {a : Fin 2 → ℝ}
    (ha : a ∈ nonIntHolonomySet) :
    (fun i ↦ a i + (k i : ℝ)) ∈ nonIntHolonomySet := by
  rintro ⟨m, n, h0, h1⟩
  apply ha
  refine ⟨m - k 0, n - k 1, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- Smoothness ($C^2$) of $L = \log D_\tau$ on `nonIntHolonomySet`. -/
theorem contDiffOn_logZetaDet (τ : ℍ) :
    ContDiffOn ℝ 2 (logZetaDet τ) nonIntHolonomySet := by
  intro a₀ ha₀
  refine (ContDiffAt.contDiffWithinAt ?_)
  let f : ℂ → ℂ := fun ζ ↦ jacobiTheta1 ζ τ / ModularForm.eta (τ : ℂ)
  have hf_diff : Differentiable ℂ f :=
    (differentiable_jacobiTheta1 τ).div_const (ModularForm.eta (τ : ℂ))
  have hf₀ : f (holonomyZeta τ (a₀ 0) (a₀ 1)) ≠ 0 :=
    div_ne_zero (jacobiTheta1_ne_zero_of_not_mem_lattice
      ((holonomyZeta_not_mem_lattice_iff τ (a₀ 0) (a₀ 1)).mpr ha₀))
      (ModularForm.eta_ne_zero τ.2)
  have hζ_c2 : ContDiff ℝ 2 (fun a : Fin 2 → ℝ ↦ holonomyZeta τ (a 0) (a 1)) := by
    have h0 : ContDiff ℝ 2 (fun a : Fin 2 → ℝ ↦ a 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (fun a : Fin 2 → ℝ ↦ a 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
    exact (Complex.ofRealCLM.contDiff.comp h1).sub
      ((Complex.ofRealCLM.contDiff.comp h0).mul contDiff_const)
  have hg_c2 : ContDiffAt ℝ 2
      (fun a : Fin 2 → ℝ ↦
        (-2 * Real.pi * (holonomyZeta τ (a 0) (a 1)).im ^ 2 / τ.im) +
          2 * Real.log ‖f (holonomyZeta τ (a 0) (a 1))‖) a₀ := by
    have him_c2 : ContDiff ℝ 2 (fun a : Fin 2 → ℝ ↦ (holonomyZeta τ (a 0) (a 1)).im) :=
      Complex.imCLM.contDiff.comp hζ_c2
    have hlog_c2 : ContDiffAt ℝ 2
        (fun a : Fin 2 → ℝ ↦ Real.log ‖f (holonomyZeta τ (a 0) (a 1))‖) a₀ := by
      have hc := (contDiffAt_log_norm_of_differentiable hf_diff hf₀).comp a₀ hζ_c2.contDiffAt
      exact hc
    exact ((contDiffAt_const.mul (him_c2.contDiffAt.pow 2)).div_const τ.im).add
      (contDiffAt_const.mul hlog_c2)
  refine hg_c2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_nonIntHolonomySet.mem_nhds ha₀] with a ha
  have hfa : f (holonomyZeta τ (a 0) (a 1)) ≠ 0 :=
    div_ne_zero (jacobiTheta1_ne_zero_of_not_mem_lattice
      ((holonomyZeta_not_mem_lattice_iff τ (a 0) (a 1)).mpr ha))
      (ModularForm.eta_ne_zero τ.2)
  have hnorm_pos : 0 < ‖f (holonomyZeta τ (a 0) (a 1))‖ := norm_pos_iff.mpr hfa
  simp only [logZetaDet_def, zetaDet_def, f]
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 hnorm_pos.ne'), Real.log_exp, Real.log_pow]
  push_cast
  ring

private lemma contDiffAt_fderiv_of_contDiffOn {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F U) {x : Fin 2 → ℝ} (hx : x ∈ U) :
    ContDiffAt ℝ 1 (fderiv ℝ F) x :=
  (hF.contDiffAt (hU.mem_nhds hx)).fderiv_right le_rfl

/-- **Local gradient vanishing (`thm:units`, Part (iii) on open invariant domain)**: If
$S \in SL_2(\mathbb{Z})$ has order $N \ge 3$, $a_0 \in U$ projects to a fixed point of $S$, and
$F$ is $C^2$ on the open $S$- and $\mathbb{Z}^2$-invariant set $U$, then $\nabla F(a_0) = 0$. -/
theorem fderiv_eq_zero_of_isProperAutomorphism_on {S : SpecialLinearGroup (Fin 2) ℤ}
    (hord : 3 ≤ orderOf S) {U : Set (Fin 2 → ℝ)} (hU_open : IsOpen U)
    (hU_S : ∀ x ∈ U, sl2Real S *ᵥ x ∈ U)
    (hU_Z : ∀ k : Fin 2 → ℤ, ∀ x ∈ U, (fun i ↦ x i + (k i : ℝ)) ∈ U)
    {a₀ : Fin 2 → ℝ} (ha₀ : a₀ ∈ U) (hfix : toHolonomyTorus a₀ ∈ fixedTorusSet S)
    {F : (Fin 2 → ℝ) → ℝ} (hF_c2 : ContDiffOn ℝ 2 F U)
    (hF_S : ∀ x : Fin 2 → ℝ, F (sl2Real S *ᵥ x) = F x)
    (hF_Z : ∀ (k : Fin 2 → ℤ) (x : Fin 2 → ℝ), F (fun i ↦ x i + (k i : ℝ)) = F x) :
    fderiv ℝ F a₀ = 0 := by
  obtain ⟨m, hm⟩ := (toHolonomyTorus_mem_fixedTorusSet_iff S a₀).mp hfix
  have ha₀_S : sl2Real S *ᵥ a₀ = fun i ↦ a₀ i + ((-m i : ℤ) : ℝ) := by
    ext i
    have hi := congrFun hm i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Int.cast_neg] at hi ⊢
    linarith
  have hF_diff_at {x : Fin 2 → ℝ} (hx : x ∈ U) : DifferentiableAt ℝ F x :=
    (hF_c2.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by decide)
  let L_S : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (sl2Real S))
  have hcomp : fderiv ℝ (fun x ↦ F (sl2Real S *ᵥ x)) a₀ =
      (fderiv ℝ F (sl2Real S *ᵥ a₀)).comp L_S :=
    ((hF_diff_at (hU_S a₀ ha₀)).hasFDerivAt.comp a₀ L_S.hasFDerivAt).fderiv
  have hshift_deriv : fderiv ℝ F (sl2Real S *ᵥ a₀) = fderiv ℝ F a₀ := by
    let c : Fin 2 → ℝ := fun i ↦ ((-m i : ℤ) : ℝ)
    have hfun : (fun x ↦ F (x + c)) = F := funext fun x ↦ hF_Z (-m) x
    have htr : fderiv ℝ (fun x ↦ F (x + c)) a₀ = fderiv ℝ F (a₀ + c) :=
      ((hF_diff_at (hU_Z (-m) a₀ ha₀)).hasFDerivAt.comp a₀ ((hasFDerivAt_id a₀).add_const c)).fderiv
    rw [ha₀_S]
    change fderiv ℝ F (a₀ + c) = fderiv ℝ F a₀
    rw [← htr, hfun]
  have hinv_deriv : (fderiv ℝ F a₀).comp L_S = fderiv ℝ F a₀ := by
    have h0 := congrFun (congrArg (fderiv ℝ) (funext hF_S)) a₀
    rw [hcomp, hshift_deriv] at h0
    exact h0
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - sl2Real S
  have hA_cast : A = (1 - S.1).map Int.cast := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sl2Real_apply]
  have hA_det : A.det ≠ 0 := by
    rw [hA_cast, ← Int.cast_det]
    exact Int.cast_ne_zero.mpr (det_one_sub_ne_zero_of_orderOf_ge_three hord)
  let g : Fin 2 → ℝ := fun i ↦ fderiv ℝ F a₀ (Pi.single i 1)
  have hg_orth : Aᵀ *ᵥ g = 0 := by
    ext i
    have h0 := congrArg (fun f ↦ f (Pi.single i 1)) hinv_deriv
    simp only [ContinuousLinearMap.comp_apply, L_S] at h0
    change fderiv ℝ F a₀ (sl2Real S *ᵥ Pi.single i 1) = fderiv ℝ F a₀ (Pi.single i 1) at h0
    have hexp : fderiv ℝ F a₀ (sl2Real S *ᵥ Pi.single i 1) =
        sl2Real S 0 i * g 0 + sl2Real S 1 i * g 1 := by
      have hv : sl2Real S *ᵥ Pi.single i 1 =
          sl2Real S 0 i • (Pi.single 0 1 : Fin 2 → ℝ) +
          sl2Real S 1 i • (Pi.single 1 1 : Fin 2 → ℝ) := by
        ext k; fin_cases k <;> fin_cases i <;>
          simp [mulVec, dotProduct, Pi.single_apply]
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    fin_cases i
    · simp at h0 hexp
      have hgi : fderiv ℝ F a₀ (Pi.single 0 1) = g 0 := rfl
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · simp at h0 hexp
      have hgi : fderiv ℝ F a₀ (Pi.single 1 1) = g 1 := rfl
      simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      linarith
  have hg0 : g = 0 := by
    have hdetT : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    calc g = (Aᵀ⁻¹ * Aᵀ) *ᵥ g := by
          rw [Matrix.nonsing_inv_mul Aᵀ hdetT.isUnit, Matrix.one_mulVec]
      _ = Aᵀ⁻¹ *ᵥ (Aᵀ *ᵥ g) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hg_orth, Matrix.mulVec_zero]
  have hg0' : g 0 = 0 ∧ g 1 = 0 := ⟨congrFun hg0 0, congrFun hg0 1⟩
  ext v
  have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → ℝ) + v 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
    ext k; fin_cases k <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change v 0 * g 0 + v 1 * g 1 = 0
  rw [hg0'.1, hg0'.2]
  ring

/-- **Local Hessian isotropy (`thm:units`, Part (iii) on open invariant domain)**: If
$S \in \mathrm{Aut}^+(Q_\tau)$ has order $N \ge 3$, $a_0 \in U$ projects to a fixed point of $S$,
and $F$ is $C^2$ on the open $S$- and $\mathbb{Z}^2$-invariant set $U$, then
$\mathrm{Hess}\,F(a_0) = c\,G_\tau^{-1}$ for some scalar $c \in \mathbb{R}$. -/
theorem hessian_proportional_invGramMatrix_on {τ : ℍ} {S : SpecialLinearGroup (Fin 2) ℤ}
    (hS : IsProperAutomorphism τ S) (hord : 3 ≤ orderOf S)
    {U : Set (Fin 2 → ℝ)} (hU_open : IsOpen U)
    (hU_S : ∀ x ∈ U, sl2Real S *ᵥ x ∈ U)
    (hU_Z : ∀ k : Fin 2 → ℤ, ∀ x ∈ U, (fun i ↦ x i + (k i : ℝ)) ∈ U)
    {a₀ : Fin 2 → ℝ} (ha₀ : a₀ ∈ U) (hfix : toHolonomyTorus a₀ ∈ fixedTorusSet S)
    {F : (Fin 2 → ℝ) → ℝ} (hF_c2 : ContDiffOn ℝ 2 F U)
    (hF_S : ∀ x : Fin 2 → ℝ, F (sl2Real S *ᵥ x) = F x)
    (hF_Z : ∀ (k : Fin 2 → ℤ) (x : Fin 2 → ℝ), F (fun i ↦ x i + (k i : ℝ)) = F x) :
    ∃ c : ℝ, ∀ u v : Fin 2 → ℝ,
      fderiv ℝ (fun x ↦ fderiv ℝ F x u) a₀ v = c * (u ⬝ᵥ (invGramMatrix τ *ᵥ v)) := by
  have hF_diff_at {x : Fin 2 → ℝ} (hx : x ∈ U) : DifferentiableAt ℝ F x :=
    (hF_c2.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by decide)
  have hF1_diff_at {x : Fin 2 → ℝ} (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (contDiffAt_fderiv_of_contDiffOn hU_open hF_c2 hx).differentiableAt one_ne_zero
  obtain ⟨m, hm⟩ := (toHolonomyTorus_mem_fixedTorusSet_iff S a₀).mp hfix
  let cShift : Fin 2 → ℝ := fun i ↦ ((-m i : ℤ) : ℝ)
  have ha₀_S : sl2Real S *ᵥ a₀ = a₀ + cShift := by
    ext i
    have hi := congrFun hm i
    simp only [cShift, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
      Int.cast_neg] at hi ⊢
    linarith
  let L_S : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (sl2Real S))
  have hL_S_cont : Continuous (fun y : Fin 2 → ℝ ↦ sl2Real S *ᵥ y) :=
    L_S.continuous
  have h1st_on : ∀ x ∈ U, ∀ u : Fin 2 → ℝ,
      fderiv ℝ F (sl2Real S *ᵥ x) (sl2Real S *ᵥ u) = fderiv ℝ F x u := by
    intro x hx u
    have hc : fderiv ℝ (fun y ↦ F (sl2Real S *ᵥ y)) x =
        (fderiv ℝ F (sl2Real S *ᵥ x)).comp L_S :=
      ((hF_diff_at (hU_S x hx)).hasFDerivAt.comp x L_S.hasFDerivAt).fderiv
    have hfun : (fun y ↦ F (sl2Real S *ᵥ y)) = F := funext hF_S
    rw [hfun] at hc
    exact (congrArg (fun f ↦ f u) hc).symm
  have h2nd_inv (u v : Fin 2 → ℝ) :
      fderiv ℝ (fun x ↦ fderiv ℝ F x (sl2Real S *ᵥ u)) a₀ (sl2Real S *ᵥ v) =
      fderiv ℝ (fun x ↦ fderiv ℝ F x u) a₀ v := by
    have hdiff_grad {x : Fin 2 → ℝ} (hx : x ∈ U) :
        DifferentiableAt ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) x :=
      (hF1_diff_at hx).clm_apply (differentiableAt_const _)
    have hcomp2 : fderiv ℝ (fun x ↦ fderiv ℝ F (sl2Real S *ᵥ x) (sl2Real S *ᵥ u)) a₀ =
        (fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) (sl2Real S *ᵥ a₀)).comp L_S :=
      ((hdiff_grad (hU_S a₀ ha₀)).hasFDerivAt.comp a₀ L_S.hasFDerivAt).fderiv
    have hshift2 : fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) (sl2Real S *ᵥ a₀) =
        fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) a₀ := by
      have hgrad_Z : ∀ y ∈ U,
          fderiv ℝ F (y + cShift) (sl2Real S *ᵥ u) = fderiv ℝ F y (sl2Real S *ᵥ u) := by
        intro y hy
        have htr : fderiv ℝ (fun z ↦ F (z + cShift)) y = fderiv ℝ F (y + cShift) :=
          (((hF_diff_at (hU_Z (-m) y hy)).hasFDerivAt.comp y
            ((hasFDerivAt_id y).add_const cShift)).fderiv).trans
            (ContinuousLinearMap.comp_id _)
        have hfun : (fun z ↦ F (z + cShift)) = F := funext (hF_Z (-m))
        rw [hfun] at htr
        exact congrArg (fun f ↦ f (sl2Real S *ᵥ u)) htr.symm
      have hev_grad : (fun z ↦ fderiv ℝ F (z + cShift) (sl2Real S *ᵥ u)) =ᶠ[𝓝 a₀]
          fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u) := by
        filter_upwards [hU_open.mem_nhds ha₀] with y hy
        exact hgrad_Z y hy
      have htr2 : fderiv ℝ (fun z ↦ fderiv ℝ F (z + cShift) (sl2Real S *ᵥ u)) a₀ =
          fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) (a₀ + cShift) :=
        (((hdiff_grad (hU_Z (-m) a₀ ha₀)).hasFDerivAt.comp a₀
          ((hasFDerivAt_id a₀).add_const cShift)).fderiv).trans
          (ContinuousLinearMap.comp_id _)
      rw [ha₀_S, ← htr2, hev_grad.fderiv_eq]
    have hev_1st : (fun x ↦ fderiv ℝ F (sl2Real S *ᵥ x) (sl2Real S *ᵥ u)) =ᶠ[𝓝 a₀]
        fun x ↦ fderiv ℝ F x u := by
      filter_upwards [hU_open.mem_nhds ha₀] with x hx
      exact h1st_on x hx u
    rw [← hshift2]
    have h1 := congrArg (fun f ↦ f v) hcomp2
    simp only [ContinuousLinearMap.comp_apply, L_S] at h1
    change fderiv ℝ (fun x ↦ fderiv ℝ F (sl2Real S *ᵥ x) (sl2Real S *ᵥ u)) a₀ v =
      fderiv ℝ (fun y ↦ fderiv ℝ F y (sl2Real S *ᵥ u)) (sl2Real S *ᵥ a₀) (sl2Real S *ᵥ v) at h1
    rw [← h1, hev_1st.fderiv_eq]
  have h2nd_symm (u v : Fin 2 → ℝ) :
      fderiv ℝ (fun x ↦ fderiv ℝ F x u) a₀ v = fderiv ℝ (fun x ↦ fderiv ℝ F x v) a₀ u := by
    have hsym := ((hF_c2.contDiffAt (hU_open.mem_nhds ha₀)).isSymmSndFDerivAt (by simp)).eq u v
    have hclm (w₁ w₂ : Fin 2 → ℝ) :
        fderiv ℝ (fderiv ℝ F) a₀ w₁ w₂ = fderiv ℝ (fun x ↦ fderiv ℝ F x w₂) a₀ w₁ := by
      exact (congrArg (fun L ↦ L w₁)
        ((ContinuousLinearMap.apply ℝ ℝ w₂).hasFDerivAt.comp a₀
          (hF1_diff_at ha₀).hasFDerivAt).fderiv).symm
    rw [← hclm v u, ← hclm u v, hsym]
  let x := (τ : ℂ).re
  let y := (τ : ℂ).im
  have hy : y ≠ 0 := τ.im_pos.ne'
  let M : Matrix (Fin 2) (Fin 2) ℝ := mat2 (-x / y) (1 / y) (-1) 0
  have hMtM : Mᵀ * M = invGramMatrix τ := by
    rw [invGramMatrix_def]
    apply mat2_ext
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, x, y, Complex.normSq_apply, sq]; field_simp
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, x, y, Complex.normSq_apply, sq]; field_simp
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, x, y, Complex.normSq_apply, sq]; field_simp
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, x, y, Complex.normSq_apply, sq]
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, mat2_00, mat2_01, mat2_10, mat2_11]
    have : -x / y * 0 - 1 / y * -1 = 1 / y := by ring
    rw [this]
    exact one_div_ne_zero hy
  have hM_inv1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det.isUnit
  have hM_inv2 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det.isUnit
  let R : Matrix (Fin 2) (Fin 2) ℝ := M * sl2Real S * M⁻¹
  have hR_orth : Rᵀ * R = 1 := by
    have hMt_det : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hS' : (sl2Real S)ᵀ * invGramMatrix τ * sl2Real S = invGramMatrix τ := by
      have hq := (isProperAutomorphism_iff_quad τ S).mp hS
      have hquad_rewrite (q : Fin 2 → ℝ) :
          (sl2Real S *ᵥ q) ⬝ᵥ (invGramMatrix τ *ᵥ (sl2Real S *ᵥ q)) =
          q ⬝ᵥ (((sl2Real S)ᵀ * invGramMatrix τ * sl2Real S) *ᵥ q) := by
        calc (sl2Real S *ᵥ q) ⬝ᵥ (invGramMatrix τ *ᵥ (sl2Real S *ᵥ q))
          _ = ((sl2Real S *ᵥ q) ᵥ* invGramMatrix τ) ⬝ᵥ (sl2Real S *ᵥ q) :=
            Matrix.dotProduct_mulVec _ _ _
          _ = ((q ᵥ* (sl2Real S)ᵀ) ᵥ* invGramMatrix τ) ⬝ᵥ (sl2Real S *ᵥ q) := by
            rw [← Matrix.vecMul_transpose (sl2Real S) q]
          _ = (q ᵥ* ((sl2Real S)ᵀ * invGramMatrix τ)) ⬝ᵥ (sl2Real S *ᵥ q) := by
            rw [Matrix.vecMul_vecMul]
          _ = q ⬝ᵥ (((sl2Real S)ᵀ * invGramMatrix τ) *ᵥ (sl2Real S *ᵥ q)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
          _ = q ⬝ᵥ (((sl2Real S)ᵀ * invGramMatrix τ * sl2Real S) *ᵥ q) := by
            rw [Matrix.mulVec_mulVec]
      ext i j
      have hpol (u v : Fin 2 → ℝ) :
          u ⬝ᵥ (((sl2Real S)ᵀ * invGramMatrix τ * sl2Real S) *ᵥ v) =
          u ⬝ᵥ (invGramMatrix τ *ᵥ v) := by
        have h1 := hq (u + v)
        have h2 := hq u
        have h3 := hq v
        simp only [dualQuadForm_apply, star_trivial, hquad_rewrite] at h1 h2 h3
        let B := (sl2Real S)ᵀ * invGramMatrix τ * sl2Real S
        have hB_symm : B.IsSymm := by
          dsimp [B]
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            (invGramMatrix_isSymm τ).eq, Matrix.mul_assoc]
        have h1' : (u + v) ⬝ᵥ (B *ᵥ (u + v)) =
            u ⬝ᵥ (B *ᵥ u) + 2 * (u ⬝ᵥ (B *ᵥ v)) + v ⬝ᵥ (B *ᵥ v) := by
          simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply, hB_symm.apply 0 1]
          ring
        have h1'' : (u + v) ⬝ᵥ (invGramMatrix τ *ᵥ (u + v)) =
            u ⬝ᵥ (invGramMatrix τ *ᵥ u) + 2 * (u ⬝ᵥ (invGramMatrix τ *ᵥ v)) +
            v ⬝ᵥ (invGramMatrix τ *ᵥ v) := by
          simp only [dotProduct, Fin.sum_univ_two, mulVec, Pi.add_apply,
            (invGramMatrix_isSymm τ).apply 0 1]
          ring
        dsimp [B] at h1'
        linarith
      simpa [dotProduct, mulVec, Pi.single_apply] using hpol (Pi.single i 1) (Pi.single j 1)
    calc Rᵀ * R
      _ = M⁻¹ᵀ * ((sl2Real S)ᵀ * (Mᵀ * M) * sl2Real S) * M⁻¹ := by
        simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ⁻¹ * (Mᵀ * M) * M⁻¹ := by
        rw [hMtM, hS', Matrix.transpose_nonsing_inv, ← hMtM, Matrix.mul_assoc]
      _ = (Mᵀ⁻¹ * Mᵀ) * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul Mᵀ hMt_det.isUnit, hM_inv1, Matrix.one_mul]
  have hR_det : R.det = 1 := by
    simp only [R, Matrix.det_mul, det_sl2Real, Matrix.det_nonsing_inv, mul_one,
      Ring.inverse_eq_inv']
    exact mul_inv_cancel₀ hM_det
  have hR_rot : R 0 0 = R 1 1 ∧ R 1 0 = -R 0 1 ∧ R 0 0 ^ 2 + R 0 1 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hR_orth 0) 0
    have h11 := congrFun (congrFun hR_orth 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.one_apply_eq] at h00 h11
    rw [Matrix.det_fin_two] at hR_det
    have hsum_sq : (R 0 0 - R 1 1) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by
      linear_combination h00 + h11 - 2 * hR_det
    have h11_eq : R 0 0 = R 1 1 := sub_eq_zero.mp
      ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        (le_antisymm (by linarith [sq_nonneg (R 0 1 + R 1 0)]) (sq_nonneg _)))
    have h10_eq : R 1 0 = -R 0 1 := eq_neg_of_add_eq_zero_right
      ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp
        (le_antisymm (by linarith [sq_nonneg (R 0 0 - R 1 1)]) (sq_nonneg _)))
    refine ⟨h11_eq, h10_eq, ?_⟩
    linear_combination h00 - (R 1 0 - R 0 1) * h10_eq
  have hR01_ne : R 0 1 ≠ 0 := by
    intro h01
    have h00_sq : R 0 0 * R 0 0 = 1 := by
      have hsq1 : R 0 0 ^ 2 = 1 := by linear_combination hR_rot.2.2 - R 0 1 * h01
      rwa [sq] at hsq1
    have h11_sq : R 1 1 * R 1 1 = 1 := by rwa [← hR_rot.1]
    have hR_sq : R * R = 1 := by
      apply mat2_ext <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hR_rot.2.1, h01, h00_sq, h11_sq,
          Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one (α := Fin 2)),
          Matrix.one_apply_ne (zero_ne_one (α := Fin 2)).symm]
        ring
    have hS_sq_real : sl2Real S * sl2Real S = 1 := by
      calc sl2Real S * sl2Real S
        _ = (M⁻¹ * R * M) * (M⁻¹ * R * M) := by
          simp only [R, Matrix.mul_assoc, Matrix.mul_one, ← Matrix.mul_assoc M⁻¹ M,
            hM_inv2, Matrix.one_mul]
        _ = M⁻¹ * (R * (M * M⁻¹) * R) * M := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * (R * R) * M := by rw [hM_inv1, Matrix.mul_one]
        _ = 1 := by rw [hR_sq, Matrix.mul_one, hM_inv2]
    have hS_sq : S ^ 2 = 1 := by
      ext i j
      have hij := congrFun (congrFun hS_sq_real i) j
      rw [sq]
      have hcast : (((S * S).1 i j : ℤ) : ℝ) = ((sl2Real S * sl2Real S) i j) := by
        simp [sl2Real_apply, Matrix.mul_apply, Fin.sum_univ_two]
      have hcast_eq :
          (((S * S).1 i j : ℤ) : ℝ) = (((1 : SpecialLinearGroup (Fin 2) ℤ).1 i j : ℤ) : ℝ) := by
        rw [hcast, hij]
        fin_cases i <;> fin_cases j <;> simp
      exact Int.cast_inj.mp hcast_eq
    have hord_le : orderOf S ≤ 2 := orderOf_le_of_pow_eq_one (by decide) hS_sq
    omega
  let b0 : Fin 2 → ℝ := M⁻¹ *ᵥ ![1, 0]
  let b1 : Fin 2 → ℝ := M⁻¹ *ᵥ ![0, 1]
  let H00 := fderiv ℝ (fun z ↦ fderiv ℝ F z b0) a₀ b0
  let H01 := fderiv ℝ (fun z ↦ fderiv ℝ F z b0) a₀ b1
  let H11 := fderiv ℝ (fun z ↦ fderiv ℝ F z b1) a₀ b1
  have hH10 : fderiv ℝ (fun z ↦ fderiv ℝ F z b1) a₀ b0 = H01 := h2nd_symm b1 b0
  have hmat : sl2Real S * M⁻¹ = M⁻¹ * R := by
    simp only [R, ← Matrix.mul_assoc, hM_inv2, Matrix.one_mul]
  have hSb0 : sl2Real S *ᵥ b0 = R 0 0 • b0 + R 1 0 • b1 := by
    have h1 : sl2Real S *ᵥ b0 = M⁻¹ *ᵥ (R *ᵥ ![1, 0]) := by
      dsimp [b0]; rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]
    rw [h1]
    have hvec : R *ᵥ ![1, 0] = R 0 0 • ![1, 0] + R 1 0 • ![0, 1] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hSb1 : sl2Real S *ᵥ b1 = R 0 1 • b0 + R 1 1 • b1 := by
    have h1 : sl2Real S *ᵥ b1 = M⁻¹ *ᵥ (R *ᵥ ![0, 1]) := by
      dsimp [b1]; rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec]
    rw [h1]
    have hvec : R *ᵥ ![0, 1] = R 0 1 • ![1, 0] + R 1 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hbilin (u₁ u₂ v₁ v₂ : ℝ) :
      fderiv ℝ (fun z ↦ fderiv ℝ F z (u₁ • b0 + u₂ • b1)) a₀ (v₁ • b0 + v₂ • b1) =
      u₁ * v₁ * H00 + (u₁ * v₂ + u₂ * v₁) * H01 + u₂ * v₂ * H11 := by
    have hlin1 (w : Fin 2 → ℝ) :
        fderiv ℝ (fun z ↦ fderiv ℝ F z (u₁ • b0 + u₂ • b1)) a₀ w =
        u₁ * fderiv ℝ (fun z ↦ fderiv ℝ F z b0) a₀ w +
        u₂ * fderiv ℝ (fun z ↦ fderiv ℝ F z b1) a₀ w := by
      rw [h2nd_symm (u₁ • b0 + u₂ • b1) w, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        h2nd_symm w b0, h2nd_symm w b1]
    rw [hlin1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hH10]
    ring
  have heq00 := h2nd_inv b0 b0
  rw [hSb0, hbilin] at heq00
  have heq01 := h2nd_inv b0 b1
  rw [hSb0, hSb1, hbilin] at heq01
  rcases hR_rot with ⟨hR11, hR10, hRsq⟩
  rw [← hR11] at heq01
  rw [hR10] at heq00 heq01
  have h1 : R 0 1 * (-2 * R 0 0 * H01 + R 0 1 * (H11 - H00)) = 0 := by
    linear_combination heq00 - H00 * hRsq
  have h2 : R 0 1 * (-2 * R 0 1 * H01 - R 0 0 * (H11 - H00)) = 0 := by
    linear_combination heq01 - H01 * hRsq
  have h1' : -2 * R 0 0 * H01 + R 0 1 * (H11 - H00) = 0 :=
    (mul_eq_zero.mp h1).resolve_left hR01_ne
  have h2' : -2 * R 0 1 * H01 - R 0 0 * (H11 - H00) = 0 :=
    (mul_eq_zero.mp h2).resolve_left hR01_ne
  have hH01_zero : H01 = 0 := by
    have hsum : -2 * (R 0 0 ^ 2 + R 0 1 ^ 2) * H01 = 0 := by
      linear_combination R 0 0 * h1' + R 0 1 * h2'
    rw [hRsq, mul_one] at hsum
    linarith
  have hH11_eq : H11 = H00 := by
    have hsum : (R 0 0 ^ 2 + R 0 1 ^ 2) * (H11 - H00) = 0 := by
      linear_combination R 0 1 * h1' - R 0 0 * h2'
    rw [hRsq, one_mul] at hsum
    linarith
  refine ⟨H00, fun u v ↦ ?_⟩
  let mu := M *ᵥ u
  let mv := M *ᵥ v
  have hu_decomp : u = mu 0 • b0 + mu 1 • b1 := by
    have hmu : mu = mu 0 • ![1, 0] + mu 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    calc u = M⁻¹ *ᵥ mu := by dsimp [mu]; rw [Matrix.mulVec_mulVec, hM_inv2, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (mu 0 • ![1, 0] + mu 1 • ![0, 1]) := by conv_lhs => rw [hmu]
      _ = mu 0 • b0 + mu 1 • b1 := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hv_decomp : v = mv 0 • b0 + mv 1 • b1 := by
    have hmv : mv = mv 0 • ![1, 0] + mv 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    calc v = M⁻¹ *ᵥ mv := by dsimp [mv]; rw [Matrix.mulVec_mulVec, hM_inv2, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (mv 0 • ![1, 0] + mv 1 • ![0, 1]) := by conv_lhs => rw [hmv]
      _ = mv 0 • b0 + mv 1 • b1 := by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hquad_M : u ⬝ᵥ (invGramMatrix τ *ᵥ v) = mu 0 * mv 0 + mu 1 * mv 1 := by
    rw [← hMtM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [mu, mv, dotProduct, Fin.sum_univ_two]
  rw [hquad_M, hu_decomp, hv_decomp, hbilin, hH01_zero, hH11_eq]
  ring

/-- Comparing $\mathrm{Hess}_a \log D_\tau = c\,G_\tau^{-1}$ against
$\Delta_\zeta \log D_\tau = -4\pi / \Im\tau$ along the coordinate directions mapping to
$1$ and $i$ forces $c = -2\pi\,\Im\tau$. -/
theorem hessian_scalar_eq_neg_two_pi_im {τ : ℍ} {a₀ : Fin 2 → ℝ} (ha₀ : a₀ ∈ nonIntHolonomySet)
    {c : ℝ}
    (hhess : ∀ u v : Fin 2 → ℝ,
      fderiv ℝ (fun x ↦ fderiv ℝ (logZetaDet τ) x u) a₀ v =
        c * (u ⬝ᵥ (invGramMatrix τ *ᵥ v))) :
    c = -2 * Real.pi * τ.im := by
  let x := (τ : ℂ).re
  let y := (τ : ℂ).im
  have hy : y ≠ 0 := τ.im_pos.ne'
  let e₁ : Fin 2 → ℝ := ![0, 1]
  let w : Fin 2 → ℝ := ![-1 / y, -x / y]
  let Lζ : ℂ → ℝ := fun ζ ↦
    Real.log (Real.exp (-2 * Real.pi * ζ.im ^ 2 / τ.im) *
      ‖jacobiTheta1 ζ τ / ModularForm.eta (τ : ℂ)‖ ^ 2)
  let X := (holonomyZeta τ (a₀ 0) (a₀ 1)).re
  let Y := (holonomyZeta τ (a₀ 0) (a₀ 1)).im
  have hζ₀ : (X : ℂ) + (Y : ℂ) * Complex.I = holonomyZeta τ (a₀ 0) (a₀ 1) :=
    Complex.re_add_im _
  have hF_diff_at {a : Fin 2 → ℝ} (ha : a ∈ nonIntHolonomySet) :
      DifferentiableAt ℝ (logZetaDet τ) a :=
    ((contDiffOn_logZetaDet τ).contDiffAt (isOpen_nonIntHolonomySet.mem_nhds ha)).differentiableAt
      (by decide)
  have hdir (v : Fin 2 → ℝ) {a : Fin 2 → ℝ} (ha : a ∈ nonIntHolonomySet) :
      fderiv ℝ (logZetaDet τ) a v = deriv (fun t : ℝ ↦ logZetaDet τ (a + t • v)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ a + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have hF0 : HasFDerivAt (logZetaDet τ) (fderiv ℝ (logZetaDet τ) a) (a + (0 : ℝ) • v) := by
      simpa using (hF_diff_at ha).hasFDerivAt
    have hc := hF0.comp_hasDerivAt (0 : ℝ) hline
    exact hc.deriv.symm
  have h1_e₁ : fderiv ℝ (fun a ↦ fderiv ℝ (logZetaDet τ) a e₁) a₀ e₁ =
      deriv (fun x' : ℝ ↦ deriv (fun x'' : ℝ ↦ Lζ ((x'' : ℂ) + (Y : ℂ) * Complex.I)) x') X := by
    have hev : (fun t : ℝ ↦ fderiv ℝ (logZetaDet τ) (a₀ + t • e₁) e₁) =ᶠ[𝓝 0]
        fun t : ℝ ↦ deriv (fun x'' : ℝ ↦ Lζ ((x'' : ℂ) + (Y : ℂ) * Complex.I)) (X + t) := by
      have hcont : Continuous (fun t : ℝ ↦ a₀ + t • e₁) := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (isOpen_nonIntHolonomySet.mem_nhds (by simpa using ha₀))] with t ht
      rw [hdir e₁ ht]
      have hcurve : (fun s : ℝ ↦ logZetaDet τ ((a₀ + t • e₁) + s • e₁)) =
          fun s : ℝ ↦ Lζ (((X + t + s : ℝ) : ℂ) + (Y : ℂ) * Complex.I) := by
        ext s
        have hζ_eq : holonomyZeta τ ((a₀ + t • e₁ + s • e₁) 0) ((a₀ + t • e₁ + s • e₁) 1) =
            ((X + t + s : ℝ) : ℂ) + (Y : ℂ) * Complex.I := by
          apply Complex.ext
          · simp only [X, holonomyZeta, e₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, sub_re, ofReal_re, mul_re, ofReal_im,
              Complex.I_re, mul_zero, zero_mul, sub_zero, add_re]
            ring
          · simp only [Y, holonomyZeta, e₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, sub_im, ofReal_im, mul_im, ofReal_re,
              UpperHalfPlane.coe_im, Complex.I_im, zero_mul, add_zero, zero_add, add_im, mul_one]
            ring
        simp only [logZetaDet_def, zetaDet_def, Lζ, hζ_eq]
      rw [hcurve]
      have hshift : deriv (fun s : ℝ ↦ Lζ (((X + t + s : ℝ) : ℂ) + (Y : ℂ) * Complex.I)) 0 =
          deriv (fun x'' : ℝ ↦ Lζ ((x'' : ℂ) + (Y : ℂ) * Complex.I)) (X + t) := by
        have := deriv_comp_add_const (fun x'' : ℝ ↦ Lζ ((x'' : ℂ) + (Y : ℂ) * Complex.I)) (X + t) 0
        simpa [add_comm, add_left_comm] using this
      exact hshift
    have hline : HasDerivAt (fun t : ℝ ↦ a₀ + t • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add a₀
    have hdiff_grad : DifferentiableAt ℝ (fun a ↦ fderiv ℝ (logZetaDet τ) a e₁) a₀ :=
      ((contDiffAt_fderiv_of_contDiffOn isOpen_nonIntHolonomySet
        (contDiffOn_logZetaDet τ) ha₀).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hdg0 : HasFDerivAt (fun a ↦ fderiv ℝ (logZetaDet τ) a e₁)
        (fderiv ℝ (fun a ↦ fderiv ℝ (logZetaDet τ) a e₁) a₀) (a₀ + (0 : ℝ) • e₁) := by
      simpa using hdiff_grad.hasFDerivAt
    have hc := (hdg0.comp_hasDerivAt (0 : ℝ) hline).deriv
    change deriv (fun t : ℝ ↦ fderiv ℝ (logZetaDet τ) (a₀ + t • e₁) e₁) 0 = _ at hc
    rw [← hc, hev.deriv_eq]
    have := deriv_comp_add_const
      (fun x' : ℝ ↦ deriv (fun x'' : ℝ ↦ Lζ ((x'' : ℂ) + (Y : ℂ) * Complex.I)) x') X 0
    simpa [add_comm] using this
  have h1_w : fderiv ℝ (fun a ↦ fderiv ℝ (logZetaDet τ) a w) a₀ w =
      deriv (fun y' : ℝ ↦ deriv (fun y'' : ℝ ↦ Lζ ((X : ℂ) + (y'' : ℂ) * Complex.I)) y') Y := by
    have hev : (fun t : ℝ ↦ fderiv ℝ (logZetaDet τ) (a₀ + t • w) w) =ᶠ[𝓝 0]
        fun t : ℝ ↦ deriv (fun y'' : ℝ ↦ Lζ ((X : ℂ) + (y'' : ℂ) * Complex.I)) (Y + t) := by
      have hcont : Continuous (fun t : ℝ ↦ a₀ + t • w) := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (isOpen_nonIntHolonomySet.mem_nhds (by simpa using ha₀))] with t ht
      rw [hdir w ht]
      have hcurve : (fun s : ℝ ↦ logZetaDet τ ((a₀ + t • w) + s • w)) =
          fun s : ℝ ↦ Lζ ((X : ℂ) + ((Y + t + s : ℝ) : ℂ) * Complex.I) := by
        ext s
        have hζ_eq : holonomyZeta τ ((a₀ + t • w + s • w) 0) ((a₀ + t • w + s • w) 1) =
            (X : ℂ) + ((Y + t + s : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp only [X, holonomyZeta, w, x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, sub_re, ofReal_re, mul_re, ofReal_im,
              Complex.I_re, mul_zero, zero_mul, sub_zero, add_re]
            field_simp
            ring
          · simp only [Y, holonomyZeta, w, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, sub_im, ofReal_im, mul_im, ofReal_re,
              UpperHalfPlane.coe_im, Complex.I_im, zero_mul, add_zero, zero_add, add_im, mul_one]
            field_simp
            ring
        simp only [logZetaDet_def, zetaDet_def, Lζ, hζ_eq]
      rw [hcurve]
      have hshift : deriv (fun s : ℝ ↦ Lζ ((X : ℂ) + ((Y + t + s : ℝ) : ℂ) * Complex.I)) 0 =
          deriv (fun y'' : ℝ ↦ Lζ ((X : ℂ) + (y'' : ℂ) * Complex.I)) (Y + t) := by
        have := deriv_comp_add_const (fun y'' : ℝ ↦ Lζ ((X : ℂ) + (y'' : ℂ) * Complex.I)) (Y + t) 0
        simpa [add_comm, add_left_comm] using this
      exact hshift
    have hline : HasDerivAt (fun t : ℝ ↦ a₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a₀
    have hdiff_grad : DifferentiableAt ℝ (fun a ↦ fderiv ℝ (logZetaDet τ) a w) a₀ :=
      ((contDiffAt_fderiv_of_contDiffOn isOpen_nonIntHolonomySet
        (contDiffOn_logZetaDet τ) ha₀).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _)
    have hdg0 : HasFDerivAt (fun a ↦ fderiv ℝ (logZetaDet τ) a w)
        (fderiv ℝ (fun a ↦ fderiv ℝ (logZetaDet τ) a w) a₀) (a₀ + (0 : ℝ) • w) := by
      simpa using hdiff_grad.hasFDerivAt
    have hc := (hdg0.comp_hasDerivAt (0 : ℝ) hline).deriv
    change deriv (fun t : ℝ ↦ fderiv ℝ (logZetaDet τ) (a₀ + t • w) w) 0 = _ at hc
    rw [← hc, hev.deriv_eq]
    have := deriv_comp_add_const
      (fun y' : ℝ ↦ deriv (fun y'' : ℝ ↦ Lζ ((X : ℂ) + (y'' : ℂ) * Complex.I)) y') Y 0
    simpa [add_comm] using this
  have hlat : ∀ m n : ℤ, (X : ℂ) + (Y : ℂ) * Complex.I ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ) := by
    rw [hζ₀]
    exact (holonomyZeta_not_mem_lattice_iff τ (a₀ 0) (a₀ 1)).mpr ha₀
  have hlap := laplacian_log_zetaDet_holonomyZeta τ X Y hlat
  have hsum_hess := congrArg₂ (· + ·) (hhess e₁ e₁) (hhess w w)
  rw [h1_e₁, h1_w] at hsum_hess
  change deriv (fun x' : ℝ ↦ deriv (fun x'' : ℝ ↦ Lζ ((x'' : ℂ) + (Y : ℂ) * Complex.I)) x') X +
    deriv (fun y' : ℝ ↦ deriv (fun y'' : ℝ ↦ Lζ ((X : ℂ) + (y'' : ℂ) * Complex.I)) y') Y =
    -4 * Real.pi / τ.im at hlap
  rw [hlap] at hsum_hess
  have hquad_sum : e₁ ⬝ᵥ (invGramMatrix τ *ᵥ e₁) + w ⬝ᵥ (invGramMatrix τ *ᵥ w) = 2 / y ^ 2 := by
    have hτim : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'
    rw [invGramMatrix_def]
    simp only [dotProduct, Fin.sum_univ_two, mulVec, e₁, w, mat2_00, mat2_01,
      mat2_10, mat2_11, x, y, Complex.normSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  rw [← mul_add, hquad_sum] at hsum_hess
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  change -4 * Real.pi / y = c * (2 / y ^ 2) at hsum_hess
  field_simp at hsum_hess
  dsimp [y] at hsum_hess
  linarith

private theorem determinantResponse_of_fixed {τ : ℍ} {S : SpecialLinearGroup (Fin 2) ℤ}
    (hS_aut : IsProperAutomorphism τ S) (hord : 3 ≤ orderOf S)
    (hS_det : ∀ x : Fin 2 → ℝ, zetaDet τ ((sl2Real S *ᵥ x) 0) ((sl2Real S *ᵥ x) 1) =
      zetaDet τ (x 0) (x 1))
    {a₀ : Fin 2 → ℝ} (ha₀ : a₀ ∈ nonIntHolonomySet) (hfix : toHolonomyTorus a₀ ∈ fixedTorusSet S) :
    fderiv ℝ (logZetaDet τ) a₀ = 0 ∧
      ∀ u v : Fin 2 → ℝ,
        -fderiv ℝ (fun x ↦ fderiv ℝ (logZetaDet τ) x u) a₀ v =
          2 * Real.pi * τ.im * (u ⬝ᵥ (invGramMatrix τ *ᵥ v)) := by
  have hS : ∀ x : Fin 2 → ℝ, logZetaDet τ (sl2Real S *ᵥ x) = logZetaDet τ x := fun x ↦ by
    simp only [logZetaDet_def, hS_det]
  refine ⟨?_, ?_⟩
  · exact fderiv_eq_zero_of_isProperAutomorphism_on hord isOpen_nonIntHolonomySet
      (fun _ hx ↦ nonIntHolonomySet_sl2 S hx)
      (fun k _ hx ↦ nonIntHolonomySet_add_int k hx)
      ha₀ hfix (contDiffOn_logZetaDet τ) hS (fun k x ↦ logZetaDet_add_int τ k x)
  · obtain ⟨c, hc⟩ := hessian_proportional_invGramMatrix_on
      hS_aut hord isOpen_nonIntHolonomySet
      (fun _ hx ↦ nonIntHolonomySet_sl2 S hx)
      (fun k _ hx ↦ nonIntHolonomySet_add_int k hx)
      ha₀ hfix (contDiffOn_logZetaDet τ) hS (fun k x ↦ logZetaDet_add_int τ k x)
    have hc_eq := hessian_scalar_eq_neg_two_pi_im ha₀ hc
    intro u v
    rw [hc u v, hc_eq]
    ring

/-- **Theorem 3.2 (, , Square Lattice)**:
At $(\tau, a) = (\mathrm{i}, (1/2, 1/2))$, the determinant current vanishes
($\bm{\mathcal{J}} = -\nabla_a \log D_{\mathrm{i}} = 0$) and the determinant susceptibility equals
$$\mathcal{K} = -\mathrm{Hess}_a \log D_{\mathrm{i}}
= 2\pi (\Im \mathrm{i})\, G_{\mathrm{i}}^{-1}.$$ -/
theorem determinantResponse_square :
    fderiv ℝ (logZetaDet squareModulus) ![1 / 2, 1 / 2] = 0 ∧
      ∀ u v : Fin 2 → ℝ,
        -fderiv ℝ (fun x ↦ fderiv ℝ (logZetaDet squareModulus) x u) ![1 / 2, 1 / 2] v =
          2 * Real.pi * squareModulus.im * (u ⬝ᵥ (invGramMatrix squareModulus *ᵥ v)) := by
  have ha₀ : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ nonIntHolonomySet := by
    rintro ⟨m, n, h0, _⟩
    simp only [Matrix.cons_val_zero] at h0
    have : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (m : ℝ))
    omega
  exact determinantResponse_of_fixed rotMat4_isProperAutomorphism
    (by rw [rotMat4_orderOf]; decide) zetaDet_rotMat4 ha₀ (by simp [fixedTorusSet_rotMat4])

/-- **Theorem 3.2 (, , Hexagonal Lattice)**:
At $(\tau, a) = (\rho, (1/3, 2/3))$, the determinant current vanishes
($\bm{\mathcal{J}} = -\nabla_a \log D_\rho = 0$) and the determinant susceptibility equals
$$\mathcal{K} = -\mathrm{Hess}_a \log D_\rho = 2\pi (\Im \rho)\, G_\rho^{-1}.$$ -/
theorem determinantResponse_hex_left :
    fderiv ℝ (logZetaDet hexModulus) ![1 / 3, 2 / 3] = 0 ∧
      ∀ u v : Fin 2 → ℝ,
        -fderiv ℝ (fun x ↦ fderiv ℝ (logZetaDet hexModulus) x u) ![1 / 3, 2 / 3] v =
          2 * Real.pi * hexModulus.im * (u ⬝ᵥ (invGramMatrix hexModulus *ᵥ v)) := by
  have ha₀ : (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ nonIntHolonomySet := by
    rintro ⟨m, n, h0, _⟩
    simp only [Matrix.cons_val_zero] at h0
    have : (1 : ℤ) = 3 * m := by exact_mod_cast (by linarith : (1 : ℝ) = 3 * (m : ℝ))
    omega
  exact determinantResponse_of_fixed rotMat3_isProperAutomorphism
    (by rw [rotMat3_orderOf]) zetaDet_rotMat3 ha₀ (by simp [fixedTorusSet_rotMat3])

/-- **Theorem 3.2 (, , Hexagonal Lattice,
second deep hole)**: At $(\tau, a) = (\rho, (2/3, 1/3))$, $\bm{\mathcal{J}} = 0$ and
$\mathcal{K} = 2\pi (\Im \rho)\, G_\rho^{-1}$. -/
theorem determinantResponse_hex_right :
    fderiv ℝ (logZetaDet hexModulus) ![2 / 3, 1 / 3] = 0 ∧
      ∀ u v : Fin 2 → ℝ,
        -fderiv ℝ (fun x ↦ fderiv ℝ (logZetaDet hexModulus) x u) ![2 / 3, 1 / 3] v =
          2 * Real.pi * hexModulus.im * (u ⬝ᵥ (invGramMatrix hexModulus *ᵥ v)) := by
  have ha₀ : (![2 / 3, 1 / 3] : Fin 2 → ℝ) ∈ nonIntHolonomySet := by
    rintro ⟨m, n, h0, _⟩
    simp only [Matrix.cons_val_zero] at h0
    have : (2 : ℤ) = 3 * m := by exact_mod_cast (by linarith : (2 : ℝ) = 3 * (m : ℝ))
    omega
  exact determinantResponse_of_fixed rotMat3_isProperAutomorphism
    (by rw [rotMat3_orderOf]) zetaDet_rotMat3 ha₀ (by simp [fixedTorusSet_rotMat3])

/-! ### 4. Transcendental Rectangular Moduli (`rem:not-detectable`) -/

/-- **Remark 2.3 (, $\tau = i\pi$)**: $\tau = i\pi$ is not imaginary
quadratic (since $\pi^2 \notin \mathbb{Q}$), yet its unique deep hole modulo $\mathbb{Z}^2$ is
the antiperiodic point $(1/2, 1/2)$. -/
theorem not_isImaginaryQuadratic_I_mul_pi :
    ¬ IsImaginaryQuadratic (imaginaryModulus Real.pi_pos) := by
  refine not_isImaginaryQuadratic_imaginaryModulus_of_irrational_sq Real.pi_pos ?_
  rintro ⟨q, hq⟩
  apply Complex.transcendental_rat_I_mul_pi
  have halg_sq : IsAlgebraic ℚ ((Complex.I * (Real.pi : ℂ)) ^ 2) := by
    have hpow : (Complex.I * (Real.pi : ℂ)) ^ 2 = -((q : ℚ) : ℂ) := by
      have hqC : ((Real.pi : ℂ) ^ 2) = ((q : ℚ) : ℂ) := by
        exact_mod_cast hq.symm
      calc (Complex.I * (Real.pi : ℂ)) ^ 2
        _ = Complex.I ^ 2 * (Real.pi : ℂ) ^ 2 := by ring
        _ = -1 * ((q : ℚ) : ℂ) := by rw [Complex.I_sq, hqC]
        _ = -((q : ℚ) : ℂ) := by ring
    rw [hpow]
    exact (isAlgebraic_algebraMap q).neg
  exact halg_sq.of_pow (by decide : 0 < 2)

theorem isDeepHole_I_mul_pi_half :
    IsDeepHole (imaginaryModulus Real.pi_pos) (fun _ ↦ 1 / 2) :=
  (isDeepHole_imaginary_axis_iff Real.pi_pos (fun _ ↦ 1 / 2)).mpr rfl

/-- **Remark 2.3 (, $\tau = i\mathrm{e}$)**: $\tau = i\mathrm{e}$ is not
imaginary quadratic (since $\mathrm{e}^2 \notin \mathbb{Q}$), yet its unique deep hole modulo
$\mathbb{Z}^2$ is the antiperiodic point $(1/2, 1/2)$. -/
theorem not_isImaginaryQuadratic_I_mul_exp_one :
    ¬ IsImaginaryQuadratic (imaginaryModulus (Real.exp_pos 1)) := by
  refine not_isImaginaryQuadratic_imaginaryModulus_of_irrational_sq (Real.exp_pos 1) ?_
  have hsq : Real.exp 1 ^ 2 = Real.exp ((2 : ℚ) : ℝ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  exact Real.irrational_exp_ratCast (by decide : (2 : ℚ) ≠ 0)

theorem isDeepHole_I_mul_exp_one_half :
    IsDeepHole (imaginaryModulus (Real.exp_pos 1)) (fun _ ↦ 1 / 2) :=
  (isDeepHole_imaginary_axis_iff (Real.exp_pos 1) (fun _ ↦ 1 / 2)).mpr rfl

end Papers.arxiv_2608_16501
