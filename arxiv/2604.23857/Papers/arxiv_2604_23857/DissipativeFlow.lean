module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathy K. R., Rickmoy Samanta,
   "Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections",
   arXiv:2604.23857 (v2), https://arxiv.org/abs/2604.23857v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dissipative Vortex Flow Equations

This module formalizes Section 3 of Aswathy K. R. and Rickmoy Samanta,
*Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections*
(`arXiv:2604.23857v2`).

## Main declarations

- `wirtingerW`, `wirtingerWBar`, `star_wirtingerW`, `fderiv_eq_wirtinger`: coordinate Wirtinger
  partial derivatives $\partial H / \partial w_j$ and $\partial H / \partial \overline{w}_j$ of a
  real-valued Hamiltonian $H : (\mathrm{Fin}\,N \to \mathbb{C}) \to \mathbb{R}$ built from
  `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`, and the complex differential
  expansion.
- `conservativeVel`, `mul_conservativeVel`, `mul_star_conservativeVel`,
  `hasDerivAt_hamiltonian_along_conservative`: conservative point-vortex equations in complex
  coordinates and conservation of $H$.
- `rotatedVel`, `dissipativeVel`, `dissipativeVel_eq_symplectic_sub_gradient`,
  `star_dissipativeVel_eq_symplectic_sub_gradient`: transverse mutual-friction rotation
  $\mathbf{v}_j - \gamma \kappa_j \hat{\mathbf{z}} \times \mathbf{v}_j$ in complex coordinates and
  its decomposition into symplectic and gradient parts.
- `hasDerivAt_hamiltonian_along_dissipative`, `hamiltonian_deriv_nonpos`,
  `hasDerivAt_hamiltonian_quantized`, `hamiltonian_quantized_deriv_nonpos`,
  `antitoneOn_hamiltonian_along_dissipative`: exact energy dissipation rate
  $dH/dt = -4\gamma \sum_j (\kappa_j / \Gamma_j)|\partial H / \partial w_j|^2$ and monotonic energy
  decay for $\gamma \ge 0$.

## Source correspondence

- Section 3: conservative complex flow, rotated velocity, symplectic--gradient decomposition,
  general energy dissipation law, and
  quantized-vortex monotonic decay.

## Formalization notes

None in this module; all statements match `arXiv:2604.23857v2` under standard Lean axioms.
-/

namespace Papers.arxiv_2604_23857

public section

/-! ### Wirtinger Derivatives and Conservative Point-Vortex Flow -/

/-- Coordinate Wirtinger holomorphic derivative $\partial H / \partial w_j$ of a real-valued
function $H : (\mathrm{Fin}\,N \to \mathbb{C}) \to \mathbb{R}$ at $w$, defined as the canonical
`TauCeti.wirtingerDeriv` evaluated along the $j$-th coordinate basis vector. -/
noncomputable def wirtingerW {N : ℕ} (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) : ℂ :=
  TauCeti.wirtingerDeriv (fun y ↦ (H y : ℂ)) w (Pi.single j 1)

/-- Function-level defining equation for `wirtingerW`. -/
theorem wirtingerW_def {N : ℕ} :
    @wirtingerW N = fun H w j ↦
      TauCeti.wirtingerDeriv (fun y ↦ (H y : ℂ)) w (Pi.single j 1) := by
  ext H w j; rfl

/-- Coordinate Wirtinger antiholomorphic derivative $\partial H / \partial \overline{w}_j$ of a
real-valued function $H : (\mathrm{Fin}\,N \to \mathbb{C}) \to \mathbb{R}$ at $w$, defined as the
canonical `TauCeti.conjWirtingerDeriv` evaluated along the $j$-th coordinate basis vector. -/
noncomputable def wirtingerWBar {N : ℕ} (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) : ℂ :=
  TauCeti.conjWirtingerDeriv (fun y ↦ (H y : ℂ)) w (Pi.single j 1)

/-- Function-level defining equation for `wirtingerWBar`. -/
theorem wirtingerWBar_def {N : ℕ} :
    @wirtingerWBar N = fun H w j ↦
      TauCeti.conjWirtingerDeriv (fun y ↦ (H y : ℂ)) w (Pi.single j 1) := by
  ext H w j; rfl

private lemma fderiv_ofReal_comp_apply {N : ℕ} (H : (Fin N → ℂ) → ℝ) (w v : Fin N → ℂ) :
    fderiv ℝ (fun y ↦ (H y : ℂ)) w v = ((fderiv ℝ H w v : ℝ) : ℂ) := by
  by_cases hH : DifferentiableAt ℝ H w
  · have hd : HasFDerivAt (fun y ↦ (H y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ H w)) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w hH.hasFDerivAt
    rw [hd.fderiv]
    rfl
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ (H y : ℂ)) w := by
      intro hd
      exact hH (Complex.reCLM.differentiableAt.comp w hd)
    simp [fderiv_zero_of_not_differentiableAt hH, fderiv_zero_of_not_differentiableAt hnot]

private lemma smul_I_single_one {N : ℕ} (j : Fin N) :
    Complex.I • (Pi.single j (1 : ℂ) : Fin N → ℂ) = Pi.single j Complex.I := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- Real Fréchet derivative formula for `wirtingerW`:
$\frac{\partial H}{\partial w_j} = \frac{1}{2}(\partial_{x_j} H - i\,\partial_{y_j} H)$. -/
theorem wirtingerW_apply {N : ℕ} (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    wirtingerW H w j =
      ((fderiv ℝ H w (Pi.single j 1) : ℝ) : ℂ) / 2 -
        Complex.I * ((fderiv ℝ H w (Pi.single j Complex.I) : ℝ) : ℂ) / 2 := by
  rw [wirtingerW, TauCeti.wirtingerDeriv_apply, smul_I_single_one,
    fderiv_ofReal_comp_apply, fderiv_ofReal_comp_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Real Fréchet derivative formula for `wirtingerWBar`:
$\frac{\partial H}{\partial \overline{w}_j} =
\frac{1}{2}(\partial_{x_j} H + i\,\partial_{y_j} H)$. -/
theorem wirtingerWBar_apply {N : ℕ} (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    wirtingerWBar H w j =
      ((fderiv ℝ H w (Pi.single j 1) : ℝ) : ℂ) / 2 +
        Complex.I * ((fderiv ℝ H w (Pi.single j Complex.I) : ℝ) : ℂ) / 2 := by
  rw [wirtingerWBar, TauCeti.conjWirtingerDeriv_apply, smul_I_single_one,
    fderiv_ofReal_comp_apply, fderiv_ofReal_comp_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- For a real-valued Hamiltonian $H$, $\overline{\partial H / \partial w_j} =
\partial H / \partial \overline{w}_j$. -/
@[simp]
theorem star_wirtingerW {N : ℕ} (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    star (wirtingerW H w j) = wirtingerWBar H w j := by
  rw [wirtingerW, wirtingerWBar, Complex.star_def,
    TauCeti.conjWirtingerDeriv_ofReal_comp_apply]

/-- For a real-valued Hamiltonian $H$, $\overline{\partial H / \partial \overline{w}_j} =
\partial H / \partial w_j$. -/
@[simp]
theorem star_wirtingerWBar {N : ℕ} (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    star (wirtingerWBar H w j) = wirtingerW H w j := by
  rw [← star_wirtingerW, star_star]

/-- Expansion of the complexified Fréchet differential $dH_w(v)$ in Wirtinger coordinates:
$dH_w(v) = \sum_{j=1}^N \left(\frac{\partial H}{\partial w_j} v_j +
\frac{\partial H}{\partial \overline{w}_j} \overline{v_j}\right)$. -/
theorem fderiv_eq_wirtinger {N : ℕ} (H : (Fin N → ℂ) → ℝ) (w v : Fin N → ℂ) :
    ((fderiv ℝ H w v : ℝ) : ℂ) =
      ∑ j : Fin N, (wirtingerW H w j * v j + wirtingerWBar H w j * star (v j)) := by
  have hv_sum : v = ∑ j : Fin N, Pi.single j (v j) := (Finset.univ_sum_single v).symm
  have hsingle : ∀ j : Fin N,
      (Pi.single j (v j) : Fin N → ℂ) =
        (v j).re • (Pi.single j (1 : ℂ) : Fin N → ℂ) +
          (v j).im • (Pi.single j Complex.I : Fin N → ℂ) := by
    intro j
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp [Complex.re_add_im]
    · simp [hkj]
  have hf : fderiv ℝ H w v =
      ∑ j : Fin N, ((v j).re * fderiv ℝ H w (Pi.single j 1) +
        (v j).im * fderiv ℝ H w (Pi.single j Complex.I)) := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsingle j, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hf, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  simp only [wirtingerW_apply, wirtingerWBar_apply, Complex.star_def]
  have hre : ((v j).re : ℂ) = (v j + starRingEnd ℂ (v j)) / 2 := by
    rw [Complex.add_conj]
    push_cast
    ring
  have him : ((v j).im : ℂ) = (v j - starRingEnd ℂ (v j)) / (2 * Complex.I) := by
    rw [Complex.sub_conj]
    push_cast
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
  rw [hre, him]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Complexified chain rule along a differentiable trajectory $w : \mathbb{R} \to \mathbb{C}^N$:
$\frac{d}{dt} H(w(t)) = \sum_j \left(\frac{\partial H}{\partial w_j}\dot{w}_j +
\frac{\partial H}{\partial \overline{w}_j}\dot{\overline{w}}_j\right)$. -/
theorem hasDerivAt_comp_wirtinger {N : ℕ} {H : (Fin N → ℂ) → ℝ} {w : ℝ → Fin N → ℂ}
    {v : Fin N → ℂ} {t : ℝ} (hH : DifferentiableAt ℝ H (w t))
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (v j) t) :
    HasDerivAt (fun s ↦ ((H (w s) : ℝ) : ℂ))
      (∑ j : Fin N, (wirtingerW H (w t) j * v j + wirtingerWBar H (w t) j * star (v j))) t := by
  have hd : HasDerivAt (fun s ↦ H (w s)) (fderiv ℝ H (w t) v) t :=
    hH.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hw)
  rw [← fderiv_eq_wirtinger]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd

/-- Conservative point-vortex velocity $\dot{w}_j = -\frac{2i}{\Gamma_j}
\frac{\partial H}{\partial \overline{w}_j}$. -/
@[expose]
noncomputable def conservativeVel {N : ℕ} (Γ : Fin N → ℝ) (H : (Fin N → ℂ) → ℝ)
    (w : Fin N → ℂ) (j : Fin N) : ℂ :=
  -2 * Complex.I / (Γ j : ℂ) * wirtingerWBar H w j

/-- Function-level defining equation for `conservativeVel`. -/
theorem conservativeVel_def {N : ℕ} :
    @conservativeVel N = fun Γ H w j ↦ -2 * Complex.I / (Γ j : ℂ) * wirtingerWBar H w j :=
  rfl

/-- Pointwise evaluation of `conservativeVel`. -/
@[simp]
theorem conservativeVel_apply {N : ℕ} (Γ : Fin N → ℝ) (H : (Fin N → ℂ) → ℝ)
    (w : Fin N → ℂ) (j : Fin N) :
    conservativeVel Γ H w j = -2 * Complex.I / (Γ j : ℂ) * wirtingerWBar H w j :=
  rfl

/-- Holomorphic conservative Hamiltonian equation $\Gamma_j \dot{w}_j =
-2i \frac{\partial H}{\partial \overline{w}_j}$. -/
theorem mul_conservativeVel {N : ℕ} {Γ : Fin N → ℝ} (H : (Fin N → ℂ) → ℝ)
    (w : Fin N → ℂ) {j : Fin N} (hΓ : Γ j ≠ 0) :
    (Γ j : ℂ) * conservativeVel Γ H w j = -2 * Complex.I * wirtingerWBar H w j := by
  have hΓc : (Γ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  simp only [conservativeVel_apply]
  field_simp [hΓc]

/-- Antiholomorphic conservative Hamiltonian equation $\Gamma_j \dot{\overline{w}}_j =
2i \frac{\partial H}{\partial w_j}$. -/
theorem mul_star_conservativeVel {N : ℕ} {Γ : Fin N → ℝ} (H : (Fin N → ℂ) → ℝ)
    (w : Fin N → ℂ) {j : Fin N} (hΓ : Γ j ≠ 0) :
    (Γ j : ℂ) * star (conservativeVel Γ H w j) = 2 * Complex.I * wirtingerW H w j := by
  have hΓc : (Γ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  simp only [conservativeVel_apply, map_mul, map_div₀, map_neg, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [← Complex.star_def, star_wirtingerWBar]
  field_simp [hΓc]

/-- Conservation of the Hamiltonian $H$ along the purely symplectic flow: $dH/dt = 0$. -/
theorem hasDerivAt_hamiltonian_along_conservative {N : ℕ} {Γ : Fin N → ℝ}
    {H : (Fin N → ℂ) → ℝ} {w : ℝ → Fin N → ℂ} {t : ℝ}
    (hΓ : ∀ j : Fin N, Γ j ≠ 0) (hH : DifferentiableAt ℝ H (w t))
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (conservativeVel Γ H (w t) j) t) :
    HasDerivAt (fun s ↦ H (w s)) 0 t := by
  have hd : HasDerivAt (fun s ↦ H (w s))
      (fderiv ℝ H (w t) (conservativeVel Γ H (w t))) t :=
    hH.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hw)
  suffices hzero : fderiv ℝ H (w t) (conservativeVel Γ H (w t)) = 0 by
    rwa [hzero] at hd
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, fderiv_eq_wirtinger]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hΓc : (Γ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓ j)
  simp only [conservativeVel_apply, map_mul, map_div₀, map_neg, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [← Complex.star_def, star_wirtingerWBar]
  field_simp [hΓc]
  ring

/-! ### Transverse Rotation and Dissipative Velocity Decomposition -/

/-- Transverse mutual-friction rotation $\mathbf{v}_j - \gamma \kappa_j \hat{\mathbf{z}} \times
\mathbf{v}_j$ in complex coordinates: $(1 - i\gamma\kappa_j) v_j$. -/
@[expose]
def rotatedVel {N : ℕ} (γ : ℝ) (κ : Fin N → ℝ) (v : Fin N → ℂ) (j : Fin N) : ℂ :=
  (1 - Complex.I * (γ : ℂ) * (κ j : ℂ)) * v j

/-- Function-level defining equation for `rotatedVel`. -/
theorem rotatedVel_def {N : ℕ} :
    @rotatedVel N = fun (γ : ℝ) (κ : Fin N → ℝ) (v : Fin N → ℂ) (j : Fin N) ↦
      (1 - Complex.I * (γ : ℂ) * (κ j : ℂ)) * v j :=
  rfl

/-- Pointwise evaluation of `rotatedVel`. -/
@[simp]
theorem rotatedVel_apply {N : ℕ} (γ : ℝ) (κ : Fin N → ℝ) (v : Fin N → ℂ) (j : Fin N) :
    rotatedVel γ κ v j = (1 - Complex.I * (γ : ℂ) * (κ j : ℂ)) * v j :=
  rfl

/-- Real ($x$) component of $(1 - i\gamma\kappa_j) v_j$, matching
$(\mathbf{v}_j - \gamma\kappa_j \hat{\mathbf{z}}\times \mathbf{v}_j)_x =
v_{x,j} + \gamma\kappa_j v_{y,j}$. -/
theorem re_rotatedVel {N : ℕ} (γ : ℝ) (κ : Fin N → ℝ) (v : Fin N → ℂ) (j : Fin N) :
    (rotatedVel γ κ v j).re = (v j).re - γ * κ j * (-(v j).im) := by
  simp [rotatedVel_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

/-- Imaginary ($y$) component of $(1 - i\gamma\kappa_j) v_j$, matching
$(\mathbf{v}_j - \gamma\kappa_j \hat{\mathbf{z}}\times \mathbf{v}_j)_y =
v_{y,j} - \gamma\kappa_j v_{x,j}$. -/
theorem im_rotatedVel {N : ℕ} (γ : ℝ) (κ : Fin N → ℝ) (v : Fin N → ℂ) (j : Fin N) :
    (rotatedVel γ κ v j).im = (v j).im - γ * κ j * (v j).re := by
  simp [rotatedVel_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Complex conjugate of the rotated velocity:
$\overline{(1 - i\gamma\kappa_j) v_j} = (1 + i\gamma\kappa_j) \overline{v_j}$. -/
theorem star_rotatedVel {N : ℕ} (γ : ℝ) (κ : Fin N → ℝ) (v : Fin N → ℂ) (j : Fin N) :
    star (rotatedVel γ κ v j) = (1 + Complex.I * (γ : ℂ) * (κ j : ℂ)) * star (v j) := by
  simp only [rotatedVel_apply, map_mul, map_sub, map_one, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Dissipative point-vortex velocity $\dot{w}_j^{\mathrm{diss}} =
(1 - i\gamma\kappa_j)\dot{w}_j$. -/
@[expose]
noncomputable def dissipativeVel {N : ℕ} (γ : ℝ) (κ Γ : Fin N → ℝ)
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) : ℂ :=
  (1 - Complex.I * (γ : ℂ) * (κ j : ℂ)) * conservativeVel Γ H w j

/-- Function-level defining equation for `dissipativeVel`. -/
theorem dissipativeVel_def {N : ℕ} :
    @dissipativeVel N = fun (γ : ℝ) (κ Γ : Fin N → ℝ) (H : (Fin N → ℂ) → ℝ)
        (w : Fin N → ℂ) (j : Fin N) ↦
      (1 - Complex.I * (γ : ℂ) * (κ j : ℂ)) * conservativeVel Γ H w j :=
  rfl

/-- Pointwise evaluation of `dissipativeVel`. -/
@[simp]
theorem dissipativeVel_apply {N : ℕ} (γ : ℝ) (κ Γ : Fin N → ℝ)
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    dissipativeVel γ κ Γ H w j =
      (1 - Complex.I * (γ : ℂ) * (κ j : ℂ)) * conservativeVel Γ H w j :=
  rfl

/-- Holomorphic rotated-velocity relation $\dot{w}_j^{\mathrm{diss}} =
(1 - i\gamma\kappa_j)\dot{w}_j$. -/
theorem dissipativeVel_eq_rotated_conservative {N : ℕ} (γ : ℝ) (κ Γ : Fin N → ℝ)
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    dissipativeVel γ κ Γ H w j = rotatedVel γ κ (conservativeVel Γ H w) j :=
  rfl

/-- Antiholomorphic rotated-velocity relation $\dot{\overline{w}}_j^{\mathrm{diss}} =
(1 + i\gamma\kappa_j)\dot{\overline{w}}_j$. -/
theorem star_dissipativeVel_eq_rotated_conservative {N : ℕ} (γ : ℝ) (κ Γ : Fin N → ℝ)
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    star (dissipativeVel γ κ Γ H w j) =
      (1 + Complex.I * (γ : ℂ) * (κ j : ℂ)) * star (conservativeVel Γ H w j) :=
  star_rotatedVel γ κ (conservativeVel Γ H w) j

/-- Symplectic–gradient splitting of the holomorphic dissipative velocity:
$\dot{w}_j^{\mathrm{diss}} = -\frac{2i}{\Gamma_j}\frac{\partial H}{\partial \overline{w}_j}
- \frac{2\gamma\kappa_j}{\Gamma_j}\frac{\partial H}{\partial \overline{w}_j}$. -/
theorem dissipativeVel_eq_symplectic_sub_gradient {N : ℕ} (γ : ℝ) (κ Γ : Fin N → ℝ)
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    dissipativeVel γ κ Γ H w j =
      -(2 * Complex.I / (Γ j : ℂ)) * wirtingerWBar H w j -
        (2 * (γ : ℂ) * (κ j : ℂ) / (Γ j : ℂ)) * wirtingerWBar H w j := by
  simp only [dissipativeVel_apply, conservativeVel_apply]
  calc
    (1 - Complex.I * (γ : ℂ) * (κ j : ℂ)) * (-2 * Complex.I / (Γ j : ℂ) * wirtingerWBar H w j) =
        -(2 * Complex.I / (Γ j : ℂ)) * wirtingerWBar H w j +
          Complex.I ^ 2 * (2 * (γ : ℂ) * (κ j : ℂ) / (Γ j : ℂ)) * wirtingerWBar H w j := by
      ring
    _ = -(2 * Complex.I / (Γ j : ℂ)) * wirtingerWBar H w j -
          (2 * (γ : ℂ) * (κ j : ℂ) / (Γ j : ℂ)) * wirtingerWBar H w j := by
      rw [Complex.I_sq]
      ring

/-- Symplectic–gradient splitting of the antiholomorphic dissipative velocity:
$\dot{\overline{w}}_j^{\mathrm{diss}} = \frac{2i}{\Gamma_j}\frac{\partial H}{\partial w_j}
- \frac{2\gamma\kappa_j}{\Gamma_j}\frac{\partial H}{\partial w_j}$. -/
theorem star_dissipativeVel_eq_symplectic_sub_gradient {N : ℕ} (γ : ℝ) (κ Γ : Fin N → ℝ)
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    star (dissipativeVel γ κ Γ H w j) =
      (2 * Complex.I / (Γ j : ℂ)) * wirtingerW H w j -
        (2 * (γ : ℂ) * (κ j : ℂ) / (Γ j : ℂ)) * wirtingerW H w j := by
  rw [star_dissipativeVel_eq_rotated_conservative]
  simp only [conservativeVel_apply, map_mul, map_div₀, map_neg, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [← Complex.star_def, star_wirtingerWBar]
  calc
    (1 + Complex.I * (γ : ℂ) * (κ j : ℂ)) * (-2 * -Complex.I / (Γ j : ℂ) * wirtingerW H w j) =
        (2 * Complex.I / (Γ j : ℂ)) * wirtingerW H w j +
          Complex.I ^ 2 * (2 * (γ : ℂ) * (κ j : ℂ) / (Γ j : ℂ)) * wirtingerW H w j := by
      ring
    _ = (2 * Complex.I / (Γ j : ℂ)) * wirtingerW H w j -
          (2 * (γ : ℂ) * (κ j : ℂ) / (Γ j : ℂ)) * wirtingerW H w j := by
      rw [Complex.I_sq]
      ring

/-! ### Energy Dissipation Identity and Monotonic Decay -/

/-- Pointwise cancellation of the symplectic terms in the Wirtinger energy pairing:
$\frac{\partial H}{\partial w_j} \dot{w}_j^{\mathrm{diss}} +
\frac{\partial H}{\partial \overline{w}_j} \dot{\overline{w}}_j^{\mathrm{diss}} =
-4\gamma \frac{\kappa_j}{\Gamma_j} \left|\frac{\partial H}{\partial w_j}\right|^2$. -/
theorem wirtinger_pairing_dissipative {N : ℕ} (γ : ℝ) (κ Γ : Fin N → ℝ)
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (j : Fin N) :
    wirtingerW H w j * dissipativeVel γ κ Γ H w j +
        wirtingerWBar H w j * star (dissipativeVel γ κ Γ H w j) =
      -4 * (γ : ℂ) * ((κ j : ℂ) / (Γ j : ℂ)) * ((‖wirtingerW H w j‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_dissipativeVel_eq_symplectic_sub_gradient, dissipativeVel_eq_symplectic_sub_gradient]
  have hnorm : wirtingerW H w j * wirtingerWBar H w j = ((‖wirtingerW H w j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← star_wirtingerW, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    wirtingerW H w j *
          (-(2 * Complex.I / (Γ j : ℂ)) * wirtingerWBar H w j -
            (2 * (γ : ℂ) * (κ j : ℂ) / (Γ j : ℂ)) * wirtingerWBar H w j) +
        wirtingerWBar H w j *
          ((2 * Complex.I / (Γ j : ℂ)) * wirtingerW H w j -
            (2 * (γ : ℂ) * (κ j : ℂ) / (Γ j : ℂ)) * wirtingerW H w j) =
        -4 * (γ : ℂ) * ((κ j : ℂ) / (Γ j : ℂ)) * (wirtingerW H w j * wirtingerWBar H w j) := by
      ring
    _ = -4 * (γ : ℂ) * ((κ j : ℂ) / (Γ j : ℂ)) * ((‖wirtingerW H w j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hnorm]

/-- General energy dissipation law along the dissipative vortex flow:
$\frac{dH}{dt} = -4\gamma \sum_{j=1}^N \frac{\kappa_j}{\Gamma_j}
\left|\frac{\partial H}{\partial w_j}\right|^2$. -/
theorem hasDerivAt_hamiltonian_along_dissipative {N : ℕ} {γ : ℝ} {κ Γ : Fin N → ℝ}
    {H : (Fin N → ℂ) → ℝ} {w : ℝ → Fin N → ℂ} {t : ℝ}
    (hH : DifferentiableAt ℝ H (w t))
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (dissipativeVel γ κ Γ H (w t) j) t) :
    HasDerivAt (fun s ↦ H (w s))
      (-4 * γ * ∑ j : Fin N, (κ j / Γ j) * ‖wirtingerW H (w t) j‖ ^ 2) t := by
  have hd : HasDerivAt (fun s ↦ H (w s))
      (fderiv ℝ H (w t) (dissipativeVel γ κ Γ H (w t))) t :=
    hH.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hw)
  suffices hval :
      fderiv ℝ H (w t) (dissipativeVel γ κ Γ H (w t)) =
        -4 * γ * ∑ j : Fin N, (κ j / Γ j) * ‖wirtingerW H (w t) j‖ ^ 2 by
    rwa [hval] at hd
  apply Complex.ofReal_injective
  rw [fderiv_eq_wirtinger]
  simp only [wirtinger_pairing_dissipative, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Nonpositivity of the Hamiltonian dissipation rate when $\gamma \ge 0$ and
$\kappa_j / \Gamma_j \ge 0$ for all $j$. -/
theorem hamiltonian_deriv_nonpos {N : ℕ} {γ : ℝ} {κ Γ : Fin N → ℝ}
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (hγ : 0 ≤ γ) (hκΓ : ∀ j : Fin N, 0 ≤ κ j / Γ j) :
    -4 * γ * ∑ j : Fin N, (κ j / Γ j) * ‖wirtingerW H w j‖ ^ 2 ≤ 0 := by
  have hsum : 0 ≤ ∑ j : Fin N, (κ j / Γ j) * ‖wirtingerW H w j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hκΓ j) (sq_nonneg _)
  have hpre : -4 * γ ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg hpre hsum

/-- Strict negativity of the Hamiltonian dissipation rate when $\gamma > 0$,
$\kappa_j / \Gamma_j > 0$ for all $j$, and the configuration is not a critical point of $H$. -/
theorem hamiltonian_deriv_neg_of_pos {N : ℕ} {γ : ℝ} {κ Γ : Fin N → ℝ}
    (H : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (hγ : 0 < γ) (hκΓ : ∀ j : Fin N, 0 < κ j / Γ j)
    {j₀ : Fin N} (hcrit : wirtingerW H w j₀ ≠ 0) :
    -4 * γ * ∑ j : Fin N, (κ j / Γ j) * ‖wirtingerW H w j‖ ^ 2 < 0 := by
  have hterm_pos : 0 < (κ j₀ / Γ j₀) * ‖wirtingerW H w j₀‖ ^ 2 :=
    mul_pos (hκΓ j₀) (sq_pos_of_pos (norm_pos_iff.mpr hcrit))
  have hsum : 0 < ∑ j : Fin N, (κ j / Γ j) * ‖wirtingerW H w j‖ ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (le_of_lt (hκΓ j)) (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  have hpre : -4 * γ < 0 := by linarith
  exact mul_neg_of_neg_of_pos hpre hsum

/-- Global monotonic energy decay along a dissipative vortex trajectory on any convex time
interval $s \subseteq \mathbb{R}$ when $\gamma \ge 0$ and $\kappa_j / \Gamma_j \ge 0$. -/
theorem antitoneOn_hamiltonian_along_dissipative {N : ℕ} {γ : ℝ} {κ Γ : Fin N → ℝ}
    {H : (Fin N → ℂ) → ℝ} {w : ℝ → Fin N → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : 0 ≤ γ) (hκΓ : ∀ j : Fin N, 0 ≤ κ j / Γ j)
    (hH : ∀ t ∈ s, DifferentiableAt ℝ H (w t))
    (hw : ∀ t ∈ s, ∀ j : Fin N, HasDerivAt (fun r ↦ w r j) (dissipativeVel γ κ Γ H (w t) j) t) :
    AntitoneOn (fun t ↦ H (w t)) s := by
  refine antitoneOn_of_deriv_nonpos hs ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_hamiltonian_along_dissipative
      (hH t ht) (hw t ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_hamiltonian_along_dissipative
      (hH t (interior_subset ht))
      (hw t (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_hamiltonian_along_dissipative
      (hH t (interior_subset ht)) (hw t (interior_subset ht))).deriv]
    exact hamiltonian_deriv_nonpos H (w t) hγ hκΓ

/-- Energy dissipation law specialized to quantized unit vortices ($\Gamma_j = \kappa_j = \pm 1$):
$\frac{dH}{dt} = -4\gamma \sum_{j=1}^N \left|\frac{\partial H}{\partial w_j}\right|^2$. -/
theorem hasDerivAt_hamiltonian_quantized {N : ℕ} {γ : ℝ} {κ Γ : Fin N → ℝ}
    {H : (Fin N → ℂ) → ℝ} {w : ℝ → Fin N → ℂ} {t : ℝ}
    (hquant : ∀ j : Fin N, Γ j = κ j ∧ (κ j = 1 ∨ κ j = -1))
    (hH : DifferentiableAt ℝ H (w t))
    (hw : ∀ j : Fin N, HasDerivAt (fun s ↦ w s j) (dissipativeVel γ κ Γ H (w t) j) t) :
    HasDerivAt (fun s ↦ H (w s)) (-4 * γ * ∑ j : Fin N, ‖wirtingerW H (w t) j‖ ^ 2) t := by
  have hd := hasDerivAt_hamiltonian_along_dissipative hH hw
  suffices hsum :
      (∑ j : Fin N, (κ j / Γ j) * ‖wirtingerW H (w t) j‖ ^ 2) =
        ∑ j : Fin N, ‖wirtingerW H (w t) j‖ ^ 2 by
    rwa [hsum] at hd
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hquant j with ⟨hΓκ, hκ⟩
  have hκ0 : κ j ≠ 0 := by rcases hκ with h1 | hm1 <;> linarith
  rw [hΓκ, div_self hκ0, one_mul]

/-- Monotonic energy decay inequality for quantized unit vortices ($\Gamma_j = \kappa_j = \pm 1$)
with $\gamma \ge 0$:
$-4\gamma \sum_{j=1}^N \left|\frac{\partial H}{\partial w_j}\right|^2 \le 0$. -/
theorem hamiltonian_quantized_deriv_nonpos {N : ℕ} {γ : ℝ} (H : (Fin N → ℂ) → ℝ)
    (w : Fin N → ℂ) (hγ : 0 ≤ γ) :
    -4 * γ * ∑ j : Fin N, ‖wirtingerW H w j‖ ^ 2 ≤ 0 := by
  have hsum : 0 ≤ ∑ j : Fin N, ‖wirtingerW H w j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hpre : -4 * γ ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg hpre hsum

/-- Global monotonic energy decay for quantized unit vortices ($\Gamma_j = \kappa_j = \pm 1$)
with $\gamma \ge 0$ on any convex time interval $s \subseteq \mathbb{R}$. -/
theorem antitoneOn_hamiltonian_quantized {N : ℕ} {γ : ℝ} {κ Γ : Fin N → ℝ}
    {H : (Fin N → ℂ) → ℝ} {w : ℝ → Fin N → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hγ : 0 ≤ γ) (hquant : ∀ j : Fin N, Γ j = κ j ∧ (κ j = 1 ∨ κ j = -1))
    (hH : ∀ t ∈ s, DifferentiableAt ℝ H (w t))
    (hw : ∀ t ∈ s, ∀ j : Fin N, HasDerivAt (fun r ↦ w r j) (dissipativeVel γ κ Γ H (w t) j) t) :
    AntitoneOn (fun t ↦ H (w t)) s := by
  refine antitoneOn_hamiltonian_along_dissipative hs hγ ?_ hH hw
  intro j
  rcases hquant j with ⟨hΓκ, hκ⟩
  have hκ0 : κ j ≠ 0 := by rcases hκ with h1 | hm1 <;> linarith
  rw [hΓκ, div_self hκ0]
  norm_num

end

end Papers.arxiv_2604_23857
