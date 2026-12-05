module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalii Shpakivskyi, "Hypercomplex Method
   for Solving Nonlinear PDEs", arXiv:2610.27042, https://arxiv.org/abs/2610.27042. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_27042/README.md.
-/

/-!
# The Pointwise Quadratic Algebra $\mathcal{A}_2(u(x,y))$ and Monogenic Functions

This module formalizes Sections 1 and 2 of Vitalii Shpakivskyi's paper *Hypercomplex Method
for Solving Nonlinear PDEs* (`arXiv:2610.27042`).

At each point $p = (x, y) \in D \subseteq \mathbb{R}^2$, the commutative associative algebra
$\mathcal{A}_2(u(p))$ with basis $\{e_1, e_2\}$ satisfying
$$e_1^2 = e_1, \qquad e_1 e_2 = e_2 e_1 = e_2, \qquad e_2^2 = A(u(p))\,e_1 + B(u(p))\,e_2$$
is modeled directly by Mathlib's `QuadraticAlgebra ℝ (A (u p)) (B (u p))`, with $e_1 = 1$ and
$e_2 = \omega$. A function $\Phi(x, y) = u(x, y)\,e_1 + v(x, y)\,e_2$ with components
$u, v \in C^2(D)$ is monogenic on $D$ when at every point $p \in D$ there exists a hypercomplex
derivative $\Phi'(p) \in \mathcal{A}_2(u(p))$ such that the algebraic total differential satisfies
$d\Phi = \Phi'(p)\,d\zeta$.

## Main declarations

- `Papers.arxiv_2610_27042.partialX`, `Papers.arxiv_2610_27042.partialY`: first partial
  derivatives in $x$ and $y$ on $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$.
- `Papers.arxiv_2610_27042.partialXX`, `Papers.arxiv_2610_27042.partialXY`,
  `Papers.arxiv_2610_27042.partialYX`, `Papers.arxiv_2610_27042.partialYY`: second partial
  derivatives on $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$.
- `Papers.arxiv_2610_27042.algebraElem`: the element $u(p) e_1 + v(p) e_2$ in
  `QuadraticAlgebra ℝ (A (u p)) (B (u p))`.
- `Papers.arxiv_2610_27042.IsMonogenicOn`: hypercomplex monogenicity (`dPhi = Phi' * dzeta`)
  on $D \subseteq \mathbb{R}^2$.
- `Papers.arxiv_2610_27042.isMonogenicOn_iff_mul_omega`: operator Cauchy–Riemann criterion
  $\Phi_y = \Phi_x e_2$.
- `Papers.arxiv_2610_27042.isMonogenicOn_iff_cauchyRiemann`: componentwise nonlinear
  Cauchy–Riemann system $u_y = A(u) v_x$, $v_y = u_x + B(u) v_x$.
- Positive and negative monogenicity witnesses for non-constant structural coefficients $A, B$.

## Source correspondence

- : `basis_one_mul_one`, `basis_one_mul_omega`,
  `basis_omega_mul_one`, `basis_omega_mul_omega`.
- : `algebraElem`, `algebraElem_eq_smul_add_smul`.
- : `IsMonogenicOn`, `isMonogenicOn_iff`.
- : `isMonogenicOn_iff_mul_omega`.
- : `isMonogenicOn_iff_cauchyRiemann`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27042

open Set
open scoped QuadraticAlgebra Topology

/-! ### Part 1: Coordinate Partial Derivatives on `ℝ × ℝ` -/

section PartialDerivatives

/-- First partial derivative of `f : ℝ × ℝ → ℝ` with respect to the first coordinate `x`. -/
def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- First partial derivative of `f : ℝ × ℝ → ℝ` with respect to the second coordinate `y`. -/
def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (0, 1)

/-- Second partial derivative `f_{xx}` at `p`. -/
def partialXX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialX f) p

/-- Mixed second partial derivative `f_{xy} = ∂_y(∂_x f)` at `p`. -/
def partialXY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialY (partialX f) p

/-- Mixed second partial derivative `f_{yx} = ∂_x(∂_y f)` at `p`. -/
def partialYX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX (partialY f) p

/-- Second partial derivative `f_{yy}` at `p`. -/
def partialYY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialY (partialY f) p

/-- Defining equation for `partialX`. -/
theorem partialX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX f p = fderiv ℝ f p (1, 0) := rfl

/-- Defining equation for `partialY`. -/
theorem partialY_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY f p = fderiv ℝ f p (0, 1) := rfl

/-- Defining equation for `partialXX`. -/
theorem partialXX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXX f p = partialX (partialX f) p := rfl

/-- Defining equation for `partialXY`. -/
theorem partialXY_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialXY f p = partialY (partialX f) p := rfl

/-- Defining equation for `partialYX`. -/
theorem partialYX_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYX f p = partialX (partialY f) p := rfl

/-- Defining equation for `partialYY`. -/
theorem partialYY_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialYY f p = partialY (partialY f) p := rfl

/-- Directional derivative expansion in coordinates on `ℝ × ℝ`. -/
theorem fderiv_apply_eq_partial (f : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ f p v = v.1 * partialX f p + v.2 * partialY f p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialX_def, partialY_def]

/-- Characterization of `partialX f p` as the ordinary derivative of the horizontal slice. -/
theorem partialX_eq_deriv_slice {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialX f p = deriv (fun x : ℝ ↦ f (x, p.2)) p.1 := by
  rw [partialX_def, ← (TauCeti.hasDerivAt_slice_left hf).deriv]

/-- Characterization of `partialY f p` as the ordinary derivative of the vertical slice. -/
theorem partialY_eq_deriv_slice {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialY f p = deriv (fun y : ℝ ↦ f (p.1, y)) p.2 := by
  rw [partialY_def, ← (TauCeti.hasDerivAt_slice_right hf).deriv]

/-- A function is `C^1` on an open set `D ⊆ ℝ × ℝ` iff `partialX f` and `partialY f` are
continuous on `D` and `f` is differentiable on `D`. -/
theorem contDiffOn_one_iff_partial {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) :
    ContDiffOn ℝ 1 f D ↔
      DifferentiableOn ℝ f D ∧ ContinuousOn (partialX f) D ∧ ContinuousOn (partialY f) D := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen hD]
  simp only [Nat.cast_zero, contDiffOn_zero]
  refine and_congr Iff.rfl ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨fun hbot ↦ by simp at hbot, ?_⟩⟩
  · exact ⟨(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn h,
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn h⟩
  · have hlin : ContinuousOn
        (fun p : ℝ × ℝ ↦
          partialX f p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialY f p • ContinuousLinearMap.snd ℝ ℝ ℝ) D :=
      (hx.smul continuousOn_const).add (hy.smul continuousOn_const)
    refine hlin.congr fun p _ ↦ ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [fderiv_apply_eq_partial, mul_comm]

/-- If `f` is `C^1` on an open set `D ⊆ ℝ × ℝ`, then `partialX f` is continuous on `D`. -/
theorem ContDiffOn.continuousOn_partialX {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ 1 f D) (hD : IsOpen D) : ContinuousOn (partialX f) D :=
  ((contDiffOn_one_iff_partial hD).mp hf).2.1

/-- If `f` is `C^1` on an open set `D ⊆ ℝ × ℝ`, then `partialY f` is continuous on `D`. -/
theorem ContDiffOn.continuousOn_partialY {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ 1 f D) (hD : IsOpen D) : ContinuousOn (partialY f) D :=
  ((contDiffOn_one_iff_partial hD).mp hf).2.2

/-- If `f` is `C^2` on an open set `D ⊆ ℝ × ℝ`, then `partialX f` is `C^1` on `D`. -/
theorem ContDiffOn.contDiffOn_partialX {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ 2 f D) (hD : IsOpen D) : ContDiffOn ℝ 1 (partialX f) D :=
  (hf.fderiv_of_isOpen hD (by norm_num)).clm_apply contDiffOn_const

/-- If `f` is `C^2` on an open set `D ⊆ ℝ × ℝ`, then `partialY f` is `C^1` on `D`. -/
theorem ContDiffOn.contDiffOn_partialY {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ 2 f D) (hD : IsOpen D) : ContDiffOn ℝ 1 (partialY f) D :=
  (hf.fderiv_of_isOpen hD (by norm_num)).clm_apply contDiffOn_const

/-- Horizontal slice derivative formula for `partialX` from `HasFDerivAt`. -/
theorem hasDerivAt_partialX_of_contDiffAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun x : ℝ ↦ partialX f (x, p.2)) (partialXX f p) p.1 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p := (hf.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hf1 : DifferentiableAt ℝ (partialX f) p := hfd.clm_apply (differentiableAt_const _)
  simpa [partialXX_def, partialX_def] using TauCeti.hasDerivAt_slice_left hf1

/-- Vertical slice derivative formula for `partialX` from `HasFDerivAt`. -/
theorem hasDerivAt_partialX_vertical_of_contDiffAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun y : ℝ ↦ partialX f (p.1, y)) (partialXY f p) p.2 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p := (hf.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hf1 : DifferentiableAt ℝ (partialX f) p := hfd.clm_apply (differentiableAt_const _)
  simpa [partialXY_def, partialY_def] using TauCeti.hasDerivAt_slice_right hf1

/-- Horizontal slice derivative formula for `partialY` from `HasFDerivAt`. -/
theorem hasDerivAt_partialY_horizontal_of_contDiffAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun x : ℝ ↦ partialY f (x, p.2)) (partialYX f p) p.1 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p := (hf.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hf2 : DifferentiableAt ℝ (partialY f) p := hfd.clm_apply (differentiableAt_const _)
  simpa [partialYX_def, partialX_def] using TauCeti.hasDerivAt_slice_left hf2

/-- Vertical slice derivative formula for `partialY` from `HasFDerivAt`. -/
theorem hasDerivAt_partialY_of_contDiffAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun y : ℝ ↦ partialY f (p.1, y)) (partialYY f p) p.2 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p := (hf.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hf2 : DifferentiableAt ℝ (partialY f) p := hfd.clm_apply (differentiableAt_const _)
  simpa [partialYY_def, partialY_def] using TauCeti.hasDerivAt_slice_right hf2

/-- Schwarz symmetry of mixed second partial derivatives for `C^2` functions at a point. -/
theorem partialXY_eq_partialYX {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialXY f p = partialYX f p := by
  rw [partialXY_def, partialYX_def, partialY_def, partialX_def]
  change fderiv ℝ (fun q ↦ fderiv ℝ f q (1, 0)) p (0, 1) =
    fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1)) p (1, 0)
  exact TauCeti.fderiv_fderiv_apply_comm hf (by simp) (1, 0) (0, 1)

/-- Equality of `partialX` under a local agreement on an open set. -/
theorem partialX_congr_on {f g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (heq : EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialX f p = partialX g p := by
  have hnhds : f =ᶠ[𝓝 p] g := Filter.eventually_of_mem (hD.mem_nhds hp) heq
  rw [partialX_def, partialX_def, hnhds.fderiv_eq]

/-- Equality of `partialY` under a local agreement on an open set. -/
theorem partialY_congr_on {f g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (heq : EqOn f g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialY f p = partialY g p := by
  have hnhds : f =ᶠ[𝓝 p] g := Filter.eventually_of_mem (hD.mem_nhds hp) heq
  rw [partialY_def, partialY_def, hnhds.fderiv_eq]

/-- Product-rule formula for `partialX (f * g)` on `ℝ × ℝ`. -/
theorem partialX_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialX (fun q ↦ f q * g q) p = partialX f p * g p + f p * partialX g p := by
  rw [partialX_def, partialX_def, partialX_def, fderiv_fun_mul hf hg]
  simp [add_comm, mul_comm]

/-- Product-rule formula for `partialY (f * g)` on `ℝ × ℝ`. -/
theorem partialY_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialY (fun q ↦ f q * g q) p = partialY f p * g p + f p * partialY g p := by
  rw [partialY_def, partialY_def, partialY_def, fderiv_fun_mul hf hg]
  simp [add_comm, mul_comm]

/-- Chain-rule formula for `partialX (φ ∘ f)` where `φ : ℝ → ℝ` and `f : ℝ × ℝ → ℝ`. -/
theorem partialX_comp_scalar {φ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (f p)) (hf : DifferentiableAt ℝ f p) :
    partialX (fun q ↦ φ (f q)) p = deriv φ (f p) * partialX f p := by
  rw [partialX_def, partialX_def, show (fun q ↦ φ (f q)) = φ ∘ f from rfl,
    (hφ.hasDerivAt.comp_hasFDerivAt p hf.hasFDerivAt).fderiv]
  simp

/-- Chain-rule formula for `partialY (φ ∘ f)` where `φ : ℝ → ℝ` and `f : ℝ × ℝ → ℝ`. -/
theorem partialY_comp_scalar {φ : ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (f p)) (hf : DifferentiableAt ℝ f p) :
    partialY (fun q ↦ φ (f q)) p = deriv φ (f p) * partialY f p := by
  rw [partialY_def, partialY_def, show (fun q ↦ φ (f q)) = φ ∘ f from rfl,
    (hφ.hasDerivAt.comp_hasFDerivAt p hf.hasFDerivAt).fderiv]
  simp

end PartialDerivatives

/-! ### Part 2: Pointwise Algebra $\mathcal{A}_2(u(x,y))$ and Monogenicity -/

section AlgebraAndMonogenicity

/-- First entry of the multiplication table for `QuadraticAlgebra ℝ a b`: $e_1 \cdot e_1 = e_1$. -/
theorem basis_one_mul_one (a b : ℝ) :
    ((1 : QuadraticAlgebra ℝ a b) * 1) = 1 :=
  one_mul 1

/-- Second entry of the multiplication table for `QuadraticAlgebra ℝ a b`: $e_1 \cdot e_2 = e_2$. -/
theorem basis_one_mul_omega (a b : ℝ) :
    ((1 : QuadraticAlgebra ℝ a b) * ω) = ω :=
  one_mul ω

/-- Third entry of the multiplication table for `QuadraticAlgebra ℝ a b`: $e_2 \cdot e_1 = e_2$. -/
theorem basis_omega_mul_one (a b : ℝ) :
    ((ω : QuadraticAlgebra ℝ a b) * 1) = ω :=
  mul_one ω

/-- Fourth entry of the multiplication table for `QuadraticAlgebra ℝ a b`:
$e_2^2 = A \cdot e_1 + B \cdot e_2$. -/
theorem basis_omega_mul_omega (a b : ℝ) :
    ((ω : QuadraticAlgebra ℝ a b) * ω) = a • 1 + b • ω :=
  QuadraticAlgebra.omega_mul_omega_eq_add

/-- The algebra element `Φ(p) = u(p) e_1 + v(p) e_2` in `QuadraticAlgebra ℝ (A (u p)) (B (u p))`. -/
def algebraElem (A B : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    QuadraticAlgebra ℝ (A (u p)) (B (u p)) :=
  ⟨u p, v p⟩

/-- Defining equation for `algebraElem`. -/
@[simp, grind =]
theorem algebraElem_def (A B : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    algebraElem A B u v p = ⟨u p, v p⟩ := rfl

/-- Basis decomposition `Φ(p) = u(p) • e_1 + v(p) • e_2`. -/
theorem algebraElem_eq_smul_add_smul (A B : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    algebraElem A B u v p = u p • (1 : QuadraticAlgebra ℝ (A (u p)) (B (u p))) + v p • ω := by
  rw [algebraElem_def]
  exact (QuadraticAlgebra.re_smul_add_im_smul ⟨u p, v p⟩).symm

/-- **Monogenicity in $\mathcal{A}_2(u(x,y))$.**
A function $\Phi(x, y) = u(x, y) e_1 + v(x, y) e_2$ is monogenic on $D \subseteq \mathbb{R}^2$
if $u, v \in C^2(D)$ and at every $p \in D$ there exists $\Phi'(p) \in \mathcal{A}_2(u(p))$ such
that the total differential $d\Phi(p)(dx, dy) = (du(p)(dx, dy)) e_1 + (dv(p)(dx, dy)) e_2$ equals
$\Phi'(p) \cdot (dx \, e_1 + dy \, e_2)$. -/
def IsMonogenicOn (A B : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 u D ∧ ContDiffOn ℝ 2 v D ∧
    ∀ p ∈ D, ∃ Φ' : QuadraticAlgebra ℝ (A (u p)) (B (u p)), ∀ dx dy : ℝ,
      (⟨fderiv ℝ u p (dx, dy), fderiv ℝ v p (dx, dy)⟩ :
        QuadraticAlgebra ℝ (A (u p)) (B (u p))) = Φ' * ⟨dx, dy⟩

/-- Defining equation for `IsMonogenicOn`. -/
theorem isMonogenicOn_def (A B : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsMonogenicOn A B u v D =
      (ContDiffOn ℝ 2 u D ∧ ContDiffOn ℝ 2 v D ∧
        ∀ p ∈ D, ∃ Φ' : QuadraticAlgebra ℝ (A (u p)) (B (u p)), ∀ dx dy : ℝ,
          (⟨fderiv ℝ u p (dx, dy), fderiv ℝ v p (dx, dy)⟩ :
            QuadraticAlgebra ℝ (A (u p)) (B (u p))) = Φ' * ⟨dx, dy⟩) :=
  rfl

/-- Equivalence characterization for `IsMonogenicOn`. -/
@[simp, grind =]
theorem isMonogenicOn_iff (A B : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsMonogenicOn A B u v D ↔
      ContDiffOn ℝ 2 u D ∧ ContDiffOn ℝ 2 v D ∧
        ∀ p ∈ D, ∃ Φ' : QuadraticAlgebra ℝ (A (u p)) (B (u p)), ∀ dx dy : ℝ,
          (⟨fderiv ℝ u p (dx, dy), fderiv ℝ v p (dx, dy)⟩ :
            QuadraticAlgebra ℝ (A (u p)) (B (u p))) = Φ' * ⟨dx, dy⟩ :=
  Iff.rfl

/-- **Operator Cauchy–Riemann condition.**
A function $\Phi = u e_1 + v e_2$ is monogenic on $D$ iff $u, v \in C^2(D)$ and at every
$p \in D$, $\Phi_y(p) = \Phi_x(p) \cdot e_2$ in $\mathcal{A}_2(u(p))$, where
$\Phi_x(p) = u_x(p) e_1 + v_x(p) e_2$ and $\Phi_y(p) = u_y(p) e_1 + v_y(p) e_2$. -/
theorem isMonogenicOn_iff_mul_omega {A B : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsMonogenicOn A B u v D ↔
      ContDiffOn ℝ 2 u D ∧ ContDiffOn ℝ 2 v D ∧
        ∀ p ∈ D,
          (⟨partialY u p, partialY v p⟩ : QuadraticAlgebra ℝ (A (u p)) (B (u p))) =
            ⟨partialX u p, partialX v p⟩ * ω := by
  rw [isMonogenicOn_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩)
  · obtain ⟨Φ', hΦ'⟩ := h p hp
    have h1 := hΦ' 1 0
    have h2 := hΦ' 0 1
    have hone : (⟨(1 : ℝ), (0 : ℝ)⟩ : QuadraticAlgebra ℝ (A (u p)) (B (u p))) = 1 := rfl
    have homega : (⟨(0 : ℝ), (1 : ℝ)⟩ : QuadraticAlgebra ℝ (A (u p)) (B (u p))) = ω := rfl
    rw [hone, mul_one] at h1
    rw [homega] at h2
    rw [partialY_def, partialY_def, partialX_def, partialX_def, h2, h1]
  · refine ⟨⟨partialX u p, partialX v p⟩, fun dx dy ↦ ?_⟩
    have hp_eq := h p hp
    have hre := congrArg QuadraticAlgebra.re hp_eq
    have him := congrArg QuadraticAlgebra.im hp_eq
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega, mul_zero, mul_one, zero_add, add_zero] at hre him
    rw [fderiv_apply_eq_partial u p (dx, dy), fderiv_apply_eq_partial v p (dx, dy)]
    ext
    · simp only [QuadraticAlgebra.re_mul, hre]
      ring
    · simp only [QuadraticAlgebra.im_mul, him]
      ring

/-- **Componentwise nonlinear Cauchy–Riemann system.**
In coordinates, the operator condition $\Phi_y = \Phi_x e_2$ is equivalent to the system
$u_y = A(u) v_x$ and $v_y = u_x + B(u) v_x$. -/
theorem isMonogenicOn_iff_cauchyRiemann {A B : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} :
    IsMonogenicOn A B u v D ↔
      ContDiffOn ℝ 2 u D ∧ ContDiffOn ℝ 2 v D ∧
        ∀ p ∈ D, partialY u p = A (u p) * partialX v p ∧
          partialY v p = partialX u p + B (u p) * partialX v p := by
  rw [isMonogenicOn_iff_mul_omega]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun p _ ↦ ?_))
  rw [QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega,
    QuadraticAlgebra.im_omega, mul_zero, zero_add, add_zero, mul_one]

/-- Positive monogenicity witness with non-constant structural coefficient `A(u) = u, B(u) = 0`:
$u(x, y) = e^y$ and $v(x, y) = x$ are monogenic on all of $\mathbb{R}^2$. -/
theorem exists_isMonogenicOn_nontrivial :
    ∃ A B : ℝ → ℝ, ∃ u v : ℝ × ℝ → ℝ,
      A (1 : ℝ) ≠ A (2 : ℝ) ∧ IsMonogenicOn A B u v univ := by
  refine ⟨fun t ↦ t, fun _ ↦ 0, fun p ↦ Real.exp p.2, fun p ↦ p.1,
    by norm_num, ?_⟩
  rw [isMonogenicOn_iff_cauchyRiemann]
  have hu : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp p.2) := by fun_prop
  have hv : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1) := by fun_prop
  refine ⟨hu.contDiffOn, hv.contDiffOn, fun p _ ↦ ?_⟩
  have hdu : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp q.2)
      (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    have hcomp := (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p hsnd
    simpa [Function.comp_def] using hcomp
  have hdv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  rw [partialY_def, partialY_def, partialX_def, partialX_def, hdu.fderiv, hdv.fderiv]
  simp [mul_comm]

/-- Negative monogenicity witness: with `A(u) = u, B(u) = 0`, the smooth pair
$u(x, y) = x, v(x, y) = x$ violates $u_y = A(u) v_x$ at $(1, 0)$ and is not monogenic. -/
theorem exists_not_isMonogenicOn :
    ∃ A B : ℝ → ℝ, ∃ u v : ℝ × ℝ → ℝ,
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ ¬ IsMonogenicOn A B u v univ := by
  refine ⟨fun t ↦ t, fun _ ↦ 0, fun p ↦ p.1, fun p ↦ p.1, by fun_prop, by fun_prop, fun h ↦ ?_⟩
  rw [isMonogenicOn_iff_cauchyRiemann] at h
  have h0 := (h.2.2 (1, 0) (mem_univ _)).1
  have hdu : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) :=
    hasFDerivAt_fst
  rw [partialY_def, partialX_def, hdu.fderiv] at h0
  norm_num at h0

end AlgebraAndMonogenicity

end Papers.arxiv_2610_27042

end
