module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2610_27042.Algebra
import Papers.arxiv_2610_27042.Poincare
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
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
# Nonlinear PDEs for Monogenic Functions and the Hodograph Transformation

This module formalizes Sections 3 and 4 of Vitalii Shpakivskyi's paper *Hypercomplex Method
for Solving Nonlinear PDEs* (`arXiv:2610.27042`).

Section 3 eliminates $v$ from the nonlinear Cauchy–Riemann system
$u_y = A(u) v_x$, $v_y = u_x + B(u) v_x$ to show that $u$ satisfies the second-order nonlinear PDE
$$A(u) u_{yy} = A(u)^2 u_{xx} + A(u) B(u) u_{xy} + A'(u) u_y^2
  + (A(u) B'(u) - B(u) A'(u)) u_x u_y$$
and, when $A(u) \neq 0$, its normalized form. Section 4 carries out the hodograph transformation
$(x, y) \mapsto (u, v)$ via local inverse mappings (`OpenPartialHomeomorph`), computes the
inverse Jacobian formulas, linearizes the Cauchy–Riemann system to $x_v = A(u) y_u$,
$x_u = y_v - B(u) y_u$, reduces it to the linear PDE $y_{vv} = A(u) y_{uu} + B(u) y_{uv} +
A'(u) y_u$, and proves the converse theorem and local correspondence using the planar Poincaré
lemma from `Poincare.lean` and the $C^2$ inverse function theorem.

## Main declarations

- `Papers.arxiv_2610_27042.SolvesNonlinearPde`: the nonlinear PDE (Section 3).
- `Papers.arxiv_2610_27042.SolvesNormalizedNonlinearPde`: normalized form when $A(u) \neq 0$.
- `Papers.arxiv_2610_27042.jacobianDet`: $2 \times 2$ Jacobian determinant
  $u_x v_y - u_y v_x$ of $(u, v)$.
- `Papers.arxiv_2610_27042.SolvesHodographCR`: the linear hodograph Cauchy–Riemann system.
- `Papers.arxiv_2610_27042.SolvesLinearHodographPde`: the second-order linear hodograph PDE.
- `Papers.arxiv_2610_27042.solvesNonlinearPde_of_isMonogenicOn`: Theorem 2.
- `Papers.arxiv_2610_27042.solvesNormalizedNonlinearPde_of_isMonogenicOn`: Remark after
  Theorem 2.
- `Papers.arxiv_2610_27042.fderiv_symm_comp_fderiv_eq_id`: Lemma 1.
- `Papers.arxiv_2610_27042.exists_c2_inverse_and_partial_eq`,
  `Papers.arxiv_2610_27042.partial_symm_eq_of_openPartialHomeomorph`: Lemma 2.
- `Papers.arxiv_2610_27042.solvesHodographCR_of_isMonogenicOn`: Theorem 3.
- `Papers.arxiv_2610_27042.solvesLinearHodographPde_of_isMonogenicOn`: Theorem 4.
- `Papers.arxiv_2610_27042.exists_hodographPotential_and_local_monogenic_of_solvesLinearPde`:
  Theorem 5.
- `Papers.arxiv_2610_27042.local_correspondence_cr_linearPde`: Corollary 1.

## Source correspondence

- : `SolvesNonlinearPde`,
  `solvesNonlinearPde_of_isMonogenicOn`.
- : `SolvesNormalizedNonlinearPde`,
  `solvesNormalizedNonlinearPde_of_isMonogenicOn`.
- : `fderiv_symm_comp_fderiv_eq_id`.
- : `exists_c2_inverse_and_partial_eq`,
  `partial_symm_eq_of_openPartialHomeomorph`.
-  and :
  `SolvesHodographCR`, `solvesHodographCR_of_isMonogenicOn`.
-  and :
  `SolvesLinearHodographPde`, `solvesLinearHodographPde_of_isMonogenicOn`.
-  and  and
  :
  `exists_hodographPotential_and_local_monogenic_of_solvesLinearPde`.
- Corollary 1: `local_correspondence_cr_linearPde`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27042

open Set
open scoped Topology

/-! ### Part 1: Nonlinear PDE Predicates and Section 3 Eliminations -/

section NonlinearPde

/-- Pointwise Jacobian determinant $J(p) = u_x(p) v_y(p) - u_y(p) v_x(p)$ of `(u, v)`. -/
def jacobianDet (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX u p * partialY v p - partialY u p * partialX v p

/-- Defining equation for `jacobianDet`. -/
@[simp, grind =]
theorem jacobianDet_def (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jacobianDet u v p = partialX u p * partialY v p - partialY u p * partialX v p := rfl

/-- Nonlinear second-order PDE satisfied by the first component $u$ of a monogenic function:
$A(u) u_{yy} = A(u)^2 u_{xx} + A(u) B(u) u_{xy} + A'(u) u_y^2 + (A(u) B'(u) - B(u) A'(u)) u_x u_y$
throughout $D$. -/
def SolvesNonlinearPde (A B : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D,
    A (u p) * partialYY u p =
      (A (u p)) ^ 2 * partialXX u p +
        A (u p) * B (u p) * partialXY u p +
        deriv A (u p) * (partialY u p) ^ 2 +
        (A (u p) * deriv B (u p) - B (u p) * deriv A (u p)) * partialX u p * partialY u p

/-- Defining equation for `SolvesNonlinearPde`. -/
theorem solvesNonlinearPde_def (A B : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    SolvesNonlinearPde A B u D =
      ∀ p ∈ D,
        A (u p) * partialYY u p =
          (A (u p)) ^ 2 * partialXX u p +
            A (u p) * B (u p) * partialXY u p +
            deriv A (u p) * (partialY u p) ^ 2 +
            (A (u p) * deriv B (u p) - B (u p) * deriv A (u p)) * partialX u p * partialY u p :=
  rfl

/-- Unfolding equivalence for `SolvesNonlinearPde`. -/
@[simp, grind =]
theorem solvesNonlinearPde_iff (A B : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    SolvesNonlinearPde A B u D ↔
      ∀ p ∈ D,
        A (u p) * partialYY u p =
          (A (u p)) ^ 2 * partialXX u p +
            A (u p) * B (u p) * partialXY u p +
            deriv A (u p) * (partialY u p) ^ 2 +
            (A (u p) * deriv B (u p) - B (u p) * deriv A (u p)) * partialX u p * partialY u p :=
  Iff.rfl

/-- Normalized form of the nonlinear PDE when $A(u(p)) \neq 0$ on $D$:
$u_{yy} = A(u) u_{xx} + B(u) u_{xy} + \frac{A'(u)}{A(u)} u_y^2 +
\left(B'(u) - \frac{B(u) A'(u)}{A(u)}\right) u_x u_y$. -/
def SolvesNormalizedNonlinearPde (A B : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, A (u p) ≠ 0 ∧
    partialYY u p =
      A (u p) * partialXX u p +
        B (u p) * partialXY u p +
        (deriv A (u p) / A (u p)) * (partialY u p) ^ 2 +
        (deriv B (u p) - B (u p) * deriv A (u p) / A (u p)) * partialX u p * partialY u p

/-- Defining equation for `SolvesNormalizedNonlinearPde`. -/
theorem solvesNormalizedNonlinearPde_def (A B : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    SolvesNormalizedNonlinearPde A B u D =
      ∀ p ∈ D, A (u p) ≠ 0 ∧
        partialYY u p =
          A (u p) * partialXX u p +
            B (u p) * partialXY u p +
            (deriv A (u p) / A (u p)) * (partialY u p) ^ 2 +
            (deriv B (u p) - B (u p) * deriv A (u p) / A (u p)) * partialX u p * partialY u p :=
  rfl

/-- Unfolding equivalence for `SolvesNormalizedNonlinearPde`. -/
@[simp, grind =]
theorem solvesNormalizedNonlinearPde_iff (A B : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    SolvesNormalizedNonlinearPde A B u D ↔
      ∀ p ∈ D, A (u p) ≠ 0 ∧
        partialYY u p =
          A (u p) * partialXX u p +
            B (u p) * partialXY u p +
            (deriv A (u p) / A (u p)) * (partialY u p) ^ 2 +
            (deriv B (u p) - B (u p) * deriv A (u p) / A (u p)) * partialX u p * partialY u p :=
  Iff.rfl

/-- Linearized hodograph Cauchy–Riemann system on $\Omega \subseteq \mathbb{R}^2_{(u,v)}$:
$x_v = A(u) y_u$ and $x_u = y_v - B(u) y_u$. -/
def SolvesHodographCR (A B : ℝ → ℝ) (x y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ Ω,
    partialY x q = A q.1 * partialX y q ∧
      partialX x q = partialY y q - B q.1 * partialX y q

/-- Defining equation for `SolvesHodographCR`. -/
theorem solvesHodographCR_def (A B : ℝ → ℝ) (x y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SolvesHodographCR A B x y Ω =
      ∀ q ∈ Ω,
        partialY x q = A q.1 * partialX y q ∧
          partialX x q = partialY y q - B q.1 * partialX y q := rfl

/-- Unfolding equivalence for `SolvesHodographCR`. -/
@[simp, grind =]
theorem solvesHodographCR_iff (A B : ℝ → ℝ) (x y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SolvesHodographCR A B x y Ω ↔
      ∀ q ∈ Ω,
        partialY x q = A q.1 * partialX y q ∧
          partialX x q = partialY y q - B q.1 * partialX y q := Iff.rfl

/-- Linear second-order hodograph PDE on $\Omega \subseteq \mathbb{R}^2_{(u,v)}$:
$y_{vv} = A(u) y_{uu} + B(u) y_{uv} + A'(u) y_u$. -/
def SolvesLinearHodographPde (A B : ℝ → ℝ) (y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ Ω,
    partialYY y q =
      A q.1 * partialXX y q + B q.1 * partialXY y q + deriv A q.1 * partialX y q

/-- Defining equation for `SolvesLinearHodographPde`. -/
theorem solvesLinearHodographPde_def (A B : ℝ → ℝ) (y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SolvesLinearHodographPde A B y Ω =
      ∀ q ∈ Ω,
        partialYY y q =
          A q.1 * partialXX y q + B q.1 * partialXY y q + deriv A q.1 * partialX y q :=
  rfl

/-- Unfolding equivalence for `SolvesLinearHodographPde`. -/
@[simp, grind =]
theorem solvesLinearHodographPde_iff (A B : ℝ → ℝ) (y : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SolvesLinearHodographPde A B y Ω ↔
      ∀ q ∈ Ω,
        partialYY y q =
          A q.1 * partialXX y q + B q.1 * partialXY y q + deriv A q.1 * partialX y q :=
  Iff.rfl

/-- If $D \subseteq \mathbb{R}^2$ and $I \subseteq \mathbb{R}$ are open sets,
$A, B \in C^1(I)$, $u$ maps $D$ into $I$, and `(u, v)` is monogenic on $D$ (`IsMonogenicOn`),
then $u$ satisfies the nonlinear second-order PDE `SolvesNonlinearPde A B u D`. -/
theorem solvesNonlinearPde_of_isMonogenicOn
    {A B : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : IsOpen D) (hI : IsOpen I)
    (hA : ContDiffOn ℝ 1 A I) (hB : ContDiffOn ℝ 1 B I)
    (huI : MapsTo u D I) (hmon : IsMonogenicOn A B u v D) :
    SolvesNonlinearPde A B u D := by
  rw [isMonogenicOn_iff_cauchyRiemann] at hmon
  rcases hmon with ⟨hu2, hv2, hcr⟩
  intro p hp
  have huAt : ContDiffAt ℝ 2 u p := hu2.contDiffAt (hD.mem_nhds hp)
  have hvAt : ContDiffAt ℝ 2 v p := hv2.contDiffAt (hD.mem_nhds hp)
  have hAAt : ContDiffAt ℝ 1 A (u p) := hA.contDiffAt (hI.mem_nhds (huI hp))
  have hBAt : ContDiffAt ℝ 1 B (u p) := hB.contDiffAt (hI.mem_nhds (huI hp))
  have huDiff : DifferentiableAt ℝ u p := (huAt.of_le (by norm_num)).differentiableAt one_ne_zero
  have hADiff : DifferentiableAt ℝ A (u p) := hAAt.differentiableAt one_ne_zero
  have hBDiff : DifferentiableAt ℝ B (u p) := hBAt.differentiableAt one_ne_zero
  have hvx_cd1 : ContDiffOn ℝ 1 (partialX v) D := ContDiffOn.contDiffOn_partialX hv2 hD
  have hux_cd1 : ContDiffOn ℝ 1 (partialX u) D := ContDiffOn.contDiffOn_partialX hu2 hD
  have hvxDiff : DifferentiableAt ℝ (partialX v) p :=
    (hvx_cd1.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hAuDiff : DifferentiableAt ℝ (fun q ↦ A (u q)) p := hADiff.comp p huDiff
  have hBuDiff : DifferentiableAt ℝ (fun q ↦ B (u q)) p := hBDiff.comp p huDiff
  have heq_uy : EqOn (partialY u) (fun q ↦ A (u q) * partialX v q) D := fun q hq ↦ (hcr q hq).1
  have heq_vy : EqOn (partialY v) (fun q ↦ partialX u q + B (u q) * partialX v q) D :=
    fun q hq ↦ (hcr q hq).2
  have huxy_eq : partialXY u p =
      deriv A (u p) * partialX u p * partialX v p + A (u p) * partialXX v p := by
    rw [partialXY_eq_partialYX huAt, partialYX_def,
      partialX_congr_on hD heq_uy hp, partialX_mul hAuDiff hvxDiff,
      partialX_comp_scalar hADiff huDiff, partialXX_def]
  have huyy_eq : partialYY u p =
      deriv A (u p) * partialY u p * partialX v p + A (u p) * partialXY v p := by
    rw [partialYY_def, partialY_congr_on hD heq_uy hp, partialY_mul hAuDiff hvxDiff,
      partialY_comp_scalar hADiff huDiff, partialXY_def]
  have hvxy_eq : partialXY v p =
      partialXX u p + deriv B (u p) * partialX u p * partialX v p + B (u p) * partialXX v p := by
    rw [partialXY_eq_partialYX hvAt, partialYX_def, partialX_congr_on hD heq_vy hp]
    have huxDiff : DifferentiableAt ℝ (partialX u) p :=
      (hux_cd1.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
    have hBvxDiff : DifferentiableAt ℝ (fun q ↦ B (u q) * partialX v q) p := hBuDiff.mul hvxDiff
    have hadd : partialX (fun q ↦ partialX u q + B (u q) * partialX v q) p =
        partialXX u p + partialX (fun q ↦ B (u q) * partialX v q) p := by
      rw [partialX_def, partialX_def, partialXX_def, partialX_def]
      change fderiv ℝ (partialX u + fun q ↦ B (u q) * partialX v q) p (1, 0) = _
      rw [fderiv_add huxDiff hBvxDiff]
      simp
    rw [hadd, partialX_mul hBuDiff hvxDiff, partialX_comp_scalar hBDiff huDiff, ← partialXX_def]
    ring
  have huy0 : partialY u p = A (u p) * partialX v p := (hcr p hp).1
  rw [huyy_eq, hvxy_eq]
  linear_combination
    -(A (u p) * B (u p)) * huxy_eq -
    (deriv A (u p) * partialY u p + A (u p) * deriv B (u p) * partialX u p -
      B (u p) * deriv A (u p) * partialX u p) * huy0

/-- If $D \subseteq \mathbb{R}^2$ and $I \subseteq \mathbb{R}$ are open sets,
$A, B \in C^1(I)$, $u$ maps $D$ into $I$, `(u, v)` is monogenic on $D$ (`IsMonogenicOn`), and
$A(u(p)) \neq 0$ for all $p \in D$, then $u$ satisfies the normalized nonlinear PDE
`SolvesNormalizedNonlinearPde A B u D`. -/
theorem solvesNormalizedNonlinearPde_of_isMonogenicOn
    {A B : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : IsOpen D) (hI : IsOpen I)
    (hA : ContDiffOn ℝ 1 A I) (hB : ContDiffOn ℝ 1 B I)
    (huI : MapsTo u D I) (hmon : IsMonogenicOn A B u v D)
    (hAne : ∀ p ∈ D, A (u p) ≠ 0) :
    SolvesNormalizedNonlinearPde A B u D := by
  have hpde := solvesNonlinearPde_of_isMonogenicOn hD hI hA hB huI hmon
  intro p hp
  have hne := hAne p hp
  refine ⟨hne, ?_⟩
  have hp' := hpde p hp
  apply mul_left_cancel₀ hne
  calc
    A (u p) * partialYY u p =
        (A (u p)) ^ 2 * partialXX u p + A (u p) * B (u p) * partialXY u p +
          deriv A (u p) * (partialY u p) ^ 2 +
          (A (u p) * deriv B (u p) - B (u p) * deriv A (u p)) * partialX u p * partialY u p := hp'
    _ = A (u p) * (A (u p) * partialXX u p + B (u p) * partialXY u p +
          (deriv A (u p) / A (u p)) * (partialY u p) ^ 2 +
          (deriv B (u p) - B (u p) * deriv A (u p) / A (u p)) *
            partialX u p * partialY u p) := by
        field_simp [hne]

end NonlinearPde

/-! ### Part 2: Hodograph Calculus and Inverse Function Theorems -/

section Hodograph

/-- For an `OpenPartialHomeomorph` `Φ` on `ℝ × ℝ`, if `p ∈ Φ.source`, `Φ` is differentiable at
`p`, and `Φ.symm` is differentiable at `Φ p`, then the Fréchet derivatives `fderiv ℝ Φ.symm (Φ p)`
and `fderiv ℝ Φ p` are two-sided continuous linear inverses. -/
theorem fderiv_symm_comp_fderiv_eq_id
    (Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) {p : ℝ × ℝ} (hp : p ∈ Φ.source)
    (hΦ : DifferentiableAt ℝ Φ p) (hΦs : DifferentiableAt ℝ Φ.symm (Φ p)) :
    (fderiv ℝ Φ.symm (Φ p)).comp (fderiv ℝ Φ p) = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
      (fderiv ℝ Φ p).comp (fderiv ℝ Φ.symm (Φ p)) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have hd1 : HasFDerivAt (Φ.symm ∘ Φ) ((fderiv ℝ Φ.symm (Φ p)).comp (fderiv ℝ Φ p)) p :=
    hΦs.hasFDerivAt.comp p hΦ.hasFDerivAt
  have hid1 : Φ.symm ∘ Φ =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (Φ.open_source.mem_nhds hp) fun q hq ↦ by simp [Φ.left_inv hq]
  have ht : Φ p ∈ Φ.target := Φ.map_source hp
  have hΦ_at : DifferentiableAt ℝ Φ (Φ.symm (Φ p)) := by
    simpa [Φ.left_inv hp] using hΦ
  have hd2 : HasFDerivAt (Φ ∘ Φ.symm)
      ((fderiv ℝ Φ (Φ.symm (Φ p))).comp (fderiv ℝ Φ.symm (Φ p))) (Φ p) :=
    hΦ_at.hasFDerivAt.comp (Φ p) hΦs.hasFDerivAt
  have hid2 : Φ ∘ Φ.symm =ᶠ[𝓝 (Φ p)] id :=
    Filter.eventually_of_mem (Φ.open_target.mem_nhds ht) fun q hq ↦ by simp [Φ.right_inv hq]
  have h2 := (hd2.congr_of_eventuallyEq hid2.symm).unique (hasFDerivAt_id (Φ p))
  rw [Φ.left_inv hp] at h2
  exact ⟨(hd1.congr_of_eventuallyEq hid1.symm).unique (hasFDerivAt_id p), h2⟩

private noncomputable def twoByTwoEquiv (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let J := a * d - b * c
  { toFun := fun v ↦ (a * v.1 + b * v.2, c * v.1 + d * v.2)
    invFun := fun w ↦ ((d * w.1 - b * w.2) / J, (-c * w.1 + a * w.2) / J)
    left_inv := fun v ↦ by
      ext
      · change (d * (a * v.1 + b * v.2) - b * (c * v.1 + d * v.2)) / J = v.1
        field_simp [J, hdet]; ring
      · change (-c * (a * v.1 + b * v.2) + a * (c * v.1 + d * v.2)) / J = v.2
        field_simp [J, hdet]; ring
    right_inv := fun w ↦ by
      ext
      · change a * ((d * w.1 - b * w.2) / J) + b * ((-c * w.1 + a * w.2) / J) = w.1
        field_simp [J, hdet]; ring
      · change c * ((d * w.1 - b * w.2) / J) + d * ((-c * w.1 + a * w.2) / J) = w.2
        field_simp [J, hdet]; ring
    map_add' := fun x y ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
    map_smul' := fun r x ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma fderiv_pair_eq_twoByTwoEquiv {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hJ : jacobianDet u v p ≠ 0) :
    (twoByTwoEquiv (partialX u p) (partialY u p) (partialX v p) (partialY v p) hJ :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      fderiv ℝ (fun q ↦ (u q, v q)) p := by
  refine ContinuousLinearMap.ext fun w ↦ Prod.ext ?_ ?_
  · rw [(hu.hasFDerivAt.prodMk hv.hasFDerivAt).fderiv]
    simp [twoByTwoEquiv, fderiv_apply_eq_partial, mul_comm]
  · rw [(hu.hasFDerivAt.prodMk hv.hasFDerivAt).fderiv]
    simp [twoByTwoEquiv, fderiv_apply_eq_partial, mul_comm]

/-- Component inverse-partial formulas for an `OpenPartialHomeomorph` $\Phi$ representing
$p \mapsto (u(p), v(p))$ with inverse $\Phi^{-1}(q) = (x(q), y(q))$. When
$p \in \Phi.\mathrm{source}$, $u, v$ are differentiable at $p$, the components of $\Phi^{-1}$ are
differentiable at $(u(p), v(p))$, and $J(p) = u_x(p) v_y(p) - u_y(p) v_x(p) \neq 0$, the first
partials of $\Phi^{-1}$ at $(u(p), v(p))$ satisfy $x_u = v_y / J$, $x_v = -u_y / J$,
$y_u = -v_x / J$, and $y_v = u_x / J$. -/
theorem partial_symm_eq_of_openPartialHomeomorph
    (Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    {u v : ℝ × ℝ → ℝ} (hΦ : (Φ : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (u p, v p))
    {p : ℝ × ℝ} (hp : p ∈ Φ.source)
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hx : DifferentiableAt ℝ (fun q ↦ (Φ.symm q).1) (u p, v p))
    (hy : DifferentiableAt ℝ (fun q ↦ (Φ.symm q).2) (u p, v p))
    (hJ : jacobianDet u v p ≠ 0) :
    partialX (fun q ↦ (Φ.symm q).1) (u p, v p) = partialY v p / jacobianDet u v p ∧
      partialY (fun q ↦ (Φ.symm q).1) (u p, v p) = -partialY u p / jacobianDet u v p ∧
      partialX (fun q ↦ (Φ.symm q).2) (u p, v p) = -partialX v p / jacobianDet u v p ∧
      partialY (fun q ↦ (Φ.symm q).2) (u p, v p) = partialX u p / jacobianDet u v p := by
  have hFp : Φ p = (u p, v p) := by rw [hΦ]
  have hΦd : DifferentiableAt ℝ Φ p := by
    rw [hΦ]
    exact hu.prodMk hv
  have hΦsd : DifferentiableAt ℝ Φ.symm (Φ p) := by
    rw [hFp]
    exact hx.prodMk hy
  have hcomp := (fderiv_symm_comp_fderiv_eq_id Φ hp hΦd hΦsd).2
  rw [hFp] at hcomp
  have hfderiv_symm : ∀ w : ℝ × ℝ,
      fderiv ℝ Φ.symm (u p, v p) w =
        (w.1 * partialX (fun q ↦ (Φ.symm q).1) (u p, v p) +
          w.2 * partialY (fun q ↦ (Φ.symm q).1) (u p, v p),
        w.1 * partialX (fun q ↦ (Φ.symm q).2) (u p, v p) +
          w.2 * partialY (fun q ↦ (Φ.symm q).2) (u p, v p)) := fun w ↦ by
    have hs : Φ.symm = fun q ↦ ((Φ.symm q).1, (Φ.symm q).2) := by ext q <;> rfl
    conv_lhs => rw [hs, (hx.hasFDerivAt.prodMk hy.hasFDerivAt).fderiv]
    simp [fderiv_apply_eq_partial]
  have hfderiv_F : ∀ w : ℝ × ℝ,
      fderiv ℝ Φ p w =
        (w.1 * partialX u p + w.2 * partialY u p,
          w.1 * partialX v p + w.2 * partialY v p) := fun w ↦ by
    rw [hΦ, (hu.hasFDerivAt.prodMk hv.hasFDerivAt).fderiv]
    simp [fderiv_apply_eq_partial]
  have h10 := DFunLike.congr_fun hcomp (1, 0)
  have h01 := DFunLike.congr_fun hcomp (0, 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h10 h01
  rw [hfderiv_symm, hfderiv_F] at h10 h01
  have h10_1 := congrArg Prod.fst h10
  have h10_2 := congrArg Prod.snd h10
  have h01_1 := congrArg Prod.fst h01
  have h01_2 := congrArg Prod.snd h01
  dsimp only at h10_1 h10_2 h01_1 h01_2
  rw [jacobianDet_def] at hJ ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff hJ]
    linear_combination (partialY v p) * h10_1 - (partialY u p) * h10_2
  · rw [eq_div_iff hJ]
    linear_combination (partialY v p) * h01_1 - (partialY u p) * h01_2
  · rw [eq_div_iff hJ]
    linear_combination -(partialX v p) * h10_1 + (partialX u p) * h10_2
  · rw [eq_div_iff hJ]
    linear_combination -(partialX v p) * h01_1 + (partialX u p) * h01_2

/-- Existence and inverse-derivative formulas via the $C^2$ inverse function theorem.
If $u, v \in C^2(D)$ on an open set $D \subseteq \mathbb{R}^2$ and
$J(p) = u_x(p) v_y(p) - u_y(p) v_x(p) \neq 0$ at $p \in D$, then $(u, v)$ restricts around $p$
to an `OpenPartialHomeomorph` $\Phi$ (`p ∈ Φ.source ⊆ D`) whose inverse $(x, y) = \Phi^{-1}$ is
$C^2$ on $\Phi.\mathrm{target}$, with nonvanishing Jacobian on $\Phi.\mathrm{source}$ and
$x_u = v_y / J$, $x_v = -u_y / J$, $y_u = -v_x / J$, $y_v = u_x / J$ at every
$q \in \Phi.\mathrm{target}$ (evaluated at $r = \Phi^{-1}(q)$). -/
theorem exists_c2_inverse_and_partial_eq
    {u v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hp : p ∈ D)
    (hu : ContDiffOn ℝ 2 u D) (hv : ContDiffOn ℝ 2 v D)
    (hJ : jacobianDet u v p ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Φ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (u q, v q)) ∧
      p ∈ Φ.source ∧ Φ.source ⊆ D ∧
      ContDiffOn ℝ 2 Φ.symm Φ.target ∧
      (∀ r ∈ Φ.source, jacobianDet u v r ≠ 0) ∧
      ∀ q ∈ Φ.target,
        let r := Φ.symm q
        partialX (fun s ↦ (Φ.symm s).1) q = partialY v r / jacobianDet u v r ∧
          partialY (fun s ↦ (Φ.symm s).1) q = -partialY u r / jacobianDet u v r ∧
          partialX (fun s ↦ (Φ.symm s).2) q = -partialX v r / jacobianDet u v r ∧
          partialY (fun s ↦ (Φ.symm s).2) q = partialX u r / jacobianDet u v r := by
  have hF : ContDiffOn ℝ 2 (fun q ↦ (u q, v q)) D := hu.prodMk hv
  have huDiff : DifferentiableAt ℝ u p :=
    ((hu.of_le (by norm_num)).contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have hvDiff : DifferentiableAt ℝ v p :=
    ((hv.of_le (by norm_num)).contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  have he := fderiv_pair_eq_twoByTwoEquiv huDiff hvDiff hJ
  obtain ⟨Φ, hΦ_eq, hp_src, hsrc_sub, hsymm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hF hD hp (by norm_num) he
  have hJ_src : ∀ r ∈ Φ.source, jacobianDet u v r ≠ 0 := by
    intro r hr heq0
    have hΦd : DifferentiableAt ℝ Φ r := by
      rw [hΦ_eq]
      exact ((hF.of_le (by norm_num)).contDiffAt (hD.mem_nhds (hsrc_sub hr))).differentiableAt
        one_ne_zero
    have hΦsd : DifferentiableAt ℝ Φ.symm (Φ r) :=
      ((hsymm_cd.of_le (by norm_num)).contDiffAt
        (Φ.open_target.mem_nhds (Φ.map_source hr))).differentiableAt one_ne_zero
    have hcomp := (fderiv_symm_comp_fderiv_eq_id Φ hr hΦd hΦsd).1
    have hur : DifferentiableAt ℝ u r :=
      ((hu.of_le (by norm_num)).contDiffAt (hD.mem_nhds (hsrc_sub hr))).differentiableAt one_ne_zero
    have hvr : DifferentiableAt ℝ v r :=
      ((hv.of_le (by norm_num)).contDiffAt (hD.mem_nhds (hsrc_sub hr))).differentiableAt one_ne_zero
    have hv0 : ((-partialY u r, partialX u r) : ℝ × ℝ) ≠ 0 ∨
        (partialX u r = 0 ∧ partialY u r = 0) := by
      by_cases hzero : partialX u r = 0 ∧ partialY u r = 0
      · exact Or.inr hzero
      · left
        intro hz
        apply hzero
        obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp hz
        exact ⟨h2, neg_eq_zero.mp h1⟩
    have hkill : ∀ w : ℝ × ℝ, fderiv ℝ Φ r w =
        (w.1 * partialX u r + w.2 * partialY u r, w.1 * partialX v r + w.2 * partialY v r) := by
      intro w
      rw [hΦ_eq, (hur.hasFDerivAt.prodMk hvr.hasFDerivAt).fderiv]
      simp [fderiv_apply_eq_partial]
    rcases hv0 with hne0 | ⟨hux0, huy0⟩
    · have h0 := DFunLike.congr_fun hcomp (-partialY u r, partialX u r)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h0
      rw [hkill] at h0
      have hfst : (-partialY u r, partialX u r).1 * partialX u r +
          (-partialY u r, partialX u r).2 * partialY u r = 0 := by ring
      have hsnd : (-partialY u r, partialX u r).1 * partialX v r +
          (-partialY u r, partialX u r).2 * partialY v r = 0 := by
        rw [jacobianDet_def] at heq0
        dsimp only
        linarith
      have hpair :
          ((-partialY u r, partialX u r).1 * partialX u r +
              (-partialY u r, partialX u r).2 * partialY u r,
            (-partialY u r, partialX u r).1 * partialX v r +
              (-partialY u r, partialX u r).2 * partialY v r) = 0 :=
        Prod.ext hfst hsnd
      rw [hpair, map_zero] at h0
      exact hne0 h0.symm
    · have h0 := DFunLike.congr_fun ((fderiv_symm_comp_fderiv_eq_id Φ hr hΦd hΦsd).2) (1, 0)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h0
      have hw : (fderiv ℝ Φ r) ((fderiv ℝ Φ.symm (Φ r)) (1, 0)) =
          (0, ((fderiv ℝ Φ.symm (Φ r)) (1, 0)).1 * partialX v r +
            ((fderiv ℝ Φ.symm (Φ r)) (1, 0)).2 * partialY v r) := by
        rw [hkill, hux0, huy0]
        simp
      rw [hw] at h0
      have h10 : (0 : ℝ) = 1 := congrArg Prod.fst h0
      norm_num at h10
  refine ⟨Φ, hΦ_eq, hp_src, hsrc_sub, hsymm_cd, hJ_src, fun q hq ↦ ?_⟩
  let r := Φ.symm q
  have hr : r ∈ Φ.source := Φ.map_target hq
  have hqr : Φ r = q := Φ.right_inv hq
  have hq_uv : (u r, v r) = q := by
    change (fun s ↦ (u s, v s)) r = q
    rw [← hΦ_eq]
    exact hqr
  have hur : DifferentiableAt ℝ u r :=
    ((hu.of_le (by norm_num)).contDiffAt (hD.mem_nhds (hsrc_sub hr))).differentiableAt one_ne_zero
  have hvr : DifferentiableAt ℝ v r :=
    ((hv.of_le (by norm_num)).contDiffAt (hD.mem_nhds (hsrc_sub hr))).differentiableAt one_ne_zero
  have hsymm_at : ContDiffAt ℝ 2 Φ.symm q := hsymm_cd.contDiffAt (Φ.open_target.mem_nhds hq)
  have hsymm_diff : DifferentiableAt ℝ Φ.symm q :=
    (hsymm_at.of_le (by norm_num)).differentiableAt one_ne_zero
  have hx_diff : DifferentiableAt ℝ (fun s ↦ (Φ.symm s).1) (u r, v r) := by
    rw [hq_uv]
    exact differentiableAt_fst.comp q hsymm_diff
  have hy_diff : DifferentiableAt ℝ (fun s ↦ (Φ.symm s).2) (u r, v r) := by
    rw [hq_uv]
    exact differentiableAt_snd.comp q hsymm_diff
  have hpart := partial_symm_eq_of_openPartialHomeomorph Φ hΦ_eq hr hur hvr hx_diff hy_diff
    (hJ_src r hr)
  simpa only [hq_uv] using hpart

/-- Given an open set $D \subseteq \mathbb{R}^2$, a basepoint $p \in D$, a monogenic pair
`(u, v)` on $D$ (`IsMonogenicOn A B u v D`), and nonvanishing Jacobian `jacobianDet u v r ≠ 0`
throughout $D$, the map `(u, v)` restricts around $p$ to an `OpenPartialHomeomorph` `Φ` with
`p ∈ Φ.source ⊆ D` whose local inverse `Φ.symm` is $C^2$ on `Φ.target` and satisfies the linear
hodograph Cauchy–Riemann system `SolvesHodographCR A B x y Φ.target`. -/
theorem solvesHodographCR_of_isMonogenicOn
    {A B : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : IsOpen D) (hp : p ∈ D) (hmon : IsMonogenicOn A B u v D)
    (hJ : ∀ r ∈ D, jacobianDet u v r ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Φ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (u q, v q)) ∧
      p ∈ Φ.source ∧ Φ.source ⊆ D ∧
      ContDiffOn ℝ 2 Φ.symm Φ.target ∧
      SolvesHodographCR A B (fun q ↦ (Φ.symm q).1) (fun q ↦ (Φ.symm q).2) Φ.target := by
  rw [isMonogenicOn_iff_cauchyRiemann] at hmon
  rcases hmon with ⟨hu2, hv2, hcr⟩
  obtain ⟨Φ, hΦ_eq, hp_src, hsrc_sub, hsymm_cd, hJ_src, hpart⟩ :=
    exists_c2_inverse_and_partial_eq hD hp hu2 hv2 (hJ p hp)
  refine ⟨Φ, hΦ_eq, hp_src, hsrc_sub, hsymm_cd, fun q hq ↦ ?_⟩
  let r := Φ.symm q
  have hr : r ∈ Φ.source := Φ.map_target hq
  have hrD : r ∈ D := hsrc_sub hr
  have hqr : Φ r = q := Φ.right_inv hq
  have hu_eq : u r = q.1 := by
    have : (u r, v r) = q := by
      change (fun s ↦ (u s, v s)) r = q
      rw [← hΦ_eq]
      exact hqr
    exact congrArg Prod.fst this
  rcases hpart q hq with ⟨hxu, hxv, hyu, hyv⟩
  rcases hcr r hrD with ⟨huy, hvy⟩
  have hJr : jacobianDet u v r ≠ 0 := hJ_src r hr
  refine ⟨?_, ?_⟩
  · rw [hxv, hyu, huy, ← hu_eq]
    field_simp [hJr]
    ring
  · rw [hxu, hyv, hyu, hvy, ← hu_eq]
    field_simp [hJr]
    ring

/-- Given open sets $D \subseteq \mathbb{R}^2$ and $I \subseteq \mathbb{R}$, a basepoint
$p \in D$, functions $A, B \in C^1(I)$, a map $u : D \to I$, a monogenic pair `(u, v)` on $D$
(`IsMonogenicOn A B u v D`), and nonvanishing Jacobian `jacobianDet u v r ≠ 0` throughout $D$,
the map `(u, v)` restricts around $p$ to an `OpenPartialHomeomorph` `Φ` with `p ∈ Φ.source ⊆ D`
whose $C^2$ local inverse `(x, y) = Φ.symm` on `Φ.target` solves both `SolvesHodographCR` and
the linear second-order hodograph PDE `SolvesLinearHodographPde A B y Φ.target`. -/
theorem solvesLinearHodographPde_of_isMonogenicOn
    {A B : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {I : Set ℝ} {p : ℝ × ℝ}
    (hD : IsOpen D) (hI : IsOpen I) (hp : p ∈ D)
    (hA : ContDiffOn ℝ 1 A I) (hB : ContDiffOn ℝ 1 B I)
    (huI : MapsTo u D I) (hmon : IsMonogenicOn A B u v D)
    (hJ : ∀ r ∈ D, jacobianDet u v r ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Φ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (u q, v q)) ∧
      p ∈ Φ.source ∧ Φ.source ⊆ D ∧
      ContDiffOn ℝ 2 Φ.symm Φ.target ∧
      SolvesHodographCR A B (fun q ↦ (Φ.symm q).1) (fun q ↦ (Φ.symm q).2) Φ.target ∧
      SolvesLinearHodographPde A B (fun q ↦ (Φ.symm q).2) Φ.target := by
  obtain ⟨Φ, hΦ_eq, hp_src, hsrc_sub, hsymm_cd, hhod⟩ :=
    solvesHodographCR_of_isMonogenicOn hD hp hmon hJ
  refine ⟨Φ, hΦ_eq, hp_src, hsrc_sub, hsymm_cd, hhod, fun q hq ↦ ?_⟩
  let x : ℝ × ℝ → ℝ := fun q ↦ (Φ.symm q).1
  let y : ℝ × ℝ → ℝ := fun q ↦ (Φ.symm q).2
  have hx2 : ContDiffOn ℝ 2 x Φ.target := contDiff_fst.comp_contDiffOn hsymm_cd
  have hy2 : ContDiffOn ℝ 2 y Φ.target := contDiff_snd.comp_contDiffOn hsymm_cd
  have hxAt : ContDiffAt ℝ 2 x q := hx2.contDiffAt (Φ.open_target.mem_nhds hq)
  have hyAt : ContDiffAt ℝ 2 y q := hy2.contDiffAt (Φ.open_target.mem_nhds hq)
  have hq1_mem : q.1 ∈ I := by
    have hr := hsrc_sub (Φ.map_target hq)
    have hqr : Φ (Φ.symm q) = q := Φ.right_inv hq
    have : u (Φ.symm q) = q.1 := by
      change ((fun s ↦ (u s, v s)) (Φ.symm q)).1 = q.1
      rw [← hΦ_eq, hqr]
    rw [← this]
    exact huI hr
  have hAAt : ContDiffAt ℝ 1 A q.1 := hA.contDiffAt (hI.mem_nhds hq1_mem)
  have hBAt : ContDiffAt ℝ 1 B q.1 := hB.contDiffAt (hI.mem_nhds hq1_mem)
  have hADiff : DifferentiableAt ℝ A q.1 := hAAt.differentiableAt one_ne_zero
  have hBDiff : DifferentiableAt ℝ B q.1 := hBAt.differentiableAt one_ne_zero
  have hAfst : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ A s.1) q := hADiff.comp q differentiableAt_fst
  have hBfst : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ B s.1) q := hBDiff.comp q differentiableAt_fst
  have hyu_cd1 : ContDiffOn ℝ 1 (partialX y) Φ.target :=
    ContDiffOn.contDiffOn_partialX hy2 Φ.open_target
  have hyuDiff : DifferentiableAt ℝ (partialX y) q :=
    (hyu_cd1.contDiffAt (Φ.open_target.mem_nhds hq)).differentiableAt one_ne_zero
  have heq_xv : EqOn (partialY x) (fun s ↦ A s.1 * partialX y s) Φ.target :=
    fun s hs ↦ (hhod s hs).1
  have heq_xu : EqOn (partialX x) (fun s ↦ partialY y s - B s.1 * partialX y s) Φ.target :=
    fun s hs ↦ (hhod s hs).2
  have hxvu : partialYX x q = deriv A q.1 * partialX y q + A q.1 * partialXX y q := by
    rw [partialYX_def, partialX_congr_on Φ.open_target heq_xv hq, partialX_mul hAfst hyuDiff,
      partialXX_def]
    have hAx : partialX (fun s : ℝ × ℝ ↦ A s.1) q = deriv A q.1 := by
      rw [partialX_comp_scalar hADiff differentiableAt_fst]
      have hf1 : partialX (Prod.fst : ℝ × ℝ → ℝ) q = 1 := by
        rw [partialX_def, hasFDerivAt_fst.fderiv]
        rfl
      rw [hf1, mul_one]
    rw [hAx]
  have hxuv : partialXY x q = partialYY y q - B q.1 * partialXY y q := by
    rw [partialXY_def, partialY_congr_on Φ.open_target heq_xu hq]
    have hyv_cd1 : ContDiffOn ℝ 1 (partialY y) Φ.target :=
      ContDiffOn.contDiffOn_partialY hy2 Φ.open_target
    have hyvDiff : DifferentiableAt ℝ (partialY y) q :=
      (hyv_cd1.contDiffAt (Φ.open_target.mem_nhds hq)).differentiableAt one_ne_zero
    have hByuDiff : DifferentiableAt ℝ (fun s ↦ B s.1 * partialX y s) q := hBfst.mul hyuDiff
    have hsub : partialY (fun s ↦ partialY y s - B s.1 * partialX y s) q =
        partialYY y q - partialY (fun s ↦ B s.1 * partialX y s) q := by
      rw [partialY_def, partialY_def, partialYY_def, partialY_def]
      change fderiv ℝ (partialY y - fun s ↦ B s.1 * partialX y s) q (0, 1) = _
      rw [fderiv_sub hyvDiff hByuDiff]
      simp
    have hBy : partialY (fun s : ℝ × ℝ ↦ B s.1) q = 0 := by
      rw [partialY_comp_scalar hBDiff differentiableAt_fst]
      have hf2 : partialY (Prod.fst : ℝ × ℝ → ℝ) q = 0 := by
        rw [partialY_def, hasFDerivAt_fst.fderiv]
        rfl
      rw [hf2, mul_zero]
    rw [hsub, partialY_mul hBfst hyuDiff, hBy, zero_mul, zero_add, partialXY_def]
  have hsymm : partialXY x q = partialYX x q := partialXY_eq_partialYX hxAt
  rw [hxuv, hxvu] at hsymm
  linarith

/-- Let $\Omega \subseteq \mathbb{R}^2_{(u,v)}$ be an open domain whose complex preimage under
`Complex.equivRealProdCLM` is simply connected, $I \subseteq \mathbb{R}$ an open set with
$\pi_1(\Omega) \subseteq I$, and $A, B \in C^1(I)$. Suppose $y \in C^2(\Omega)$ solves the
linear hodograph PDE $y_{vv} = A(u) y_{uu} + B(u) y_{uv} + A'(u) y_u$ on $\Omega$.
Then:
1. There exists $x \in C^2(\Omega)$ solving the linear hodograph Cauchy–Riemann system
   `SolvesHodographCR A B x y Ω`.
2. For every $q_0 \in \Omega$ where $K(q_0) = x_u(q_0) y_v(q_0) - x_v(q_0) y_u(q_0) \neq 0$,
   the map $(u, v) \mapsto (x(u, v), y(u, v))$ restricts around $q_0$ to an `OpenPartialHomeomorph`
   $\Psi$ (`q₀ ∈ Ψ.source ⊆ Ω`) whose local inverse $(u, v) = \Psi^{-1}$ is $C^2$ on
   $\Psi.\mathrm{target}$, maps $\Psi.\mathrm{target}$ into $I$ via $u$, satisfies the nonlinear
   Cauchy–Riemann system, is monogenic on $\Psi.\mathrm{target}$, and satisfies the nonlinear PDE
   `SolvesNonlinearPde A B u Ψ.target`. -/
theorem exists_hodographPotential_and_local_monogenic_of_solvesLinearPde
    {A B : ℝ → ℝ} {y : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {I : Set ℝ}
    (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected (Complex.equivRealProdCLM ⁻¹' Ω))
    (hI : IsOpen I)
    (hA : ContDiffOn ℝ 1 A I) (hB : ContDiffOn ℝ 1 B I)
    (hΩI : MapsTo Prod.fst Ω I)
    (hy : ContDiffOn ℝ 2 y Ω)
    (hpde : SolvesLinearHodographPde A B y Ω) :
    ∃ x : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 x Ω ∧
      SolvesHodographCR A B x y Ω ∧
      ∀ q₀ ∈ Ω, jacobianDet x y q₀ ≠ 0 →
        ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
          (Ψ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (x q, y q)) ∧
          q₀ ∈ Ψ.source ∧ Ψ.source ⊆ Ω ∧
          ContDiffOn ℝ 2 Ψ.symm Ψ.target ∧
          MapsTo (fun p ↦ (Ψ.symm p).1) Ψ.target I ∧
          (∀ p ∈ Ψ.target,
            partialY (fun s ↦ (Ψ.symm s).1) p =
              A (Ψ.symm p).1 * partialX (fun s ↦ (Ψ.symm s).2) p ∧
            partialY (fun s ↦ (Ψ.symm s).2) p =
              partialX (fun s ↦ (Ψ.symm s).1) p +
                B (Ψ.symm p).1 * partialX (fun s ↦ (Ψ.symm s).2) p) ∧
          IsMonogenicOn A B (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
          SolvesNonlinearPde A B (fun p ↦ (Ψ.symm p).1) Ψ.target := by
  let P : ℝ × ℝ → ℝ := fun q ↦ partialY y q - B q.1 * partialX y q
  let Q : ℝ × ℝ → ℝ := fun q ↦ A q.1 * partialX y q
  have hAfst_cd1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ A q.1) Ω :=
    hA.comp contDiff_fst.contDiffOn hΩI
  have hBfst_cd1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1) Ω :=
    hB.comp contDiff_fst.contDiffOn hΩI
  have hyu_cd1 : ContDiffOn ℝ 1 (partialX y) Ω := ContDiffOn.contDiffOn_partialX hy hΩ
  have hyv_cd1 : ContDiffOn ℝ 1 (partialY y) Ω := ContDiffOn.contDiffOn_partialY hy hΩ
  have hP_cd1 : ContDiffOn ℝ 1 P Ω := hyv_cd1.sub (hBfst_cd1.mul hyu_cd1)
  have hQ_cd1 : ContDiffOn ℝ 1 Q Ω := hAfst_cd1.mul hyu_cd1
  have hcompat : ∀ q ∈ Ω, partialX Q q = partialY P q := by
    intro q hq
    have hq1 : q.1 ∈ I := hΩI hq
    have hADiff : DifferentiableAt ℝ A q.1 :=
      (hA.contDiffAt (hI.mem_nhds hq1)).differentiableAt one_ne_zero
    have hBDiff : DifferentiableAt ℝ B q.1 :=
      (hB.contDiffAt (hI.mem_nhds hq1)).differentiableAt one_ne_zero
    have hAfstDiff : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ A s.1) q :=
      hADiff.comp q differentiableAt_fst
    have hBfstDiff : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ B s.1) q :=
      hBDiff.comp q differentiableAt_fst
    have hyuDiff : DifferentiableAt ℝ (partialX y) q :=
      (hyu_cd1.contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero
    have hyvDiff : DifferentiableAt ℝ (partialY y) q :=
      (hyv_cd1.contDiffAt (hΩ.mem_nhds hq)).differentiableAt one_ne_zero
    have hAx : partialX (fun s : ℝ × ℝ ↦ A s.1) q = deriv A q.1 := by
      rw [partialX_comp_scalar hADiff differentiableAt_fst]
      have hf1 : partialX (Prod.fst : ℝ × ℝ → ℝ) q = 1 := by
        rw [partialX_def, hasFDerivAt_fst.fderiv]
        rfl
      rw [hf1, mul_one]
    have hBy : partialY (fun s : ℝ × ℝ ↦ B s.1) q = 0 := by
      rw [partialY_comp_scalar hBDiff differentiableAt_fst]
      have hf2 : partialY (Prod.fst : ℝ × ℝ → ℝ) q = 0 := by
        rw [partialY_def, hasFDerivAt_fst.fderiv]
        rfl
      rw [hf2, mul_zero]
    have hQx : partialX Q q = deriv A q.1 * partialX y q + A q.1 * partialXX y q := by
      change partialX (fun s ↦ A s.1 * partialX y s) q = _
      rw [partialX_mul hAfstDiff hyuDiff, hAx, partialXX_def]
    have hPy : partialY P q = partialYY y q - B q.1 * partialXY y q := by
      change partialY (fun s ↦ partialY y s - B s.1 * partialX y s) q = _
      have hBvxDiff : DifferentiableAt ℝ (fun s ↦ B s.1 * partialX y s) q := hBfstDiff.mul hyuDiff
      have hsub : partialY (fun s ↦ partialY y s - B s.1 * partialX y s) q =
          partialYY y q - partialY (fun s ↦ B s.1 * partialX y s) q := by
        rw [partialY_def, partialY_def, partialYY_def, partialY_def]
        change fderiv ℝ (partialY y - fun s ↦ B s.1 * partialX y s) q (0, 1) = _
        rw [fderiv_sub hyvDiff hBvxDiff]
        simp
      rw [hsub, partialY_mul hBfstDiff hyuDiff, hBy, zero_mul, zero_add, partialXY_def]
    rw [hQx, hPy]
    have hp := hpde q hq
    linarith
  obtain ⟨x, hx_cd2, hx_part⟩ :=
    exists_contDiffOn_partial_eq_of_isSimplyConnected hΩ hsc hP_cd1 hQ_cd1 hcompat
  have hhod : SolvesHodographCR A B x y Ω := fun q hq ↦ ⟨(hx_part q hq).2, (hx_part q hq).1⟩
  refine ⟨x, hx_cd2, hhod, fun q₀ hq₀ hK₀ ↦ ?_⟩
  obtain ⟨Ψ, hΨ_eq, hq₀_src, hsrc_sub, hsymm_cd, hK_src, hpart⟩ :=
    exists_c2_inverse_and_partial_eq hΩ hq₀ hx_cd2 hy hK₀
  let u : ℝ × ℝ → ℝ := fun p ↦ (Ψ.symm p).1
  let v : ℝ × ℝ → ℝ := fun p ↦ (Ψ.symm p).2
  have hu2 : ContDiffOn ℝ 2 u Ψ.target := contDiff_fst.comp_contDiffOn hsymm_cd
  have hv2 : ContDiffOn ℝ 2 v Ψ.target := contDiff_snd.comp_contDiffOn hsymm_cd
  have huI : MapsTo u Ψ.target I := fun p hp ↦ hΩI (hsrc_sub (Ψ.map_target hp))
  have hcr : ∀ p ∈ Ψ.target, partialY u p = A (u p) * partialX v p ∧
      partialY v p = partialX u p + B (u p) * partialX v p := by
    intro p hp
    let r := Ψ.symm p
    have hr : r ∈ Ψ.source := Ψ.map_target hp
    have hrΩ : r ∈ Ω := hsrc_sub hr
    have hKr : jacobianDet x y r ≠ 0 := hK_src r hr
    have hr_fst : u p = r.1 := rfl
    rcases hpart p hp with ⟨hux, huy, hvx, hvy⟩
    rcases hhod r hrΩ with ⟨hxv, hxu⟩
    refine ⟨?_, ?_⟩
    · rw [huy, hvx, hxv, hr_fst]
      field_simp [hKr]
      ring
    · rw [hvy, hux, hvx, hxu, hr_fst]
      field_simp [hKr]
      ring
  have hmon : IsMonogenicOn A B u v Ψ.target :=
    isMonogenicOn_iff_cauchyRiemann.mpr ⟨hu2, hv2, hcr⟩
  have hpde_nl : SolvesNonlinearPde A B u Ψ.target :=
    solvesNonlinearPde_of_isMonogenicOn Ψ.open_target hI hA hB huI hmon
  exact ⟨Ψ, hΨ_eq, hq₀_src, hsrc_sub, hsymm_cd, huI, hcr, hmon, hpde_nl⟩

/-- Local one-to-one correspondence between monogenic pairs `(u, v)` and solutions `y` of the
linear hodograph PDE for $A, B \in C^1(I)$ on an open set $I \subseteq \mathbb{R}$:
1. A $C^2$ monogenic pair `(u, v)` on open `D` mapping `u` into `I` with `jacobianDet u v ≠ 0` on
   `D` restricts around any `p ∈ D` to an `OpenPartialHomeomorph` `Φ` whose $C^2$ local inverse
   `(x, y) = Φ.symm` on `Φ.target` satisfies `SolvesLinearHodographPde A B y Φ.target`.
2. Conversely, any $C^2$ solution `y` of `SolvesLinearHodographPde A B y Ω` on an open set `Ω`
   whose complex preimage under `Complex.equivRealProdCLM` is simply connected and satisfies
   `π₁(Ω) ⊆ I` produces a $C^2$ partner `x` solving `SolvesHodographCR A B x y Ω`, and around
   every `q₀ ∈ Ω` with `jacobianDet x y q₀ ≠ 0`, an `OpenPartialHomeomorph` `Ψ` representing
   `(x, y)` whose $C^2$ local inverse `(u, v) = Ψ.symm` on `Ψ.target` is monogenic and solves
   `SolvesNonlinearPde A B u Ψ.target`. -/
theorem local_correspondence_cr_linearPde
    {A B : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hA : ContDiffOn ℝ 1 A I) (hB : ContDiffOn ℝ 1 B I) :
    (∀ {D : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ},
      IsOpen D → p ∈ D → MapsTo u D I → IsMonogenicOn A B u v D →
      (∀ r ∈ D, jacobianDet u v r ≠ 0) →
      ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
        (Φ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (u q, v q)) ∧
        p ∈ Φ.source ∧ Φ.source ⊆ D ∧
        ContDiffOn ℝ 2 Φ.symm Φ.target ∧
        SolvesLinearHodographPde A B (fun q ↦ (Φ.symm q).2) Φ.target) ∧
    (∀ {Ω : Set (ℝ × ℝ)} {y : ℝ × ℝ → ℝ},
      IsOpen Ω → IsSimplyConnected (Complex.equivRealProdCLM ⁻¹' Ω) →
      MapsTo Prod.fst Ω I → ContDiffOn ℝ 2 y Ω →
      SolvesLinearHodographPde A B y Ω →
      ∃ x : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 x Ω ∧
        SolvesHodographCR A B x y Ω ∧
        ∀ q₀ ∈ Ω, jacobianDet x y q₀ ≠ 0 →
          ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
            (Ψ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (x q, y q)) ∧
            q₀ ∈ Ψ.source ∧ Ψ.source ⊆ Ω ∧
            ContDiffOn ℝ 2 Ψ.symm Ψ.target ∧
            IsMonogenicOn A B (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
            SolvesNonlinearPde A B (fun p ↦ (Ψ.symm p).1) Ψ.target) := by
  refine ⟨?_, ?_⟩
  · intro D u v p hD hp huI hmon hJ
    obtain ⟨Φ, hΦ_eq, hp_src, hsrc_sub, hsymm_cd, _, hpde⟩ :=
      solvesLinearHodographPde_of_isMonogenicOn hD hI hp hA hB huI hmon hJ
    exact ⟨Φ, hΦ_eq, hp_src, hsrc_sub, hsymm_cd, hpde⟩
  · intro Ω y hΩ hsc hΩI hy hpde
    obtain ⟨x, hx_cd2, hhod, hinv⟩ :=
      exists_hodographPotential_and_local_monogenic_of_solvesLinearPde
        hΩ hsc hI hA hB hΩI hy hpde
    refine ⟨x, hx_cd2, hhod, fun q₀ hq₀ hK₀ ↦ ?_⟩
    obtain ⟨Ψ, hΨ_eq, hq₀_src, hsrc_sub, hsymm_cd, _, _, hmon, hpde_nl⟩ := hinv q₀ hq₀ hK₀
    exact ⟨Ψ, hΨ_eq, hq₀_src, hsrc_sub, hsymm_cd, hmon, hpde_nl⟩

end Hodograph

end Papers.arxiv_2610_27042

end
