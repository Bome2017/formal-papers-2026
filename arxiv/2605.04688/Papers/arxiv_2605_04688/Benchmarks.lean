module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.Existence
public import Papers.arxiv_2605_04688.InterfaceTransport
public import Papers.arxiv_2605_04688.ReducedGradient

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 5 Flow Benchmarks and Intended-Domain Non-Vacuity Witnesses

Exact analytic properties of the benchmark flows of Section 5 and concrete intended-domain
non-vacuity witnesses for the main theorems of Section 3:

1. **Cellular-flow basis (`eq:cellular`, Sections 5.1.1, 5.2, 5.5)**:
   $h_k(x_1, x_2) = \sin(k \pi x_1) \sin(k \pi x_2)$ on $\Omega = (0, 1)^2$ is smooth, vanishes on
   $\partial\Omega$, yields the exact divergence-free velocity field (`eq:cellular`), and has
   diagonal $L^2(\Omega)$ Gram matrix $M = \frac{1}{4} I_N$.
2. **Doswell frontogenesis velocity field (`eq:v_Doswell`, Sections 5.1.2, 5.3)**:
   the disc $\Omega = B((1/2, 1/2), 1/2)$ is a bounded $C^2$ domain (`TauCeti.IsC2BoundedDomain`);
   the Doswell field $\mathbf{v}(x) = g(r) J(x - x_c)$ is divergence-free on $x \ne x_c$ and
   tangent to every concentric circle (hence $\mathbf{v} \cdot \mathbf{n} = 0$ on $\partial\Omega$);
   the cubic radial cutoff $C(r) = (1 - (r/R_c)^2)^3 \mathbf{1}_{r < R_c}$ satisfies
   $C(R_c) = C'(R_c) = 0$ and $C \in C^1(\mathbb{R})$, and preserves incompressibility and boundary
   tangency.
3. **Intended-domain non-vacuity witnesses on the unit disc $B(0, 1) \subset \mathbb{R}^2$**:
   a genuine non-degenerate 2-mode smooth stream-function basis vanishing on $\partial B(0, 1)$
   and a $W^{2,\infty}$ initial chord satisfying all standing hypotheses of Section 3 jointly,
   instantiating `theorem_H3`, `adjoint_wellPosed`, `reduced_gradient_via_adjoint`, and
   `transport_zero_contour` (with an explicit nonzero rotational control and time-varying scalar).

## Main declarations

* `Papers.arxiv_2605_04688.unitSquare`, `Papers.arxiv_2605_04688.cellularMode`,
  `Papers.arxiv_2605_04688.cellularBasis`,
  `Papers.arxiv_2605_04688.streamVelocity_cellularMode`,
  `Papers.arxiv_2605_04688.pointwiseDiv_streamVelocity_cellularMode`,
  `Papers.arxiv_2605_04688.gramMatrix_cellularBasis`: cellular-flow benchmark and exact
  $\frac{1}{4} I_N$ Gram matrix.
* `Papers.arxiv_2605_04688.doswellDomain`, `Papers.arxiv_2605_04688.doswellAngularVel`,
  `Papers.arxiv_2605_04688.doswellVelocity`,
  `Papers.arxiv_2605_04688.inner_doswellVelocity_sub`,
  `Papers.arxiv_2605_04688.pointwiseDiv_doswellVelocity_eq_zero`,
  `Papers.arxiv_2605_04688.doswellCutoff`,
  `Papers.arxiv_2605_04688.hasDerivAt_doswellCutoff_boundary`,
  `Papers.arxiv_2605_04688.contDiff_one_doswellCutoff`,
  `Papers.arxiv_2605_04688.inner_cutoff_doswellVelocity_sub`: Doswell benchmark and cubic cutoff.
* `Papers.arxiv_2605_04688.unitDisc`, `Papers.arxiv_2605_04688.discStreamBasis`,
  `Papers.arxiv_2605_04688.discInitCurve`,
  `Papers.arxiv_2605_04688.exists_minimizer_unitDisc_example`,
  `Papers.arxiv_2605_04688.adjoint_and_gradient_unitDisc_example`,
  `Papers.arxiv_2605_04688.transport_zero_contour_unitDisc_example`: intended-domain
  non-vacuity witnesses for Section 3.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 5.1.1, Section 5.2, Section 5.5: `cellularMode`,
    `streamVelocity_cellularMode`, `gramMatrix_cellularBasis`.
  - Section 5.1.2, Section 5.3: `doswellDomain`, `doswellVelocity`,
    `pointwiseDiv_doswellVelocity_eq_zero`, `doswellCutoff`, `contDiff_one_doswellCutoff`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

/-! ### Cellular-flow benchmark (Sections 5.1.1, 5.2, 5.5) -/

section CellularFlow

/-- The open unit square $\Omega = (0, 1)^2 \subset \mathbb{R}^2$. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}

/-- Definitional unfolding of `unitSquare`. -/
lemma unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} := by
  rw [unitSquare]

/-- The $k$-th cellular stream-function mode ($0$-indexed: frequency $k + 1$),
$h_k(x_1, x_2) = \sin((k + 1)\pi x_1)\sin((k + 1)\pi x_2)$. -/
noncomputable def cellularMode (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (((k : ℝ) + 1) * Real.pi * x 0) * Real.sin (((k : ℝ) + 1) * Real.pi * x 1)

/-- Definitional unfolding of `cellularMode`. -/
lemma cellularMode_def (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    cellularMode k x =
      Real.sin (((k : ℝ) + 1) * Real.pi * x 0) * Real.sin (((k : ℝ) + 1) * Real.pi * x 1) := by
  rw [cellularMode]

/-- The $N$-mode cellular stream-function basis $\{h_k\}_{k=1}^N$. -/
noncomputable def cellularBasis (N : ℕ) : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun k ↦ cellularMode k.1

/-- Definitional unfolding of `cellularBasis`. -/
lemma cellularBasis_def (N : ℕ) (k : Fin N) :
    cellularBasis N k = cellularMode k.1 := by
  rw [cellularBasis]

/-- Every cellular mode is globally $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_cellularMode (k : ℕ) : ContDiff ℝ ∞ (cellularMode k) := by
  have heq : cellularMode k = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (((k : ℝ) + 1) * Real.pi * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) *
        Real.sin (((k : ℝ) + 1) * Real.pi * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) :=
    funext fun x ↦ cellularMode_def k x
  rw [heq]
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((k : ℝ) + 1) * Real.pi * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((k : ℝ) + 1) * Real.pi * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (Real.contDiff_sin.comp h0).mul (Real.contDiff_sin.comp h1)

/-- Every cellular mode vanishes identically on $\partial((0, 1)^2)$. -/
theorem cellularMode_eq_zero_on_frontier (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier unitSquare) : cellularMode k x = 0 := by
  have hcl : unitSquare ⊆ {y : EuclideanSpace ℝ (Fin 2) |
      y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (0 : ℝ) 1} :=
    fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) |
      y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (0 : ℝ) 1} :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hx_cl : x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 :=
    closure_minimal hcl hclosed hx.1
  have hopen : IsOpen unitSquare :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hnot_in : x ∉ unitSquare := by
    simpa [frontier, hopen.interior_eq] using hx.2
  rw [unitSquare_def] at hnot_in
  have hbd : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
    by_contra hnone
    push Not at hnone
    exact hnot_in ⟨⟨lt_of_le_of_ne hx_cl.1.1 (Ne.symm hnone.1),
        lt_of_le_of_ne hx_cl.1.2 hnone.2.1⟩,
      ⟨lt_of_le_of_ne hx_cl.2.1 (Ne.symm hnone.2.2.1),
        lt_of_le_of_ne hx_cl.2.2 hnone.2.2.2⟩⟩
  rw [cellularMode_def]
  rcases hbd with h0 | h1 | h2 | h3
  · simp [h0]
  · rw [h1, mul_one]
    have hs : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
      have : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [this]; exact Real.sin_nat_mul_pi (k + 1)
    simp [hs]
  · simp [h2]
  · rw [h3, mul_one]
    have hs : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
      have : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [this]; exact Real.sin_nat_mul_pi (k + 1)
    simp [hs]

/-- Exact Hamiltonian velocity field of the $k$-th cellular mode (`eq:cellular` for $k = 0$). -/
theorem streamVelocity_cellularMode (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    streamVelocity (cellularMode k) x 0 =
      -(((k : ℝ) + 1) * Real.pi * Real.sin (((k : ℝ) + 1) * Real.pi * x 0) *
        Real.cos (((k : ℝ) + 1) * Real.pi * x 1)) ∧
    streamVelocity (cellularMode k) x 1 =
      ((k : ℝ) + 1) * Real.pi * Real.cos (((k : ℝ) + 1) * Real.pi * x 0) *
        Real.sin (((k : ℝ) + 1) * Real.pi * x 1) := by
  let freq : ℝ := ((k : ℝ) + 1) * Real.pi
  have hdiff : DifferentiableAt ℝ (cellularMode k) x :=
    ((contDiff_cellularMode k).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
  have hcoords := streamVelocity_coords hdiff
  have hfd_eval : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (cellularMode k) x v =
        freq * Real.cos (freq * x 0) * Real.sin (freq * x 1) * v 0 +
          freq * Real.sin (freq * x 0) * Real.cos (freq * x 1) * v 1 := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (freq * y 0))
        ((Real.cos (freq * x 0) * freq) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ freq * y 0)
          (freq • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul freq
      have hcomp := (Real.hasDerivAt_sin (freq * x 0)).comp_hasFDerivAt x hlin
      refine hcomp.congr_fderiv ?_
      ext w; simp only [smul_apply, smul_eq_mul]; ring
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (freq * y 1))
        ((Real.cos (freq * x 1) * freq) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ freq * y 1)
          (freq • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).const_mul freq
      have hcomp := (Real.hasDerivAt_sin (freq * x 1)).comp_hasFDerivAt x hlin
      refine hcomp.congr_fderiv ?_
      ext w; simp only [smul_apply, smul_eq_mul]; ring
    have hmul : HasFDerivAt (cellularMode k)
        (Real.sin (freq * x 0) •
            ((Real.cos (freq * x 1) * freq) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
          Real.sin (freq * x 1) •
            ((Real.cos (freq * x 0) * freq) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
      h0.mul h1
    intro v
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change Real.sin (freq * x 0) * (Real.cos (freq * x 1) * freq * v 1) +
        Real.sin (freq * x 1) * (Real.cos (freq * x 0) * freq * v 0) = _
    ring
  rw [hcoords.1, hcoords.2, hfd_eval, hfd_eval]
  constructor
  · simp [EuclideanSpace.single]; ring
  · simp [EuclideanSpace.single]; ring

/-- Explicit steady cellular velocity field (`eq:cellular`):
$\mathbf{v}(x_1, x_2) = (-\pi \sin(\pi x_1)\cos(\pi x_2), \pi \cos(\pi x_1)\sin(\pi x_2))$. -/
theorem streamVelocity_cellularMode_zero (x : EuclideanSpace ℝ (Fin 2)) :
    streamVelocity (cellularMode 0) x 0 =
      -(Real.pi * Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)) ∧
    streamVelocity (cellularMode 0) x 1 =
      Real.pi * Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
  simpa using streamVelocity_cellularMode 0 x

/-- Every cellular velocity field is divergence-free everywhere on $\mathbb{R}^2$. -/
theorem pointwiseDiv_streamVelocity_cellularMode (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (streamVelocity (cellularMode k)) x = 0 :=
  pointwiseDiv_streamVelocity_eq_zero ((contDiff_cellularMode k).contDiffAt.of_le (by simp))

/-- One-dimensional sine orthogonality:
$\int_0^1 \sin((i + 1)\pi t)\sin((j + 1)\pi t)\,dt = \frac{1}{2}\delta_{ij}$. -/
private lemma integral_sin_mul_sin_Ioo (i j : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1,
      Real.sin (((i : ℝ) + 1) * Real.pi * t) * Real.sin (((j : ℝ) + 1) * Real.pi * t) =
      if i = j then 1 / 2 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let a : ℝ := ((i : ℝ) + 1) * Real.pi
  let b : ℝ := ((j : ℝ) + 1) * Real.pi
  change ∫ t in (0 : ℝ)..1, Real.sin (a * t) * Real.sin (b * t) = _
  have htrig : ∀ t : ℝ, Real.sin (a * t) * Real.sin (b * t) =
      (Real.cos ((a - b) * t) - Real.cos ((a + b) * t)) / 2 := fun t ↦ by
    have h1 := Real.cos_sub (a * t) (b * t)
    have h2 := Real.cos_add (a * t) (b * t)
    have hsub : (a - b) * t = a * t - b * t := by ring
    have hadd : (a + b) * t = a * t + b * t := by ring
    rw [hsub, hadd, h1, h2]
    ring
  simp_rw [htrig]
  have hcos_int : ∀ m : ℤ, m ≠ 0 →
      ∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) = 0 := fun m hm ↦ by
    have hc : (m : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
    have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ)) (b := 1) hc
    have h1 : ∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) =
        ((m : ℝ) * Real.pi)⁻¹ * ∫ u in ((m : ℝ) * Real.pi * 0)..((m : ℝ) * Real.pi * 1),
          Real.cos u := by
      simpa [smul_eq_mul] using hcomp
    rw [h1, mul_zero, mul_one, integral_cos, Real.sin_zero, Real.sin_int_mul_pi, sub_self, mul_zero]
  have hsum_int : ∫ t in (0 : ℝ)..1, Real.cos ((a + b) * t) = 0 := by
    have hne : ((i : ℤ) + (j : ℤ) + 2) ≠ 0 := by omega
    have heq : a + b = (((i : ℤ) + (j : ℤ) + 2 : ℤ) : ℝ) * Real.pi := by
      dsimp only [a, b]; push_cast; ring
    rw [heq]
    exact hcos_int _ hne
  have hc1 : IntervalIntegrable (fun t ↦ Real.cos ((a - b) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun t ↦ Real.cos ((a + b) * t)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hc1 hc2, hsum_int, sub_zero]
  by_cases hij : i = j
  · subst hij
    have hab : a - b = 0 := sub_self a
    simp only [hab, zero_mul, Real.cos_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hij, ↓reduceIte]
    have hne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
    have heq : a - b = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi := by
      dsimp only [a, b]; push_cast; ring
    rw [heq, hcos_int _ hne, zero_div]

/-- Exact $L^2((0, 1)^2)$ Gram matrix of the $N$-mode cellular-flow basis:
$M = \frac{1}{4} I_N$ (Remark `rem:disc_cont_consistency`, Sections 5.2 and 5.5). -/
theorem gramMatrix_cellularBasis (N : ℕ) :
    gramMatrix unitSquare (cellularBasis N) = (1 / 4 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j
  rw [gramMatrix_def, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    cellularBasis_def, cellularBasis_def]
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e ⁻¹' unitSquare = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext ⟨x₀, x₁⟩
    simp [e, unitSquare_def, MeasurableEquiv.finTwoArrow]
  have hsq : ∫ x in unitSquare, cellularMode i.1 x * cellularMode j.1 x =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        cellularMode i.1 (e p) * cellularMode j.1 (e p) := by
    rw [← hpre]
    exact (he_mp.setIntegral_preimage_emb e.measurableEmbedding _ _).symm
  rw [hsq]
  let f : ℝ → ℝ := fun t ↦
    Real.sin (((i.1 : ℝ) + 1) * Real.pi * t) * Real.sin (((j.1 : ℝ) + 1) * Real.pi * t)
  have hprod : (fun p : ℝ × ℝ ↦ cellularMode i.1 (e p) * cellularMode j.1 (e p)) =
      fun p : ℝ × ℝ ↦ f p.1 * f p.2 := by
    ext ⟨x₀, x₁⟩
    simp only [e, f, cellularMode_def, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
      MeasurableEquiv.finTwoArrow]
    change (Real.sin (((i.1 : ℝ) + 1) * Real.pi * x₀) *
        Real.sin (((i.1 : ℝ) + 1) * Real.pi * x₁)) *
        (Real.sin (((j.1 : ℝ) + 1) * Real.pi * x₀) *
        Real.sin (((j.1 : ℝ) + 1) * Real.pi * x₁)) = _
    ring
  rw [hprod, Measure.volume_eq_prod, setIntegral_prod_mul f f, integral_sin_mul_sin_Ioo]
  by_cases hij : i = j
  · subst hij; simp; norm_num
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

end CellularFlow

/-! ### Doswell frontogenesis benchmark and cubic radial cutoff (Sections 5.1.2, 5.3) -/

section DoswellFlow

/-- Center $\mathbf{x}_c = (0.5, 0.5)$ of the Doswell frontogenesis disc. -/
noncomputable def doswellCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]

/-- The circular Doswell domain $\Omega = B((0.5, 0.5), 0.5) \subset \mathbb{R}^2$. -/
noncomputable def doswellDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball doswellCenter (1 / 2)

/-- The Doswell disc $\Omega = B((0.5, 0.5), 0.5)$ is a bounded $C^2$ domain. -/
theorem isC2BoundedDomain_doswellDomain : TauCeti.IsC2BoundedDomain doswellDomain :=
  TauCeti.isC2BoundedDomain_ball doswellCenter (by norm_num)

/-- Doswell angular velocity profile $g(r) = \frac{\overline{v}}{r}\mathrm{sech}^2(r)\tanh(r)$
extended continuously at $r = 0$ by $\lim_{r \to 0} g(r) = \overline{v}$. -/
noncomputable def doswellAngularVel (vbar r : ℝ) : ℝ :=
  if r = 0 then vbar else (vbar / r) * (Real.cosh r)⁻¹ ^ 2 * Real.tanh r

/-- Definitional unfolding of `doswellAngularVel`. -/
lemma doswellAngularVel_def (vbar r : ℝ) :
    doswellAngularVel vbar r =
      if r = 0 then vbar else (vbar / r) * (Real.cosh r)⁻¹ ^ 2 * Real.tanh r := by
  rw [doswellAngularVel]

/-- Doswell frontogenesis velocity field (`eq:v_Doswell`):
$\mathbf{v}(x) = g(|x - c|)\,J(x - c) = (-(x_2 - c_2)g(r),\,(x_1 - c_1)g(r))$. -/
noncomputable def doswellVelocity (vbar : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  doswellAngularVel vbar ‖x - c‖ • symplecticJ (x - c)

/-- Definitional unfolding of `doswellVelocity`. -/
lemma doswellVelocity_def (vbar : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    doswellVelocity vbar c x = doswellAngularVel vbar ‖x - c‖ • symplecticJ (x - c) := by
  rw [doswellVelocity]

/-- Coordinate formula for `doswellVelocity`, matching (`eq:v_Doswell`). -/
theorem doswellVelocity_coords (vbar : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    doswellVelocity vbar c x 0 = -(x 1 - c 1) * doswellAngularVel vbar ‖x - c‖ ∧
    doswellVelocity vbar c x 1 = (x 0 - c 0) * doswellAngularVel vbar ‖x - c‖ := by
  rw [doswellVelocity_def]
  constructor
  · simp [PiLp.smul_apply, smul_eq_mul]; ring
  · simp [PiLp.smul_apply, smul_eq_mul]; ring

/-- Boundary tangency: `doswellVelocity` is orthogonal to the radial vector $x - c$ everywhere,
so $\mathbf{v} \cdot \mathbf{n} = 0$ on every concentric circle $\partial B(c, R)$. -/
theorem inner_doswellVelocity_sub (vbar : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    ⟪doswellVelocity vbar c x, x - c⟫_ℝ = 0 := by
  rw [doswellVelocity_def, inner_smul_left, inner_symplecticJ_self, mul_zero]

/-- Any radially modulated rotational vector field $F(x) = g(|x - c|)\,J(x - c)$ is
divergence-free at every $x \ne c$ where $g$ is differentiable at $|x - c|$. -/
theorem pointwiseDiv_radial_rot_eq_zero {g : ℝ → ℝ} {c x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ c) (hg : DifferentiableAt ℝ g ‖x - c‖) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ g ‖y - c‖ • symplecticJ (y - c)) x = 0 := by
  set y : EuclideanSpace ℝ (Fin 2) := x - c
  have hy : y ≠ 0 := sub_ne_zero.mpr hx
  have hnorm_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - c‖)
      ((‖y‖⁻¹) • innerSL ℝ y) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - c‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ y) x := by
      have h1 := ((hasFDerivAt_id x).sub_const c).norm_sq
      refine h1.congr_fderiv ?_
      ext v; simp [y, two_smul]
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖z - c‖ ^ 2))
        ((1 / (2 * Real.sqrt (‖y‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ y)) x :=
      (Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').comp_hasFDerivAt x hsq
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖z - c‖ ^ 2)) =
        fun z ↦ ‖z - c‖ := funext fun z ↦ Real.sqrt_sq (norm_nonneg _)
    rw [heq, Real.sqrt_sq hpos.le] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
  have hg_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g ‖z - c‖)
      ((deriv g ‖y‖ * ‖y‖⁻¹) • innerSL ℝ y) x := by
    have hcomp := hg.hasDerivAt.comp_hasFDerivAt x hnorm_fd
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hJ_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ symplecticJ (z - c))
      symplecticJ x := by
    have h1 := symplecticJ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    simpa [Function.comp_def] using h1
  have hF_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g ‖z - c‖ • symplecticJ (z - c))
      (g ‖y‖ • symplecticJ +
        ((deriv g ‖y‖ * ‖y‖⁻¹) • innerSL ℝ y).smulRight (symplecticJ y)) x :=
    hg_fd.smul hJ_fd
  have htrace : TauCeti.PDE.pointwiseDiv (fun z ↦ g ‖z - c‖ • symplecticJ (z - c)) x =
      ∑ i : Fin 2, fderiv ℝ (fun z ↦ (g ‖z - c‖ • symplecticJ (z - c)) i) x
        (EuclideanSpace.single i 1) := by
    rw [TauCeti.PDE.pointwiseDiv_apply,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : HasFDerivAt (fun z ↦ (g ‖z - c‖ • symplecticJ (z - c)) i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (fderiv ℝ (fun z ↦ g ‖z - c‖ • symplecticJ (z - c)) x)) x := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF_fd.differentiableAt.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one,
      one_mul]
    rfl
  have hcoord : ∀ i : Fin 2,
      fderiv ℝ (fun z ↦ (g ‖z - c‖ • symplecticJ (z - c)) i) x (EuclideanSpace.single i 1) =
        (g ‖y‖ • symplecticJ (EuclideanSpace.single i 1) +
          ((deriv g ‖y‖ * ‖y‖⁻¹) • innerSL ℝ y) (EuclideanSpace.single i 1) • symplecticJ y) i :=
    fun i ↦ by
      have hi : HasFDerivAt (fun z ↦ (g ‖z - c‖ • symplecticJ (z - c)) i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
            (g ‖y‖ • symplecticJ +
              ((deriv g ‖y‖ * ‖y‖⁻¹) • innerSL ℝ y).smulRight (symplecticJ y))) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF_fd
      rw [hi.fderiv]
      rfl
  rw [htrace, Fin.sum_univ_two, hcoord 0, hcoord 1]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, symplecticJ_apply_zero,
    symplecticJ_apply_one, EuclideanSpace.single]
  norm_num
  ring

/-- Differentiability of `doswellAngularVel vbar` at every nonzero radius $r \ne 0$. -/
lemma differentiableAt_doswellAngularVel (vbar : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (doswellAngularVel vbar) r := by
  have hev : doswellAngularVel vbar =ᶠ[𝓝 r]
      fun t ↦ (vbar / t) * (Real.cosh t)⁻¹ ^ 2 * Real.tanh t := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    rw [doswellAngularVel_def]
    simp [ht]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have h1 : DifferentiableAt ℝ (fun t ↦ vbar / t) r :=
    (differentiableAt_const vbar).div differentiableAt_id hr
  have h2 : DifferentiableAt ℝ (fun t ↦ (Real.cosh t)⁻¹ ^ 2) r :=
    ((Real.differentiable_cosh r).inv (Real.cosh_pos r).ne').pow 2
  have h3 : DifferentiableAt ℝ Real.tanh r := by
    have hth : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
    rw [hth]
    exact (Real.differentiable_sinh r).div (Real.differentiable_cosh r) (Real.cosh_pos r).ne'
  exact (h1.mul h2).mul h3

/-- Incompressibility of the Doswell frontogenesis velocity field (`eq:v_Doswell`) on $x \ne c$. -/
theorem pointwiseDiv_doswellVelocity_eq_zero (vbar : ℝ) {c x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ c) : TauCeti.PDE.pointwiseDiv (doswellVelocity vbar c) x = 0 := by
  have heq : doswellVelocity vbar c =
      fun y ↦ doswellAngularVel vbar ‖y - c‖ • symplecticJ (y - c) :=
    funext fun y ↦ doswellVelocity_def vbar c y
  rw [heq]
  exact pointwiseDiv_radial_rot_eq_zero hx
    (differentiableAt_doswellAngularVel vbar (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

/-- Cubic radial cutoff of Section 5.3:
$C(r) = (1 - (r / R_c)^2)^3$ for $r < R_c$ and $C(r) = 0$ for $r \ge R_c$. -/
noncomputable def doswellCutoff (Rc r : ℝ) : ℝ :=
  if r < Rc then (1 - (r / Rc) ^ 2) ^ 3 else 0

/-- Definitional unfolding of `doswellCutoff`. -/
lemma doswellCutoff_def (Rc r : ℝ) :
    doswellCutoff Rc r = if r < Rc then (1 - (r / Rc) ^ 2) ^ 3 else 0 := by
  rw [doswellCutoff]

/-- `doswellCutoff` vanishes outside the disc ($r \ge R_c$). -/
@[simp]
theorem doswellCutoff_eq_zero_of_le {Rc r : ℝ} (h : Rc ≤ r) : doswellCutoff Rc r = 0 := by
  rw [doswellCutoff_def]
  simp [not_lt.mpr h]

/-- Boundary vanishing $C(R_c) = 0$. -/
theorem doswellCutoff_boundary (Rc : ℝ) : doswellCutoff Rc Rc = 0 :=
  doswellCutoff_eq_zero_of_le le_rfl

/-- Explicit derivative of the cubic radial cutoff everywhere on $\mathbb{R}$ (for $R_c > 0$). -/
theorem hasDerivAt_doswellCutoff {Rc : ℝ} (hRc : 0 < Rc) (r : ℝ) :
    HasDerivAt (doswellCutoff Rc)
      (if r < Rc then -6 * r / Rc ^ 2 * (1 - (r / Rc) ^ 2) ^ 2 else 0) r := by
  rcases lt_trichotomy r Rc with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    have hev : doswellCutoff Rc =ᶠ[𝓝 r] fun t ↦ (1 - (t / Rc) ^ 2) ^ 3 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      rw [doswellCutoff_def]
      simp [Set.mem_Iio.mp ht]
    have hinner : HasDerivAt (fun t ↦ 1 - (t / Rc) ^ 2) (-2 * r / Rc ^ 2) r := by
      have hdiv : HasDerivAt (fun t ↦ t / Rc) (1 / Rc) r := (hasDerivAt_id r).div_const Rc
      have hsq : HasDerivAt (fun t ↦ (t / Rc) ^ 2) (2 * (r / Rc) * (1 / Rc)) r := by
        simpa using hdiv.fun_pow 2
      have hsub := (hasDerivAt_const r (1 : ℝ)).sub hsq
      refine hsub.congr_deriv ?_
      field_simp [hRc.ne']; ring
    have hpow := hinner.fun_pow 3
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  · simp only [lt_irrefl r, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, t ≠ 0 →
        ‖t⁻¹ • (doswellCutoff r (r + t) - doswellCutoff r r)‖ ≤
          (|t| / r) ^ 2 * (2 + |t| / r) ^ 3 / r := by
      intro t ht
      rw [doswellCutoff_boundary, sub_zero, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, doswellCutoff_def]
      split_ifs with hlt
      · have hdiff : 1 - ((r + t) / r) ^ 2 = -(t / r) * (2 + t / r) := by
          field_simp [hRc.ne']; ring
        rw [hdiff, abs_pow, abs_mul, abs_neg, abs_div, abs_of_pos hRc]
        have htri : |2 + t / r| ≤ 2 + |t| / r := by
          calc |2 + t / r| ≤ |(2 : ℝ)| + |t / r| := abs_add_le _ _
            _ = 2 + |t| / r := by rw [abs_of_pos two_pos, abs_div, abs_of_pos hRc]
        have hpow_le : |2 + t / r| ^ 3 ≤ (2 + |t| / r) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) htri 3
        have halg : |t|⁻¹ * ((|t| / r * |2 + t / r|) ^ 3) =
            (|t| / r) ^ 2 * |2 + t / r| ^ 3 / r := by
          field_simp [abs_ne_zero.mpr ht, hRc.ne']
        rw [halg]
        gcongr
      · rw [abs_zero, mul_zero]
        positivity
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (|t| / r) ^ 2 * (2 + |t| / r) ^ 3 / r) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbound t ht
    · have hcont : Continuous (fun t : ℝ ↦ (|t| / r) ^ 2 * (2 + |t| / r) ^ 3 / r) := by
        fun_prop
      have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using h0
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hev : doswellCutoff Rc =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      exact doswellCutoff_eq_zero_of_le (le_of_lt ht)
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

/-- Boundary derivative vanishing $C'(R_c) = 0$ (Section 5.3). -/
theorem hasDerivAt_doswellCutoff_boundary {Rc : ℝ} (hRc : 0 < Rc) :
    HasDerivAt (doswellCutoff Rc) 0 Rc := by
  simpa using hasDerivAt_doswellCutoff hRc Rc

/-- Global $C^1$ regularity of the cubic radial cutoff $C(r)$ for $R_c > 0$ (Section 5.3). -/
theorem contDiff_one_doswellCutoff {Rc : ℝ} (hRc : 0 < Rc) :
    ContDiff ℝ 1 (doswellCutoff Rc) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_doswellCutoff hRc r).differentiableAt, ?_⟩
  have hderiv_eq : deriv (doswellCutoff Rc) =
      fun r ↦ if r ≤ Rc then -6 * r / Rc ^ 2 * (1 - (r / Rc) ^ 2) ^ 2 else 0 := by
    ext r
    rw [(hasDerivAt_doswellCutoff hRc r).deriv]
    rcases lt_trichotomy r Rc with hlt | rfl | hgt
    · simp [hlt, hlt.le]
    · simp [div_self hRc.ne']
    · simp [not_lt.mpr hgt.le, not_le.mpr hgt]
  rw [hderiv_eq]
  have hpoly_cont : Continuous (fun r : ℝ ↦ -6 * r / Rc ^ 2 * (1 - (r / Rc) ^ 2) ^ 2) := by
    fun_prop
  refine continuous_if_le continuous_id continuous_const hpoly_cont.continuousOn continuousOn_const
    fun r hr ↦ ?_
  rw [hr, div_self hRc.ne']
  norm_num

/-- Cutoff-multiplied Doswell vortex $C(|x - c|)\,\mathbf{v}(x)$ remains divergence-free at
every $x \ne c$. -/
theorem pointwiseDiv_cutoff_doswellVelocity_eq_zero (vbar : ℝ) {Rc : ℝ} (hRc : 0 < Rc)
    {c x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ c) :
    TauCeti.PDE.pointwiseDiv
      (fun y ↦ doswellCutoff Rc ‖y - c‖ • doswellVelocity vbar c y) x = 0 := by
  have heq : (fun y ↦ doswellCutoff Rc ‖y - c‖ • doswellVelocity vbar c y) =
      fun y ↦ (doswellCutoff Rc ‖y - c‖ * doswellAngularVel vbar ‖y - c‖) •
        symplecticJ (y - c) := by
    ext y
    rw [doswellVelocity_def, smul_smul]
  rw [heq]
  exact pointwiseDiv_radial_rot_eq_zero hx
    ((hasDerivAt_doswellCutoff hRc ‖x - c‖).differentiableAt.mul
      (differentiableAt_doswellAngularVel vbar (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))))

/-- Boundary tangency of the cutoff-multiplied Doswell vortex:
$\langle C(|x - c|)\,\mathbf{v}(x), x - c \rangle = 0$ everywhere (in particular on
$\partial B(c, R_c)$ and $\partial \Omega$). -/
theorem inner_cutoff_doswellVelocity_sub (vbar Rc : ℝ) (c x : EuclideanSpace ℝ (Fin 2)) :
    ⟪doswellCutoff Rc ‖x - c‖ • doswellVelocity vbar c x, x - c⟫_ℝ = 0 := by
  rw [inner_smul_left, inner_doswellVelocity_sub, mul_zero]

end DoswellFlow

/-! ### Intended-domain non-vacuity witness on the unit disc $B(0, 1) \subset \mathbb{R}^2$ -/

section NonVacuityWitness

/-- The open unit disc $\Omega = B(0, 1) \subset \mathbb{R}^2$. -/
noncomputable def unitDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 1

/-- Non-degenerate 2-mode smooth stream-function basis on the unit disc:
$h_0(x) = 1 - |x|^2$ and $h_1(x) = (1 - |x|^2) x_0$. -/
noncomputable def discStreamBasis : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, x => 1 - ‖x‖ ^ 2
  | 1, x => (1 - ‖x‖ ^ 2) * x 0

/-- Initial horizontal chord $\gamma_0(s) = (s - 1/2, 0)$ inside the unit disc. -/
noncomputable def discInitCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (s - 1 / 2) • EuclideanSpace.single 0 (1 : ℝ)

/-- The unit disc satisfies `TauCeti.IsC2BoundedDomain`. -/
theorem isC2BoundedDomain_unitDisc : TauCeti.IsC2BoundedDomain unitDisc :=
  TauCeti.isC2BoundedDomain_ball 0 zero_lt_one

/-- `discStreamBasis` satisfies `IsStreamBasis unitDisc univ`. -/
theorem isStreamBasis_discStreamBasis : IsStreamBasis unitDisc univ discStreamBasis := by
  rw [isStreamBasis_def]
  refine ⟨isOpen_univ, subset_univ _, fun k ↦ ?_, fun k x hx ↦ ?_, fun c hc ↦ ?_⟩
  · fin_cases k
    · exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
    · exact ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contDiffOn
  · have hnorm : ‖x‖ = 1 := by
      have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
          Metric.sphere 0 1 := Metric.frontier_ball_subset_sphere
      simpa [unitDisc, Metric.mem_sphere, dist_zero_right] using hfr hx
    fin_cases k <;> simp [discStreamBasis, hnorm]
  · have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitDisc := by simp [unitDisc]
    have h1_mem : ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ unitDisc := by
      simp [unitDisc, Metric.mem_ball, norm_smul, PiLp.norm_single]
      norm_num
    have he0 := hc 0 h0_mem
    have he1 := hc ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) h1_mem
    rw [Fin.sum_univ_two] at he0 he1
    simp only [discStreamBasis, norm_zero, zero_pow two_ne_zero, sub_zero, PiLp.zero_apply,
      mul_zero, add_zero, mul_one] at he0
    have hnorm_half : ‖(1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 / 2 := by
      simp [norm_smul, PiLp.norm_single]
    have hcoord_half :
        ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 / 2 := by
      simp [PiLp.smul_apply, EuclideanSpace.single]
    simp only [discStreamBasis] at he1
    rw [he0, zero_mul, zero_add, hnorm_half, hcoord_half] at he1
    have hc1 : c 1 = 0 := by linarith
    ext k
    fin_cases k
    · exact he0
    · exact hc1

/-- `discInitCurve` satisfies `IsW2InfCurve unitDisc`. -/
theorem isW2InfCurve_discInitCurve : IsW2InfCurve unitDisc discInitCurve := by
  rw [isW2InfCurve_def]
  refine ⟨fun s hs ↦ subset_closure ?_,
    fun _ ↦ EuclideanSpace.single 0 (1 : ℝ), fun _ ↦ 0, 0, le_rfl,
    fun s _ ↦ ?_, aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ by simp,
    fun s _ ↦ by simp⟩
  · simp only [unitDisc, Metric.mem_ball, dist_zero_right, discInitCurve, norm_smul,
      Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  · have hlin : HasDerivAt discInitCurve ((1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) s :=
      ((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))
    rw [one_smul] at hlin
    exact hlin.hasDerivWithinAt

/-- Concrete intended-domain instantiation of Theorem `prop:H3` on the unit disc with the 2-mode
basis `discStreamBasis` and initial chord `discInitCurve`: there exists an admissible optimal
control $u^* \in \mathcal{U}_{\mathrm{ad}}^1$ minimizing $\mathcal{J}_{1, 1/10}$ on $[0, 1]$. -/
theorem exists_minimizer_unitDisc_example :
    ∃ u_star ∈ admissibleControls 2 1 1,
      ∀ u ∈ admissibleControls 2 1 1,
        costFunctional isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis
          zero_le_one 1 (1 / 10) discInitCurve u_star ≤
        costFunctional isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis
          zero_le_one 1 (1 / 10) discInitCurve u :=
  (theorem_H3 isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis
    zero_le_one zero_le_one zero_le_one (by norm_num) isW2InfCurve_discInitCurve).2

/-- Concrete intended-domain instantiation of Lemma `lem:adjoint_wp` and Proposition `prop:adjoint`
on the unit disc with `discStreamBasis` and `discInitCurve`: for every control $u \in
L^2(0, 1; \mathbb{R}^2)$, the backward adjoint $(p, q)$ is jointly continuous on $[0, 1]^2$ and
gives the exact Fréchet derivative of $\mathcal{J}_{1, 1/10}$ at $u$. -/
theorem adjoint_and_gradient_unitDisc_example (u : ControlSpace 2 1) :
    ContinuousOn
      (fun z : ℝ × ℝ ↦
        (adjointP isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis zero_le_one
            (1 / 10) u discInitCurve z.1 z.2,
         adjointQ isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis zero_le_one
            (1 / 10) u discInitCurve z.1 z.2))
      (Icc 0 1 ×ˢ Icc 0 1) ∧
    HasFDerivAt
      (costFunctional isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis
        zero_le_one 1 (1 / 10) discInitCurve)
      (innerSL ℝ (reducedCostGrad isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis
        zero_le_one 1 (by norm_num : (0 : ℝ) < 1 / 10) isW2InfCurve_discInitCurve u)) u :=
  ⟨(adjoint_wellPosed isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 10) u isW2InfCurve_discInitCurve).1,
   (reduced_gradient_via_adjoint isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis
      zero_le_one 1 (by norm_num : (0 : ℝ) < 1 / 10) isW2InfCurve_discInitCurve).2.1 u 0 |>.1⟩

/-- Concrete intended-domain instantiation of Proposition `prop:zero_contour` on the unit disc:
the rotating scalar $\theta(t, x) = x_0 \cos(2t) - x_1 \sin(2t)$ solves the transport equation
under the nonzero rotational control $u(t) = (1, 0)$ (stream function $h_0(x) = 1 - |x|^2$,
velocity $\mathbf{v}(x) = (2 x_1, -2 x_0)$), so its zero contour rotates from $\{x_0 = 0\}$
along `hamiltonianFlow`. -/
theorem transport_zero_contour_unitDisc_example :
    ∃ u : ControlSpace 2 1, u ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        {x ∈ closure unitDisc | x 0 * Real.cos (2 * t) - x 1 * Real.sin (2 * t) = 0} =
          hamiltonianFlow isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis zero_le_one u t
            '' {x ∈ closure unitDisc | x 0 = 0} := by
  have hmem : MemLp (fun _ : ℝ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 2
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    memLp_const _
  let u : ControlSpace 2 1 := hmem.toLp (fun _ ↦ EuclideanSpace.single 0 1)
  have hu_ne : u ≠ 0 := by
    intro hzero
    have hae : (fun _ : ℝ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        =ᵐ[volume.restrict (Icc 0 1)] (0 : ℝ → EuclideanSpace ℝ (Fin 2)) := by
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (Icc (0 : ℝ) 1))] with t ht h0
      have ht' : u t = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := ht
      rw [← ht', hzero]
      exact h0
    have hpos : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := fun h ↦ by
      have h1 := congrArg (fun μ ↦ μ univ) h
      simp at h1
    have : NeBot (ae (volume.restrict (Icc (0 : ℝ) 1))) := ae_neBot.mpr hpos
    obtain ⟨_, ht⟩ := hae.exists
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
    simp at h01
  refine ⟨u, hu_ne, ?_⟩
  let θ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ p.2 0 * Real.cos (2 * p.1) - p.2 1 * Real.sin (2 * p.1)
  have hθ_smooth : ContDiffOn ℝ 1 θ univ := by
    have h0 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have hc : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * p.1)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
    have hs : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * p.1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
    exact (((h0.mul hc).sub (h1.mul hs)).of_le (by simp)).contDiffOn
  have hθ_init : ∀ x ∈ closure unitDisc, θ (0, x) = x 0 := fun x _ ↦ by simp [θ]
  have hθ_pde : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ x ∈ closure unitDisc,
      fderiv ℝ θ (t, x)
        (1, ∑ k : Fin 2, u t k • streamVelocity (discStreamBasis k) x) = 0 := by
    filter_upwards [hmem.coeFn_toLp] with t ht x _
    have hgrad0 : gradient (discStreamBasis 0) x = (-2 : ℝ) • x := by
      have hfd : HasFDerivAt (discStreamBasis 0) ((-2 : ℝ) • innerSL ℝ x) x := by
        have h1 := (hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_id x).norm_sq
        refine h1.congr_fderiv ?_
        ext v; simp [two_smul]
      have hg : HasGradientAt (discStreamBasis 0) ((-2 : ℝ) • x) x := by
        change HasFDerivAt (discStreamBasis 0)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((-2 : ℝ) • x)) x
        rw [map_smul]; exact hfd
      exact hg.gradient
    have hx0 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ _))
        (t, x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp (t, x) hasFDerivAt_snd
    have hx1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ _))
        (t, x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp (t, x) hasFDerivAt_snd
    have ht2 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 2 * p.1)
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (t, x) :=
      hasFDerivAt_fst.const_mul 2
    have hcos := (Real.hasDerivAt_cos (2 * t)).comp_hasFDerivAt (t, x) ht2
    have hsin := (Real.hasDerivAt_sin (2 * t)).comp_hasFDerivAt (t, x) ht2
    have hθ_fd : HasFDerivAt θ _ (t, x) := (hx0.mul hcos).sub (hx1.mul hsin)
    have hvel : ∑ k : Fin 2, u t k • streamVelocity (discStreamBasis k) x =
        (-2 : ℝ) • symplecticJ x := by
      rw [ht, Fin.sum_univ_two]
      simp [EuclideanSpace.single, hgrad0]
    rw [hθ_fd.fderiv, hvel]
    calc _ = x 0 * (-Real.sin (2 * t) * (2 * 1)) + Real.cos (2 * t) * (-2 * -x 1) -
          (x 1 * (Real.cos (2 * t) * (2 * 1)) + Real.sin (2 * t) * (-2 * x 0)) := by
          simp [PiLp.smul_apply, symplecticJ_apply_zero, symplecticJ_apply_one]
      _ = 0 := by ring
  exact transport_zero_contour isC2BoundedDomain_unitDisc isStreamBasis_discStreamBasis zero_le_one
    u isOpen_univ (subset_univ _) hθ_smooth hθ_init hθ_pde

end NonVacuityWitness

end Papers.arxiv_2605_04688
