module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_11273.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# 2D Stokeslet Matrix Kernel, Multi-Source Superpositions, and Exact Stokes Gauss's Law

This module develops the $2 \times 2$ planar Stokeslet matrix kernel, finite Stokeslet
superpositions, their exterior Stokes PDE satisfaction and far-field asymptotics, the exact 2D
Stokeslet stresslet formula, and the exact circular Stokes Gauss's law for hydrodynamic force and
torque around disk boundaries (`arXiv:2606.11273v1`).

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `stokesletMatrix`, `stokesletMatrix_toEuclideanLin`, `stokesletMatrix_transpose`,
  `stokesletMatrix_comm`: the $2 \times 2$ planar Stokeslet matrix kernel $\mathbb{S}_\mu(x, y)$,
  its linear action matching `planarStokesletVel`, transpose symmetry, and target-source
  reciprocity.
* `stokesletSumVel`, `stokesletSumPress`, `isHomogeneousStokesOn_stokesletSum`,
  `isHomogeneousStokesOn_stokesletSum_fluidDomain`,
  `isLittleO_stokesletSumVel_sub_planarStokesletVel`, `tendsto_stokesletSumPress_cocompact`:
  multi-source Stokeslet superpositions, classical homogeneous Stokes PDE satisfaction away from
  sources and on `fluidDomain`, and $o(1)$ far-field expansion with total force $\sum_j \lambda_j$
  and $w = 0$.
* `cauchyStress_planarStokesletVel`, `cauchyStress_planarStokesletVel_planarPerp`: exact rank-one
  radial stresslet identity $\mathcal{T}_\mu(\mathcal{U}^{\mathrm{St}}_{2,\mu}(f),
  \mathcal{P}^{\mathrm{St}}_2(f))(z)(v) = -\frac{\langle z, f \rangle \langle z, v \rangle}
  {\pi \|z\|^4} z$ and vanishing tangential traction along $z^\perp$.
* `integral_cauchyStress_planarStokesletVel_of_norm_lt`,
  `integral_torque_planarStokesletVel_of_norm_lt`,
  `integral_cauchyStress_planarStokesletVel_of_lt_norm`,
  `integral_torque_planarStokesletVel_of_lt_norm`, `diskHydrodynamicForce_stokesletSum`,
  `diskHydrodynamicTorque_stokesletSum`, `rigidBodyMatrix_transpose_mulVec_eq_neg_hydrodynamic`:
  exact 2D Stokes Gauss's law for interior and exterior Stokeslets, multi-source superpositions,
  and the transpose action of `rigidBodyMatrix`.

* `mfsBlockMatrix`, `mfsBlockMatrix_mulVec`, `mfsBlockMatrix_translate`,
  `mfsBlockMatrix_transpose`, `globalMfsMatrix`, `globalMfsMatrix_mulVec_apply`,
  `mfsPairBlockMatrix`: target-from-source $2M \times 2N$ MFS kernel blocks, translation
  invariance of congruent body blocks, global $2PM \times 2PN$ MFS matrix $\mathbf{S}$, and
  two-body block assembly.

## Source correspondence

* `\label{stokeslet2d}`, `\label{Gmat}` (Section 3):
  `stokesletMatrix`, `stokesletMatrix_toEuclideanLin`, `stokesletSumVel`, `stokesletSumPress`,
  `isHomogeneousStokesOn_stokesletSum`, `isHomogeneousStokesOn_stokesletSum_fluidDomain`,
  `isLittleO_stokesletSumVel_sub_planarStokesletVel`, `mfsBlockMatrix`, `mfsBlockMatrix_mulVec`,
  `mfsBlockMatrix_translate`, `globalMfsMatrix`, `globalMfsMatrix_mulVec_apply`,
  `mfsPairBlockMatrix`.
* `\label{eq:forces}`, `\label{force_syst}` (Sections 1 and 3.4):
  `cauchyStress_planarStokesletVel`, `integral_cauchyStress_planarStokesletVel_of_norm_lt`,
  `integral_torque_planarStokesletVel_of_norm_lt`,
  `integral_cauchyStress_planarStokesletVel_of_lt_norm`,
  `integral_torque_planarStokesletVel_of_lt_norm`, `diskHydrodynamicForce_stokesletSum`,
  `diskHydrodynamicTorque_stokesletSum`, `rigidBodyMatrix_transpose_mulVec_eq_neg_hydrodynamic`,
  `diskHydrodynamicForce_planarStokesletVel_ne_self`.

## Formalization Notes

* Outward-normal traction sign convention in `\eqref{eq:forces}` vs. `\eqref{force_eq}`
  (`arXiv:2606.11273v1`, Section 1 lines 355--361 vs. Section 3.4 line 1892): `\label{eq:forces}`
  integrates $\sigma n$ and $(x - c^{(i)})^\perp \cdot \sigma n$ with unit normal $n$ pointing
  outward from particle $i$ into the fluid (the force and torque exerted *by the fluid on the
  particle*). Because the Stokeslet `\label{stokeslet2d}` satisfies $-\mathrm{div}\,\sigma =
  f \delta_{y_0}$, the divergence theorem gives outward-normal boundary integrals $-f$ and
  $-\langle f, (y_0 - c^{(i)})^\perp \rangle$ for $y_0 \in \Omega^{(i)}$
  (`integral_cauchyStress_planarStokesletVel_of_norm_lt`,
  `integral_torque_planarStokesletVel_of_norm_lt`,
  `diskHydrodynamicForce_planarStokesletVel_ne_self`), so the positive source sums in
  `\label{force_eq}` and `\label{force_syst}` represent the equal-and-opposite force and torque
  exerted *by the particle on the fluid* (matching $\Sigma = \sum_i f^{(i)}$ in Remark 2,
  line 689).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Asymptotics Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TauCeti.PDE
  Topology
open scoped ContDiff Gradient Matrix RealInnerProductSpace

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### 2D Stokeslet matrix kernel and multi-source superpositions -/

section StokesletMatrixAndSuperposition

/-- Planar $2 \times 2$ Stokeslet matrix kernel
$\mathbb{S}_\mu(x, y) = \frac{1}{4\pi\mu}\left(-\log\|x - y\|\,I_2 +
\|x - y\|^{-2} (x - y)(x - y)^T\right)$ on `EuclideanSpace ℝ (Fin 2)` (taking value $0$ on the
diagonal $x = y$). -/
def stokesletMatrix (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 * Real.pi * μ)⁻¹ •
    ((-Real.log ‖x - y‖) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (‖x - y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec (x - y).ofLp (x - y).ofLp)

/-- Definitional unfolding of `stokesletMatrix`. -/
theorem stokesletMatrix_def (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    stokesletMatrix μ x y =
      (4 * Real.pi * μ)⁻¹ •
        ((-Real.log ‖x - y‖) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (‖x - y‖ ^ (-2 : ℝ)) • Matrix.vecMulVec (x - y).ofLp (x - y).ofLp) := by
  rw [stokesletMatrix]

@[simp, grind =]
theorem stokesletMatrix_self (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletMatrix μ x x = 0 := by
  simp [stokesletMatrix_def]

/-- Matrix transpose symmetry $\mathbb{S}_\mu(x, y)^T = \mathbb{S}_\mu(x, y)$. -/
@[simp, grind =]
theorem stokesletMatrix_transpose (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    (stokesletMatrix μ x y)ᵀ = stokesletMatrix μ x y := by
  ext a b
  simp only [stokesletMatrix_def, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; ring
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]; ring

/-- Target-source reciprocity $\mathbb{S}_\mu(y, x) = \mathbb{S}_\mu(x, y)$. -/
theorem stokesletMatrix_comm (μ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    stokesletMatrix μ y x = stokesletMatrix μ x y := by
  rw [stokesletMatrix_def, stokesletMatrix_def, norm_sub_rev]
  have hvec : Matrix.vecMulVec (y - x).ofLp (y - x).ofLp =
      Matrix.vecMulVec (x - y).ofLp (x - y).ofLp := by
    ext a b; simp only [Matrix.vecMulVec_apply, PiLp.sub_apply]; ring
  rw [hvec]

/-- **Action of `stokesletMatrix` on `EuclideanSpace ℝ (Fin 2)`.** Applying the $2 \times 2$
Stokeslet matrix kernel $\mathbb{S}_\mu(x, y)$ to any point-force vector $f \in \mathbb{R}^2$
coincides with `planarStokesletVel μ f (x - y)`. -/
@[simp, grind =]
theorem stokesletMatrix_toEuclideanLin (μ : ℝ) (x y f : EuclideanSpace ℝ (Fin 2)) :
    (stokesletMatrix μ x y).toEuclideanLin f = planarStokesletVel μ f (x - y) := by
  rw [stokesletMatrix_def, planarStokesletVel_def]
  ext a
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, PiLp.smul_apply,
    PiLp.add_apply, Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp,
    Matrix.vecMulVec_mulVec, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    PiLp.inner_apply, dotProduct, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

/-- Multi-source 2D Stokeslet superposition velocity field
$u(x) = \sum_j \mathcal{U}^{\mathrm{St}}_{2, \mu}(\lambda_j)(x - y_j)$ indexed by a finite source
family $\iota$. -/
def stokesletSumVel {ι : Type*} [Fintype ι] (μ : ℝ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ j, planarStokesletVel μ (lam j) (x - y j)

/-- Definitional unfolding of `stokesletSumVel`. -/
theorem stokesletSumVel_def {ι : Type*} [Fintype ι] (μ : ℝ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumVel μ y lam x = ∑ j, planarStokesletVel μ (lam j) (x - y j) := by
  rw [stokesletSumVel]

/-- Matrix-kernel representation $u(x) = \sum_j \mathbb{S}_\mu(x, y_j) \lambda_j$ of
`stokesletSumVel`. -/
theorem stokesletSumVel_eq_sum_stokesletMatrix {ι : Type*} [Fintype ι] (μ : ℝ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumVel μ y lam x =
      ∑ j, (stokesletMatrix μ x (y j)).toEuclideanLin (lam j) := by
  simp [stokesletSumVel_def]

@[simp, grind =]
theorem stokesletSumVel_zero_lam {ι : Type*} [Fintype ι] (μ : ℝ)
    (y : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumVel μ y 0 x = 0 := by
  simp [stokesletSumVel_def]

@[simp, grind =]
theorem stokesletSumVel_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (μ : ℝ)
    (y₁ lam₁ : ι₁ → EuclideanSpace ℝ (Fin 2)) (y₂ lam₂ : ι₂ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumVel μ (Sum.elim y₁ y₂) (Sum.elim lam₁ lam₂) x =
      stokesletSumVel μ y₁ lam₁ x + stokesletSumVel μ y₂ lam₂ x := by
  simp [stokesletSumVel_def, Fintype.sum_sum_type]

/-- Multi-source 2D Stokeslet superposition pressure field
$p(x) = \sum_j \mathcal{P}^{\mathrm{St}}_2(\lambda_j)(x - y_j)$. -/
def stokesletSumPress {ι : Type*} [Fintype ι]
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j, stokesletPress 2 (lam j) (x - y j)

/-- Definitional unfolding of `stokesletSumPress`. -/
theorem stokesletSumPress_def {ι : Type*} [Fintype ι]
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumPress y lam x = ∑ j, stokesletPress 2 (lam j) (x - y j) := by
  rw [stokesletSumPress]

@[simp, grind =]
theorem stokesletSumPress_zero_lam {ι : Type*} [Fintype ι]
    (y : ι → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumPress y 0 x = 0 := by
  simp [stokesletSumPress_def]

@[simp, grind =]
theorem stokesletSumPress_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (y₁ lam₁ : ι₁ → EuclideanSpace ℝ (Fin 2)) (y₂ lam₂ : ι₂ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    stokesletSumPress (Sum.elim y₁ y₂) (Sum.elim lam₁ lam₂) x =
      stokesletSumPress y₁ lam₁ x + stokesletSumPress y₂ lam₂ x := by
  simp [stokesletSumPress_def, Fintype.sum_sum_type]

private lemma fderiv_comp_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Vec2 → F} (y₀ x : Vec2) (hg : DifferentiableAt ℝ g (x - y₀)) :
    fderiv ℝ (fun z ↦ g (z - y₀)) x = fderiv ℝ g (x - y₀) := by
  have hd : HasFDerivAt (fun z : Vec2 ↦ g (z - y₀))
      ((fderiv ℝ g (x - y₀)).comp (ContinuousLinearMap.id ℝ Vec2)) x :=
    hg.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y₀)
  exact (hd.congr_fderiv (by ext w; simp)).fderiv

/-- **Translated single-Stokeslet PDE satisfaction.** For $\mu > 0$ and any source point
$y_0 \in \mathbb{R}^2$, the translated Stokeslet pair solves the homogeneous classical Stokes
system on $\mathbb{R}^2 \setminus \{y_0\}$. -/
theorem isHomogeneousStokesOn_planarStokesletVel_sub {μ : ℝ} (hμ : 0 < μ)
    (y₀ f : EuclideanSpace ℝ (Fin 2)) :
    IsHomogeneousStokesOn ({y₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) μ
      (fun x ↦ planarStokesletVel μ f (x - y₀))
      (fun x ↦ stokesletPress 2 f (x - y₀)) := by
  have hmaps : Set.MapsTo (fun x : Vec2 ↦ x - y₀) ({y₀}ᶜ) ({0}ᶜ) := fun x hx ↦
    mem_compl_singleton_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx))
  have hu_cd : ContDiffOn ℝ ∞ (fun x ↦ planarStokesletVel μ f (x - y₀)) ({y₀}ᶜ) :=
    (contDiffOn_planarStokesletVel μ f).comp (contDiff_id.sub contDiff_const).contDiffOn hmaps
  have hp_cd : ContDiffOn ℝ ∞ (fun x ↦ stokesletPress 2 f (x - y₀)) ({y₀}ᶜ) :=
    (contDiffOn_stokesletPress 2 f).comp (contDiff_id.sub contDiff_const).contDiffOn hmaps
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨hu_cd.of_le (by simp), hp_cd.differentiableOn (by simp), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hne : x - y₀ ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx)
    have hud : DifferentiableAt ℝ (planarStokesletVel μ f) (x - y₀) :=
      ((contDiffOn_planarStokesletVel μ f).contDiffAt
        (isOpen_compl_singleton.mem_nhds hne)).differentiableAt (by simp)
    rw [pointwiseDiv_apply, fderiv_comp_sub_const y₀ x hud, ← pointwiseDiv_apply,
      pointwiseDiv_planarStokesletVel μ f hne]
  · have hne : x - y₀ ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hx)
    have hucd := (contDiffOn_planarStokesletVel μ f).contDiffAt
      (isOpen_compl_singleton.mem_nhds hne)
    have hev_fd : fderiv ℝ (fun z ↦ planarStokesletVel μ f (z - y₀)) =ᶠ[𝓝 x]
        fun z ↦ fderiv ℝ (planarStokesletVel μ f) (z - y₀) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
      have hzne : z - y₀ ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz)
      exact fderiv_comp_sub_const y₀ z (((contDiffOn_planarStokesletVel μ f).contDiffAt
        (isOpen_compl_singleton.mem_nhds hzne)).differentiableAt (by simp))
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (planarStokesletVel μ f)) (x - y₀) :=
      ((hucd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hlap : Δ (fun z ↦ planarStokesletVel μ f (z - y₀)) x =
        Δ (planarStokesletVel μ f) (x - y₀) := by
      rw [TauCeti.laplacian_eq_traceL, hev_fd.fderiv_eq,
        fderiv_comp_sub_const y₀ x hfd_diff, ← TauCeti.laplacian_eq_traceL]
    have hp_diff : DifferentiableAt ℝ (stokesletPress 2 f) (x - y₀) :=
      ((contDiffOn_stokesletPress 2 f).contDiffAt
        (isOpen_compl_singleton.mem_nhds hne)).differentiableAt (by simp)
    have hgrad : ∇ (fun z ↦ stokesletPress 2 f (z - y₀)) x =
        ∇ (stokesletPress 2 f) (x - y₀) := by
      simp only [gradient, fderiv_comp_sub_const y₀ x hp_diff]
    rw [stokesResidual_def, hlap, hgrad, ← stokesResidual_def,
      stokesResidual_planarStokesletVel hμ f hne, Pi.zero_apply]

/-- **Multi-source Stokeslet PDE satisfaction on any source-free open domain.** For $\mu > 0$ and
any open set $\Omega \subseteq \mathbb{R}^2$ avoiding all source points ($\forall j, y_j \notin
\Omega$), `(stokesletSumVel μ y lam, stokesletSumPress y lam)` solves the homogeneous classical
Stokes system on $\Omega$. -/
theorem isHomogeneousStokesOn_stokesletSum_of_isOpen {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 < μ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hy : ∀ j, y j ∉ Ω) :
    IsHomogeneousStokesOn Ω μ (stokesletSumVel μ y lam) (stokesletSumPress y lam) := by
  have hind : ∀ s : Finset ι,
      IsHomogeneousStokesOn Ω μ
        (fun x ↦ ∑ j ∈ s, planarStokesletVel μ (lam j) (x - y j))
        (fun x ↦ ∑ j ∈ s, stokesletPress 2 (lam j) (x - y j)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa using isHomogeneousStokesOn_const Ω μ 0 0
    | insert j₀ s hj₀ ih =>
        have hsub : Ω ⊆ {y j₀}ᶜ := fun x hx hxj ↦ hy j₀ (mem_singleton_iff.mp hxj ▸ hx)
        have hsingle := isHomogeneousStokesOn_iff.mp
          ((isHomogeneousStokesOn_planarStokesletVel_sub hμ (y j₀) (lam j₀)).mono hsub)
        have hsum := hsingle.add hΩ (isHomogeneousStokesOn_iff.mp ih)
        simp only [add_zero] at hsum
        have hu_eq : (fun x ↦ planarStokesletVel μ (lam j₀) (x - y j₀)) +
            (fun x ↦ ∑ j ∈ s, planarStokesletVel μ (lam j) (x - y j)) =
            (fun x ↦ ∑ j ∈ insert j₀ s, planarStokesletVel μ (lam j) (x - y j)) :=
          funext fun x ↦ by rw [Pi.add_apply, Finset.sum_insert hj₀]
        have hp_eq : (fun x ↦ stokesletPress 2 (lam j₀) (x - y j₀)) +
            (fun x ↦ ∑ j ∈ s, stokesletPress 2 (lam j) (x - y j)) =
            (fun x ↦ ∑ j ∈ insert j₀ s, stokesletPress 2 (lam j) (x - y j)) :=
          funext fun x ↦ by rw [Pi.add_apply, Finset.sum_insert hj₀]
        rw [isHomogeneousStokesOn_iff, ← hu_eq, ← hp_eq]
        exact hsum
  have h_univ := hind Finset.univ
  rwa [show (fun x ↦ ∑ j ∈ Finset.univ, planarStokesletVel μ (lam j) (x - y j)) =
      stokesletSumVel μ y lam from funext (fun x ↦ (stokesletSumVel_def μ y lam x).symm),
    show (fun x ↦ ∑ j ∈ Finset.univ, stokesletPress 2 (lam j) (x - y j)) =
      stokesletSumPress y lam from funext (fun x ↦ (stokesletSumPress_def y lam x).symm)] at h_univ

/-- **Multi-source Stokeslet PDE satisfaction away from the source range.** For $\mu > 0$,
`(stokesletSumVel μ y lam, stokesletSumPress y lam)` solves the homogeneous classical Stokes
system on $(\mathrm{range}\,y)^c$. -/
theorem isHomogeneousStokesOn_stokesletSum {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 < μ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) :
    IsHomogeneousStokesOn ((Set.range y)ᶜ) μ
      (stokesletSumVel μ y lam) (stokesletSumPress y lam) :=
  isHomogeneousStokesOn_stokesletSum_of_isOpen hμ y lam
    (Set.finite_range y).isClosed.isOpen_compl
    (fun j hmem ↦ hmem ⟨j, rfl⟩)

/-- **Multi-source Stokeslet PDE satisfaction on `fluidDomain c R`.** When all source points lie
in `particleClosureUnion c R` and $\mu > 0$, `(stokesletSumVel μ y lam, stokesletSumPress y lam)`
solves the homogeneous classical Stokes system on `fluidDomain c R`. -/
theorem isHomogeneousStokesOn_stokesletSum_fluidDomain {P : ℕ} {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ j, y j ∈ particleClosureUnion c R) :
    IsHomogeneousStokesOn (fluidDomain c R) μ
      (stokesletSumVel μ y lam) (stokesletSumPress y lam) :=
  isHomogeneousStokesOn_stokesletSum_of_isOpen hμ y lam (isOpen_fluidDomain c R)
    fun j hmem ↦ (fluidDomain_def c R ▸ hmem) (hy j)

private lemma tendsto_planarStokesletVel_sub_cocompact (μ : ℝ) (y₀ f : Vec2) :
    Tendsto (fun x : Vec2 ↦ planarStokesletVel μ f (x - y₀) - planarStokesletVel μ f x)
      (Filter.cocompact Vec2) (𝓝 0) := by
  let K : Set Vec2 := {w | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 / 2}
  let Ψ : Vec2 → Vec2 := fun w ↦ (‖w‖ ^ 2)⁻¹ • (⟪w, f⟫_ℝ • w)
  have hΨ_cont : ContinuousOn Ψ K := fun w hw ↦ by
    have hw0 : ‖w‖ ≠ 0 := by linarith [hw.1]
    exact (((continuous_norm.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hw0)).smul
      ((ContinuousAt.inner (𝕜 := ℝ) continuous_id.continuousAt continuousAt_const).smul
        continuous_id.continuousAt)).continuousWithinAt
  have hΨ_uc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_annulus (1 / 2) (3 / 2)).uniformContinuousOn_of_continuous hΨ_cont)
  have hlog_lim : Tendsto (fun x : Vec2 ↦ -Real.log ‖‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀‖)
      (Filter.cocompact Vec2) (𝓝 0) := by
    have hnorm1 : Tendsto (fun x : Vec2 ↦ ‖‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀‖)
        (Filter.cocompact Vec2) (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(tendsto_norm_cocompact_atTop (E := Vec2)).eventually_gt_atTop
        (max 1 (‖y₀‖ / ε))] with x hx
      have hx_pos : 0 < ‖x‖ := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hx)
      have hx_eps : ‖y₀‖ / ε < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx
      have hz_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      rw [Real.dist_eq, ← hz_norm]
      calc |‖‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀‖ - ‖‖x‖⁻¹ • x‖|
          ≤ ‖(‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀) - ‖x‖⁻¹ • x‖ := abs_norm_sub_norm_le _ _
        _ = ‖y₀‖ / ‖x‖ := by
            rw [sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), div_eq_inv_mul]
        _ < ε := (div_lt_iff₀ hx_pos).mpr (((div_lt_iff₀ hε).mp hx_eps).trans_eq (mul_comm _ _))
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hnorm1).neg
  have hdip_lim : Tendsto (fun x : Vec2 ↦ Ψ (‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀) - Ψ (‖x‖⁻¹ • x))
      (Filter.cocompact Vec2) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hΨ_uc ε hε
    filter_upwards [(tendsto_norm_cocompact_atTop (E := Vec2)).eventually_gt_atTop
      (max 1 (max (2 * ‖y₀‖) (‖y₀‖ / δ)))] with x hx
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hx)
    have hx_2y : 2 * ‖y₀‖ < ‖x‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx
    have hx_δ : ‖y₀‖ / δ < ‖x‖ :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
    let z := ‖x‖⁻¹ • x
    let d := ‖x‖⁻¹ • y₀
    have hz_norm : ‖z‖ = 1 := by simp [z, norm_smul, hx_pos.ne']
    have hd_norm : ‖d‖ = ‖y₀‖ / ‖x‖ := by simp [d, norm_smul, div_eq_inv_mul]
    have hd_half : ‖d‖ < 1 / 2 := by rw [hd_norm, div_lt_iff₀ hx_pos]; linarith
    have hz_K : z ∈ K := ⟨by rw [hz_norm]; norm_num, by rw [hz_norm]; norm_num⟩
    have hzd_K : z - d ∈ K := by
      have h1 := norm_sub_norm_le z d
      have h2 := norm_sub_le z d
      rw [hz_norm] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hdist : dist (z - d) z < δ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hd_norm, div_lt_iff₀ hx_pos]
      exact ((div_lt_iff₀ hδ_pos).mp hx_δ).trans_eq (mul_comm _ _)
    simpa [dist_eq_norm] using hδ (z - d) hzd_K z hz_K hdist
  have hcomb : Tendsto (fun x : Vec2 ↦ (4 * Real.pi * μ)⁻¹ •
      ((-Real.log ‖‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀‖) • f +
        (Ψ (‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀) - Ψ (‖x‖⁻¹ • x))))
      (Filter.cocompact Vec2) (𝓝 0) := by
    simpa using ((hlog_lim.smul_const f).add hdip_lim).const_smul (4 * Real.pi * μ)⁻¹
  refine hcomb.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := Vec2)).eventually_gt_atTop (‖y₀‖ + 1)]
    with x hx
  have hx_pos : 0 < ‖x‖ := by linarith [norm_nonneg y₀]
  have hxy_pos : 0 < ‖x - y₀‖ := by linarith [norm_sub_norm_le x y₀]
  have hscale_xy : ‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀ = ‖x‖⁻¹ • (x - y₀) := (smul_sub _ _ _).symm
  have hn_ratio : ‖‖x‖⁻¹ • x - ‖x‖⁻¹ • y₀‖ = ‖x - y₀‖ / ‖x‖ := by
    rw [hscale_xy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), div_eq_inv_mul]
  have hΨ_scale : ∀ {w : Vec2}, w ≠ 0 →
      Ψ (‖x‖⁻¹ • w) = (‖w‖ ^ (-2 : ℝ) * ⟪w, f⟫_ℝ) • w := fun {w} hw ↦ by
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    dsimp [Ψ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), real_inner_smul_left,
      smul_smul, smul_smul, Real.rpow_neg hw_pos.le, Real.rpow_two]
    exact congrArg (· • w) (by field_simp [hx_pos.ne', hw_pos.ne'])
  rw [planarStokesletVel_def, planarStokesletVel_def, ← smul_sub (4 * Real.pi * μ)⁻¹]
  congr 1
  rw [hn_ratio, Real.log_div hxy_pos.ne' hx_pos.ne', hscale_xy,
    hΨ_scale (norm_pos_iff.mp hxy_pos), hΨ_scale (norm_pos_iff.mp hx_pos), neg_sub, sub_smul]
  module

private lemma planarStokesletVel_sum_force {ι : Type*} [Fintype ι] (μ : ℝ)
    (lam : ι → Vec2) (x : Vec2) :
    planarStokesletVel μ (∑ j, lam j) x = ∑ j, planarStokesletVel μ (lam j) x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
      rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀, planarStokesletVel_add_force, ih]

private lemma tendsto_sum_zero_local {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j₀ s hj₀ ih =>
      simp_rw [Finset.sum_insert hj₀]
      simpa using (hf j₀ (Finset.mem_insert_self j₀ s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Far-field $o(1)$ Stokeslet expansion of `stokesletSumVel`.** For any finite source family,
$u(x) - \mathcal{U}^{\mathrm{St}}_{2, \mu}\!\left(\sum_j \lambda_j\right)(x) = o(1)$ as
$\|x\| \to \infty$ (corresponding to $F_{\mathrm{tot}} = \sum_j \lambda_j$ and $w = 0$). -/
theorem isLittleO_stokesletSumVel_sub_planarStokesletVel {ι : Type*} [Fintype ι] (μ : ℝ)
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) :
    (fun x ↦ stokesletSumVel μ y lam x - planarStokesletVel μ (∑ j, lam j) x)
      =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff]
  have hsum : Tendsto
      (fun x : Vec2 ↦ ∑ j : ι,
        (planarStokesletVel μ (lam j) (x - y j) - planarStokesletVel μ (lam j) x))
      (Filter.cocompact Vec2) (𝓝 0) :=
    tendsto_sum_zero_local Finset.univ fun j _ ↦
      tendsto_planarStokesletVel_sub_cocompact μ (y j) (lam j)
  refine hsum.congr fun x ↦ ?_
  rw [Finset.sum_sub_distrib, ← stokesletSumVel_def, ← planarStokesletVel_sum_force]

/-- **Far-field pressure decay of `stokesletSumPress`.** As $\|x\| \to \infty$,
`stokesletSumPress y lam x` tends to $0$. -/
theorem tendsto_stokesletSumPress_cocompact {ι : Type*} [Fintype ι]
    (y lam : ι → EuclideanSpace ℝ (Fin 2)) :
    Tendsto (stokesletSumPress y lam) (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  have hsingle : ∀ j : ι, Tendsto (fun x : Vec2 ↦ stokesletPress 2 (lam j) (x - y j))
      (Filter.cocompact Vec2) (𝓝 0) := fun j ↦ by
    have hshift : Tendsto (fun x : Vec2 ↦ x - y j) (Filter.cocompact Vec2)
        (Filter.cocompact Vec2) := by
      conv_rhs => rw [← Metric.cobounded_eq_cocompact]
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun x ↦ ?_)
        ((tendsto_norm_cocompact_atTop (E := Vec2)).atTop_add (tendsto_const_nhds (x := -‖y j‖)))
      change ‖x‖ + -‖y j‖ ≤ ‖x - y j‖
      linarith [norm_sub_norm_le x (y j)]
    exact (tendsto_stokesletPress_cocompact (by decide : 2 ≤ 2) (lam j)).comp hshift
  exact (tendsto_sum_zero_local Finset.univ fun j _ ↦ hsingle j).congr fun x ↦
    (stokesletSumPress_def y lam x).symm

end StokesletMatrixAndSuperposition

/-! ### Exact 2D Stokeslet stresslet and circular Stokes Gauss's law -/

section StokesGaussLaw

/-- **Exact 2D Stokeslet stresslet formula.** For $\mu > 0$, $z \in \mathbb{R}^2 \setminus \{0\}$,
and any $f, v \in \mathbb{R}^2$, the Newtonian Cauchy stress of the planar Stokeslet evaluates to
the rank-one radial stresslet
$\mathcal{T}_\mu(\mathcal{U}^{\mathrm{St}}_{2, \mu}(f), \mathcal{P}^{\mathrm{St}}_2(f))(z)(v) =
-\frac{\langle z, f \rangle \langle z, v \rangle}{\pi \|z\|^4} z$. -/
theorem cauchyStress_planarStokesletVel {μ : ℝ} (hμ : 0 < μ)
    (f : EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    cauchyStress μ (planarStokesletVel μ f) (stokesletPress 2 f) z v =
      -((Real.pi⁻¹ * ‖z‖ ^ (-4 : ℝ) * ⟪z, f⟫_ℝ * ⟪z, v⟫_ℝ) • z) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : HasFDerivAt (fun y : Vec2 ↦ (-Real.log ‖y‖) • f)
      (((-(‖z‖ ^ 2)⁻¹) • innerSL ℝ z).smulRight f) z := by
    refine (TauCeti.hasFDerivAt_log_norm_of_ne hz).neg.smul_const f |>.congr_fderiv ?_
    ext w; simp
  have h2 : HasFDerivAt (fun y : Vec2 ↦ (‖y‖ ^ (-2 : ℝ) * ⟪y, f⟫_ℝ) • y)
      ((‖z‖ ^ (-2 : ℝ) * ⟪z, f⟫_ℝ) • ContinuousLinearMap.id ℝ Vec2 +
        (((-2 : ℝ) * ‖z‖ ^ ((-2 : ℝ) - 2) * ⟪z, f⟫_ℝ) • innerSL ℝ z +
          ‖z‖ ^ (-2 : ℝ) • innerSL ℝ f).smulRight z) z :=
    (hasFDerivAt_dipole (-2 : ℝ) f hz).smul (hasFDerivAt_id z)
      |>.congr_fderiv (by ext w; simp [add_comm])
  have hfd : fderiv ℝ (planarStokesletVel μ f) z =
      (4 * Real.pi * μ)⁻¹ • (((-(‖z‖ ^ 2)⁻¹) • innerSL ℝ z).smulRight f +
        ((‖z‖ ^ (-2 : ℝ) * ⟪z, f⟫_ℝ) • ContinuousLinearMap.id ℝ Vec2 +
          (((-2 : ℝ) * ‖z‖ ^ ((-2 : ℝ) - 2) * ⟪z, f⟫_ℝ) • innerSL ℝ z +
            ‖z‖ ^ (-2 : ℝ) • innerSL ℝ f).smulRight z)) := by
    rw [funext (planarStokesletVel_def μ f)]
    exact ((h1.add h2).const_smul (4 * Real.pi * μ)⁻¹).fderiv
  have hp2 : ‖z‖ ^ (-2 : ℝ) = (‖z‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hz_pos.le, Real.rpow_two]
  have hp4 : ‖z‖ ^ ((-2 : ℝ) - 2) = (‖z‖ ^ 4)⁻¹ := by
    rw [show (-2 : ℝ) - 2 = -4 by norm_num, Real.rpow_neg hz_pos.le, Real.rpow_ofNat]
  have hp4' : ‖z‖ ^ (-4 : ℝ) = (‖z‖ ^ 4)⁻¹ := by
    rw [Real.rpow_neg hz_pos.le, Real.rpow_ofNat]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [cauchyStress_apply, stokesletPress_def, unitSphereArea_two, hfd]
  simp only [Nat.cast_ofNat, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_add_left, inner_add_right,
    inner_neg_left, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, smul_eq_mul, hp2, hp4, hp4']
  rw [real_inner_comm f v, real_inner_comm v z]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hμ.ne', hpi, hz_pos.ne']
  ring

/-- Pointwise vanishing of the tangential Stokeslet traction
$\mathcal{T}_\mu(\mathcal{U}^{\mathrm{St}}_{2, \mu}(f), \mathcal{P}^{\mathrm{St}}_2(f))(z)(z^\perp)
= 0$. -/
@[grind =]
theorem cauchyStress_planarStokesletVel_planarPerp {μ : ℝ} (hμ : 0 < μ)
    (f z : EuclideanSpace ℝ (Fin 2)) :
    cauchyStress μ (planarStokesletVel μ f) (stokesletPress 2 f) z (planarPerp z) = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [cauchyStress_planarStokesletVel hμ f hz (planarPerp z), inner_self_planarPerp, mul_zero,
      zero_smul, neg_zero]

private lemma cauchyStress_planarStokesletVel_sub_eq (μ : ℝ) (y₀ f : Vec2)
    {x : Vec2} (hx : x ≠ y₀) (v : Vec2) :
    cauchyStress μ (fun z ↦ planarStokesletVel μ f (z - y₀))
      (fun z ↦ stokesletPress 2 f (z - y₀)) x v =
      cauchyStress μ (planarStokesletVel μ f) (stokesletPress 2 f) (x - y₀) v := by
  have hne : x - y₀ ≠ 0 := sub_ne_zero.mpr hx
  have hud : DifferentiableAt ℝ (planarStokesletVel μ f) (x - y₀) :=
    ((contDiffOn_planarStokesletVel μ f).contDiffAt
      (isOpen_compl_singleton.mem_nhds hne)).differentiableAt (by simp)
  rw [cauchyStress_apply, cauchyStress_apply, fderiv_comp_sub_const y₀ x hud]

private def stressletField (f e z : Vec2) : Vec2 :=
  -((Real.pi⁻¹ * ‖z‖ ^ (-4 : ℝ) * ⟪z, f⟫_ℝ * ⟪z, e⟫_ℝ) • z)

private lemma contDiffOn_stressletField (f e : Vec2) :
    ContDiffOn ℝ ∞ (stressletField f e) ({0}ᶜ) := fun z hz ↦ by
  have hz0 : z ≠ 0 := mem_compl_singleton_iff.mp hz
  have hn := (contDiffAt_norm (n := ∞) ℝ hz0).rpow_const_of_ne
    (norm_ne_zero_iff.mpr hz0) (p := -4)
  exact (((((contDiffAt_const.mul hn).mul (contDiffAt_id.inner ℝ contDiffAt_const)).mul
    (contDiffAt_id.inner ℝ contDiffAt_const)).smul contDiffAt_id).neg).contDiffWithinAt

private lemma norm_stressletField_le (f e : Vec2) {z : Vec2} (hz : 0 < ‖z‖) :
    ‖stressletField f e z‖ ≤ (Real.pi⁻¹ * ‖f‖ * ‖e‖) / ‖z‖ := by
  dsimp [stressletField]
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr Real.pi_pos), abs_of_pos (Real.rpow_pos_of_pos hz (-4 : ℝ)),
    Real.rpow_neg hz.le, Real.rpow_ofNat]
  calc Real.pi⁻¹ * (‖z‖ ^ 4)⁻¹ * |⟪z, f⟫_ℝ| * |⟪z, e⟫_ℝ| * ‖z‖
      ≤ Real.pi⁻¹ * (‖z‖ ^ 4)⁻¹ * (‖z‖ * ‖f‖) * (‖z‖ * ‖e‖) * ‖z‖ := by
        gcongr <;> exact abs_real_inner_le_norm _ _
    _ = (Real.pi⁻¹ * ‖f‖ * ‖e‖) / ‖z‖ := by field_simp [hz.ne']

private lemma pointwiseDiv_stressletField_eq_zero (f e : Vec2) {z : Vec2} (hz : z ≠ 0) :
    pointwiseDiv (stressletField f e) z = 0 := by
  let ψ : Vec2 → ℝ := fun w ↦ -(Real.pi⁻¹ * ‖w‖ ^ (-4 : ℝ) * ⟪w, f⟫_ℝ * ⟪w, e⟫_ℝ)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hψ_diff : DifferentiableAt ℝ ψ z := by
    have hn := (contDiffAt_norm (n := ∞) ℝ hz).rpow_const_of_ne hz_pos.ne' (p := -4)
    exact (((((contDiffAt_const.mul hn).mul (contDiffAt_id.inner ℝ contDiffAt_const)).mul
      (contDiffAt_id.inner ℝ contDiffAt_const)).neg).differentiableAt (by simp))
  have hd1 : HasDerivAt (fun t : ℝ ↦ ψ (t • z)) (fderiv ℝ ψ z z) 1 := by
    have hpt : HasDerivAt (fun t : ℝ ↦ t • z) z 1 := by
      simpa [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const z
    have hψ_diff1 : DifferentiableAt ℝ ψ ((1 : ℝ) • z) := by simpa using hψ_diff
    exact ((hψ_diff1.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hpt).congr_of_eventuallyEq
      (f := fun t ↦ ψ (t • z)) (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [one_smul])
  have hev : (fun t : ℝ ↦ ψ (t • z)) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ (t ^ 2)⁻¹ * ψ z := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t (ht : 0 < t)
    dsimp [ψ]
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le hz_pos.le, Real.rpow_neg ht.le,
      Real.rpow_ofNat, real_inner_smul_left, real_inner_smul_left]
    field_simp [ht.ne']
  have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹ * ψ z) (-2 * ψ z) 1 :=
    (((hasDerivAt_pow 2 (1 : ℝ)).inv (pow_ne_zero 2 one_ne_zero)).mul_const (ψ z)).congr_deriv
      (by ring)
  have heuler : fderiv ℝ ψ z z = -2 * ψ z := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have hfun : stressletField f e = fun w ↦ ψ w • w := funext fun _ ↦ by simp [stressletField, ψ]
  have hid_div : pointwiseDiv (fun w : Vec2 ↦ w) z = 2 := by
    rw [show (fun w : Vec2 ↦ w) = id from rfl, pointwiseDiv_id, finrank_euclideanSpace_fin,
      Nat.cast_ofNat]
  rw [hfun, pointwiseDiv_smul hψ_diff differentiableAt_fun_id, inner_gradient_left, heuler,
    hid_div]
  ring

private lemma hasDerivAt_polarVec_local (θ : ℝ) :
    HasDerivAt planarPolarVec (planarPolarPerp θ) θ := by
  rw [show planarPolarVec = fun t ↦
      Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1 from
      funext planarPolarVec_def, planarPolarPerp_def]
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

private lemma trace_zero_polar_identity {A : Vec2 →L[ℝ] Vec2}
    (htr : LinearMap.trace ℝ Vec2 A.toLinearMap = 0) (v : Vec2) (θ : ℝ) :
    -⟪A v, planarPolarVec θ⟫_ℝ = ⟪A (planarPolarPerp θ), planarPerp v⟫_ℝ := by
  let e0 : Vec2 := EuclideanSpace.single 0 1
  let e1 : Vec2 := EuclideanSpace.single 1 1
  rw [LinearMap.trace_eq_sum_inner A.toLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ),
    Fin.sum_univ_two] at htr
  simp only [EuclideanSpace.basisFun_apply] at htr
  change ⟪e0, A e0⟫_ℝ + ⟪e1, A e1⟫_ℝ = 0 at htr
  let v0 : ℝ := v 0
  let v1 : ℝ := v 1
  have hv : v = v0 • e0 + v1 • e1 := by ext i; fin_cases i <;> simp [v0, v1, e0, e1]
  have hpv : planarPerp v = (-v1) • e0 + v0 • e1 := by
    ext i; fin_cases i <;> simp [v0, v1, e0, e1]
  rw [planarPolarVec_def, planarPolarPerp_def]
  change -⟪A v, Real.cos θ • e0 + Real.sin θ • e1⟫_ℝ =
    ⟪A ((-Real.sin θ) • e0 + Real.cos θ • e1), planarPerp v⟫_ℝ
  rw [hpv, hv]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm (A e0) e0, real_inner_comm (A e1) e1] at htr
  linear_combination -(v0 * Real.cos θ + v1 * Real.sin θ) * htr

private lemma circle_pt_ne_source {R₀ : ℝ} (hR₀ : 0 < R₀) {c₀ y₀ : Vec2}
    (hy₀ : ‖y₀ - c₀‖ ≠ R₀) (θ : ℝ) :
    c₀ + R₀ • planarPolarVec θ ≠ y₀ := fun heq ↦ by
  have hn : ‖c₀ + R₀ • planarPolarVec θ - c₀‖ = R₀ := by
    rw [add_sub_cancel_left, norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hR₀.le]
  rw [heq] at hn
  exact hy₀ hn

private lemma intervalIntegrable_cauchyStress_planarStokesletVel {μ R₀ : ℝ}
    (hμ : 0 < μ) (hR₀ : 0 < R₀) {c₀ y₀ : Vec2} (f : Vec2) (hy₀ : ‖y₀ - c₀‖ ≠ R₀) :
    IntervalIntegrable
      (fun θ : ℝ ↦ R₀ • cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
        (fun x ↦ stokesletPress 2 f (x - y₀)) (c₀ + R₀ • planarPolarVec θ) (planarPolarVec θ))
      volume 0 (2 * Real.pi) := by
  let w₀ := y₀ - c₀
  have hcont : Continuous (fun θ : ℝ ↦
      R₀ • -((Real.pi⁻¹ * ‖R₀ • planarPolarVec θ - w₀‖ ^ (-4 : ℝ) *
        ⟪R₀ • planarPolarVec θ - w₀, f⟫_ℝ *
        ⟪R₀ • planarPolarVec θ - w₀, planarPolarVec θ⟫_ℝ) • (R₀ • planarPolarVec θ - w₀))) := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    have hc1 : ContinuousAt (fun t : ℝ ↦ R₀ • planarPolarVec t - w₀) θ :=
      ((continuous_planarPolarVec.const_smul R₀).sub continuous_const).continuousAt
    have hne_θ : R₀ • planarPolarVec θ - w₀ ≠ 0 := by
      have hsub : c₀ + R₀ • planarPolarVec θ - y₀ = R₀ • planarPolarVec θ - w₀ := by
        dsimp [w₀]; abel
      rw [← hsub]; exact sub_ne_zero.mpr (circle_pt_ne_source hR₀ hy₀ θ)
    have hn_at := ContinuousAt.rpow_const hc1.norm (Or.inl (norm_ne_zero_iff.mpr hne_θ)) (p := -4)
    exact (((((continuousAt_const.mul hn_at).mul
      (ContinuousAt.inner (𝕜 := ℝ) hc1 continuousAt_const)).mul
      (ContinuousAt.inner (𝕜 := ℝ) hc1 continuous_planarPolarVec.continuousAt)).smul hc1
      ).neg).const_smul R₀
  refine (hcont.intervalIntegrable _ _).congr fun θ _ ↦ ?_
  have hsub : c₀ + R₀ • planarPolarVec θ - y₀ = R₀ • planarPolarVec θ - w₀ := by dsimp [w₀]; abel
  have hne_w : R₀ • planarPolarVec θ - w₀ ≠ 0 := by
    rw [← hsub]; exact sub_ne_zero.mpr (circle_pt_ne_source hR₀ hy₀ θ)
  rw [cauchyStress_planarStokesletVel_sub_eq μ y₀ f (circle_pt_ne_source hR₀ hy₀ θ), hsub,
    cauchyStress_planarStokesletVel hμ f hne_w]

private lemma stresslet_flux_segment_eq {R₀ : ℝ} (hR₀ : 0 < R₀) (f e y₀ v : Vec2)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖y₀ + t • v‖ ≠ R₀) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - (y₀ + v)), planarPolarVec θ⟫_ℝ) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - y₀), planarPolarVec θ⟫_ℝ := by
  let z : ℝ × ℝ → Vec2 := fun q ↦ R₀ • planarPolarVec q.2 - (y₀ + q.1 • v)
  let K : ℝ × ℝ → ℝ := fun q ↦
    -R₀ * ⟪fderiv ℝ (stressletField f e) (z q) v, planarPolarVec q.2⟫_ℝ
  have hz_ne : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → z q ≠ 0 := fun q hq h0 ↦ by
    have hn := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hR₀.le] at hn
    exact hseg q.1 hq hn.symm
  have hZ_cd := contDiffOn_stressletField f e
  have hz_cont : Continuous z :=
    ((continuous_planarPolarVec.comp continuous_snd).const_smul R₀).sub
      (continuous_const.add (continuous_fst.smul continuous_const))
  have hK_at : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → ContinuousAt K q := fun q hq ↦ by
    have hdZ_at : ContinuousAt (fderiv ℝ (stressletField f e)) (z q) :=
      ((hZ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen
        isOpen_compl_singleton le_rfl).continuousAt
        (isOpen_compl_singleton.mem_nhds (hz_ne q hq))
    exact continuousAt_const.mul (ContinuousAt.inner (𝕜 := ℝ)
      ((ContinuousAt.comp hdZ_at hz_cont.continuousAt).clm_apply continuousAt_const)
      (continuous_planarPolarVec.comp continuous_snd).continuousAt)
  have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hjoint_int : IntegrableOn K
      (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) (2 * Real.pi)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, uIoc_of_le zero_le_one, uIoc_of_le hpi_le]
    have hK_cont : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      fun q hq ↦ (hK_at q hq.1).continuousWithinAt
    exact (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := intervalIntegral_intervalIntegral_swap (F := Function.curry K) hjoint_int
  have hslice_zero : ∀ t ∈ Icc (0 : ℝ) 1, ∫ θ in (0 : ℝ)..(2 * Real.pi), K (t, θ) = 0 := by
    intro t ht
    have hK_eq : ∀ θ : ℝ, K (t, θ) =
        R₀ * ⟪fderiv ℝ (stressletField f e) (z (t, θ)) (planarPolarPerp θ),
          planarPerp v⟫_ℝ := fun θ ↦ by
      have hdiv := pointwiseDiv_stressletField_eq_zero f e (hz_ne (t, θ) ht)
      have hid := trace_zero_polar_identity hdiv v θ
      dsimp [K]; linear_combination R₀ * hid
    let G : ℝ → ℝ := fun φ ↦ ⟪stressletField f e (z (t, φ)), planarPerp v⟫_ℝ
    have hG_cont : Continuous G :=
      Continuous.inner (𝕜 := ℝ)
        (hZ_cd.continuousOn.comp_continuous
          (hz_cont.comp (continuous_const.prodMk continuous_id)) fun φ ↦ hz_ne (t, φ) ht)
        continuous_const
    have hG_deriv : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt G (K (t, θ)) θ := fun θ _ ↦ by
      have hZd : DifferentiableAt ℝ (stressletField f e) (z (t, θ)) :=
        (hZ_cd.contDiffAt (isOpen_compl_singleton.mem_nhds (hz_ne (t, θ) ht))).differentiableAt
          (by simp)
      have hzd : HasDerivAt (fun φ ↦ z (t, φ)) (R₀ • planarPolarPerp θ) θ :=
        (((hasDerivAt_polarVec_local θ).const_smul R₀).sub_const (y₀ + t • v)
          ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact (((hZd.hasFDerivAt.comp_hasDerivAt θ hzd).inner ℝ
        (hasDerivAt_const θ (planarPerp v))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
          simp only [Function.comp_apply, map_smul, real_inner_smul_left, inner_zero_right,
            zero_add]
          exact (hK_eq θ).symm)
    have hK_θ_cont : Continuous (fun θ ↦ K (t, θ)) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        ContinuousAt.comp (f := fun φ : ℝ ↦ (t, φ)) (hK_at (t, θ) ht)
          (continuous_const.prodMk continuous_id).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi_le hG_cont.continuousOn
      hG_deriv (hK_θ_cont.intervalIntegrable _ _)]
    have hpv : planarPolarVec (2 * Real.pi) = planarPolarVec 0 := by ext i; fin_cases i <;> simp
    simp [G, z, hpv]
  have ht_ftc : ∀ θ : ℝ, ∫ t in (0 : ℝ)..1, K (t, θ) =
      R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - (y₀ + v)), planarPolarVec θ⟫_ℝ -
        R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - y₀), planarPolarVec θ⟫_ℝ := fun θ ↦ by
    let H : ℝ → ℝ := fun t ↦ R₀ * ⟪stressletField f e (z (t, θ)), planarPolarVec θ⟫_ℝ
    have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul (ContinuousOn.inner (𝕜 := ℝ)
        (hZ_cd.continuousOn.comp
          (hz_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun t ht ↦ hz_ne (t, θ) ht) continuousOn_const)
    have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H (K (t, θ)) t := fun t ht ↦ by
      have hZd : DifferentiableAt ℝ (stressletField f e) (z (t, θ)) :=
        (hZ_cd.contDiffAt (isOpen_compl_singleton.mem_nhds
          (hz_ne (t, θ) (Ioo_subset_Icc_self ht)))).differentiableAt (by simp)
      have h1 : HasDerivAt (fun s : ℝ ↦ y₀ + s • v) (0 + (1 : ℝ) • v) t :=
        (hasDerivAt_const t y₀).add ((hasDerivAt_id' t).smul_const v)
      have hzd : HasDerivAt (fun s ↦ z (s, θ)) (-v) t :=
        (((hasDerivAt_const t (R₀ • planarPolarVec θ)).sub h1).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
      have hraw := ((hZd.hasFDerivAt.comp_hasDerivAt t hzd).inner ℝ
        (hasDerivAt_const t (planarPolarVec θ))).const_mul R₀
      have hev_H : H =ᶠ[𝓝 t] _ := Eventually.of_forall fun _ ↦ rfl
      exact (hraw.congr_of_eventuallyEq hev_H).congr_deriv (by
        dsimp [K]
        simp only [map_neg, inner_neg_left, inner_zero_right, zero_add]
        ring)
    have hKt_cont : ContinuousOn (fun t ↦ K (t, θ)) (Icc (0 : ℝ) 1) := fun t ht ↦
      (ContinuousAt.comp (f := fun s : ℝ ↦ (s, θ)) (hK_at (t, θ) ht)
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    simpa [H, z] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hH_cont
      hH_deriv (hKt_cont.intervalIntegrable_of_Icc zero_le_one)
  have hint_end : ∀ t ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun θ ↦ R₀ * ⟪stressletField f e (z (t, θ)), planarPolarVec θ⟫_ℝ)
        volume 0 (2 * Real.pi) := fun t ht ↦
    (continuous_const.mul (Continuous.inner (𝕜 := ℝ)
      (hZ_cd.continuousOn.comp_continuous
        (hz_cont.comp (continuous_const.prodMk continuous_id)) fun θ ↦ hz_ne (t, θ) ht)
      continuous_planarPolarVec)).intervalIntegrable _ _
  have hlhs_zero : ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), K (t, θ) = 0 := by
    rw [intervalIntegral.integral_congr
      fun t ht ↦ hslice_zero t (uIcc_of_le (zero_le_one' ℝ) ▸ ht), intervalIntegral.integral_zero]
  change (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), K (t, θ)) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, K (t, θ) at hswap
  have hint1 : IntervalIntegrable
      (fun θ ↦ R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - (y₀ + v)), planarPolarVec θ⟫_ℝ)
      volume 0 (2 * Real.pi) := by
    simpa [z] using hint_end 1 ⟨zero_le_one, le_rfl⟩
  have hint0 : IntervalIntegrable
      (fun θ ↦ R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - y₀), planarPolarVec θ⟫_ℝ)
      volume 0 (2 * Real.pi) := by
    simpa [z] using hint_end 0 ⟨le_rfl, zero_le_one⟩
  rw [hlhs_zero, intervalIntegral.integral_congr fun θ _ ↦ ht_ftc θ,
    intervalIntegral.integral_sub hint1 hint0] at hswap
  exact sub_eq_zero.mp hswap.symm

/-- **Exact 2D Stokes Gauss's law for an interior Stokeslet (force).** For $\mu > 0$, $R_0 > 0$,
and any source point $y_0 \in \mathbb{R}^2$ strictly inside the disk $\|y_0 - c_0\| < R_0$, the
circular boundary integral of the outward Cauchy traction equals $-f$. -/
theorem integral_cauchyStress_planarStokesletVel_of_norm_lt {μ R₀ : ℝ}
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (c₀ y₀ f : EuclideanSpace ℝ (Fin 2))
    (hy₀ : ‖y₀ - c₀‖ < R₀) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      R₀ • cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
        (fun x ↦ stokesletPress 2 f (x - y₀)) (c₀ + R₀ • planarPolarVec θ) (planarPolarVec θ)) =
      -f := by
  let w₀ : Vec2 := y₀ - c₀
  have hint_main := intervalIntegrable_cauchyStress_planarStokesletVel hμ hR₀ f hy₀.ne
  refine ext_inner_right ℝ fun e ↦ ?_
  have hcomm := (innerSL ℝ e).intervalIntegral_comp_comm hint_main
  rw [real_inner_comm, ← innerSL_apply_apply ℝ, ← hcomm]
  have hintegrand : ∀ θ : ℝ,
      innerSL ℝ e (R₀ • cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
        (fun x ↦ stokesletPress 2 f (x - y₀)) (c₀ + R₀ • planarPolarVec θ) (planarPolarVec θ)) =
        R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - w₀), planarPolarVec θ⟫_ℝ := fun θ ↦ by
    have hpt_ne := circle_pt_ne_source hR₀ hy₀.ne θ
    have hsub_eq : c₀ + R₀ • planarPolarVec θ - y₀ = R₀ • planarPolarVec θ - w₀ := by
      dsimp [w₀]; abel
    have hne_w : R₀ • planarPolarVec θ - w₀ ≠ 0 := by
      rw [← hsub_eq]; exact sub_ne_zero.mpr hpt_ne
    rw [innerSL_apply_apply, real_inner_smul_right,
      cauchyStress_planarStokesletVel_sub_eq μ y₀ f hpt_ne, ← inner_cauchyStress_eq,
      hsub_eq, cauchyStress_planarStokesletVel hμ f hne_w e]
    simp [stressletField]
  simp_rw [hintegrand]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖(0 : Vec2) + t • w₀‖ ≠ R₀ := fun t ht heq ↦ by
    rw [zero_add, norm_smul, Real.norm_of_nonneg ht.1] at heq
    nlinarith [ht.2, hy₀, norm_nonneg w₀]
  have hshift := stresslet_flux_segment_eq hR₀ f e 0 w₀ hseg
  rw [zero_add] at hshift
  rw [hshift]
  have hpt0 : ∀ θ : ℝ,
      R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - 0), planarPolarVec θ⟫_ℝ =
        (-Real.pi⁻¹) * innerSL ℝ e (⟪planarPolarVec θ, f⟫_ℝ • planarPolarVec θ) := fun θ ↦ by
    dsimp [stressletField]
    rw [sub_zero, norm_smul, norm_planarPolarVec, mul_one, Real.norm_of_nonneg hR₀.le,
      Real.rpow_neg hR₀.le, Real.rpow_ofNat, inner_neg_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_planarPolarVec, one_pow, real_inner_smul_right, real_inner_comm e]
    field_simp [hR₀.ne']
  simp_rw [hpt0]
  have hint_sc : IntervalIntegrable
      (fun θ : ℝ ↦ ⟪planarPolarVec θ, f⟫_ℝ • planarPolarVec θ) volume 0 (2 * Real.pi) :=
    ((Continuous.inner (𝕜 := ℝ) continuous_planarPolarVec continuous_const).smul
      continuous_planarPolarVec).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, (innerSL ℝ e).intervalIntegral_comp_comm hint_sc,
    integral_zero_two_pi_inner_planarPolarVec_smul, innerSL_apply_apply, real_inner_smul_right,
    inner_neg_left, real_inner_comm f e]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- **Exact 2D Stokes Gauss's law for an exterior Stokeslet (force).** For $\mu > 0$, $R_0 > 0$,
and any source point $y_0 \in \mathbb{R}^2$ strictly outside the closed disk
($R_0 < \|y_0 - c_0\|$), the circular boundary integral of the outward Cauchy traction vanishes. -/
theorem integral_cauchyStress_planarStokesletVel_of_lt_norm {μ R₀ : ℝ}
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (c₀ y₀ f : EuclideanSpace ℝ (Fin 2))
    (hy₀ : R₀ < ‖y₀ - c₀‖) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      R₀ • cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
        (fun x ↦ stokesletPress 2 f (x - y₀)) (c₀ + R₀ • planarPolarVec θ) (planarPolarVec θ)) =
      0 := by
  let w₀ : Vec2 := y₀ - c₀
  have hw₀_pos : 0 < ‖w₀‖ := hR₀.trans hy₀
  have hint_main := intervalIntegrable_cauchyStress_planarStokesletVel hμ hR₀ f hy₀.ne'
  refine ext_inner_right ℝ fun e ↦ ?_
  rw [inner_zero_left]
  have hcomm := (innerSL ℝ e).intervalIntegral_comp_comm hint_main
  rw [real_inner_comm, ← innerSL_apply_apply ℝ, ← hcomm]
  have hintegrand : ∀ θ : ℝ,
      innerSL ℝ e (R₀ • cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
        (fun x ↦ stokesletPress 2 f (x - y₀)) (c₀ + R₀ • planarPolarVec θ) (planarPolarVec θ)) =
        R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - w₀), planarPolarVec θ⟫_ℝ := fun θ ↦ by
    have hpt_ne := circle_pt_ne_source hR₀ hy₀.ne' θ
    have hsub_eq : c₀ + R₀ • planarPolarVec θ - y₀ = R₀ • planarPolarVec θ - w₀ := by
      dsimp [w₀]; abel
    have hne_w : R₀ • planarPolarVec θ - w₀ ≠ 0 := by
      rw [← hsub_eq]; exact sub_ne_zero.mpr hpt_ne
    rw [innerSL_apply_apply, real_inner_smul_right,
      cauchyStress_planarStokesletVel_sub_eq μ y₀ f hpt_ne, ← inner_cauchyStress_eq,
      hsub_eq, cauchyStress_planarStokesletVel hμ f hne_w e]
    simp [stressletField]
  simp_rw [hintegrand]
  let Φ : ℝ → ℝ := fun s ↦
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - s • w₀), planarPolarVec θ⟫_ℝ
  have hΦ_const : ∀ s ≥ 1, Φ s = Φ 1 := fun s hs ↦ by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖w₀ + t • ((s - 1) • w₀)‖ ≠ R₀ := fun t ht heq ↦ by
      have hcomb : w₀ + t • ((s - 1) • w₀) = (1 + t * (s - 1)) • w₀ := by module
      have hcoef : 1 ≤ 1 + t * (s - 1) := by nlinarith [ht.1, hs]
      rw [hcomb, norm_smul, Real.norm_of_nonneg (by linarith)] at heq
      nlinarith [hy₀]
    have heq := stresslet_flux_segment_eq hR₀ f e w₀ ((s - 1) • w₀) hseg
    have h1 : w₀ + (s - 1) • w₀ = s • w₀ := by module
    simpa [Φ, h1, one_smul] using heq
  have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
    let C_num : ℝ := 2 * Real.pi * R₀ * (Real.pi⁻¹ * ‖f‖ * ‖e‖)
    have hden_top : Tendsto (fun s : ℝ ↦ s * ‖w₀‖ - R₀) atTop atTop :=
      (tendsto_id.atTop_mul_const hw₀_pos).atTop_add (tendsto_const_nhds (x := -R₀))
    have hmaj : Tendsto (fun s : ℝ ↦ C_num * (s * ‖w₀‖ - R₀)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hden_top).const_mul C_num
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hgap : 0 < s * ‖w₀‖ - R₀ := by nlinarith [hy₀]
    have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hne_s : ∀ θ : ℝ, 0 < ‖R₀ • planarPolarVec θ - s • w₀‖ := fun θ ↦ by
      have hle := norm_sub_norm_le (s • w₀) (R₀ • planarPolarVec θ)
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs), norm_smul,
        norm_planarPolarVec, mul_one, Real.norm_of_nonneg hR₀.le] at hle
      linarith
    have hint_s : IntervalIntegrable
        (fun θ ↦ R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - s • w₀), planarPolarVec θ⟫_ℝ)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Continuous.inner (𝕜 := ℝ)
        (((contDiffOn_stressletField f e).continuousOn).comp_continuous
          ((continuous_planarPolarVec.const_smul R₀).sub continuous_const)
          fun θ hx0 ↦ by
            have hx0' : R₀ • planarPolarVec θ - s • w₀ = 0 := mem_singleton_iff.mp hx0
            exact (hne_s θ).ne' (by rw [hx0', norm_zero]))
        continuous_planarPolarVec)).intervalIntegrable _ _
    have hpt_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        |R₀ * ⟪stressletField f e (R₀ • planarPolarVec θ - s • w₀), planarPolarVec θ⟫_ℝ| ≤
          R₀ * ((Real.pi⁻¹ * ‖f‖ * ‖e‖) / (s * ‖w₀‖ - R₀)) := fun θ _ ↦ by
      have hgap_θ : s * ‖w₀‖ - R₀ ≤ ‖R₀ • planarPolarVec θ - s • w₀‖ := by
        have hle := norm_sub_norm_le (s • w₀) (R₀ • planarPolarVec θ)
        rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs), norm_smul,
          norm_planarPolarVec, mul_one, Real.norm_of_nonneg hR₀.le] at hle
        linarith
      rw [abs_mul, abs_of_pos hR₀]
      refine mul_le_mul_of_nonneg_left ?_ hR₀.le
      calc |⟪stressletField f e (R₀ • planarPolarVec θ - s • w₀), planarPolarVec θ⟫_ℝ|
          ≤ ‖stressletField f e (R₀ • planarPolarVec θ - s • w₀)‖ * ‖planarPolarVec θ‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ((Real.pi⁻¹ * ‖f‖ * ‖e‖) / ‖R₀ • planarPolarVec θ - s • w₀‖) * 1 := by
            rw [norm_planarPolarVec]; gcongr; exact norm_stressletField_le f e (hne_s θ)
        _ ≤ (Real.pi⁻¹ * ‖f‖ * ‖e‖) / (s * ‖w₀‖ - R₀) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by positivity) hgap hgap_θ
    rw [Real.norm_eq_abs]
    exact (intervalIntegral.abs_integral_le_integral_abs hpi_le).trans
      ((intervalIntegral.integral_mono_on hpi_le hint_s.abs intervalIntegrable_const hpt_le
        ).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [C_num]; ring))
  have hconst : Tendsto (fun _ : ℝ ↦ Φ 1) atTop (𝓝 0) :=
    hΦ_lim.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs using hΦ_const s hs)
  simpa [Φ, one_smul] using tendsto_nhds_unique tendsto_const_nhds hconst

private lemma torque_integrand_eq_inner_force {μ : ℝ} (hμ : 0 < μ) (R₀ : ℝ)
    (c₀ y₀ f : Vec2) {θ : ℝ} (hne : c₀ + R₀ • planarPolarVec θ ≠ y₀) :
    R₀ * ⟪planarPerp (R₀ • planarPolarVec θ),
        cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
          (fun x ↦ stokesletPress 2 f (x - y₀)) (c₀ + R₀ • planarPolarVec θ)
          (planarPolarVec θ)⟫_ℝ =
      innerSL ℝ (planarPerp (y₀ - c₀))
        (R₀ • cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
          (fun x ↦ stokesletPress 2 f (x - y₀)) (c₀ + R₀ • planarPolarVec θ)
          (planarPolarVec θ)) := by
  have hdecomp : planarPerp (R₀ • planarPolarVec θ) =
      planarPerp ((c₀ + R₀ • planarPolarVec θ) - y₀) + planarPerp (y₀ - c₀) := by
    rw [← planarPerp_add]; congr 1; abel
  rw [innerSL_apply_apply, real_inner_smul_right, hdecomp, inner_add_left,
    cauchyStress_planarStokesletVel_sub_eq μ y₀ f hne,
    ← inner_cauchyStress_eq, cauchyStress_planarStokesletVel_planarPerp hμ,
    inner_zero_left, zero_add]

/-- **Exact 2D Stokes Gauss's law for an interior Stokeslet (torque).** For $\mu > 0$, $R_0 > 0$,
and any source point $y_0 \in \mathbb{R}^2$ strictly inside the disk $\|y_0 - c_0\| < R_0$, the
circular boundary torque integral equals $-\langle f, (y_0 - c_0)^\perp \rangle$. -/
theorem integral_torque_planarStokesletVel_of_norm_lt {μ R₀ : ℝ}
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (c₀ y₀ f : EuclideanSpace ℝ (Fin 2))
    (hy₀ : ‖y₀ - c₀‖ < R₀) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      R₀ * ⟪planarPerp (R₀ • planarPolarVec θ),
        cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
          (fun x ↦ stokesletPress 2 f (x - y₀))
          (c₀ + R₀ • planarPolarVec θ) (planarPolarVec θ)⟫_ℝ) =
      -⟪f, planarPerp (y₀ - c₀)⟫_ℝ := by
  have hint := intervalIntegrable_cauchyStress_planarStokesletVel hμ hR₀ f hy₀.ne
  simp_rw [fun θ ↦ torque_integrand_eq_inner_force hμ R₀ c₀ y₀ f
    (circle_pt_ne_source hR₀ hy₀.ne θ)]
  rw [(innerSL ℝ (planarPerp (y₀ - c₀))).intervalIntegral_comp_comm hint,
    integral_cauchyStress_planarStokesletVel_of_norm_lt hμ hR₀ c₀ y₀ f hy₀,
    innerSL_apply_apply, inner_neg_right, real_inner_comm]

/-- **Exact 2D Stokes Gauss's law for an exterior Stokeslet (torque).** For $\mu > 0$, $R_0 > 0$,
and any source point $y_0 \in \mathbb{R}^2$ strictly outside the closed disk
($R_0 < \|y_0 - c_0\|$), the circular boundary torque integral vanishes. -/
theorem integral_torque_planarStokesletVel_of_lt_norm {μ R₀ : ℝ}
    (hμ : 0 < μ) (hR₀ : 0 < R₀) (c₀ y₀ f : EuclideanSpace ℝ (Fin 2))
    (hy₀ : R₀ < ‖y₀ - c₀‖) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      R₀ * ⟪planarPerp (R₀ • planarPolarVec θ),
        cauchyStress μ (fun x ↦ planarStokesletVel μ f (x - y₀))
          (fun x ↦ stokesletPress 2 f (x - y₀))
          (c₀ + R₀ • planarPolarVec θ) (planarPolarVec θ)⟫_ℝ) =
      0 := by
  have hint := intervalIntegrable_cauchyStress_planarStokesletVel hμ hR₀ f hy₀.ne'
  simp_rw [fun θ ↦ torque_integrand_eq_inner_force hμ R₀ c₀ y₀ f
    (circle_pt_ne_source hR₀ hy₀.ne' θ)]
  rw [(innerSL ℝ (planarPerp (y₀ - c₀))).intervalIntegral_comp_comm hint,
    integral_cauchyStress_planarStokesletVel_of_lt_norm hμ hR₀ c₀ y₀ f hy₀, map_zero]

private lemma cauchyStress_stokesletSum_eq_sum {ι : Type*} [Fintype ι] (μ : ℝ)
    (y lam : ι → Vec2) {x : Vec2} (hx : ∀ j, x ≠ y j) (v : Vec2) :
    cauchyStress μ (stokesletSumVel μ y lam) (stokesletSumPress y lam) x v =
      ∑ j, cauchyStress μ (fun z ↦ planarStokesletVel μ (lam j) (z - y j))
        (fun z ↦ stokesletPress 2 (lam j) (z - y j)) x v := by
  have hud : ∀ j ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun z ↦ planarStokesletVel μ (lam j) (z - y j)) x := fun j _ ↦ by
    have hne : x - y j ≠ 0 := sub_ne_zero.mpr (hx j)
    exact (((contDiffOn_planarStokesletVel μ (lam j)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hne)).differentiableAt (by simp)).comp x
      (differentiableAt_id.sub_const (y j))
  have hfd_sum : fderiv ℝ (stokesletSumVel μ y lam) x =
      ∑ j, fderiv ℝ (fun z ↦ planarStokesletVel μ (lam j) (z - y j)) x := by
    rw [funext (stokesletSumVel_def μ y lam), fderiv_fun_sum hud]
  rw [cauchyStress_apply, stokesletSumPress_def, hfd_sum, map_sum,
    sum_apply, sum_apply, ← Finset.sum_add_distrib,
    Finset.smul_sum, Finset.sum_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cauchyStress_apply]

private lemma intervalIntegral_sum_local {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, f i θ) =
      ∑ i ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
      have hi₀_int := hf i₀ (Finset.mem_insert_self i₀ s)
      have hs_int : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume 0 (2 * Real.pi) :=
        (IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).congr
          fun θ _ ↦ Finset.sum_apply θ s f
      simp_rw [Finset.sum_insert hi₀]
      rw [intervalIntegral.integral_add hi₀_int hs_int,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Multi-source 2D Stokes Gauss's law for `diskHydrodynamicForce`.** For $\mu > 0$,
$R^{(i)} > 0$, and any finite Stokeslet source family avoiding the boundary circle
$\partial B(c^{(i)}, R^{(i)})$, only sources strictly inside disk $i$ contribute to the outward
traction integral:
$f^{(i)} = -\sum_{\|y_j - c^{(i)}\| < R^{(i)}} \lambda_j$. -/
theorem diskHydrodynamicForce_stokesletSum {P : ℕ} {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (y lam : ι → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ j, ‖y j - c i‖ ≠ R i) :
    diskHydrodynamicForce μ (stokesletSumVel μ y lam) (stokesletSumPress y lam) c R i =
      -∑ j ∈ Finset.univ.filter (fun j ↦ ‖y j - c i‖ < R i), lam j := by
  rw [diskHydrodynamicForce_def]
  have hpt : ∀ θ : ℝ,
      R i • cauchyStress μ (stokesletSumVel μ y lam) (stokesletSumPress y lam)
        (c i + R i • planarPolarVec θ) (planarPolarVec θ) =
      ∑ j : ι, R i • cauchyStress μ (fun z ↦ planarStokesletVel μ (lam j) (z - y j))
        (fun z ↦ stokesletPress 2 (lam j) (z - y j))
        (c i + R i • planarPolarVec θ) (planarPolarVec θ) := fun θ ↦ by
    rw [cauchyStress_stokesletSum_eq_sum μ y lam
      (fun j ↦ circle_pt_ne_source hR (hy j) θ), Finset.smul_sum]
  simp_rw [hpt]
  rw [intervalIntegral_sum_local Finset.univ fun j _ ↦
    intervalIntegrable_cauchyStress_planarStokesletVel hμ hR (lam j) (hy j)]
  have hterm : ∀ j : ι,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        R i • cauchyStress μ (fun z ↦ planarStokesletVel μ (lam j) (z - y j))
          (fun z ↦ stokesletPress 2 (lam j) (z - y j))
          (c i + R i • planarPolarVec θ) (planarPolarVec θ)) =
      if ‖y j - c i‖ < R i then -lam j else 0 := fun j ↦ by
    rcases lt_or_gt_of_ne (hy j) with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      exact integral_cauchyStress_planarStokesletVel_of_norm_lt hμ hR (c i) (y j) (lam j) hlt
    · simp only [not_lt.mpr hgt.le, ↓reduceIte]
      exact integral_cauchyStress_planarStokesletVel_of_lt_norm hμ hR (c i) (y j) (lam j) hgt
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_neg_distrib]

/-- **Multi-source 2D Stokes Gauss's law for `diskHydrodynamicTorque`.** For $\mu > 0$,
$R^{(i)} > 0$, and any finite Stokeslet source family avoiding $\partial B(c^{(i)}, R^{(i)})$,
$t^{(i)} = -\sum_{\|y_j - c^{(i)}\| < R^{(i)}} \langle \lambda_j, (y_j - c^{(i)})^\perp \rangle$. -/
theorem diskHydrodynamicTorque_stokesletSum {P : ℕ} {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (y lam : ι → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ j, ‖y j - c i‖ ≠ R i) :
    diskHydrodynamicTorque μ (stokesletSumVel μ y lam) (stokesletSumPress y lam) c R i =
      -∑ j ∈ Finset.univ.filter (fun j ↦ ‖y j - c i‖ < R i),
        ⟪lam j, planarPerp (y j - c i)⟫_ℝ := by
  rw [diskHydrodynamicTorque_def]
  have hpt : ∀ θ : ℝ,
      R i * ⟪planarPerp (R i • planarPolarVec θ),
        cauchyStress μ (stokesletSumVel μ y lam) (stokesletSumPress y lam)
          (c i + R i • planarPolarVec θ) (planarPolarVec θ)⟫_ℝ =
      ∑ j : ι, R i * ⟪planarPerp (R i • planarPolarVec θ),
        cauchyStress μ (fun z ↦ planarStokesletVel μ (lam j) (z - y j))
          (fun z ↦ stokesletPress 2 (lam j) (z - y j))
          (c i + R i • planarPolarVec θ) (planarPolarVec θ)⟫_ℝ := fun θ ↦ by
    rw [cauchyStress_stokesletSum_eq_sum μ y lam
      (fun j ↦ circle_pt_ne_source hR (hy j) θ), inner_sum, Finset.mul_sum]
  simp_rw [hpt]
  have hint_j : ∀ j ∈ (Finset.univ : Finset ι),
      IntervalIntegrable (fun θ : ℝ ↦ R i * ⟪planarPerp (R i • planarPolarVec θ),
        cauchyStress μ (fun z ↦ planarStokesletVel μ (lam j) (z - y j))
          (fun z ↦ stokesletPress 2 (lam j) (z - y j))
          (c i + R i • planarPolarVec θ) (planarPolarVec θ)⟫_ℝ) volume 0 (2 * Real.pi) := by
    intro j _
    have hbase := intervalIntegrable_cauchyStress_planarStokesletVel hμ hR (lam j) (hy j)
    let L := innerSL ℝ (planarPerp (y j - c i))
    have hL_int : IntervalIntegrable (fun θ ↦ L _) volume 0 (2 * Real.pi) :=
      ⟨L.integrable_comp hbase.1, L.integrable_comp hbase.2⟩
    refine hL_int.congr fun θ _ ↦ ?_
    exact (torque_integrand_eq_inner_force hμ (R i) (c i) (y j) (lam j)
      (circle_pt_ne_source hR (hy j) θ)).symm
  rw [intervalIntegral_sum_local Finset.univ hint_j]
  have hterm : ∀ j : ι,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), R i * ⟪planarPerp (R i • planarPolarVec θ),
        cauchyStress μ (fun z ↦ planarStokesletVel μ (lam j) (z - y j))
          (fun z ↦ stokesletPress 2 (lam j) (z - y j))
          (c i + R i • planarPolarVec θ) (planarPolarVec θ)⟫_ℝ) =
      if ‖y j - c i‖ < R i then -⟪lam j, planarPerp (y j - c i)⟫_ℝ else 0 := fun j ↦ by
    rcases lt_or_gt_of_ne (hy j) with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      exact integral_torque_planarStokesletVel_of_norm_lt hμ hR (c i) (y j) (lam j) hlt
    · simp only [not_lt.mpr hgt.le, ↓reduceIte]
      exact integral_torque_planarStokesletVel_of_lt_norm hμ hR (c i) (y j) (lam j) hgt
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_neg_distrib]

/-- Specialization of `diskHydrodynamicForce_stokesletSum` when all sources lie strictly inside
disk $i$. -/
theorem diskHydrodynamicForce_stokesletSum_of_norm_lt {P : ℕ} {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (y lam : ι → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ j, ‖y j - c i‖ < R i) :
    diskHydrodynamicForce μ (stokesletSumVel μ y lam) (stokesletSumPress y lam) c R i =
      -∑ j, lam j := by
  rw [diskHydrodynamicForce_stokesletSum hμ c R i hR y lam (fun j ↦ (hy j).ne),
    Finset.filter_true_of_mem (fun j _ ↦ hy j)]

/-- Specialization of `diskHydrodynamicTorque_stokesletSum` when all sources lie strictly inside
disk $i$. -/
theorem diskHydrodynamicTorque_stokesletSum_of_norm_lt {P : ℕ} {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (y lam : ι → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ j, ‖y j - c i‖ < R i) :
    diskHydrodynamicTorque μ (stokesletSumVel μ y lam) (stokesletSumPress y lam) c R i =
      -∑ j, ⟪lam j, planarPerp (y j - c i)⟫_ℝ := by
  rw [diskHydrodynamicTorque_stokesletSum hμ c R i hR y lam (fun j ↦ (hy j).ne),
    Finset.filter_true_of_mem (fun j _ ↦ hy j)]

/-- Specialization of `diskHydrodynamicForce_stokesletSum` when all sources lie strictly outside
disk $i$. -/
theorem diskHydrodynamicForce_stokesletSum_of_lt_norm {P : ℕ} {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (y lam : ι → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ j, R i < ‖y j - c i‖) :
    diskHydrodynamicForce μ (stokesletSumVel μ y lam) (stokesletSumPress y lam) c R i = 0 := by
  rw [diskHydrodynamicForce_stokesletSum hμ c R i hR y lam (fun j ↦ (hy j).ne'),
    Finset.filter_false_of_mem (fun j _ ↦ not_lt.mpr (hy j).le), Finset.sum_empty, neg_zero]

/-- Specialization of `diskHydrodynamicTorque_stokesletSum` when all sources lie strictly outside
disk $i$. -/
theorem diskHydrodynamicTorque_stokesletSum_of_lt_norm {P : ℕ} {ι : Type*} [Fintype ι]
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (y lam : ι → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ j, R i < ‖y j - c i‖) :
    diskHydrodynamicTorque μ (stokesletSumVel μ y lam) (stokesletSumPress y lam) c R i = 0 := by
  rw [diskHydrodynamicTorque_stokesletSum hμ c R i hR y lam (fun j ↦ (hy j).ne'),
    Finset.filter_false_of_mem (fun j _ ↦ not_lt.mpr (hy j).le), Finset.sum_empty, neg_zero]

/-- **Bridge between `rigidBodyMatrix` transpose and hydrodynamic force/torque.** For interior
sources `pts : Fin N → ℝ²` inside disk $i$ ($\|\mathrm{pts}_j - c^{(i)}\| < R^{(i)}$),
`(rigidBodyMatrix pts (c i))ᵀ *ᵥ (fun ja ↦ lam ja.1 ja.2)` equals minus the outward-normal
hydrodynamic force and torque vector `(f_0, f_1, t)` of the Stokeslet sum, i.e., the force and
torque exerted *by particle $i$ on the fluid*. -/
theorem rigidBodyMatrix_transpose_mulVec_eq_neg_hydrodynamic {P N : ℕ}
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) (pts lam : Fin N → EuclideanSpace ℝ (Fin 2))
    (hpts : ∀ j, ‖pts j - c i‖ < R i) :
    (rigidBodyMatrix pts (c i))ᵀ *ᵥ (fun ja ↦ lam ja.1 ja.2) =
      -![diskHydrodynamicForce μ (stokesletSumVel μ pts lam)
           (stokesletSumPress pts lam) c R i 0,
         diskHydrodynamicForce μ (stokesletSumVel μ pts lam)
           (stokesletSumPress pts lam) c R i 1,
         diskHydrodynamicTorque μ (stokesletSumVel μ pts lam)
           (stokesletSumPress pts lam) c R i] := by
  rw [rigidBodyMatrix_transpose_mulVec_ofLp,
    diskHydrodynamicForce_stokesletSum_of_norm_lt hμ c R i hR pts lam hpts,
    diskHydrodynamicTorque_stokesletSum_of_norm_lt hμ c R i hR pts lam hpts]
  ext k; fin_cases k <;> simp

/-- **Outward-normal traction sign witness.** For $\mu > 0$, $R^{(i)} > 0$, and any nonzero point
force $f \ne 0$ placed at the center $c^{(i)}$ of disk $i$, the outward-normal traction integral
`diskHydrodynamicForce` equals $-f$ and is therefore distinct from $+f$. -/
theorem diskHydrodynamicForce_planarStokesletVel_ne_self {P : ℕ}
    {μ : ℝ} (hμ : 0 < μ) (c : Fin P → EuclideanSpace ℝ (Fin 2)) (R : Fin P → ℝ)
    (i : Fin P) (hR : 0 < R i) {f : EuclideanSpace ℝ (Fin 2)} (hf : f ≠ 0) :
    diskHydrodynamicForce μ (fun x ↦ planarStokesletVel μ f (x - c i))
      (fun x ↦ stokesletPress 2 f (x - c i)) c R i = -f ∧
    diskHydrodynamicForce μ (fun x ↦ planarStokesletVel μ f (x - c i))
      (fun x ↦ stokesletPress 2 f (x - c i)) c R i ≠ f := by
  have heq : diskHydrodynamicForce μ (fun x ↦ planarStokesletVel μ f (x - c i))
      (fun x ↦ stokesletPress 2 f (x - c i)) c R i = -f := by
    rw [diskHydrodynamicForce_def]
    exact integral_cauchyStress_planarStokesletVel_of_norm_lt hμ hR (c i) (c i) f
      (by simpa using hR)
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hneg
  apply hf
  ext a
  have ha := congrArg (fun v : Vec2 ↦ v a) hneg
  simp only [PiLp.neg_apply, PiLp.zero_apply] at ha ⊢
  linarith

end StokesGaussLaw

/-! ### MFS target-from-source block matrices and global assembly -/

section MfsBlockMatrices

/-- Target-from-source $2M \times 2N$ MFS block matrix evaluating $\mathbb{S}_\mu(X_m, Y_n)$
between target nodes $X : \mathrm{Fin}\,M \to \mathbb{R}^2$ and source points
$Y : \mathrm{Fin}\,N \to \mathbb{R}^2$. -/
def mfsBlockMatrix {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin M × Fin 2) (Fin N × Fin 2) ℝ :=
  Matrix.of fun ma nb ↦ stokesletMatrix μ (X ma.1) (Y nb.1) ma.2 nb.2

/-- Definitional unfolding of `mfsBlockMatrix`. -/
theorem mfsBlockMatrix_def {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) :
    mfsBlockMatrix μ X Y = Matrix.of fun ma nb ↦ stokesletMatrix μ (X ma.1) (Y nb.1) ma.2 nb.2 := by
  rw [mfsBlockMatrix]

@[simp, grind =]
theorem mfsBlockMatrix_apply {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (m : Fin M) (a : Fin 2) (n : Fin N) (b : Fin 2) :
    mfsBlockMatrix μ X Y (m, a) (n, b) = stokesletMatrix μ (X m) (Y n) a b := by
  rw [mfsBlockMatrix_def, Matrix.of_apply]

/-- Applying `mfsBlockMatrix μ X Y` to a flattened strength vector `lam` evaluates
`stokesletSumVel` at every target node `X m` and component `a`. -/
@[simp, grind =]
theorem mfsBlockMatrix_mulVec {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (lam : Fin N × Fin 2 → ℝ) (m : Fin M) (a : Fin 2) :
    (mfsBlockMatrix μ X Y *ᵥ lam) (m, a) =
      stokesletSumVel μ Y (fun n ↦ WithLp.toLp 2 fun b ↦ lam (n, b)) (X m) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stokesletSumVel_eq_sum_stokesletMatrix]
  change _ = (∑ n, (stokesletMatrix μ (X m) (Y n)).toEuclideanLin
    (WithLp.toLp 2 fun b ↦ lam (n, b))).ofLp a
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.toLpLin_apply]
  change ∑ b : Fin 2, mfsBlockMatrix μ X Y (m, a) (n, b) * lam (n, b) =
    (stokesletMatrix μ (X m) (Y n) *ᵥ fun b ↦ lam (n, b)) a
  simp only [mfsBlockMatrix_apply, Matrix.mulVec, dotProduct]

/-- Translation invariance of `mfsBlockMatrix`: congruent rigid shifts of targets and sources
yield the exact same MFS block matrix (sharing the self-interaction block $P$ across identically
discretized disks). -/
theorem mfsBlockMatrix_translate {M N : ℕ} (μ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (X : Fin M → EuclideanSpace ℝ (Fin 2)) (Y : Fin N → EuclideanSpace ℝ (Fin 2)) :
    mfsBlockMatrix μ (fun m ↦ c + X m) (fun n ↦ c + Y n) = mfsBlockMatrix μ X Y := by
  ext ⟨m, a⟩ ⟨n, b⟩
  simp only [mfsBlockMatrix_apply, stokesletMatrix_def, add_sub_add_left_eq_sub]

/-- Transpose reciprocity `(mfsBlockMatrix μ X Y)ᵀ = mfsBlockMatrix μ Y X`. -/
@[simp, grind =]
theorem mfsBlockMatrix_transpose {M N : ℕ} (μ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (mfsBlockMatrix μ X Y)ᵀ = mfsBlockMatrix μ Y X := by
  ext ⟨n, b⟩ ⟨m, a⟩
  simp only [Matrix.transpose_apply, mfsBlockMatrix_apply]
  rw [stokesletMatrix_comm μ (Y n) (X m)]
  conv_lhs => rw [← stokesletMatrix_transpose μ (Y n) (X m), Matrix.transpose_apply]

/-- Global $2PM \times 2PN$ MFS target-from-source matrix `S` assembled from
all pairwise blocks `mfsBlockMatrix μ (X i) (Y k)`. -/
def globalMfsMatrix {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin P × (Fin M × Fin 2)) (Fin P × (Fin N × Fin 2)) ℝ :=
  Matrix.of fun ima knb ↦ mfsBlockMatrix μ (X ima.1) (Y knb.1) ima.2 knb.2

/-- Definitional unfolding of `globalMfsMatrix`. -/
theorem globalMfsMatrix_def {P M N : ℕ} (μ : ℝ) (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) :
    globalMfsMatrix μ X Y =
      Matrix.of fun ima knb ↦ mfsBlockMatrix μ (X ima.1) (Y knb.1) ima.2 knb.2 := by
  rw [globalMfsMatrix]

@[simp, grind =]
theorem globalMfsMatrix_apply {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (i : Fin P) (ma : Fin M × Fin 2) (k : Fin P) (nb : Fin N × Fin 2) :
    globalMfsMatrix μ X Y (i, ma) (k, nb) = mfsBlockMatrix μ (X i) (Y k) ma nb := by
  rw [globalMfsMatrix_def, Matrix.of_apply]

/-- Each $(i, k)$ submatrix block of `globalMfsMatrix μ X Y` equals `mfsBlockMatrix μ (X i) (Y k)`.
-/
@[simp, grind =]
theorem submatrix_globalMfsMatrix {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2)) (i k : Fin P) :
    (globalMfsMatrix μ X Y).submatrix (Prod.mk i) (Prod.mk k) = mfsBlockMatrix μ (X i) (Y k) := by
  ext ma nb
  simp only [Matrix.submatrix_apply, globalMfsMatrix_apply]

/-- Action of `globalMfsMatrix μ X Y` on stacked body strength vectors evaluates the total
multi-particle Stokeslet superposition velocity at every coarse collocation node `X i m`. -/
theorem globalMfsMatrix_mulVec_apply {P M N : ℕ} (μ : ℝ)
    (X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2))
    (Y : Fin P → Fin N → EuclideanSpace ℝ (Fin 2))
    (lam : Fin P → Fin N × Fin 2 → ℝ) (i : Fin P) (m : Fin M) (a : Fin 2) :
    (globalMfsMatrix μ X Y *ᵥ fun knb ↦ lam knb.1 knb.2) (i, (m, a)) =
      (∑ k : Fin P,
        stokesletSumVel μ (Y k) (fun n ↦ WithLp.toLp 2 fun b ↦ lam k (n, b)) (X i m)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (mfsBlockMatrix μ (X i) (Y k) *ᵥ lam k) (m, a) = _
  exact mfsBlockMatrix_mulVec μ (X i) (Y k) (lam k) m a

/-- Two-body $2(M_1 + M_2) \times 2(N_1 + N_2)$ block MFS matrix evaluating sources `Y₁ ⊕ Y₂` at
targets `X₁ ⊕ X₂`. -/
def mfsPairBlockMatrix {M₁ M₂ N₁ N₂ : ℕ} (μ : ℝ)
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (X₂ : Fin M₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) :
    Matrix ((Fin M₁ × Fin 2) ⊕ (Fin M₂ × Fin 2))
      ((Fin N₁ × Fin 2) ⊕ (Fin N₂ × Fin 2)) ℝ :=
  Matrix.fromBlocks
    (mfsBlockMatrix μ X₁ Y₁) (mfsBlockMatrix μ X₁ Y₂)
    (mfsBlockMatrix μ X₂ Y₁) (mfsBlockMatrix μ X₂ Y₂)

/-- Definitional unfolding of `mfsPairBlockMatrix`. -/
theorem mfsPairBlockMatrix_def {M₁ M₂ N₁ N₂ : ℕ} (μ : ℝ)
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (X₂ : Fin M₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2)) :
    mfsPairBlockMatrix μ X₁ X₂ Y₁ Y₂ = Matrix.fromBlocks
      (mfsBlockMatrix μ X₁ Y₁) (mfsBlockMatrix μ X₁ Y₂)
      (mfsBlockMatrix μ X₂ Y₁) (mfsBlockMatrix μ X₂ Y₂) := by
  rw [mfsPairBlockMatrix]

/-- Evaluating `mfsPairBlockMatrix` on a split strength vector `Sum.elim beta₁ beta₂` computes the
pair Stokeslet sum `stokesletSumVel` at both `X₁` and `X₂`. -/
theorem mfsPairBlockMatrix_mulVec {M₁ M₂ N₁ N₂ : ℕ} (μ : ℝ)
    (X₁ : Fin M₁ → EuclideanSpace ℝ (Fin 2)) (X₂ : Fin M₂ → EuclideanSpace ℝ (Fin 2))
    (Y₁ : Fin N₁ → EuclideanSpace ℝ (Fin 2)) (Y₂ : Fin N₂ → EuclideanSpace ℝ (Fin 2))
    (beta₁ : Fin N₁ × Fin 2 → ℝ) (beta₂ : Fin N₂ × Fin 2 → ℝ) :
    mfsPairBlockMatrix μ X₁ X₂ Y₁ Y₂ *ᵥ Sum.elim beta₁ beta₂ =
      Sum.elim
        (mfsBlockMatrix μ X₁ Y₁ *ᵥ beta₁ + mfsBlockMatrix μ X₁ Y₂ *ᵥ beta₂)
        (mfsBlockMatrix μ X₂ Y₁ *ᵥ beta₁ + mfsBlockMatrix μ X₂ Y₂ *ᵥ beta₂) := by
  rw [mfsPairBlockMatrix_def, Matrix.fromBlocks_mulVec]
  rfl

end MfsBlockMatrices

end Papers.arxiv_2606_11273

end
