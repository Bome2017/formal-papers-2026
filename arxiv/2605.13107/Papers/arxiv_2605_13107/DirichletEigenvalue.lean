module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Roman Vershynin, "Discrepancy
   and Fisher information", arXiv:2605.13107, https://arxiv.org/abs/2605.13107. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13107.MetropolisOnline
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Calculus.SegmentIncrement
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fisher Information via Dirichlet Eigenvalues and Isotropic Random Walks

Formalization of Section 1.5 of Smirnov and Vershynin (*Discrepancy and Fisher information*) under
standard Lean axioms: the Fisher information matrix and trace of $\pi = \psi^2$, the
variational first Dirichlet eigenvalue $\lambda_1(K)$ and its identification with the spectral
first Dirichlet eigenvalue of $-\Delta$, the identity $\mathrm{tr}\,\mathcal{I}_\pi = 4\lambda_1(K)$
for the first Dirichlet eigenfunction, the isotropic random walk discrepancy corollary, and a
two-dimensional non-vacuity instantiation on the unit square with Rademacher-coordinate steps.

## Main declarations

* `integrable_sq_fisherInfo`, `fisherInfoMatrix_sq_eq`, `fisherInfoMatrix_sq_eq_setIntegral`,
  `trace_fisherInfoMatrix_sq_eq`, `trace_fisherInfoMatrix_sq_eq_setIntegral`,
  `integrable_sq_fisherInfo_of_interior`, `fisherInfoMatrix_sq_eq_of_interior`,
  `trace_fisherInfoMatrix_sq_eq_of_interior`: Fisher information matrix and trace of $\pi = \psi^2$.
* `dirichletFirstEigenvalue`, `dirichletFirstEigenvalue_nonneg`,
  `dirichletFirstEigenvalue_le_of_testFunction`, `dirichletFirstEigenvalue_le_div_of_testFunction`,
  `dirichletFirstEigenvalue_eq_firstDirichletEigenvalue`: variational first Dirichlet eigenvalue and
  its equality with `TauCeti.PDE.firstDirichletEigenvalue`.
* `trace_fisherInfoMatrix_eigenfunction_eq`, `trace_fisherInfoMatrix_eigenfunction_eq_of_pde`:
  $\mathrm{tr}\,\mathcal{I}_{\psi^2} = 4\lambda_1(K)$ in variational and classical PDE forms.
* `corollary_isotropic_random_walk`: isotropic random walk discard bound
  $\mathbb{E}\,\#\{\mathrm{discarded}\} \le \sqrt{\lambda_1(K)}\,n$ with deterministic $2K$
  confinement.
* `unitSquare2`, `rademacherVec2Measure`, `rademacherStep2`,
  `nonvacuity_isotropic_random_walk_unitSquare2`: concrete instantiation in $\mathbb{R}^2$.

## Source correspondence

* Section 1.5, Eqs. (1.3)-(1.4): `integrable_sq_fisherInfo`, `fisherInfoMatrix_sq_eq`,
  `fisherInfoMatrix_sq_eq_setIntegral`, `trace_fisherInfoMatrix_sq_eq`,
  `trace_fisherInfoMatrix_sq_eq_setIntegral`, `integrable_sq_fisherInfo_of_interior`,
  `fisherInfoMatrix_sq_eq_of_interior`, `trace_fisherInfoMatrix_sq_eq_of_interior`.
* Section 1.5, Eqs. (1.5)-(1.7): `dirichletFirstEigenvalue`,
  `dirichletFirstEigenvalue_eq_firstDirichletEigenvalue`,
  `trace_fisherInfoMatrix_eigenfunction_eq`, `trace_fisherInfoMatrix_eigenfunction_eq_of_pde`.
* Section 1.5, Corollary 1.2: `corollary_isotropic_random_walk`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Distributions ENNReal Matrix Pointwise Topology InnerProductSpace

namespace Papers.arxiv_2605_13107

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section FisherSquare

variable {d : ℕ}

private lemma continuous_gradient_of_contDiff {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma gradient_sq_apply {ψ : Euc d → ℝ} (hψ : ContDiff ℝ 1 ψ) (x : Euc d) :
    gradient (fun y ↦ ψ y ^ 2) x = (2 * ψ x) • gradient ψ x := by
  have hd : DifferentiableAt ℝ ψ x := (hψ.differentiable one_ne_zero) x
  have hf : HasFDerivAt (fun y ↦ ψ y ^ 2) ((2 * ψ x) • fderiv ℝ ψ x) x := by
    convert (hd.hasFDerivAt.pow 2) using 1
    ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [gradient, hf.fderiv, map_smul, ← gradient]

private lemma gradient_ae_eq_zero_of_eq_zero {ψ : Euc d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∀ᵐ x ∂volume, ψ x = 0 → gradient ψ x = 0 := by
  have h := TauCeti.gradient_ae_eq_zero_on_level_set_of_contDiffOn (mu := volume) (Omega := ⊤)
    hψ.contDiffOn 0
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma sq_fisherInfo_ae_eq {ψ : Euc d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    (fun x ↦ ‖gradient (fun y ↦ ψ y ^ 2) x‖ ^ 2 / (ψ x ^ 2)) =ᵐ[volume]
      fun x ↦ 4 * ‖gradient ψ x‖ ^ 2 := by
  filter_upwards [gradient_ae_eq_zero_of_eq_zero hψ] with x hx0
  rw [gradient_sq_apply hψ x]
  by_cases hx : ψ x = 0
  · simp [hx, hx0 hx]
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hx]
    ring

private lemma sq_fisherInfo_entry_ae_eq {ψ : Euc d → ℝ} (hψ : ContDiff ℝ 1 ψ) (i j : Fin d) :
    (fun x ↦ (gradient (fun y ↦ ψ y ^ 2) x i * gradient (fun y ↦ ψ y ^ 2) x j) / (ψ x ^ 2))
      =ᵐ[volume] fun x ↦ 4 * (gradient ψ x i * gradient ψ x j) := by
  filter_upwards [gradient_ae_eq_zero_of_eq_zero hψ] with x hx0
  rw [gradient_sq_apply hψ x]
  by_cases hx : ψ x = 0
  · simp [hx, hx0 hx]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hx]
    ring

/-- Integrability of the Fisher information density $\|\nabla(\psi^2)\|^2 / \psi^2$ when
$\psi \in C^1$ and $\|\nabla\psi\|^2 \in L^1$. -/
theorem integrable_sq_fisherInfo {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_grad : Integrable (fun x ↦ ‖gradient ψ x‖ ^ 2)) :
    Integrable (fun x ↦ ‖gradient (fun y ↦ ψ y ^ 2) x‖ ^ 2 / (ψ x ^ 2)) :=
  (hψ_grad.const_mul 4).congr (sq_fisherInfo_ae_eq hψ_cd).symm

private lemma integrable_gradient_mul_gradient {ψ : Euc d → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_grad : Integrable (fun x ↦ ‖gradient ψ x‖ ^ 2)) (i j : Fin d) :
    Integrable (fun x ↦ gradient ψ x i * gradient ψ x j) := by
  have hg_cont := continuous_gradient_of_contDiff hψ_cd
  have hmeas : AEStronglyMeasurable (fun x ↦ gradient ψ x i * gradient ψ x j) volume :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hg_cont).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp hg_cont)).aestronglyMeasurable
  refine hψ_grad.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |gradient ψ x i| * |gradient ψ x j|
    _ ≤ ‖gradient ψ x‖ * ‖gradient ψ x‖ := mul_le_mul
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient ψ x) i)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient ψ x) j)
        (abs_nonneg _) (norm_nonneg _)
    _ = ‖gradient ψ x‖ ^ 2 := (sq _).symm

/-- Entrywise Fisher information matrix identity for $\pi = \psi^2$:
$(\mathcal{I}_{\psi^2})_{i,j} = 4 \int \partial_i \psi \, \partial_j \psi$. -/
theorem fisherInfoMatrix_sq_eq {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_int : ∫ x, ψ x ^ 2 = 1) (i j : Fin d) :
    fisherInfoMatrix (fun x ↦ ψ x ^ 2) i j = 4 * ∫ x, gradient ψ x i * gradient ψ x j := by
  rw [fisherInfoMatrix_eq_integral_div (hψ_cd.pow 2) (fun x ↦ sq_nonneg _) hψ_int i j,
    integral_congr_ae (sq_fisherInfo_entry_ae_eq hψ_cd i j), integral_const_mul]

/-- Set-integral form of the Fisher information matrix identity for $\pi = \psi^2$ when
$\mathrm{supp}(\psi) \subseteq K$. -/
theorem fisherInfoMatrix_sq_eq_setIntegral {K : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : Function.support ψ ⊆ K) (hψ_int : ∫ x, ψ x ^ 2 = 1) (i j : Fin d) :
    fisherInfoMatrix (fun x ↦ ψ x ^ 2) i j = 4 * ∫ x in K, gradient ψ x i * gradient ψ x j := by
  rw [fisherInfoMatrix_sq_eq hψ_cd hψ_int i j]
  congr 1
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [gradient_ae_eq_zero_of_eq_zero hψ_cd] with x hx0 hxK
  have hψ0 : ψ x = 0 := Function.notMem_support.mp fun h ↦ hxK (hψ_supp h)
  simp [hx0 hψ0]

/-- Trace of the Fisher information matrix of $\pi = \psi^2$:
$\mathrm{tr}\,\mathcal{I}_{\psi^2} = 4 \int \|\nabla \psi\|^2$. -/
theorem trace_fisherInfoMatrix_sq_eq {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_int : ∫ x, ψ x ^ 2 = 1) (hψ_grad : Integrable (fun x ↦ ‖gradient ψ x‖ ^ 2)) :
    (fisherInfoMatrix (fun x ↦ ψ x ^ 2)).trace = 4 * ∫ x, ‖gradient ψ x‖ ^ 2 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, fisherInfoMatrix_sq_eq hψ_cd hψ_int, ← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_gradient_mul_gradient hψ_cd hψ_grad i i]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]

/-- Set-integral form of the trace identity for $\pi = \psi^2$ when
$\mathrm{supp}(\psi) \subseteq K$. -/
theorem trace_fisherInfoMatrix_sq_eq_setIntegral {K : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : Function.support ψ ⊆ K) (hψ_int : ∫ x, ψ x ^ 2 = 1)
    (hψ_grad : Integrable (fun x ↦ ‖gradient ψ x‖ ^ 2)) :
    (fisherInfoMatrix (fun x ↦ ψ x ^ 2)).trace = 4 * ∫ x in K, ‖gradient ψ x‖ ^ 2 := by
  rw [trace_fisherInfoMatrix_sq_eq hψ_cd hψ_int hψ_grad]
  congr 1
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [gradient_ae_eq_zero_of_eq_zero hψ_cd] with x hx0 hxK
  have hψ0 : ψ x = 0 := Function.notMem_support.mp fun h ↦ hxK (hψ_supp h)
  simp [hx0 hψ0]

private lemma continuousOn_gradient_of_contDiffOn {K : Set (Euc d)} {ψ : Euc d → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (interior K)) :
    ContinuousOn (gradient ψ) (interior K) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn
    (hψ.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl)

private lemma gradient_sq_apply_of_mem {K : Set (Euc d)} {ψ : Euc d → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (interior K)) {x : Euc d} (hx : x ∈ interior K) :
    gradient (fun y ↦ ψ y ^ 2) x = (2 * ψ x) • gradient ψ x := by
  have hd : DifferentiableAt ℝ ψ x :=
    (hψ.differentiableOn one_ne_zero).differentiableAt (isOpen_interior.mem_nhds hx)
  have hf : HasFDerivAt (fun y ↦ ψ y ^ 2) ((2 * ψ x) • fderiv ℝ ψ x) x := by
    convert (hd.hasFDerivAt.pow 2) using 1
    ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [gradient, hf.fderiv, map_smul, ← gradient]

private lemma gradient_ae_eq_zero_of_eq_zero_on_interior {K : Set (Euc d)} {ψ : Euc d → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (interior K)) :
    ∀ᵐ x ∂volume, x ∈ interior K → ψ x = 0 → gradient ψ x = 0 := by
  have h := TauCeti.gradient_ae_eq_zero_on_level_set_of_contDiffOn
    (mu := volume) (Omega := ⟨interior K, isOpen_interior⟩) hψ 0
  exact (ae_restrict_iff' isOpen_interior.measurableSet).mp h

private lemma sq_fisherInfo_ae_eq_of_interior {K : Set (Euc d)} {ψ : Euc d → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (interior K)) (hψ_supp : Function.support ψ ⊆ interior K) :
    (fun x ↦ ‖gradient (fun y ↦ ψ y ^ 2) x‖ ^ 2 / (ψ x ^ 2)) =ᵐ[volume]
      (interior K).indicator (fun x ↦ 4 * ‖gradient ψ x‖ ^ 2) := by
  filter_upwards [gradient_ae_eq_zero_of_eq_zero_on_interior hψ] with x hx0
  by_cases hxK : x ∈ interior K
  · rw [Set.indicator_of_mem hxK, gradient_sq_apply_of_mem hψ hxK]
    by_cases hx : ψ x = 0
    · simp [hx, hx0 hxK hx]
    · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hx]
      ring
  · have hψ0 : ψ x = 0 := Function.notMem_support.mp fun h ↦ hxK (hψ_supp h)
    rw [Set.indicator_of_notMem hxK, hψ0, zero_pow two_ne_zero, div_zero]

private lemma sq_fisherInfo_entry_ae_eq_of_interior {K : Set (Euc d)} {ψ : Euc d → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (interior K)) (hψ_supp : Function.support ψ ⊆ interior K)
    (i j : Fin d) :
    (fun x ↦ (gradient (fun y ↦ ψ y ^ 2) x i * gradient (fun y ↦ ψ y ^ 2) x j) / (ψ x ^ 2))
      =ᵐ[volume] (interior K).indicator (fun x ↦ 4 * (gradient ψ x i * gradient ψ x j)) := by
  filter_upwards [gradient_ae_eq_zero_of_eq_zero_on_interior hψ] with x hx0
  by_cases hxK : x ∈ interior K
  · rw [Set.indicator_of_mem hxK, gradient_sq_apply_of_mem hψ hxK]
    by_cases hx : ψ x = 0
    · simp [hx, hx0 hxK hx]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [hx]
      ring
  · have hψ0 : ψ x = 0 := Function.notMem_support.mp fun h ↦ hxK (hψ_supp h)
    rw [Set.indicator_of_notMem hxK, hψ0, zero_pow two_ne_zero, div_zero]

/-- Integrability of $\|\nabla(\psi^2)\|^2 / \psi^2$ when $\psi \in C^1(\mathrm{int}(K))$,
$\mathrm{supp}(\psi) \subseteq \mathrm{int}(K)$, and $\|\nabla\psi\|^2 \in L^1(\mathrm{int}(K))$. -/
theorem integrable_sq_fisherInfo_of_interior {K : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiffOn ℝ 1 ψ (interior K))
    (hψ_supp : Function.support ψ ⊆ interior K)
    (hψ_grad : IntegrableOn (fun x ↦ ‖gradient ψ x‖ ^ 2) (interior K)) :
    Integrable (fun x ↦ ‖gradient (fun y ↦ ψ y ^ 2) x‖ ^ 2 / (ψ x ^ 2)) :=
  ((integrable_indicator_iff isOpen_interior.measurableSet).mpr (hψ_grad.const_mul 4)).congr
    (sq_fisherInfo_ae_eq_of_interior hψ_cd hψ_supp).symm

private lemma integrable_gradient_mul_gradient_on_interior {K : Set (Euc d)} {ψ : Euc d → ℝ}
    (hψ_cd : ContDiffOn ℝ 1 ψ (interior K))
    (hψ_grad : IntegrableOn (fun x ↦ ‖gradient ψ x‖ ^ 2) (interior K)) (i j : Fin d) :
    IntegrableOn (fun x ↦ gradient ψ x i * gradient ψ x j) (interior K) := by
  have hg_cont := continuousOn_gradient_of_contDiffOn hψ_cd
  have hmeas : AEStronglyMeasurable (fun x ↦ gradient ψ x i * gradient ψ x j)
      (volume.restrict (interior K)) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn hg_cont).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn
        hg_cont)).aestronglyMeasurable isOpen_interior.measurableSet
  refine hψ_grad.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |gradient ψ x i| * |gradient ψ x j|
    _ ≤ ‖gradient ψ x‖ * ‖gradient ψ x‖ := mul_le_mul
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient ψ x) i)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient ψ x) j)
        (abs_nonneg _) (norm_nonneg _)
    _ = ‖gradient ψ x‖ ^ 2 := (sq _).symm

/-- Entrywise Fisher information matrix identity for $\pi = \psi^2$ when
$\psi \in C^1(\mathrm{int}(K))$, $\psi^2 \in C^1(\mathbb{R}^d)$, and
$\mathrm{supp}(\psi) \subseteq \mathrm{int}(K)$:
$(\mathcal{I}_{\psi^2})_{i,j} = 4 \int_{\mathrm{int}(K)} \partial_i \psi \, \partial_j \psi$. -/
theorem fisherInfoMatrix_sq_eq_of_interior {K : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiffOn ℝ 1 ψ (interior K))
    (hπ_cd : ContDiff ℝ 1 (fun x ↦ ψ x ^ 2)) (hψ_supp : Function.support ψ ⊆ interior K)
    (hψ_int : ∫ x, ψ x ^ 2 = 1) (i j : Fin d) :
    fisherInfoMatrix (fun x ↦ ψ x ^ 2) i j =
      4 * ∫ x in interior K, gradient ψ x i * gradient ψ x j := by
  rw [fisherInfoMatrix_eq_integral_div hπ_cd (fun x ↦ sq_nonneg _) hψ_int i j,
    integral_congr_ae (sq_fisherInfo_entry_ae_eq_of_interior hψ_cd hψ_supp i j),
    integral_indicator isOpen_interior.measurableSet, integral_const_mul]

/-- Trace identity for $\pi = \psi^2$ when $\psi \in C^1(\mathrm{int}(K))$,
$\psi^2 \in C^1(\mathbb{R}^d)$, $\mathrm{supp}(\psi) \subseteq \mathrm{int}(K)$, and
$\|\nabla \psi\|^2 \in L^1(\mathrm{int}(K))$:
$\mathrm{tr}\,\mathcal{I}_{\psi^2} = 4 \int_{\mathrm{int}(K)} \|\nabla \psi\|^2$. -/
theorem trace_fisherInfoMatrix_sq_eq_of_interior {K : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiffOn ℝ 1 ψ (interior K))
    (hπ_cd : ContDiff ℝ 1 (fun x ↦ ψ x ^ 2)) (hψ_supp : Function.support ψ ⊆ interior K)
    (hψ_int : ∫ x, ψ x ^ 2 = 1)
    (hψ_grad : IntegrableOn (fun x ↦ ‖gradient ψ x‖ ^ 2) (interior K)) :
    (fisherInfoMatrix (fun x ↦ ψ x ^ 2)).trace = 4 * ∫ x in interior K, ‖gradient ψ x‖ ^ 2 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, fisherInfoMatrix_sq_eq_of_interior hψ_cd hπ_cd hψ_supp hψ_int,
    ← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_gradient_mul_gradient_on_interior hψ_cd hψ_grad i i]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]

end FisherSquare

section DirichletEigenvalue

variable {d : ℕ}

/-- Variational first Dirichlet eigenvalue $\lambda_1(K)$ of a set $K \subseteq \mathbb{R}^d$,
defined as the infimum of the Dirichlet energy $\int \|\nabla\varphi\|^2$ over $L^2$-normalized
smooth test functions $\varphi \in C_c^\infty(\mathrm{int}(K))$. -/
def dirichletFirstEigenvalue (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf { r : ℝ | ∃ φ : 𝓓(⟨interior K, isOpen_interior⟩, ℝ),
    (∫ x, (φ x) ^ 2 = 1) ∧ r = ∫ x, ‖gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 }

/-- Definitional unfolding of `Papers.arxiv_2605_13107.dirichletFirstEigenvalue`. -/
theorem dirichletFirstEigenvalue_def (K : Set (EuclideanSpace ℝ (Fin d))) :
    dirichletFirstEigenvalue K = sInf { r : ℝ | ∃ φ : 𝓓(⟨interior K, isOpen_interior⟩, ℝ),
      (∫ x, (φ x) ^ 2 = 1) ∧ r = ∫ x, ‖gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 } :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2605_13107.dirichletFirstEigenvalue`. -/
theorem dirichletFirstEigenvalue_nonneg (K : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ dirichletFirstEigenvalue K :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ integral_nonneg fun _ ↦ sq_nonneg _

private lemma bddBelow_dirichletRayleighSet (K : Set (Euc d)) :
    BddBelow { r : ℝ | ∃ φ : 𝓓(⟨interior K, isOpen_interior⟩, ℝ),
      (∫ x, (φ x) ^ 2 = 1) ∧ r = ∫ x, ‖gradient (φ : Euc d → ℝ) x‖ ^ 2 } :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Upper bound on `dirichletFirstEigenvalue` from any $L^2$-normalized test function supported in
$\mathrm{int}(K)$. -/
theorem dirichletFirstEigenvalue_le_of_testFunction {K : Set (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(⟨interior K, isOpen_interior⟩, ℝ)) (hφ : ∫ x, (φ x) ^ 2 = 1) :
    dirichletFirstEigenvalue K ≤ ∫ x, ‖gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 :=
  csInf_le (bddBelow_dirichletRayleighSet K) ⟨φ, hφ, rfl⟩

private lemma integral_testFunction_sq_pos {Ω : Opens (Euc d)} (φ : 𝓓(Ω, ℝ)) (hφ : φ ≠ 0) :
    0 < ∫ x, (φ x) ^ 2 := by
  have hne : ∃ x, (φ : Euc d → ℝ) x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ (TestFunction.ext hall)
  obtain ⟨x₀, hx₀⟩ := hne
  have hsupp_ne : (Function.support (fun x ↦ (φ x) ^ 2)).Nonempty :=
    ⟨x₀, by simp [hx₀]⟩
  have hcont : Continuous (fun x ↦ (φ x) ^ 2) := φ.continuous.pow 2
  have hcs : HasCompactSupport (fun x ↦ (φ x) ^ 2) :=
    φ.hasCompactSupport.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
  have hint : Integrable (fun x ↦ (φ x) ^ 2) := hcont.integrable_of_hasCompactSupport hcs
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint).mpr ?_
  have hopen : IsOpen (Function.support (fun x ↦ (φ x) ^ 2)) :=
    isOpen_ne_fun hcont continuous_const
  exact hopen.measure_pos volume hsupp_ne

/-- Rayleigh quotient bound for `dirichletFirstEigenvalue` from any nonzero test function supported
in $\mathrm{int}(K)$. -/
theorem dirichletFirstEigenvalue_le_div_of_testFunction {K : Set (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(⟨interior K, isOpen_interior⟩, ℝ)) (hφ : φ ≠ 0) :
    dirichletFirstEigenvalue K ≤
      (∫ x, ‖gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) / ∫ x, (φ x) ^ 2 := by
  have hpos : 0 < ∫ x, (φ x) ^ 2 := integral_testFunction_sq_pos φ hφ
  let c : ℝ := (Real.sqrt (∫ x, (φ x) ^ 2))⁻¹
  let ψ : 𝓓(⟨interior K, isOpen_interior⟩, ℝ) := c • φ
  have hc2 : c ^ 2 = (∫ x, (φ x) ^ 2)⁻¹ := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt hpos.le]
  have hψ1 : ∫ x, (ψ x) ^ 2 = 1 := by
    have hfn : (fun x ↦ (ψ x) ^ 2) = fun x ↦ c ^ 2 * (φ x) ^ 2 := funext fun x ↦ by
      change (c * φ x) ^ 2 = c ^ 2 * (φ x) ^ 2; ring
    rw [hfn, integral_const_mul, hc2, inv_mul_cancel₀ hpos.ne']
  have hle := dirichletFirstEigenvalue_le_of_testFunction ψ hψ1
  have hgrad : (fun x ↦ ‖gradient (ψ : Euc d → ℝ) x‖ ^ 2) =
      fun x ↦ c ^ 2 * ‖gradient (φ : Euc d → ℝ) x‖ ^ 2 := funext fun x ↦ by
    have hsmul : (ψ : Euc d → ℝ) = c • (φ : Euc d → ℝ) := rfl
    rw [hsmul, TauCeti.gradient_const_smul, conj_trivial, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
  rw [hgrad, integral_const_mul, hc2, inv_mul_eq_div] at hle
  exact hle

private lemma dirichletRayleighSet_nonempty {K : Set (Euc d)} (hK_int : (interior K).Nonempty) :
    { r : ℝ | ∃ φ : 𝓓(⟨interior K, isOpen_interior⟩, ℝ),
      (∫ x, (φ x) ^ 2 = 1) ∧ r = ∫ x, ‖gradient (φ : Euc d → ℝ) x‖ ^ 2 }.Nonempty := by
  obtain ⟨x, hx⟩ := hK_int
  obtain ⟨g, hgs, hgc, hg, _, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (isOpen_interior.mem_nhds hx)
  let φ : 𝓓(⟨interior K, isOpen_interior⟩, ℝ) := ⟨g, hg, hgc, hgs⟩
  have hφ_ne : φ ≠ 0 := fun h ↦ by
    have := congrArg (fun q : 𝓓(⟨interior K, isOpen_interior⟩, ℝ) ↦ q x) h
    simp [φ, hgx] at this
  have hpos := integral_testFunction_sq_pos φ hφ_ne
  let c : ℝ := (Real.sqrt (∫ y, (φ y) ^ 2))⁻¹
  refine ⟨_, c • φ, ?_, rfl⟩
  have hfn : (fun y ↦ ((c • φ) y) ^ 2) = fun y ↦ c ^ 2 * (φ y) ^ 2 := funext fun y ↦ by
    change (c * φ y) ^ 2 = c ^ 2 * (φ y) ^ 2; ring
  rw [hfn, integral_const_mul]
  dsimp [c]
  rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma norm_value_ofTestFunctionₗ_sq {Ω : Opens (Euc d)} (φ : 𝓓(Ω, ℝ)) :
    ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 = ∫ x, (φ x) ^ 2 := by
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  have hae : (fun x ↦ (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x) ^ 2)
      =ᵐ[volume.restrict Ω] fun x ↦ (φ x) ^ 2 :=
    (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ).mono
      fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  rw [φ.zero_on_compl hx, Pi.zero_apply, sq, mul_zero]

private lemma norm_gradient_ofTestFunctionₗ_sq {Ω : Opens (Euc d)} (φ : 𝓓(Ω, ℝ)) :
    ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 =
      ∫ x, ‖gradient (φ : Euc d → ℝ) x‖ ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hae : (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x‖ ^ 2)
      =ᵐ[volume.restrict Ω] fun x ↦ ‖gradient (φ : Euc d → ℝ) x‖ ^ 2 := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono
      fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hzero : gradient (φ : Euc d → ℝ) x = 0 :=
    Function.notMem_support.mp fun h ↦ hx (TauCeti.support_gradient_testFunction_subset φ h)
  simp [hzero]

private lemma energyFormH1_laplacian_self {Ω : Opens (Euc d)} (u : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u u = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]

private lemma energyFormH1_laplacian_symm {Ω : Opens (Euc d)}
    (u v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u : TauCeti.W1p volume Ω 2)
        (v : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (v : TauCeti.W1p volume Ω 2)
        (u : TauCeti.W1p volume Ω 2) :=
  TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _

private lemma exists_normalized_firstDirichletEigenfunction {m : ℕ}
    (Ω : Opens (Euc (m + 1))) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Euc (m + 1))))
    (hΩ_ne : (Ω : Set (Euc (m + 1))).Nonempty)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) x)
      ((0 : Euc (m + 1) → Euc (m + 1)) x)
      ((0 : Euc (m + 1) → ℝ) x)) ⊤ (volume.restrict (Ω : Set (Euc (m + 1)))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff)) :
    ∃ u₀ : TauCeti.W1p0 volume Ω 2,
      ‖TauCeti.W1p.value (u₀ : TauCeti.W1p volume Ω 2)‖ = 1 ∧
      ‖TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume Ω 2)‖ ^ 2 =
        TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive := by
  refine ((TauCeti.PDE.isDirichletEigenvalue_iff _).mp
    (TauCeti.PDE.isDirichletEigenvalue_first hcoeff hcoercive hΩ_bdd
      energyFormH1_laplacian_symm hΩ_ne)).elim fun u₁ hu₁ ↦ ?_
  have hval_ne : TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2) ≠ 0 := fun h ↦ by
    have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    exact hu₁.1 (Subtype.ext (TauCeti.W1p.ext_value (h.trans hv0.symm)))
  have hc_pos : 0 < ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖ := norm_pos_iff.mpr hval_ne
  refine ⟨‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖⁻¹ • u₁, ?_, ?_⟩
  · have hv : TauCeti.W1p.value
        ((‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖⁻¹ • u₁ : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) =
        ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖⁻¹ •
          TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2) := by
      simpa only [TauCeti.W1p.valueL_apply, Submodule.coe_smul] using
        map_smul (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
          ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖⁻¹ (u₁ : TauCeti.W1p volume Ω 2)
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
      inv_mul_cancel₀ hc_pos.ne']
  · have hg : TauCeti.W1p.gradient
        ((‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖⁻¹ • u₁ : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) =
        ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖⁻¹ •
          TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2) := by
      simpa only [TauCeti.W1p.gradientL_apply, Submodule.coe_smul] using
        map_smul (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
          ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖⁻¹ (u₁ : TauCeti.W1p volume Ω 2)
    have heq : ‖TauCeti.W1p.gradient (u₁ : TauCeti.W1p volume Ω 2)‖ ^ 2 =
        TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive *
          ‖TauCeti.W1p.value (u₁ : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
      simpa only [energyFormH1_laplacian_self, real_inner_self_eq_norm_sq] using hu₁.2 u₁
    rw [hg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), mul_pow, heq, inv_pow,
      mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne'), mul_one]

private lemma tendsto_norm_sq_eq {α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    {f : α → E} {u : E} {a : ℝ} (hf : Filter.Tendsto f l (𝓝 u)) (ha : ‖u‖ ^ 2 = a) :
    Filter.Tendsto (fun x ↦ ‖f x‖ ^ 2) l (𝓝 a) :=
  ha ▸ hf.norm.pow 2

private lemma tendsto_div_nhds_one {α : Type*} {l : Filter α} {f g : α → ℝ} {a : ℝ}
    (hf : Filter.Tendsto f l (𝓝 a)) (hg : Filter.Tendsto g l (𝓝 1)) :
    Filter.Tendsto (fun x ↦ f x / g x) l (𝓝 a) := by
  have h : Filter.Tendsto (fun x ↦ f x / g x) l (𝓝 (a / 1)) := hf.div hg one_ne_zero
  simpa only [div_one] using h

/-- Equality of the variational first Dirichlet eigenvalue `dirichletFirstEigenvalue` and the
spectral first Dirichlet eigenvalue `TauCeti.PDE.firstDirichletEigenvalue` on any bounded domain
with nonempty interior in $\mathbb{R}^{m+1}$. -/
theorem dirichletFirstEigenvalue_eq_firstDirichletEigenvalue {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK_bdd : Bornology.IsBounded K)
    (hK_int : (interior K).Nonempty)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)) ⊤
      (volume.restrict (⟨interior K, isOpen_interior⟩ :
        Opens (EuclideanSpace ℝ (Fin (m + 1))))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff)) :
    dirichletFirstEigenvalue K = TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive := by
  let Ω : Opens (Euc (m + 1)) := ⟨interior K, isOpen_interior⟩
  have hle_right : TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive ≤
      dirichletFirstEigenvalue K := by
    rw [dirichletFirstEigenvalue_def]
    refine le_csInf (dirichletRayleighSet_nonempty hK_int) fun r ⟨φ, hφ1, hr⟩ ↦ ?_
    let u : TauCeti.W1p0 volume Ω 2 :=
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hpoinc := TauCeti.PDE.firstDirichletEigenvalue_mul_norm_value_sq_le hcoeff hcoercive
      energyFormH1_laplacian_symm u
    rw [energyFormH1_laplacian_self, norm_value_ofTestFunctionₗ_sq,
      norm_gradient_ofTestFunctionₗ_sq, hφ1, mul_one, ← hr] at hpoinc
    exact hpoinc
  have hle_left : dirichletFirstEigenvalue K ≤
      TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive := by
    refine (exists_normalized_firstDirichletEigenfunction Ω
      (hK_bdd.subset interior_subset) hK_int hcoeff hcoercive).elim fun u₀ hu₀ ↦ ?_
    have hu₀_mem : (u₀ : TauCeti.W1p volume Ω 2) ∈
        closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ω 2)) := by
      rw [← TauCeti.coe_w1p0Submodule]
      exact u₀.2
    rw [Metric.mem_closure_iff] at hu₀_mem
    have hex : ∀ k : ℕ, ∃ φ : 𝓓(Ω, ℝ),
        dist (u₀ : TauCeti.W1p volume Ω 2) (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) <
          1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨y, ⟨φ, rfl⟩, hdist⟩ := hu₀_mem (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨φ, hdist⟩
    choose φ hφ_dist using hex
    have h_tend : Filter.Tendsto (fun k ↦ TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ k))
        Filter.atTop (𝓝 (u₀ : TauCeti.W1p volume Ω 2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_comm]
      exact (hφ_dist k).trans_le (lt_of_le_of_lt (Nat.one_div_le_one_div hk) hN).le
    rw [TauCeti.W1p.tendsto_iff_value_gradient] at h_tend
    have hval_lim : Filter.Tendsto
        (fun k ↦ ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ k))‖ ^ 2)
        Filter.atTop (𝓝 (1 : ℝ)) :=
      tendsto_norm_sq_eq h_tend.1 (by rw [hu₀.1, one_pow])
    have hgrad_lim : Filter.Tendsto
        (fun k ↦ ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ k))‖ ^ 2)
        Filter.atTop (𝓝 (TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive)) :=
      tendsto_norm_sq_eq h_tend.2 hu₀.2
    have hquot_lim : Filter.Tendsto
        (fun k ↦ ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ k))‖ ^ 2 /
          ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ k))‖ ^ 2)
        Filter.atTop (𝓝 (TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive)) :=
      tendsto_div_nhds_one hgrad_lim hval_lim
    have hev_le : ∀ᶠ k in Filter.atTop,
        dirichletFirstEigenvalue K ≤
          ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ k))‖ ^ 2 /
            ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ k))‖ ^ 2 := by
      filter_upwards [hval_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
      have hφ_ne : φ k ≠ 0 := fun hzero ↦ by
        have hv0 : ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (φ k))‖ ^ 2 = 0 := by
          rw [norm_value_ofTestFunctionₗ_sq, hzero]
          simp
        linarith
      simpa only [norm_value_ofTestFunctionₗ_sq, norm_gradient_ofTestFunctionₗ_sq] using
        dirichletFirstEigenvalue_le_div_of_testFunction (φ k) hφ_ne
    exact ge_of_tendsto hquot_lim hev_le
  exact le_antisymm hle_left hle_right

private lemma exists_normalized_dirichlet_w1p0 {m : ℕ} {K : Set (Euc (m + 1))}
    (hK_bdd : Bornology.IsBounded K) (hK_int : (interior K).Nonempty) :
    ∃ u₀ : TauCeti.W1p0 volume (⟨interior K, isOpen_interior⟩ : Opens (Euc (m + 1))) 2,
      ‖TauCeti.W1p.value u₀.1‖ = 1 ∧
      ‖TauCeti.W1p.gradient u₀.1‖ ^ 2 = dirichletFirstEigenvalue K := by
  let ΩK : Opens (Euc (m + 1)) := ⟨interior K, isOpen_interior⟩
  refine (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (Omega := ΩK)
    (hK_bdd.subset interior_subset)).elim fun hcoeff hcoercive ↦ ?_
  refine (exists_normalized_firstDirichletEigenfunction ΩK (hK_bdd.subset interior_subset)
    hK_int hcoeff hcoercive).elim fun u₀ hu₀ ↦ ⟨u₀, hu₀.1, ?_⟩
  exact hu₀.2.trans (dirichletFirstEigenvalue_eq_firstDirichletEigenvalue hK_bdd hK_int hcoeff
    hcoercive).symm

/-- Positivity of `dirichletFirstEigenvalue` on bounded domains with nonempty interior in
$\mathbb{R}^{m+1}$. -/
theorem dirichletFirstEigenvalue_pos {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hK_bdd : Bornology.IsBounded K) (hK_int : (interior K).Nonempty) :
    0 < dirichletFirstEigenvalue K := by
  let Ω : Opens (Euc (m + 1)) := ⟨interior K, isOpen_interior⟩
  refine (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (Omega := Ω)
    (hK_bdd.subset interior_subset)).elim fun hcoeff hcoercive ↦ ?_
  simpa only [dirichletFirstEigenvalue_eq_firstDirichletEigenvalue hK_bdd hK_int hcoeff hcoercive]
    using TauCeti.PDE.firstDirichletEigenvalue_pos hcoeff hcoercive
      (hK_bdd.subset interior_subset) energyFormH1_laplacian_symm hK_int

private lemma continuous_of_contDiffOn_of_contDiff_sq {K : Set (Euc d)} {ψ : Euc d → ℝ}
    (hψ_cd : ContDiffOn ℝ 1 ψ (interior K)) (hπ_cd : ContDiff ℝ 1 (fun x ↦ ψ x ^ 2))
    (hψ_supp : Function.support ψ ⊆ interior K) : Continuous ψ := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ interior K
  · exact hψ_cd.continuousOn.continuousAt (isOpen_interior.mem_nhds hx)
  · have hψx : ψ x = 0 := Function.notMem_support.mp fun h ↦ hx (hψ_supp h)
    have hsq_cont : ContinuousAt (fun y ↦ ψ y ^ 2) x := hπ_cd.continuous.continuousAt
    rw [ContinuousAt, hψx, Metric.tendsto_nhds]
    intro ε hε
    have hball : ∀ᶠ y in 𝓝 x, dist (ψ y ^ 2) (ψ x ^ 2) < ε ^ 2 :=
      (Metric.tendsto_nhds.mp hsq_cont) (ε ^ 2) (sq_pos_of_pos hε)
    filter_upwards [hball] with y hy
    rw [hψx, zero_pow two_ne_zero, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hy
    rw [Real.dist_eq, sub_zero]
    by_contra hnot
    rw [not_lt] at hnot
    nlinarith [sq_abs (ψ y)]

/-- Trace of the Fisher information matrix of a normalized variational eigenfunction
$\psi \in C^1(\mathrm{int}(K))$ with $\psi^2 \in C^1(\mathbb{R}^d)$ and
$\mathrm{supp}(\psi) \subseteq \mathrm{int}(K)$. -/
theorem trace_fisherInfoMatrix_eigenfunction_eq {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cd1 : ContDiffOn ℝ 1 ψ (interior K)) (hπ_cd1 : ContDiff ℝ 1 (fun x ↦ ψ x ^ 2))
    (hψ_supp : Function.support ψ ⊆ interior K) (hψ_int : ∫ x, ψ x ^ 2 = 1)
    (hψ_grad_int : IntegrableOn (fun x ↦ ‖gradient ψ x‖ ^ 2) (interior K))
    (hψ_grad : ∫ x in interior K, ‖gradient ψ x‖ ^ 2 = dirichletFirstEigenvalue K) :
    (fisherInfoMatrix (fun x ↦ ψ x ^ 2)).trace = 4 * dirichletFirstEigenvalue K := by
  rw [trace_fisherInfoMatrix_sq_eq_of_interior hψ_cd1 hπ_cd1 hψ_supp hψ_int hψ_grad_int, hψ_grad]

/-- Classical PDE form of the Dirichlet energy and Fisher trace identities: on a bounded set
$K \subseteq \mathbb{R}^{m+1}$, any $L^2$-normalized function $\psi \in C^2(\mathrm{int}(K))$
with $\psi^2 \in C^1(\mathbb{R}^{m+1})$ and $\mathrm{supp}(\psi) \subseteq \mathrm{int}(K)$ that
solves $\Delta \psi = -\lambda_1(K)\psi$ on $\mathrm{int}(K)$ has Dirichlet energy $\lambda_1(K)$
and satisfies $\mathrm{tr}\,\mathcal{I}_{\psi^2} = 4\lambda_1(K)$. -/
theorem trace_fisherInfoMatrix_eigenfunction_eq_of_pde {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK_bdd : Bornology.IsBounded K)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hψ_cd2 : ContDiffOn ℝ 2 ψ (interior K))
    (hπ_cd1 : ContDiff ℝ 1 (fun x ↦ ψ x ^ 2)) (hψ_supp : Function.support ψ ⊆ interior K)
    (hψ_int : ∫ x, ψ x ^ 2 = 1)
    (hψ_pde : ∀ x ∈ interior K, Laplacian.laplacian ψ x = -dirichletFirstEigenvalue K * ψ x) :
    ∫ x in interior K, ‖gradient ψ x‖ ^ 2 = dirichletFirstEigenvalue K ∧
      (fisherInfoMatrix (fun x ↦ ψ x ^ 2)).trace = 4 * dirichletFirstEigenvalue K := by
  let Ω : Opens (Euc (m + 1)) := ⟨interior K, isOpen_interior⟩
  have hψ_bdd : Bornology.IsBounded (Ω : Set (Euc (m + 1))) := hK_bdd.subset interior_subset
  have hψ_cd1 : ContDiffOn ℝ 1 ψ (interior K) := hψ_cd2.of_le one_le_two
  have hψ_cont_cl : ContinuousOn ψ (closure (Ω : Set (Euc (m + 1)))) :=
    (continuous_of_contDiffOn_of_contDiff_sq hψ_cd1 hπ_cd1 hψ_supp).continuousOn
  have hψ_frontier : ∀ x ∈ frontier (Ω : Set (Euc (m + 1))), ψ x = 0 := fun x hx ↦
    Function.notMem_support.mp fun h ↦ hx.2 (by simpa [Ω, interior_interior] using hψ_supp h)
  obtain ⟨u, hu_val, hu_eq⟩ := TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := volume) (Omega := Ω) hψ_bdd hψ_cd2 hψ_cont_cl hψ_frontier hψ_pde
  have hu_weak : TauCeti.HasWeakFDerivOn volume Ω ψ
      (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x)) :=
    (TauCeti.W1p.hasWeakFDerivOn (u : TauCeti.W1p volume Ω 2)).congr_ae hu_val
  have hcl_weak : TauCeti.HasWeakFDerivOn volume Ω ψ (fun x ↦ innerSL ℝ (gradient ψ x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hψ_cd1
  have hgrad_ae : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict Ω]
      gradient ψ := by
    filter_upwards [hu_weak.ae_eq hcl_weak] with x hx
    exact innerSL_inj.mp hx
  have hval_ae2 : (fun x ↦ (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x) ^ 2)
      =ᵐ[volume.restrict Ω] fun x ↦ ψ x ^ 2 :=
    hu_val.mono fun x hx ↦ by dsimp only; rw [hx]
  have hval_sq : ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ^ 2 = 1 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, integral_congr_ae hval_ae2]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hψ0 : ψ x = 0 := Function.notMem_support.mp fun h ↦ hx (hψ_supp h)
      simp [hψ0], hψ_int]
  have hgrad_ae2 : (fun x ↦ ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2)
      =ᵐ[volume.restrict Ω] fun x ↦ ‖gradient ψ x‖ ^ 2 :=
    hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx]
  have hψ_grad_int : IntegrableOn (fun x ↦ ‖gradient ψ x‖ ^ 2) (interior K) :=
    ((Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))).norm.integrable_sq).congr
      hgrad_ae2
  have hgrad_sq : ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 =
      ∫ x in interior K, ‖gradient ψ x‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, integral_congr_ae hgrad_ae2]
    rfl
  have heq_u := hu_eq u
  rw [energyFormH1_laplacian_self, real_inner_self_eq_norm_sq, hgrad_sq, hval_sq, mul_one] at heq_u
  refine ⟨heq_u, trace_fisherInfoMatrix_eigenfunction_eq hψ_cd1 hπ_cd1 hψ_supp hψ_int hψ_grad_int
    heq_u⟩

end DirichletEigenvalue

section IsotropicRandomWalk

private lemma integral_sq_sub_le_l2_prod {d : ℕ} (f g : Euc d → ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, |f x ^ 2 - g x ^ 2| ≤
      Real.sqrt (∫ x, (f x - g x) ^ 2) * Real.sqrt (∫ x, (f x + g x) ^ 2) := by
  have hfg_sub : MemLp (fun x ↦ |f x - g x|) (ENNReal.ofReal 2) volume := by
    simpa using (hf.sub hg).norm
  have hfg_add : MemLp (fun x ↦ |f x + g x|) (ENNReal.ofReal 2) volume := by
    simpa using (hf.add hg).norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hfg_sub hfg_add
  have hlhs : (fun x ↦ |f x ^ 2 - g x ^ 2|) = fun x ↦ ‖|f x - g x|‖ * ‖|f x + g x|‖ :=
    funext fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_abs, ← abs_mul,
        show (f x - g x) * (f x + g x) = f x ^ 2 - g x ^ 2 by ring]
  rw [hlhs]
  refine hcs.trans_eq ?_
  congr 1 <;> [simp only [Real.rpow_two, Real.norm_eq_abs, abs_abs, sq_abs,
    ← Real.sqrt_eq_rpow]; simp only [Real.rpow_two, Real.norm_eq_abs, abs_abs, sq_abs,
    ← Real.sqrt_eq_rpow]]

private lemma l1_shift_sq_le_testFunction {d : ℕ} (φ : 𝓓((⊤ : Opens (Euc d)), ℝ)) (δ : Euc d) :
    ∫ x, |(φ (x + δ)) ^ 2 - (φ x) ^ 2| ≤
      2 * Real.sqrt (∫ x, (φ x) ^ 2) *
        Real.sqrt (∫ x, (inner ℝ (gradient (φ : Euc d → ℝ) x) δ) ^ 2) := by
  let f : Euc d → ℝ := fun x ↦ (φ x) ^ 2
  have hf_cd : ContDiff ℝ 1 f := (φ.contDiff.of_le (by simp)).pow 2
  have hgrad_f : ∀ y, fderiv ℝ f y δ = 2 * φ y * inner ℝ (gradient (φ : Euc d → ℝ) y) δ :=
    fun y ↦ by
      rw [← inner_gradient_left, gradient_sq_apply (φ.contDiff.of_le (by simp)) y,
        real_inner_smul_left, mul_assoc]
  have hcont_g : Continuous (fun y ↦ 2 * φ y * inner ℝ (gradient (φ : Euc d → ℝ) y) δ) :=
    (continuous_const.mul φ.continuous).mul
      ((continuous_gradient_of_contDiff (φ.contDiff.of_le (by simp))).inner continuous_const)
  have hcs_g : HasCompactSupport (fun y ↦ 2 * φ y * inner ℝ (gradient (φ : Euc d → ℝ) y) δ) :=
    (φ.hasCompactSupport.mul_left).mul_right
  have hint_g : Integrable (fun y ↦ |2 * φ y * inner ℝ (gradient (φ : Euc d → ℝ) y) δ|) :=
    hcont_g.abs.integrable_of_hasCompactSupport (hcs_g.comp_left (g := abs) abs_zero)
  have hφ_sq_int : Integrable (fun y ↦ (φ y) ^ 2) :=
    (φ.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mono fun x hx ↦ by
        simp only [Function.mem_support, ne_eq] at hx ⊢
        exact fun h0 ↦ hx (by simp [h0]))
  have hint_diff : Integrable (fun x ↦ |(φ (x + δ)) ^ 2 - (φ x) ^ 2|) :=
    ((hφ_sq_int.comp_add_right δ).sub hφ_sq_int).abs
  have hl1_le : ∫ x, |(φ (x + δ)) ^ 2 - (φ x) ^ 2| ≤
      ∫ x, |2 * φ x * inner ℝ (gradient (φ : Euc d → ℝ) x) δ| := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun _ ↦ abs_nonneg _)]
    simpa only [Real.eNorm_eq_ofReal_abs] using calc
      ∫⁻ x, ‖f (x + δ) - f x‖ₑ
        ≤ ∫⁻ x, ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ‖2 * φ (x + t • δ) * inner ℝ (gradient (φ : Euc d → ℝ) (x + t • δ)) δ‖ₑ :=
          lintegral_mono fun x ↦ (TauCeti.enorm_sub_le_lintegral_enorm_fderiv_apply (u := f) x δ
            fun t _ ↦ (hf_cd.differentiable one_ne_zero) (x + t • δ)).trans_eq
            (setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [hgrad_f])
      _ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ∫⁻ x,
            ‖2 * φ (x + t • δ) * inner ℝ (gradient (φ : Euc d → ℝ) (x + t • δ)) δ‖ₑ :=
          lintegral_lintegral_swap ((hcont_g.comp (continuous_fst.add
            (continuous_snd.smul continuous_const))).measurable.eNorm).aemeasurable
      _ = ∫⁻ _ in Set.Icc (0 : ℝ) 1, ∫⁻ x,
            ‖2 * φ x * inner ℝ (gradient (φ : Euc d → ℝ) x) δ‖ₑ :=
          setLIntegral_congr_fun measurableSet_Icc fun t _ ↦
            lintegral_add_right_eq_self
              (fun x ↦ ‖2 * φ x * inner ℝ (gradient (φ : Euc d → ℝ) x) δ‖ₑ) (t • δ)
      _ = ∫⁻ x, ‖2 * φ x * inner ℝ (gradient (φ : Euc d → ℝ) x) δ‖ₑ := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hmem1 : MemLp (fun x ↦ |(φ : Euc d → ℝ) x|) (ENNReal.ofReal 2) volume := by
    simpa using (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).norm
  have hmem2 : MemLp (fun x ↦ |inner ℝ (gradient (φ : Euc d → ℝ) x) δ|)
      (ENNReal.ofReal 2) volume := by
    have hcont_i : Continuous (fun x ↦ inner ℝ (gradient (φ : Euc d → ℝ) x) δ) :=
      (continuous_gradient_of_contDiff (φ.contDiff.of_le (by simp))).inner continuous_const
    have hcs_i : HasCompactSupport (fun x ↦ inner ℝ (gradient (φ : Euc d → ℝ) x) δ) := by
      refine φ.hasCompactSupport.mono' fun x hx ↦ ?_
      by_contra h
      exact hx (show inner ℝ (gradient (φ : Euc d → ℝ) x) δ = 0 by
        rw [TauCeti.gradient_of_notMem_tsupport h, inner_zero_left])
    simpa using (hcont_i.memLp_of_hasCompactSupport hcs_i).norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hmem1 hmem2
  have hpt : (fun x ↦ |2 * φ x * inner ℝ (gradient (φ : Euc d → ℝ) x) δ|) =
      fun x ↦ 2 * (‖|φ x|‖ * ‖|inner ℝ (gradient (φ : Euc d → ℝ) x) δ|‖) := funext fun x ↦ by
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  refine hl1_le.trans ?_
  rw [hpt, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hcs (by norm_num)).trans_eq ?_
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_abs, sq_abs, ← Real.sqrt_eq_rpow, mul_assoc]

private lemma l1_shift_sq_le_of_w1p {d : ℕ} (U : TauCeti.W1p0 volume (⊤ : Opens (Euc d)) 2)
    (δ : Euc d) :
    ∫ x, |(TauCeti.W1p.value (U : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2) (x + δ)) ^ 2 -
        (TauCeti.W1p.value (U : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2) x) ^ 2| ≤
      2 * ‖TauCeti.W1p.value (U : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2)‖ *
        Real.sqrt (∫ x, (inner ℝ
          (TauCeti.W1p.gradient (U : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2) x) δ) ^ 2) := by
  let U' : TauCeti.W1p volume (⊤ : Opens (Euc d)) 2 := U
  have hU_mem : U' ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact U.2
  rw [Metric.mem_closure_iff] at hU_mem
  have hex : ∀ k : ℕ, ∃ φ : 𝓓((⊤ : Opens (Euc d)), ℝ),
      dist U' (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨y, ⟨φ, rfl⟩, hdist⟩ := hU_mem (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨φ, hdist⟩
  choose φ hφ_dist using hex
  have h_tend : Filter.Tendsto (fun k ↦ TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ k))
      Filter.atTop (𝓝 U') := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_comm]
    exact (hφ_dist k).trans_le (lt_of_le_of_lt (Nat.one_div_le_one_div hk) hN).le
  rw [TauCeti.W1p.tendsto_iff_value_gradient] at h_tend
  have hu_mem : MemLp (TauCeti.W1p.value U' : Euc d → ℝ) 2 volume :=
    TauCeti.W1p.memLp_value U'
  have hu_sq : Integrable (fun x ↦ (TauCeti.W1p.value U' x) ^ 2) := hu_mem.integrable_sq
  have hu_diff_int : Integrable
      (fun x ↦ |(TauCeti.W1p.value U' (x + δ)) ^ 2 - (TauCeti.W1p.value U' x) ^ 2|) :=
    ((hu_sq.comp_add_right δ).sub hu_sq).abs
  let uk : ℕ → TauCeti.W1p volume (⊤ : Opens (Euc d)) 2 :=
    fun k ↦ TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ k)
  have huk_mem : ∀ k, MemLp (TauCeti.W1p.value (uk k) : Euc d → ℝ) 2 volume := fun k ↦
    TauCeti.W1p.memLp_value (uk k)
  have hlhs_tend : Filter.Tendsto (fun k ↦ ∫ x, |(φ k (x + δ)) ^ 2 - (φ k x) ^ 2|)
      Filter.atTop (𝓝 (∫ x,
        |(TauCeti.W1p.value U' (x + δ)) ^ 2 - (TauCeti.W1p.value U' x) ^ 2|)) := by
    have heq_k : ∀ k, ∫ x, |(φ k (x + δ)) ^ 2 - (φ k x) ^ 2| =
        ∫ x, |(TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value (uk k) x) ^ 2| :=
      fun k ↦ by
        have h1 : (fun x ↦ TauCeti.W1p.value (uk k) x) =ᵐ[volume] (φ k : Euc d → ℝ) :=
          TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ k)
        have h2 : (fun x ↦ TauCeti.W1p.value (uk k) (x + δ)) =ᵐ[volume] fun x ↦ φ k (x + δ) :=
          (measurePreserving_add_right volume δ).quasiMeasurePreserving.ae_eq_comp h1
        refine (integral_congr_ae ?_).symm
        filter_upwards [h1, h2] with x hx1 hx2
        rw [hx1, hx2]
    simp_rw [heq_k]
    rw [Metric.tendsto_atTop]
    have hnorm_sub : Filter.Tendsto
        (fun k ↦ ‖TauCeti.W1p.value (uk k) - TauCeti.W1p.value U'‖)
        Filter.atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h_tend.1
    have hnorm_bnd : Filter.Tendsto (fun k ↦ ‖TauCeti.W1p.value (uk k)‖)
        Filter.atTop (𝓝 ‖TauCeti.W1p.value U'‖) :=
      h_tend.1.norm
    let M : ℝ := ‖TauCeti.W1p.value U'‖ + 1
    have hM : ∀ᶠ k in Filter.atTop, ‖TauCeti.W1p.value (uk k)‖ ≤ M :=
      (hnorm_bnd.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    intro ε hε
    have hbound_prod : Filter.Tendsto (fun k ↦
        2 * ‖TauCeti.W1p.value (uk k) - TauCeti.W1p.value U'‖ * (2 * M))
        Filter.atTop (𝓝 0) := by
      simpa using (hnorm_sub.const_mul 2).mul_const (2 * M)
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [hM, hbound_prod.eventually (Iio_mem_nhds hε)] with k hkM hk_eps
    have huk_sq : Integrable (fun x ↦ (TauCeti.W1p.value (uk k) x) ^ 2) :=
      (huk_mem k).integrable_sq
    have huk_diff_int : Integrable
        (fun x ↦ |(TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value (uk k) x) ^ 2|) :=
      ((huk_sq.comp_add_right δ).sub huk_sq).abs
    have hdiff_k_lim : Integrable
        (fun x ↦ |(TauCeti.W1p.value (uk k) x) ^ 2 - (TauCeti.W1p.value U' x) ^ 2|) :=
      (huk_sq.sub hu_sq).abs
    have hdiff_shift : Integrable
        (fun x ↦ |(TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value U' (x + δ)) ^ 2|) :=
      hdiff_k_lim.comp_add_right δ
    have hdist_le : dist
        (∫ x, |(TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value (uk k) x) ^ 2|)
        (∫ x, |(TauCeti.W1p.value U' (x + δ)) ^ 2 - (TauCeti.W1p.value U' x) ^ 2|) ≤
        ∫ x, (|(TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value U' (x + δ)) ^ 2| +
          |(TauCeti.W1p.value (uk k) x) ^ 2 - (TauCeti.W1p.value U' x) ^ 2|) := by
      rw [Real.dist_eq, ← integral_sub huk_diff_int hu_diff_int]
      refine (abs_integral_le_integral_abs).trans
        (integral_mono (huk_diff_int.sub hu_diff_int).abs (hdiff_shift.add hdiff_k_lim) fun x ↦ ?_)
      calc |(|(TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value (uk k) x) ^ 2| -
              |(TauCeti.W1p.value U' (x + δ)) ^ 2 - (TauCeti.W1p.value U' x) ^ 2|)|
        _ ≤ |((TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value (uk k) x) ^ 2) -
              ((TauCeti.W1p.value U' (x + δ)) ^ 2 - (TauCeti.W1p.value U' x) ^ 2)| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = |((TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value U' (x + δ)) ^ 2) -
              ((TauCeti.W1p.value (uk k) x) ^ 2 - (TauCeti.W1p.value U' x) ^ 2)| := by
            congr 1; ring
        _ ≤ |(TauCeti.W1p.value (uk k) (x + δ)) ^ 2 - (TauCeti.W1p.value U' (x + δ)) ^ 2| +
              |(TauCeti.W1p.value (uk k) x) ^ 2 - (TauCeti.W1p.value U' x) ^ 2| :=
            abs_sub _ _
    rw [integral_add hdiff_shift hdiff_k_lim, integral_add_right_eq_self
      (fun x ↦ |(TauCeti.W1p.value (uk k) x) ^ 2 - (TauCeti.W1p.value U' x) ^ 2|) δ,
      ← two_mul] at hdist_le
    have hcs_kl := integral_sq_sub_le_l2_prod
      (TauCeti.W1p.value (uk k)) (TauCeti.W1p.value U') (huk_mem k) hu_mem
    have hsub_sq : ∫ x, (TauCeti.W1p.value (uk k) x - TauCeti.W1p.value U' x) ^ 2 =
        ‖TauCeti.W1p.value (uk k) - TauCeti.W1p.value U'‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      simp only [Opens.coe_top, Measure.restrict_univ]
      refine integral_congr_ae ?_
      have hsub := Lp.coeFn_sub (TauCeti.W1p.value (uk k)) (TauCeti.W1p.value U')
      simp only [Opens.coe_top, Measure.restrict_univ] at hsub
      filter_upwards [hsub] with x hx
      rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    have hadd_sq : ∫ x, (TauCeti.W1p.value (uk k) x + TauCeti.W1p.value U' x) ^ 2 =
        ‖TauCeti.W1p.value (uk k) + TauCeti.W1p.value U'‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      simp only [Opens.coe_top, Measure.restrict_univ]
      refine integral_congr_ae ?_
      have hadd := Lp.coeFn_add (TauCeti.W1p.value (uk k)) (TauCeti.W1p.value U')
      simp only [Opens.coe_top, Measure.restrict_univ] at hadd
      filter_upwards [hadd] with x hx
      rw [hx, Pi.add_apply, Real.norm_eq_abs, sq_abs]
    rw [hsub_sq, hadd_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs_kl
    have hadd_le : ‖TauCeti.W1p.value (uk k) + TauCeti.W1p.value U'‖ ≤ 2 * M :=
      (norm_add_le _ _).trans (by linarith)
    have hk_tot : 2 * ∫ x, |(TauCeti.W1p.value (uk k) x) ^ 2 - (TauCeti.W1p.value U' x) ^ 2| ≤
        2 * ‖TauCeti.W1p.value (uk k) - TauCeti.W1p.value U'‖ * (2 * M) := by
      calc 2 * ∫ x, |(TauCeti.W1p.value (uk k) x) ^ 2 - (TauCeti.W1p.value U' x) ^ 2|
        _ ≤ 2 * (‖TauCeti.W1p.value (uk k) - TauCeti.W1p.value U'‖ *
            ‖TauCeti.W1p.value (uk k) + TauCeti.W1p.value U'‖) := by gcongr
        _ ≤ 2 * (‖TauCeti.W1p.value (uk k) - TauCeti.W1p.value U'‖ * (2 * M)) := by gcongr
        _ = _ := by ring
    exact hdist_le.trans_lt (hk_tot.trans_lt hk_eps)
  let Tδ : Lp (Euc d) 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) :=
    (innerSL ℝ δ).compLpL 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))
  have hTδ_norm : ∀ g : Lp (Euc d) 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))),
      ‖Tδ g‖ = Real.sqrt (∫ x, (inner ℝ (g x) δ) ^ 2) := fun g ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (Tδ g)), ← Lp.integral_norm_sq_eq_norm_sq (Tδ g)]
    simp only [Opens.coe_top, Measure.restrict_univ]
    congr 1
    refine integral_congr_ae ?_
    have hvol : volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)) = volume := by
      simp only [Opens.coe_top, Measure.restrict_univ]
    have hcomp : (Tδ g : Euc d → ℝ) =ᵐ[volume] fun x ↦ (innerSL ℝ δ) (g x) :=
      Eq.mp (congrArg (fun ν ↦ (Tδ g : Euc d → ℝ) =ᵐ[ν] fun x ↦ (innerSL ℝ δ) (g x)) hvol)
        ((innerSL ℝ δ).coeFn_compLpL g)
    filter_upwards [hcomp] with x hx
    rw [hx, innerSL_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
  have hrhs_tend : Filter.Tendsto (fun k ↦ 2 * Real.sqrt (∫ x, (φ k x) ^ 2) *
        Real.sqrt (∫ x, (inner ℝ (gradient (φ k : Euc d → ℝ) x) δ) ^ 2))
      Filter.atTop (𝓝 (2 * ‖TauCeti.W1p.value U'‖ *
        Real.sqrt (∫ x, (inner ℝ (TauCeti.W1p.gradient U' x) δ) ^ 2))) := by
    have heq_rhs : ∀ k, 2 * Real.sqrt (∫ x, (φ k x) ^ 2) *
          Real.sqrt (∫ x, (inner ℝ (gradient (φ k : Euc d → ℝ) x) δ) ^ 2) =
        2 * ‖TauCeti.W1p.value (uk k)‖ * ‖Tδ (TauCeti.W1p.gradient (uk k))‖ := by
      intro k
      have h1 : Real.sqrt (∫ x, (φ k x) ^ 2) = ‖TauCeti.W1p.value (uk k)‖ := by
        rw [← norm_value_ofTestFunctionₗ_sq, Real.sqrt_sq (norm_nonneg _)]
      have h2 : ∫ x, (inner ℝ (gradient (φ k : Euc d → ℝ) x) δ) ^ 2 =
          ∫ x, (inner ℝ (TauCeti.W1p.gradient (uk k) x) δ) ^ 2 := by
        refine (integral_congr_ae ?_).symm
        filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ k)]
          with x hx
        dsimp only [uk]
        rw [hx]
      rw [h1, hTδ_norm, h2]
    simp_rw [heq_rhs]
    have hT_tend := (Tδ.continuous.tendsto _).comp h_tend.2
    rw [← hTδ_norm]
    exact (h_tend.1.norm.const_mul 2).mul hT_tend.norm
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Filter.Eventually.of_forall fun k ↦ l1_shift_sq_le_testFunction (φ k) δ)

private lemma integrable_gradient_coord_mul {d : ℕ}
    (g : Lp (Euc d) 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))))
    (i₁ i₂ : Fin d) : Integrable (fun x ↦ g x i₁ * g x i₂) := by
  have hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp g).norm.integrable_sq
  have hg_meas : AEStronglyMeasurable (g : Euc d → Euc d) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp g).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x ↦ g x i₁ * g x i₂) volume :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₁).comp_aestronglyMeasurable hg_meas).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₂).comp_aestronglyMeasurable hg_meas)
  refine hg_sq.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |g x i₁| * |g x i₂|
    _ ≤ ‖g x‖ * ‖g x‖ := mul_le_mul
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g x) i₁)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g x) i₂)
        (abs_nonneg _) (norm_nonneg _)
    _ = ‖g x‖ ^ 2 := (sq _).symm

private lemma integral_inner_sq_coord_sum {d : ℕ}
    (g : Lp (Euc d) 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))) (δ : Euc d) :
    ∫ x, (inner ℝ (g x) δ) ^ 2 =
      ∑ i₁ : Fin d, ∑ i₂ : Fin d, (δ i₁ * δ i₂) * ∫ x, g x i₁ * g x i₂ := by
  have hint_ij : ∀ i₁ i₂ : Fin d, Integrable (fun x ↦ (δ i₁ * δ i₂) * (g x i₁ * g x i₂)) :=
    fun i₁ i₂ ↦ (integrable_gradient_coord_mul g i₁ i₂).const_mul _
  have hpt : (fun x ↦ (inner ℝ (g x) δ) ^ 2) =
      fun x ↦ ∑ i₁ : Fin d, ∑ i₂ : Fin d, (δ i₁ * δ i₂) * (g x i₁ * g x i₂) := funext fun x ↦ by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    ring
  rw [hpt, integral_finsetSum Finset.univ fun i₁ _ ↦
    integrable_finsetSum Finset.univ fun i₂ _ ↦ hint_ij i₁ i₂]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i₂ _ ↦ hint_ij i₁ i₂]
  refine Finset.sum_congr rfl fun i₂ _ ↦ integral_const_mul _ _

private lemma continuous_inner_sq_integral {d : ℕ}
    (g : Lp (Euc d) 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d)))) :
    Continuous fun δ : Euc d ↦ ∫ x, (inner ℝ (g x) δ) ^ 2 := by
  have hcont : Continuous fun δ : Euc d ↦
      ∑ i₁ : Fin d, ∑ i₂ : Fin d, (δ i₁ * δ i₂) * ∫ x, g x i₁ * g x i₂ :=
    continuous_finsetSum _ fun i₁ _ ↦ continuous_finsetSum _ fun i₂ _ ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₁).mul
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₂)).mul continuous_const)
  exact hcont.congr fun δ ↦ (integral_inner_sq_coord_sum g δ).symm

private lemma half_integral_le_sqrt_of_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) {lam : ℝ}
    (hsq : ∫ ω, f ω ^ 2 ∂P = 4 * lam) :
    (1 / 2 : ℝ) * ∫ ω, f ω ∂P ≤ Real.sqrt lam := by
  set C : ℝ := ∫ ω, f ω ∂P
  have hvar_nonneg : 0 ≤ ∫ ω, (f ω - C) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - C) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * C * f ω + C ^ 2 :=
    funext fun ω ↦ by ring
  rw [hexp, integral_add (f := fun ω ↦ f ω ^ 2 - 2 * C * f ω) (g := fun _ ↦ C ^ 2)
      (hf2.sub (hf.const_mul (2 * C))) (integrable_const (C ^ 2)),
    integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * C * f ω)
      hf2 (hf.const_mul (2 * C)), integral_const_mul, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, hsq] at hvar_nonneg
  have hC_sq_le : C ^ 2 ≤ 4 * lam := by linarith
  have hC_le : C ≤ Real.sqrt (4 * lam) := Real.le_sqrt_of_sq_le hC_sq_le
  rw [show (4 : ℝ) * lam = 2 ^ 2 * lam by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hC_le
  linarith

/-- **Isotropic random walk corollary**: for any compact convex centrally symmetric set $K$ with
nonempty interior and any independent symmetric isotropic random vectors $v_1, \dots, v_n$ in
$\mathbb{R}^d$, there exists a measurable deterministic causal online discarding rule keeping all
accepted partial sums inside $2K$ while discarding at most $\sqrt{\lambda_1(K)}\,n$ steps in
expectation. -/
theorem corollary_isotropic_random_walk {d n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hv_indep : iIndepFun v P)
    (hv_meas : ∀ j, AEMeasurable (v j) P)
    (hv_symm : ∀ j, P.map (v j) = P.map (fun ω ↦ -(v j ω)))
    (hv_iso : ∀ j (i₁ i₂ : Fin d),
      ∫ ω, v j ω i₁ * v j ω i₂ ∂P = if i₁ = i₂ then 1 else 0) :
    ∃ accept : (k : Fin n) → (Fin (k.1 + 1) → EuclideanSpace ℝ (Fin d)) → Bool,
      (∀ k : Fin n, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ v j ω) : ℝ)) P ∧
      (∀ ω (k : Fin n), metroAcceptedSum accept (fun j ↦ v j ω) k ∈ (2 : ℝ) • K) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ v j ω) : ℝ) ∂P ≤
        Real.sqrt (dirichletFirstEigenvalue K) * n := by
  cases d with
  | zero =>
    refine ⟨fun _ _ ↦ true, fun _ ↦ measurable_const,
      integrable_metroDiscardedCount_of_measurable (fun _ ↦ measurable_const) hv_meas,
      fun ω k ↦ ?_, ?_⟩
    · have h0 : metroAcceptedSum (fun _ _ ↦ true) (fun j ↦ v j ω) k = 0 := by
        rw [metroAcceptedSum_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        ext i; exact Fin.elim0 i
      rw [h0]
      obtain ⟨x₀, hx₀⟩ := hK_int
      have hK0 : (0 : Euc 0) ∈ K := by
        simpa [smul_neg, add_neg_cancel] using hK_conv (interior_subset hx₀)
          (hK_symm x₀ (interior_subset hx₀)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      exact ⟨0, hK0, by simp⟩
    · have hcnt : ∀ ω, metroDiscardedCount (fun _ _ ↦ true) (fun j ↦ v j ω) = 0 := fun ω ↦ by
        rw [metroDiscardedCount_def]
        simp
      simp only [hcnt, Nat.cast_zero, integral_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  | succ m =>
    refine (exists_normalized_dirichlet_w1p0 hK_cpt.isBounded hK_int).elim fun u₀ hu₀ ↦ ?_
    let U₀ : TauCeti.W1p0 volume (⊤ : Opens (Euc (m + 1))) 2 :=
      TauCeti.W1p0.extendByZeroL le_top u₀
    let U₀' : TauCeti.W1p volume (⊤ : Opens (Euc (m + 1))) 2 := U₀
    have hU₀_val_norm : ‖TauCeti.W1p.value U₀'‖ = 1 := by
      rw [TauCeti.W1p0.norm_value_extendByZeroL]; exact hu₀.1
    have hU₀_grad_norm : ‖TauCeti.W1p.gradient U₀'‖ ^ 2 = dirichletFirstEigenvalue K := by
      rw [TauCeti.W1p0.norm_gradient_extendByZeroL]; exact hu₀.2
    let u_rep : Euc (m + 1) → ℝ := (interior K).indicator (TauCeti.W1p.value U₀')
    let π : Euc (m + 1) → ℝ := fun x ↦ (u_rep x) ^ 2
    have hπ_meas : Measurable π :=
      ((Lp.stronglyMeasurable _).measurable.indicator isOpen_interior.measurableSet).pow_const 2
    have hπ_nonneg : ∀ x, 0 ≤ π x := fun _ ↦ sq_nonneg _
    have hπ_supp : Function.support π ⊆ interior K := fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, π, u_rep,
        Set.indicator_apply_eq_zero, not_forall] at hx
      exact hx.1
    have hπ_ae : π =ᵐ[volume] fun x ↦ (TauCeti.W1p.value U₀' x) ^ 2 := by
      filter_upwards [TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl u₀] with x hx
      by_cases hxK : x ∈ interior K
      · dsimp only [π, u_rep]; rw [Set.indicator_of_mem hxK]
      · dsimp only [π, u_rep]; rw [Set.indicator_of_notMem hxK, zero_pow two_ne_zero]
        have hx0 : TauCeti.W1p.value U₀' x = 0 := hx hxK
        rw [hx0, zero_pow two_ne_zero]
    have hπ_int : ∫ x, π x = 1 := by
      rw [integral_congr_ae hπ_ae]
      have hsq : ∫ x, (TauCeti.W1p.value U₀' x) ^ 2 = ‖TauCeti.W1p.value U₀'‖ ^ 2 := by
        rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
        simp only [Opens.coe_top, Measure.restrict_univ]
      rw [hsq, hU₀_val_norm, one_pow]
    let g_rep := TauCeti.W1p.gradient U₀'
    let M : Fin (m + 1) → Fin (m + 1) → ℝ := fun i₁ i₂ ↦ ∫ x, g_rep x i₁ * g_rep x i₂
    let Q : Euc (m + 1) → ℝ := fun δ ↦ ∫ x, (inner ℝ (g_rep x) δ) ^ 2
    let B : Euc (m + 1) → ℝ := fun δ ↦ 2 * Real.sqrt (Q δ)
    have hQ_eq : ∀ δ, Q δ = ∑ i₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1), (δ i₁ * δ i₂) * M i₁ i₂ :=
      fun δ ↦ integral_inner_sq_coord_sum g_rep δ
    have hQ_cont : Continuous Q := continuous_inner_sq_integral g_rep
    have hB_meas : Measurable B := (continuous_const.mul hQ_cont.sqrt).measurable
    have hB_le : ∀ δ, ∫ x, |π (x + δ) - π x| ≤ B δ := fun δ ↦ by
      have hπ_shift : (fun x ↦ π (x + δ)) =ᵐ[volume] fun x ↦ (TauCeti.W1p.value U₀' (x + δ)) ^ 2 :=
        (measurePreserving_add_right volume δ).quasiMeasurePreserving.ae_eq_comp hπ_ae
      have hl1_eq : ∫ x, |π (x + δ) - π x| =
          ∫ x, |(TauCeti.W1p.value U₀' (x + δ)) ^ 2 - (TauCeti.W1p.value U₀' x) ^ 2| := by
        refine integral_congr_ae ?_
        filter_upwards [hπ_shift, hπ_ae] with x h1 h2
        rw [h1, h2]
      rw [hl1_eq]
      have h := l1_shift_sq_le_of_w1p U₀ δ
      change _ ≤ 2 * ‖TauCeti.W1p.value U₀'‖ * Real.sqrt (Q δ) at h
      rwa [hU₀_val_norm, mul_one] at h
    have hv_coord_sq_int : ∀ j (i : Fin (m + 1)), Integrable (fun ω ↦ v j ω i * v j ω i) P :=
      fun j i ↦ by
        by_contra hnot
        have h0 := integral_undef hnot
        rw [hv_iso j i i] at h0
        simp only [↓reduceIte] at h0
        norm_num at h0
    have hv_coord_mul_int : ∀ j (i₁ i₂ : Fin (m + 1)),
        Integrable (fun ω ↦ v j ω i₁ * v j ω i₂) P := fun j i₁ i₂ ↦ by
      have hm : AEStronglyMeasurable (fun ω ↦ v j ω i₁ * v j ω i₂) P :=
        (((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i₁).measurable.comp_aemeasurable
          (hv_meas j)).aestronglyMeasurable.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i₂).measurable.comp_aemeasurable
          (hv_meas j)).aestronglyMeasurable)
      refine (((hv_coord_sq_int j i₁).add (hv_coord_sq_int j i₂)).div_const 2).mono' hm
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|v j ω i₁| - |v j ω i₂|), sq_abs (v j ω i₁), sq_abs (v j ω i₂)]
    have hB_sq_int : ∀ j, Integrable (fun ω ↦ (B (v j ω)) ^ 2) P := fun j ↦ by
      have hpt : (fun ω ↦ (B (v j ω)) ^ 2) =
          fun ω ↦ 4 * ∑ i₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1),
            (v j ω i₁ * v j ω i₂) * M i₁ i₂ := funext fun ω ↦ by
        dsimp [B, M]
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          integral_inner_sq_coord_sum g_rep (v j ω)]
        norm_num
      rw [hpt]
      exact (integrable_finsetSum Finset.univ fun i₁ _ ↦
        integrable_finsetSum Finset.univ fun i₂ _ ↦
          (hv_coord_mul_int j i₁ i₂).mul_const _).const_mul 4
    have hB_int : ∀ j, Integrable (fun ω ↦ B (v j ω)) P := fun j ↦ by
      have hm : AEStronglyMeasurable (fun ω ↦ B (v j ω)) P :=
        (hB_meas.comp_aemeasurable (hv_meas j)).aestronglyMeasurable
      refine ((integrable_const (1 : ℝ)).add (hB_sq_int j)).mono' hm (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (B (v j ω) - 1)]
    have hB_sq_eval : ∀ j, ∫ ω, (B (v j ω)) ^ 2 ∂P = 4 * dirichletFirstEigenvalue K := fun j ↦ by
      have hpt : (fun ω ↦ (B (v j ω)) ^ 2) =
          fun ω ↦ 4 * ∑ i₁ : Fin (m + 1), ∑ i₂ : Fin (m + 1),
            (v j ω i₁ * v j ω i₂) * M i₁ i₂ := funext fun ω ↦ by
        dsimp [B, M]
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          integral_inner_sq_coord_sum g_rep (v j ω)]
        norm_num
      rw [hpt, integral_const_mul, integral_finsetSum Finset.univ fun i₁ _ ↦
        integrable_finsetSum Finset.univ fun i₂ _ ↦ (hv_coord_mul_int j i₁ i₂).mul_const _]
      simp_rw [integral_finsetSum Finset.univ fun i₂ _ ↦ (hv_coord_mul_int j _ i₂).mul_const _,
        integral_mul_const, hv_iso]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hM_sum : ∑ i₁ : Fin (m + 1), M i₁ i₁ = ‖g_rep‖ ^ 2 := by
        dsimp [M]
        rw [← integral_finsetSum Finset.univ fun i₁ _ ↦
          integrable_gradient_coord_mul g_rep i₁ i₁]
        have hnorm : ∫ x, ‖g_rep x‖ ^ 2 = ‖g_rep‖ ^ 2 := by
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            Lp.integral_norm_sq_eq_norm_sq g_rep
        rw [← hnorm]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
      rw [hM_sum, hU₀_grad_norm]
    have hB_mean_le : ∀ j, (1 / 2 : ℝ) * ∫ ω, B (v j ω) ∂P ≤
        Real.sqrt (dirichletFirstEigenvalue K) := fun j ↦
      half_integral_le_sqrt_of_sq_integral (hB_int j) (hB_sq_int j) (hB_sq_eval j)
    obtain ⟨accept, hacc_meas, hacc_int, hmem, hbd⟩ :=
      exists_deterministic_online_discard_bound_of_l1_le
        hK_conv hK_symm hK_int hπ_meas hπ_nonneg hπ_int hπ_supp hB_meas hB_le
        hv_indep hv_meas hv_symm hB_int
    refine ⟨accept, hacc_meas, hacc_int, hmem, hbd.trans ?_⟩
    rw [Finset.mul_sum]
    calc ∑ j : Fin n, (1 / 2 : ℝ) * ∫ ω, B (v j ω) ∂P
      _ ≤ ∑ _j : Fin n, Real.sqrt (dirichletFirstEigenvalue K) :=
          Finset.sum_le_sum fun j _ ↦ hB_mean_le j
      _ = Real.sqrt (dirichletFirstEigenvalue K) * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end IsotropicRandomWalk

section NonVacuity

/-- Closed unit square $[-1, 1]^2$ in $\mathbb{R}^2$ for concrete non-vacuity verification. -/
def unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x | ∀ i : Fin 2, |x i| ≤ 1 }

/-- Definitional unfolding of `Papers.arxiv_2605_13107.unitSquare2`. -/
theorem unitSquare2_def :
    unitSquare2 = { x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| ≤ 1 } := rfl

private lemma isCompact_unitSquare2 : IsCompact unitSquare2 := by
  have hclosed : IsClosed unitSquare2 := by
    rw [unitSquare2_def, show { x : Euc 2 | ∀ i : Fin 2, |x i| ≤ 1 } =
        ⋂ i : Fin 2, { x : Euc 2 | |x i| ≤ 1 } by ext x; simp]
    exact isClosed_iInter fun i ↦
      isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).abs) continuous_const
  have hsub : unitSquare2 ⊆ Metric.closedBall 0 2 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      have h0 : x 0 * x 0 ≤ 1 := by
        simpa [sq, sq_abs] using sq_le_sq' (abs_le.mp (hx 0)).1 (abs_le.mp (hx 0)).2
      have h1 : x 1 * x 1 ≤ 1 := by
        simpa [sq, sq_abs] using sq_le_sq' (abs_le.mp (hx 1)).1 (abs_le.mp (hx 1)).2
      linarith
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset hclosed hsub

private lemma convex_unitSquare2 : Convex ℝ unitSquare2 := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i|
    _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = 1 := by linarith

private lemma symm_unitSquare2 : ∀ x ∈ unitSquare2, -x ∈ unitSquare2 := fun x hx i ↦ by
  simpa [abs_neg] using hx i

private lemma interior_nonempty_unitSquare2 : (interior unitSquare2).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, fun x hx i ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one⟩⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact (PiLp.norm_apply_le x i).trans_lt hx |>.le

private def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]

private def fairBoolVec2Measure : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ ↦ fairBoolMeasure

private instance : IsProbabilityMeasure fairBoolVec2Measure := by
  rw [fairBoolVec2Measure]; infer_instance

/-- Product probability measure of independent fair coin-flip vectors on `Fin n → Fin 2 → Bool`.
-/
def rademacherVec2Measure (n : ℕ) : Measure (Fin n → Fin 2 → Bool) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma rademacherVec2Measure_eq (n : ℕ) :
    rademacherVec2Measure n = Measure.pi fun _ ↦ fairBoolVec2Measure := rfl

/-- Probability measure instance for `Papers.arxiv_2605_13107.rademacherVec2Measure`. -/
instance instIsProbabilityMeasureRademacherVec2Measure (n : ℕ) :
    IsProbabilityMeasure (rademacherVec2Measure n) := by
  rw [rademacherVec2Measure_eq]; infer_instance

/-- $j$-th two-dimensional Rademacher coordinate step vector $\pm 1 \in \mathbb{R}^2$ on
`Fin n → Fin 2 → Bool`. -/
def rademacherStep2 {n : ℕ} (j : Fin n) (ω : Fin n → Fin 2 → Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if ω j i then 1 else -1

private lemma fairBoolMeasure_map_not : fairBoolMeasure.map Bool.not = fairBoolMeasure := by
  rw [fairBoolMeasure, Measure.map_add _ _ .of_discrete,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' .of_discrete true, Measure.map_dirac' .of_discrete false]
  simp [add_comm]

private lemma fairBoolVec2Measure_map_not :
    fairBoolVec2Measure.map (fun b : Fin 2 → Bool ↦ fun i ↦ !b i) = fairBoolVec2Measure := by
  rw [fairBoolVec2Measure]
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [Measure.map_apply .of_discrete (.univ_pi fun _ ↦ .of_discrete)]
  have hpre : (fun b : Fin 2 → Bool ↦ fun i ↦ !b i) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ Bool.not ⁻¹' s i) := by
    ext b; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply .of_discrete .of_discrete, fairBoolMeasure_map_not]

private lemma integral_rademacherCoord_mul (i₁ i₂ : Fin 2) :
    ∫ b : Fin 2 → Bool, (if b i₁ then (1 : ℝ) else -1) * (if b i₂ then 1 else -1)
      ∂fairBoolVec2Measure = if i₁ = i₂ then 1 else 0 := by
  by_cases h : i₁ = i₂
  · subst h
    have h1 : (fun b : Fin 2 → Bool ↦ (if b i₁ then (1 : ℝ) else -1) *
        (if b i₁ then 1 else -1)) = fun _ ↦ (1 : ℝ) := funext fun b ↦ by
      cases b i₁ <;> norm_num
    rw [h1, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      mul_one]
    simp only [↓reduceIte]
  · rw [ite_eq_right fun heq ↦ (h heq).elim, integral_fintype Integrable.of_finite]
    have hmeas_b : ∀ b : Fin 2 → Bool,
        (fairBoolVec2Measure.real {b}) = (1 / 4 : ℝ) := fun b ↦ by
      rw [measureReal_def, fairBoolVec2Measure, show ({b} : Set (Fin 2 → Bool)) =
          Set.univ.pi (fun i ↦ {b i}) by ext x; simp [Set.mem_pi, funext_iff], Measure.pi_pi,
        Fin.prod_univ_two]
      have hsing : ∀ x : Bool, fairBoolMeasure {x} = (1 / 2 : ℝ≥0∞) := fun x ↦ by
        cases x <;> simp [fairBoolMeasure]
      rw [hsing (b 0), hsing (b 1)]
      norm_num
    simp_rw [smul_eq_mul, hmeas_b]
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      ⟨fun b ↦ (b 0, b 1), fun p i ↦ if i = 0 then p.1 else p.2,
        fun b ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have he_sum : ∀ f : (Fin 2 → Bool) → ℝ,
        ∑ b : Fin 2 → Bool, f b = ∑ p : Bool × Bool, f (e.symm p) :=
      fun f ↦ Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) fun b ↦ by simp
    rw [he_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all

/-- Non-vacuity check in $\mathbb{R}^2$: instantiates `corollary_isotropic_random_walk` on the unit
square $[-1, 1]^2$ with independent two-dimensional Rademacher-coordinate step vectors. -/
theorem nonvacuity_isotropic_random_walk_unitSquare2 (n : ℕ) :
    ∃ accept : (k : Fin n) → (Fin (k.1 + 1) → EuclideanSpace ℝ (Fin 2)) → Bool,
      (∀ k : Fin n, Measurable (accept k)) ∧
      Integrable (fun ω ↦ (metroDiscardedCount accept (fun j ↦ rademacherStep2 j ω) : ℝ))
        (rademacherVec2Measure n) ∧
      (∀ ω (k : Fin n),
        metroAcceptedSum accept (fun j ↦ rademacherStep2 j ω) k ∈ (2 : ℝ) • unitSquare2) ∧
      ∫ ω, (metroDiscardedCount accept (fun j ↦ rademacherStep2 j ω) : ℝ)
          ∂(rademacherVec2Measure n) ≤
        Real.sqrt (dirichletFirstEigenvalue unitSquare2) * n := by
  let g : (Fin 2 → Bool) → Euc 2 := fun b ↦ WithLp.toLp 2 fun i ↦ if b i then 1 else -1
  have hv_indep : iIndepFun (fun j ω ↦ rademacherStep2 (n := n) j ω) (rademacherVec2Measure n) := by
    rw [rademacherVec2Measure_eq]
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ b ↦ g b)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hv_meas : ∀ j : Fin n, AEMeasurable (rademacherStep2 (n := n) j) (rademacherVec2Measure n) :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have hlaw : ∀ j : Fin n, (rademacherVec2Measure n).map (fun ω : Fin n → Fin 2 → Bool ↦ ω j) =
      fairBoolVec2Measure := fun j ↦ by
    rw [rademacherVec2Measure_eq]
    exact (measurePreserving_eval (fun _ : Fin n ↦ fairBoolVec2Measure) j).map_eq
  have hv_symm : ∀ j : Fin n, (rademacherVec2Measure n).map (rademacherStep2 j) =
      (rademacherVec2Measure n).map (fun ω ↦ -(rademacherStep2 j ω)) := fun j ↦ by
    have h1 : (rademacherVec2Measure n).map (rademacherStep2 j) = fairBoolVec2Measure.map g := by
      rw [show rademacherStep2 (n := n) j = g ∘ (fun ω : Fin n → Fin 2 → Bool ↦ ω j) from rfl,
        ← Measure.map_map .of_discrete .of_discrete, hlaw j]
    have h2 : (rademacherVec2Measure n).map (fun ω ↦ -(rademacherStep2 j ω)) =
        fairBoolVec2Measure.map (fun b ↦ -(g b)) := by
      rw [show (fun ω ↦ -(rademacherStep2 (n := n) j ω)) =
          (fun b ↦ -(g b)) ∘ (fun ω : Fin n → Fin 2 → Bool ↦ ω j) from rfl,
        ← Measure.map_map .of_discrete .of_discrete, hlaw j]
    have hneg_g : (fun b : Fin 2 → Bool ↦ -(g b)) =
        g ∘ (fun b : Fin 2 → Bool ↦ fun i ↦ !b i) := funext fun b ↦ by
      ext i; cases hb : b i <;> simp [g, hb]
    rw [h1, h2, hneg_g, ← Measure.map_map .of_discrete .of_discrete,
      fairBoolVec2Measure_map_not]
  have hv_iso : ∀ (j : Fin n) (i₁ i₂ : Fin 2),
      ∫ ω, rademacherStep2 j ω i₁ * rademacherStep2 j ω i₂ ∂(rademacherVec2Measure n) =
        if i₁ = i₂ then 1 else 0 := fun j i₁ i₂ ↦ by
    have him := integral_map (μ := rademacherVec2Measure n)
      (φ := fun ω : Fin n → Fin 2 → Bool ↦ ω j)
      (f := fun b : Fin 2 → Bool ↦ (if b i₁ then (1 : ℝ) else -1) * (if b i₂ then 1 else -1))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [hlaw j] at him
    exact him.symm.trans (integral_rademacherCoord_mul i₁ i₂)
  exact corollary_isotropic_random_walk isCompact_unitSquare2 convex_unitSquare2
    symm_unitSquare2 interior_nonempty_unitSquare2 hv_indep hv_meas hv_symm hv_iso

end NonVacuity

end Papers.arxiv_2605_13107
