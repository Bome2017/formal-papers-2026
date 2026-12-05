module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nibedita Ghosh, "Analysis of an inexact
   Schwarz domain decomposition method in 3D", arXiv:2610.13793, https://arxiv.org/abs/2610.13793.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13793.KernelPositivity
public import Papers.arxiv_2610_13793.PoissonSphere

import PaperLib.Analysis.Approximation.LegendreProjection

/-!
# Inexact Local Solver $\Delta_1^{-1} P_N^1$ and Subball Maximum Principle (`arXiv:2610.13793`)

Formalizes the $L^2(\mathbb{S}^2)$-orthogonal projection $P_N^1$ onto $\mathcal{S}_N^1 = \Pi_N^3$,
its explicit continuous integral representative via $K_N(1, \langle \eta, \xi \rangle)$, the
inexact local Dirichlet solver $\Delta_1^{-1} P_N^1$ and its truncated-kernel integral
representation (`lemma:fmv`), the positivity subball $B_1^+(N) = \overline{B}_{r_N}(0)$, and the
subball maximum and comparison principles (`thm:nmp`) from Sections 5 and 5.1 of Nibedita Ghosh,
*Analysis of an inexact Schwarz domain decomposition method in 3D* (`arXiv:2610.13793`,
`main.tex`, lines 319–395 and 546–575).

## Main declarations

* Measure bridge & finite-dimensionality:
  `Papers.arxiv_2610_13793.memLp_toSphere_of_memLp_sphereMeasure3`,
  `Papers.arxiv_2610_13793.IsPiecewiseContOnSphere.memLp_toSphere`,
  `Papers.arxiv_2610_13793.instFiniteDimensionalSpherePolyLpSubmodule3`.
* Spherical harmonic projection $P_N^1$: `Papers.arxiv_2610_13793.sphericalHarmonicProjLp`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjLp_mem`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjLp_idempotent`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjLp_eq_self_iff`,
  `Papers.arxiv_2610_13793.inner_sub_sphericalHarmonicProjLp_eq_zero`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjLp_eq_starProjection`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjFun`,
  `Papers.arxiv_2610_13793.continuous_sphericalHarmonicProjFun`,
  `Papers.arxiv_2610_13793.coeFn_sphericalHarmonicProjLp`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjLp_toLp_eq`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjFun_eq_fourierLaplacePartialSumSphere`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjFun_const_one`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjFun_self_adjoint`,
  `Papers.arxiv_2610_13793.sphericalHarmonicProjFun_four_pi_mul_ballPoissonKernel`.
* Inexact local solver & `\label{lemma:fmv}`: `Papers.arxiv_2610_13793.inexactUnitBallSol`,
  `Papers.arxiv_2610_13793.inexactUnitBallSolExt`,
  `Papers.arxiv_2610_13793.harmonicOnNhd_inexactUnitBallSolExt`,
  `Papers.arxiv_2610_13793.continuousOn_closedBall_inexactUnitBallSolExt`,
  `Papers.arxiv_2610_13793.truncatedPoissonIntegral`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_eq_truncatedPoissonIntegral`,
  `Papers.arxiv_2610_13793.harmonic_iff_eq_truncatedPoissonIntegral`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_eq_sum_fourierLaplace`.
* Positivity subball & `\label{thm:nmp}`: `Papers.arxiv_2610_13793.positiveKernelSubball`,
  `Papers.arxiv_2610_13793.positiveKernelSubball_subset_unitBall3`,
  `Papers.arxiv_2610_13793.truncatedPoissonKernel_nonneg_of_mem_positiveKernelSubball`,
  `Papers.arxiv_2610_13793.integral_truncatedPoissonKernel_eq_one`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_mem_Icc_of_bdd`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_mem_Icc_of_isPiecewiseContOnSphere`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_smul_mem_Icc_of_isPiecewiseContOnSphere`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_le_of_ae_le_of_mem_positiveKernelSubball`,
  `Papers.arxiv_2610_13793.abs_inexactUnitBallSol_le_of_mem_positiveKernelSubball`.
* Witnesses: `Papers.arxiv_2610_13793.positiveKernelSubball_nonempty_of_four_le`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_const_one`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_coord_two`,
  `Papers.arxiv_2610_13793.inexactUnitBallSol_five_spike_witness`.

## Source correspondence

* `main.tex` (Sections 5 & 5.1, lines 319–395 and 546–575):
  - `\eqref{eqn:bsp}` (line 322): `MvPolynomial.spherePolyLpSubmodule 3 2 N`,
    `sphericalHarmonicProjLp`, `sphericalHarmonicProjLp_eq_starProjection`.
  - Lines 343, 378–394: `sphericalHarmonicProjFun_self_adjoint`,
    `sphericalHarmonicProjFun_four_pi_mul_ballPoissonKernel`,
    `inexactUnitBallSol_eq_truncatedPoissonIntegral`,
    `harmonic_iff_eq_truncatedPoissonIntegral`, `inexactUnitBallSol_eq_sum_fourierLaplace`.
  - Lines 548–570 (`\label{thm:nmp}`, `\eqref{eqn:ptk}`, `\eqref{eqn:atk}`, `\eqref{eqn:ulbtk}`):
    `positiveKernelSubball`, `truncatedPoissonKernel_nonneg_of_mem_positiveKernelSubball`,
    `integral_truncatedPoissonKernel_eq_one`,
    `inexactUnitBallSol_mem_Icc_of_isPiecewiseContOnSphere`,
    `inexactUnitBallSol_smul_mem_Icc_of_isPiecewiseContOnSphere`.

## Formalization Notes

None (for the formalized Section 5 / 5.1 identities and subball maximum principle; kernel
positivity and the subball bounds hold unconditionally for every $N \ge 4$).
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2610_13793

/-! ### Measure Bridge and Finite-Dimensionality of $\Pi_N^3$ -/

/-- Transfers `MemLp` from `sphereMeasure3` to `(volume : Measure E3).toSphere`. -/
theorem memLp_toSphere_of_memLp_sphereMeasure3 {F : Type*} [NormedAddCommGroup F]
    {f : UnitSphere3 → F} {p : ℝ≥0∞} (hf : MemLp f p sphereMeasure3) :
    MemLp f p (volume : Measure E3).toSphere := by
  rwa [← sphereMeasure3_def]

/-- Transfers `Integrable` from `sphereMeasure3` to `(volume : Measure E3).toSphere`. -/
theorem integrable_toSphere_of_integrable_sphereMeasure3 {F : Type*} [NormedAddCommGroup F]
    {f : UnitSphere3 → F} (hf : Integrable f sphereMeasure3) :
    Integrable f (volume : Measure E3).toSphere := by
  rwa [← sphereMeasure3_def]

/-- Transfers `Integrable` from `(volume : Measure E3).toSphere` to `sphereMeasure3`. -/
theorem integrable_sphereMeasure3_of_integrable_toSphere {F : Type*} [NormedAddCommGroup F]
    {f : UnitSphere3 → F} (hf : Integrable f (volume : Measure E3).toSphere) :
    Integrable f sphereMeasure3 := by
  rwa [sphereMeasure3_def]

/-- Every piecewise-continuous function on $\mathbb{S}^2$ lies in
$L^2((volume : Measure E3).toSphere)$. -/
theorem IsPiecewiseContOnSphere.memLp_toSphere {f : UnitSphere3 → ℝ}
    {D : Finset UnitSphere3} (hf : IsPiecewiseContOnSphere f D) :
    MemLp f 2 (volume : Measure E3).toSphere :=
  memLp_toSphere_of_memLp_sphereMeasure3 hf.memLp_two

private lemma ae_eq_toSphere_of_ae_eq_sphereMeasure3 {α β : UnitSphere3 → ℝ}
    (h : α =ᵐ[sphereMeasure3] β) : α =ᵐ[(volume : Measure E3).toSphere] β := by
  rwa [← sphereMeasure3_def]

private lemma ae_eq_sphereMeasure3_of_ae_eq_toSphere {α β : UnitSphere3 → ℝ}
    (h : α =ᵐ[(volume : Measure E3).toSphere] β) : α =ᵐ[sphereMeasure3] β := by
  rwa [sphereMeasure3_def]

private lemma finiteDimensional_sphericalHarmonicLpSubmoduleP (j : ℕ) :
    FiniteDimensional ℝ (MvPolynomial.sphericalHarmonicLpSubmoduleP 3 2 j) := by
  rw [MvPolynomial.sphericalHarmonicLpSubmoduleP_def]; infer_instance

private lemma spherePolyLpSubmodule_succ (N : ℕ) :
    MvPolynomial.spherePolyLpSubmodule 3 2 (N + 1) =
      MvPolynomial.spherePolyLpSubmodule 3 2 N ⊔
        MvPolynomial.sphericalHarmonicLpSubmoduleP 3 2 (N + 1) := by
  rw [MvPolynomial.spherePolyLpSubmodule_def, MvPolynomial.spherePolyLpSubmodule_def]
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (sup_le (iSup₂_le fun j hj ↦
    le_iSup₂ (f := fun j (_ : j ≤ N + 1) ↦ MvPolynomial.sphericalHarmonicLpSubmoduleP 3 2 j) j
      (Nat.le_succ_of_le hj))
    (le_iSup₂ (f := fun j (_ : j ≤ N + 1) ↦ MvPolynomial.sphericalHarmonicLpSubmoduleP 3 2 j)
      (N + 1) le_rfl))
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · exact le_sup_of_le_left (le_iSup₂ (f := fun j (_ : j ≤ N) ↦
      MvPolynomial.sphericalHarmonicLpSubmoduleP 3 2 j) j (Nat.lt_succ_iff.mp hlt))
  · exact le_sup_right

/-- Finite-dimensionality of $\Pi_N^3$ inside $L^2(\mathbb{S}^2)$. -/
instance instFiniteDimensionalSpherePolyLpSubmodule3 (N : ℕ) :
    FiniteDimensional ℝ (MvPolynomial.spherePolyLpSubmodule 3 2 N) := by
  induction N with
  | zero =>
    rw [MvPolynomial.spherePolyLpSubmodule_zero, MvPolynomial.sphereConstLpSubmodule_def]
    exact finiteDimensional_sphericalHarmonicLpSubmoduleP 0
  | succ N ih =>
    rw [spherePolyLpSubmodule_succ]
    have := ih; have := finiteDimensional_sphericalHarmonicLpSubmoduleP (N + 1)
    exact Submodule.finiteDimensional_sup _ _

/-- Completeness of $\Pi_N^3$ inside $L^2(\mathbb{S}^2)$. -/
instance instCompleteSpaceSpherePolyLpSubmodule3 (N : ℕ) :
    CompleteSpace (MvPolynomial.spherePolyLpSubmodule 3 2 N) :=
  FiniteDimensional.completeSpace ℝ _

/-! ### Helper Lemmas on $\mathbb{S}^2$ Integrals -/

private lemma inner_mem_Icc_unitSphere3 (η ξ : UnitSphere3) :
    ⟪(η : E3), (ξ : E3)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (η : E3) (ξ : E3)
  rw [norm_eq_of_mem_sphere η, norm_eq_of_mem_sphere ξ, mul_one] at h
  exact abs_le.mp h

private lemma continuous_truncatedPoissonKernel_inner_fst (N : ℕ) (r : ℝ) (η : UnitSphere3) :
    Continuous (fun ξ : UnitSphere3 ↦ truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ) := by
  rw [show (fun ξ : UnitSphere3 ↦ truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ) =
      fun ξ : UnitSphere3 ↦ ∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ from
      funext fun ξ ↦ truncatedPoissonKernel_apply N r ⟪(η : E3), (ξ : E3)⟫_ℝ]
  fun_prop

private lemma continuous_truncatedPoissonKernel_inner_prod (N : ℕ) (r : ℝ) :
    Continuous (fun q : UnitSphere3 × UnitSphere3 ↦
      truncatedPoissonKernel N r ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ) := by
  rw [show (fun q : UnitSphere3 × UnitSphere3 ↦
        truncatedPoissonKernel N r ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ) =
      fun q : UnitSphere3 × UnitSphere3 ↦ ∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ from
      funext fun q ↦ truncatedPoissonKernel_apply N r ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ]
  fun_prop

private lemma integrable_truncatedPoissonKernel_mul (N : ℕ) (r : ℝ) (η : UnitSphere3)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3) :
    Integrable (fun ξ : UnitSphere3 ↦
      truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) sphereMeasure3 := by
  have hc := continuous_truncatedPoissonKernel_inner_fst N r η
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hf.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ hC ξ (mem_univ ξ))

private lemma integral_legendre_inner_mul_zonalHarmonic (k n : ℕ) (η ζ : UnitSphere3) :
    ∫ ξ : UnitSphere3, (Polynomial.legendre k).eval ⟪(η : E3), (ξ : E3)⟫_ℝ *
        ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(ζ : E3), (ξ : E3)⟫_ℝ)
        ∂sphereMeasure3 =
      if k = n then 4 * Real.pi * (Polynomial.legendre n).eval ⟪(η : E3), (ζ : E3)⟫_ℝ
      else 0 := by
  simp_rw [fun ξ : UnitSphere3 ↦ (MvPolynomial.zonalHarmonic_fin_three_apply n ζ ξ).symm]
  rw [sphereMeasure3_def, MvPolynomial.integral_toSphere_funkHecke_fin_three η
    ((Polynomial.legendre k).continuous.intervalIntegrable (-1) 1)
    (MvPolynomial.zonalHarmonic n ζ), MvPolynomial.funkHeckeEigenvalue_def,
    Polynomial.integral_legendre_mul_legendre, MvPolynomial.zonalHarmonic_fin_three_apply]
  by_cases hkn : k = n
  · subst hkn
    have h2n1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    simp only [↓reduceIte]; rw [real_inner_comm (ζ : E3) (η : E3)]; field_simp [h2n1]; ring
  · simp [hkn, Ne.symm hkn]

/-! ### Section 1: Orthogonal Projection $P_N^1$ onto $\mathcal{S}_N^1 = \Pi_N^3$ -/

/-- The $L^2(\mathbb{S}^2)$-orthogonal projection $P_N^1$ onto $\Pi_N^3$, defined as the sum
$\sum_{n=0}^N Y_n$ of the degree-$n$ zonal projections. -/
def sphericalHarmonicProjLp (N : ℕ) :
    Lp ℝ 2 (volume : Measure E3).toSphere →L[ℝ] Lp ℝ 2 (volume : Measure E3).toSphere :=
  ∑ n ∈ Finset.range (N + 1), MvPolynomial.zonalProjectionLp 3 2 (by decide) n

lemma sphericalHarmonicProjLp_def (N : ℕ) :
    sphericalHarmonicProjLp N =
      ∑ n ∈ Finset.range (N + 1), MvPolynomial.zonalProjectionLp 3 2 (by decide) n := rfl

@[simp, grind =]
lemma sphericalHarmonicProjLp_apply (N : ℕ) (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    sphericalHarmonicProjLp N f =
      ∑ n ∈ Finset.range (N + 1), MvPolynomial.zonalProjectionLp 3 2 (by decide) n f := by
  rw [sphericalHarmonicProjLp_def, sum_apply]

/-- For every $f \in L^2(\mathbb{S}^2)$, $P_N^1 f \in \Pi_N^3$. -/
theorem sphericalHarmonicProjLp_mem (N : ℕ) (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    sphericalHarmonicProjLp N f ∈ MvPolynomial.spherePolyLpSubmodule 3 2 N := by
  rw [sphericalHarmonicProjLp_apply, MvPolynomial.spherePolyLpSubmodule_def]
  refine Submodule.sum_mem _ fun n hn ↦ Submodule.mem_iSup_of_mem n
    (Submodule.mem_iSup_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) ?_)
  rw [← MvPolynomial.range_zonalProjectionLp_eq (n := 3) (p := 2) (by decide)]
  exact ⟨f, rfl⟩

/-- Idempotence of $P_N^1$: $P_N^1(P_N^1 f) = P_N^1 f$. -/
theorem sphericalHarmonicProjLp_idempotent (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    sphericalHarmonicProjLp N (sphericalHarmonicProjLp N f) = sphericalHarmonicProjLp N f := by
  rw [sphericalHarmonicProjLp_apply]
  conv_rhs => rw [sphericalHarmonicProjLp_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [sphericalHarmonicProjLp_apply, map_sum]
  simp_rw [MvPolynomial.zonalProjectionLp_zonalProjectionLp (n := 3) (p := 2) (by decide)]
  rw [Finset.sum_ite_eq]; simp [Finset.mem_range.mp hj]

/-- Fixed-point characterization of $P_N^1$: $P_N^1 f = f$ iff $f \in \Pi_N^3$. -/
theorem sphericalHarmonicProjLp_eq_self_iff (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    sphericalHarmonicProjLp N f = f ↔ f ∈ MvPolynomial.spherePolyLpSubmodule 3 2 N := by
  refine ⟨fun h ↦ h ▸ sphericalHarmonicProjLp_mem N f, fun hf ↦ sub_eq_zero.mp ?_⟩
  refine MvPolynomial.eq_zero_of_forall_zonalProjectionLp_eq_zero (n := 3) (p := 2) (by decide)
    fun j ↦ ?_
  rw [map_sub, sphericalHarmonicProjLp_apply, map_sum]
  simp_rw [MvPolynomial.zonalProjectionLp_zonalProjectionLp (n := 3) (p := 2) (by decide)]
  rw [Finset.sum_ite_eq]
  by_cases hj : j ≤ N
  · simp [Finset.mem_range, Nat.lt_succ_iff.mpr hj]
  · have h0 := (MvPolynomial.mem_spherePolyLpSubmodule_iff (n := 3) (p := 2) (d := N)
      (by decide)).mp hf j (Nat.lt_of_not_ge hj)
    simp [Finset.mem_range, show ¬(j < N + 1) by omega, h0]

private lemma inner_hilbertBasis_zonalProjectionLp (k n : ℕ)
    (i : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) k)))
    (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨k, i⟩,
        MvPolynomial.zonalProjectionLp 3 2 (by decide) n f⟫_ℝ =
      if k = n then
        ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨k, i⟩, f⟫_ℝ
      else 0 := by
  rw [zonalProjectionLp_eq_sum_sphericalHarmonicToSphereHilbertBasis n f, inner_sum]
  simp_rw [inner_smul_right]
  have horth := (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).orthonormal
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [horth.2 (i := ⟨k, i⟩) (j := ⟨k, j⟩)
        (fun h ↦ hji (eq_of_heq (Sigma.ext_iff.mp h).2).symm), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
      real_inner_self_eq_norm_sq, horth.1 ⟨k, i⟩, one_pow, mul_one]
  · simp only [hkn, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [horth.2 (i := ⟨k, i⟩) (j := ⟨n, j⟩) (fun h ↦ hkn (congrArg Sigma.fst h)), mul_zero]

/-- Orthogonality of $f - P_N^1 f$ to every $g \in \Pi_N^3$ in $L^2(\mathbb{S}^2)$. -/
theorem inner_sub_sphericalHarmonicProjLp_eq_zero (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure E3).toSphere)
    {g : Lp ℝ 2 (volume : Measure E3).toSphere}
    (hg : g ∈ MvPolynomial.spherePolyLpSubmodule 3 2 N) :
    ⟪f - sphericalHarmonicProjLp N f, g⟫_ℝ = 0 := by
  have horth_basis (k : ℕ) (hk : k < N + 1)
      (i : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) k))) :
      ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨k, i⟩,
          sphericalHarmonicProjLp N f⟫_ℝ =
        ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨k, i⟩, f⟫_ℝ := by
    rw [sphericalHarmonicProjLp_apply, inner_sum]
    simp_rw [inner_hilbertBasis_zonalProjectionLp k _ i f]
    rw [Finset.sum_ite_eq]; simp [hk]
  have hg_eq : g = ∑ k ∈ Finset.range (N + 1), MvPolynomial.zonalProjectionLp 3 2 le_rfl k g := by
    conv_lhs => rw [← (sphericalHarmonicProjLp_eq_self_iff N g).mpr hg]
    rw [sphericalHarmonicProjLp_apply]
  rw [hg_eq, inner_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [zonalProjectionLp_eq_sum_sphericalHarmonicToSphereHilbertBasis k g, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hb := horth_basis k (Finset.mem_range.mp hk) i
  rw [real_inner_comm] at hb
  rw [inner_smul_right, inner_sub_left, hb]
  have h1 : ⟪f, MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨k, i⟩⟫_ℝ =
      ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨k, i⟩, f⟫_ℝ :=
    real_inner_comm _ _
  rw [h1, sub_self, mul_zero]

/-- Identification of $P_N^1$ with the $L^2(\mathbb{S}^2)$-orthogonal projection onto $\Pi_N^3$. -/
theorem sphericalHarmonicProjLp_eq_starProjection (N : ℕ) :
    sphericalHarmonicProjLp N = (MvPolynomial.spherePolyLpSubmodule 3 2 N).starProjection := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (sphericalHarmonicProjLp_mem N f)
    fun g hg ↦ inner_sub_sphericalHarmonicProjLp_eq_zero N f hg).symm

/-- Explicit continuous representative of $P_N^1 f$ on $\mathbb{S}^2$:
$$(P_N^1 f)(\eta) = \frac{1}{4\pi} \int_{\mathbb{S}^2} K_N(1, \langle \eta, \xi \rangle)
  f(\xi)\,d\sigma(\xi).$$ -/
def sphericalHarmonicProjFun (N : ℕ) (f : UnitSphere3 → ℝ) (η : UnitSphere3) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ ξ : UnitSphere3, truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ ∂sphereMeasure3

lemma sphericalHarmonicProjFun_def (N : ℕ) :
    sphericalHarmonicProjFun N = fun (f : UnitSphere3 → ℝ) (η : UnitSphere3) ↦
      (4 * Real.pi)⁻¹ * ∫ ξ : UnitSphere3,
        truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ ∂sphereMeasure3 := rfl

@[simp, grind =]
lemma sphericalHarmonicProjFun_apply (N : ℕ) (f : UnitSphere3 → ℝ) (η : UnitSphere3) :
    sphericalHarmonicProjFun N f η =
      (4 * Real.pi)⁻¹ * ∫ ξ : UnitSphere3,
        truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ ∂sphereMeasure3 := rfl

/-- Almost-everywhere congruence for `sphericalHarmonicProjFun`. -/
theorem sphericalHarmonicProjFun_congr_ae {N : ℕ} {f g : UnitSphere3 → ℝ}
    (hfg : f =ᵐ[sphereMeasure3] g) :
    sphericalHarmonicProjFun N f = sphericalHarmonicProjFun N g := by
  ext η; simp only [sphericalHarmonicProjFun_apply]
  congr 1; exact integral_congr_ae (hfg.mono fun ξ hξ ↦ by dsimp only; rw [hξ])

/-- Scaling linearity of `sphericalHarmonicProjFun`. -/
theorem sphericalHarmonicProjFun_smul (N : ℕ) (c : ℝ) (f : UnitSphere3 → ℝ) (η : UnitSphere3) :
    sphericalHarmonicProjFun N (c • f) η = c * sphericalHarmonicProjFun N f η := by
  rw [sphericalHarmonicProjFun_apply, sphericalHarmonicProjFun_apply,
    show (fun ξ : UnitSphere3 ↦
        truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * (c • f) ξ) =
      fun ξ : UnitSphere3 ↦ c * (truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) from
      funext fun ξ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    integral_const_mul]
  ring

/-- Additivity of `sphericalHarmonicProjFun` on integrable boundary data. -/
theorem sphericalHarmonicProjFun_add (N : ℕ) {f g : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) (hg : Integrable g sphereMeasure3) (η : UnitSphere3) :
    sphericalHarmonicProjFun N (f + g) η =
      sphericalHarmonicProjFun N f η + sphericalHarmonicProjFun N g η := by
  rw [sphericalHarmonicProjFun_apply, sphericalHarmonicProjFun_apply,
    sphericalHarmonicProjFun_apply,
    show (fun ξ : UnitSphere3 ↦
        truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * (f + g) ξ) =
      fun ξ : UnitSphere3 ↦ truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ +
        truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * g ξ from
      funext fun ξ ↦ by simp only [Pi.add_apply, mul_add],
    integral_add (integrable_truncatedPoissonKernel_mul N 1 η hf)
      (integrable_truncatedPoissonKernel_mul N 1 η hg), mul_add]

/-- Continuity of `sphericalHarmonicProjFun N f` on $\mathbb{S}^2$ for any integrable $f$. -/
@[fun_prop]
theorem continuous_sphericalHarmonicProjFun (N : ℕ) {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) :
    Continuous (sphericalHarmonicProjFun N f) := by
  have hfun : sphericalHarmonicProjFun N f = fun η ↦
      (4 * Real.pi)⁻¹ * MvPolynomial.zonalConvFun 3 (truncatedPoissonKernel N 1) f η :=
    funext fun η ↦ by rw [sphericalHarmonicProjFun_apply, MvPolynomial.zonalConvFun_def,
      ← sphereMeasure3_def]
  have hg : ContinuousOn (truncatedPoissonKernel N 1) (Set.Icc (-1 : ℝ) 1) := by
    rw [show truncatedPoissonKernel N 1 = fun t : ℝ ↦ ∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * (1 : ℝ) ^ n * (Polynomial.legendre n).eval t from
      funext (truncatedPoissonKernel_apply N 1)]
    exact (by fun_prop : Continuous fun t : ℝ ↦ _).continuousOn
  rw [hfun]
  exact continuous_const.mul
    (MvPolynomial.continuous_zonalConvFun hg (integrable_toSphere_of_integrable_sphereMeasure3 hf))

private lemma coeFn_finset_sum_lp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (g : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, g i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (g i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (Lp.coeFn_zero ℝ 2 μ).trans (ae_of_all _ fun _ ↦ rfl)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine (Lp.coeFn_add (g a) (∑ i ∈ s, g i)).trans ?_
    filter_upwards [ih] with x hx
    simp only [Pi.add_apply, hx]

/-- Almost-everywhere pointwise formula for `sphericalHarmonicProjLp N f` via
`sphericalHarmonicProjFun N f`. -/
theorem coeFn_sphericalHarmonicProjLp (N : ℕ) (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    (sphericalHarmonicProjLp N f : UnitSphere3 → ℝ) =ᵐ[(volume : Measure E3).toSphere]
      sphericalHarmonicProjFun N f := by
  rw [sphericalHarmonicProjLp_apply]
  refine (coeFn_finset_sum_lp (volume : Measure E3).toSphere (Finset.range (N + 1))
    (fun n ↦ MvPolynomial.zonalProjectionLp 3 2 (by decide) n f)).trans ?_
  refine ae_eq_toSphere_of_ae_eq_sphereMeasure3 ?_
  have hterm : ∀ n ∈ Finset.range (N + 1),
      (MvPolynomial.zonalProjectionLp 3 2 (by decide) n f : UnitSphere3 → ℝ) =ᵐ[sphereMeasure3]
        fun η ↦ (4 * Real.pi)⁻¹ * ∫ ξ : UnitSphere3,
          (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ
            ∂sphereMeasure3 := fun n _ ↦ zonalProjectionLp_fin_three_coeFn n f
  have hall : (fun η : UnitSphere3 ↦ ∑ n ∈ Finset.range (N + 1),
        (MvPolynomial.zonalProjectionLp 3 2 (by decide) n f : UnitSphere3 → ℝ) η) =ᵐ[
          sphereMeasure3]
      fun η ↦ ∑ n ∈ Finset.range (N + 1), (4 * Real.pi)⁻¹ * ∫ ξ : UnitSphere3,
        (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ
          ∂sphereMeasure3 := by
    filter_upwards [(Filter.eventually_all_finset (Finset.range (N + 1))).mpr hterm] with η hη
    exact Finset.sum_congr rfl fun n hn ↦ hη n hn
  refine hall.trans (ae_of_all _ fun η ↦ ?_)
  dsimp only
  have hf_int := integrable_sphereMeasure3_of_integrable_toSphere
    (MvPolynomial.integrable_toSphere_of_lp f)
  have hterm_int (n : ℕ) : Integrable (fun ξ : UnitSphere3 ↦
      (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ)
      sphereMeasure3 := by
    have hc : Continuous (fun ξ : UnitSphere3 ↦
        (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) := by fun_prop
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hf_int.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ hC ξ (mem_univ ξ))
  rw [← Finset.mul_sum, ← integral_finsetSum (Finset.range (N + 1)) (fun n _ ↦ hterm_int n),
    sphericalHarmonicProjFun_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [truncatedPoissonKernel_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by simp only [one_pow, mul_one]

/-- Equality of `sphericalHarmonicProjLp N (hf.toLp f)` and the `ContinuousMap.toLp` embedding
of `sphericalHarmonicProjFun N f`. -/
theorem sphericalHarmonicProjLp_toLp_eq (N : ℕ) {f : UnitSphere3 → ℝ}
    (hf : MemLp f 2 (volume : Measure E3).toSphere) :
    sphericalHarmonicProjLp N (hf.toLp f) =
      ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
        ⟨sphericalHarmonicProjFun N f,
          continuous_sphericalHarmonicProjFun N
            (integrable_sphereMeasure3_of_integrable_toSphere
              (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)))⟩ := by
  have hfun : sphericalHarmonicProjFun N (hf.toLp f) = sphericalHarmonicProjFun N f :=
    sphericalHarmonicProjFun_congr_ae (ae_eq_sphereMeasure3_of_ae_eq_toSphere hf.coeFn_toLp)
  refine Lp.ext ((coeFn_sphericalHarmonicProjLp N (hf.toLp f)).trans ?_)
  rw [hfun]
  exact (ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ)
    ⟨sphericalHarmonicProjFun N f, _⟩).symm

/-- **Unit mean of the truncated Poisson kernel (`eqn:atk`)**: for every degree $N \in \mathbb{N}$,
radius $r \in \mathbb{R}$, and pole $\eta \in \mathbb{S}^2$,
$$\frac{1}{4\pi} \int_{\mathbb{S}^2} K_N(r, \langle \eta, \xi \rangle)\,d\sigma(\xi) = 1.$$ -/
theorem integral_truncatedPoissonKernel_eq_one (N : ℕ) (r : ℝ) (η : UnitSphere3) :
    (4 * Real.pi)⁻¹ *
        ∫ ξ : UnitSphere3, truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ ∂sphereMeasure3 =
      1 := by
  have hint (n : ℕ) : Integrable (fun ξ : UnitSphere3 ↦
      r ^ n * ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ))
      sphereMeasure3 :=
    (by fun_prop : Continuous fun ξ : UnitSphere3 ↦ _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [show (fun ξ : UnitSphere3 ↦ truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ) =
      fun ξ : UnitSphere3 ↦ ∑ n ∈ Finset.range (N + 1),
        r ^ n * ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) from
      funext fun ξ ↦ by
        rw [truncatedPoissonKernel_apply]; exact Finset.sum_congr rfl fun n _ ↦ by ring,
    integral_finsetSum (Finset.range (N + 1)) (fun n _ ↦ hint n)]
  have hterm (n : ℕ) :
      ∫ ξ : UnitSphere3,
          r ^ n * ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ)
          ∂sphereMeasure3 = if 0 = n then 4 * Real.pi else 0 := by
    rw [integral_const_mul]
    have h0 := integral_legendre_inner_mul_zonalHarmonic 0 n η η
    simp only [Polynomial.legendre_zero, Polynomial.eval_one, one_mul] at h0
    rw [h0]
    by_cases hn0 : 0 = n <;> [subst hn0; simp [hn0]]
    simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_range, Nat.succ_pos, ↓reduceIte]
  exact inv_mul_cancel₀ (by positivity)

/-- The projection $P_N^1$ fixes the constant function `1`. -/
theorem sphericalHarmonicProjFun_const_one (N : ℕ) (η : UnitSphere3) :
    sphericalHarmonicProjFun N (fun _ : UnitSphere3 ↦ (1 : ℝ)) η = 1 := by
  simpa only [sphericalHarmonicProjFun_apply, mul_one] using
    integral_truncatedPoissonKernel_eq_one N 1 η

/-- The projection $P_N^1$ fixes every constant function on $\mathbb{S}^2$. -/
theorem sphericalHarmonicProjFun_const (N : ℕ) (c : ℝ) (η : UnitSphere3) :
    sphericalHarmonicProjFun N (fun _ : UnitSphere3 ↦ c) η = c := by
  have hsmul : (fun _ : UnitSphere3 ↦ c) = c • fun _ : UnitSphere3 ↦ (1 : ℝ) :=
    funext fun _ ↦ by simp [smul_eq_mul]
  rw [hsmul, sphericalHarmonicProjFun_smul, sphericalHarmonicProjFun_const_one, mul_one]

/-- Self-adjointness of $P_N^1$ for integrable pairs on $\mathbb{S}^2$. -/
theorem sphericalHarmonicProjFun_self_adjoint (N : ℕ) {f g : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) (hg : Integrable g sphereMeasure3) :
    ∫ ξ : UnitSphere3, sphericalHarmonicProjFun N f ξ * g ξ ∂sphereMeasure3 =
      ∫ ξ : UnitSphere3, f ξ * sphericalHarmonicProjFun N g ξ ∂sphereMeasure3 := by
  have hK := continuous_truncatedPoissonKernel_inner_prod N 1
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hprod : Integrable (fun q : UnitSphere3 × UnitSphere3 ↦
      truncatedPoissonKernel N 1 ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ * f q.2 * g q.1)
      (sphereMeasure3.prod sphereMeasure3) := by
    refine ((hg.norm.mul_prod hf.norm).const_mul (max M 0)).mono'
      ((hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).mul
        hg.aestronglyMeasurable.comp_fst) (ae_of_all _ fun q ↦ ?_)
    rw [norm_mul, norm_mul, mul_assoc]
    calc ‖truncatedPoissonKernel N 1 ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ‖ * (‖f q.2‖ * ‖g q.1‖)
        ≤ max M 0 * (‖f q.2‖ * ‖g q.1‖) :=
          mul_le_mul_of_nonneg_right ((hM q (mem_univ q)).trans (le_max_left _ _)) (by positivity)
      _ = max M 0 * (‖g q.1‖ * ‖f q.2‖) := by ring
  have hLHS : ∫ ξ : UnitSphere3, sphericalHarmonicProjFun N f ξ * g ξ ∂sphereMeasure3 =
      (4 * Real.pi)⁻¹ * ∫ q : UnitSphere3 × UnitSphere3,
        truncatedPoissonKernel N 1 ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ * f q.2 * g q.1
          ∂(sphereMeasure3.prod sphereMeasure3) := by
    rw [integral_prod _ hprod, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only; rw [sphericalHarmonicProjFun_apply, mul_assoc, ← integral_mul_const]
  have hRHS : ∫ ξ : UnitSphere3, f ξ * sphericalHarmonicProjFun N g ξ ∂sphereMeasure3 =
      (4 * Real.pi)⁻¹ * ∫ q : UnitSphere3 × UnitSphere3,
        truncatedPoissonKernel N 1 ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ * f q.2 * g q.1
          ∂(sphereMeasure3.prod sphereMeasure3) := by
    rw [integral_prod_symm _ hprod, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [sphericalHarmonicProjFun_apply, mul_left_comm, ← integral_const_mul]
    congr 1; exact integral_congr_ae (ae_of_all _ fun η ↦ by
      dsimp only; rw [real_inner_comm (η : E3) (ξ : E3)]; ring)
  exact hLHS.trans hRHS.symm

/-- Projection of the exact 3D Poisson kernel onto $\Pi_N^3$ yields the truncated kernel
(`main.tex` line 389): $P_N^1(4\pi K(r\eta, \cdot))(\zeta) = K_N(r, \langle \eta, \zeta \rangle)$
for all $0 \le r < 1$ and $\eta, \zeta \in \mathbb{S}^2$. -/
theorem sphericalHarmonicProjFun_four_pi_mul_ballPoissonKernel (N : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (η ζ : UnitSphere3) :
    sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦
        4 * Real.pi * TauCeti.ballPoissonKernel 3 (r • (η : E3)) (ξ : E3)) ζ =
      truncatedPoissonKernel N r ⟪(η : E3), (ζ : E3)⟫_ℝ := by
  let g : UnitSphere3 → ℝ := fun ξ ↦ truncatedPoissonKernel N 1 ⟪(ζ : E3), (ξ : E3)⟫_ℝ
  have hg_int : Integrable g sphereMeasure3 :=
    (continuous_truncatedPoissonKernel_inner_fst N 1 ζ).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hrew : sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦
        4 * Real.pi * TauCeti.ballPoissonKernel 3 (r • (η : E3)) (ξ : E3)) ζ =
      TauCeti.ballPoissonIntegral g (r • (η : E3)) := by
    rw [sphericalHarmonicProjFun_apply, TauCeti.ballPoissonIntegral_def, ← sphereMeasure3_def,
      show (fun ξ : UnitSphere3 ↦
          g ξ * (4 * Real.pi * TauCeti.ballPoissonKernel 3 (r • (η : E3)) (ξ : E3))) =
        fun ξ : UnitSphere3 ↦
          (4 * Real.pi) * (TauCeti.ballPoissonKernel 3 (r • (η : E3)) (ξ : E3) * g ξ) from
        funext fun _ ↦ by ring,
      integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hrew, ballPoissonIntegral_eq_tsum_legendre hg_int hr0 hr1 η]
  have hterm (k : ℕ) :
      (2 * (k : ℝ) + 1) * r ^ k *
          ∫ ξ : UnitSphere3, (Polynomial.legendre k).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * g ξ
            ∂sphereMeasure3 =
        if k < N + 1 then
          4 * Real.pi * ((2 * (k : ℝ) + 1) * r ^ k *
            (Polynomial.legendre k).eval ⟪(η : E3), (ζ : E3)⟫_ℝ) else 0 := by
    have hsplit : (fun ξ : UnitSphere3 ↦
          (Polynomial.legendre k).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * g ξ) =
        fun ξ : UnitSphere3 ↦ ∑ n ∈ Finset.range (N + 1),
          (Polynomial.legendre k).eval ⟪(η : E3), (ξ : E3)⟫_ℝ *
            ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(ζ : E3), (ξ : E3)⟫_ℝ) :=
      funext fun ξ ↦ by
        dsimp only [g]; rw [truncatedPoissonKernel_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by simp only [one_pow, mul_one]
    have hint_n (n : ℕ) : Integrable (fun ξ : UnitSphere3 ↦
        (Polynomial.legendre k).eval ⟪(η : E3), (ξ : E3)⟫_ℝ *
          ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(ζ : E3), (ξ : E3)⟫_ℝ))
        sphereMeasure3 :=
      (by fun_prop : Continuous fun ξ : UnitSphere3 ↦ _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hsplit, integral_finsetSum (Finset.range (N + 1)) (fun n _ ↦ hint_n n)]
    simp_rw [integral_legendre_inner_mul_zonalHarmonic k _ η ζ, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs <;> [ring; simp]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by simp [Finset.mem_range.not.mp hk],
    Finset.sum_congr rfl (g := fun k : ℕ ↦ 4 * Real.pi * ((2 * (k : ℝ) + 1) * r ^ k *
      (Polynomial.legendre k).eval ⟪(η : E3), (ζ : E3)⟫_ℝ))
      fun k hk ↦ by simp only [Finset.mem_range.mp hk, ↓reduceIte],
    ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
    ← truncatedPoissonKernel_apply]

/-! ### Fourier–Laplace Partial Sum Connection -/

private lemma integral_truncatedPoissonKernel_mul_eq_sum_fourierLaplace (N : ℕ) (r : ℝ)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3) (η : UnitSphere3) :
    (((4 * Real.pi)⁻¹ * ∫ ξ : UnitSphere3,
        truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ ∂sphereMeasure3 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), (r : ℂ) ^ n * ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff (fun ξ ↦ (f ξ : ℂ)) n m * sphericalHarmonicSphere n m η := by
  have hint (n : ℕ) : Integrable (fun ξ : UnitSphere3 ↦
      (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ)
      sphereMeasure3 := by
    have hc : Continuous (fun ξ : UnitSphere3 ↦
        (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) := by
      fun_prop
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hf.bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun ξ ↦ hC ξ (mem_univ ξ))
  rw [show (fun ξ : UnitSphere3 ↦ truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) =
      fun ξ : UnitSphere3 ↦ ∑ n ∈ Finset.range (N + 1),
        (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ from
      funext fun ξ ↦ by rw [truncatedPoissonKernel_apply, Finset.sum_mul],
    integral_finsetSum (Finset.range (N + 1)) (fun n _ ↦ hint n),
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (fun ξ : UnitSphere3 ↦
        (2 * (n : ℝ) + 1) * r ^ n * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) =
      fun ξ : UnitSphere3 ↦ r ^ n * ((2 * (n : ℝ) + 1) *
        ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ)) from funext fun _ ↦ by ring,
    integral_const_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    show (((4 * Real.pi)⁻¹ : ℝ) : ℂ) * ((r : ℂ) ^ n *
        ((∫ ξ : UnitSphere3, (2 * (n : ℝ) + 1) *
          ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) ∂sphereMeasure3 : ℝ) : ℂ)) =
      (r : ℂ) ^ n * ((((4 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ((∫ ξ : UnitSphere3, (2 * (n : ℝ) + 1) *
          ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) ∂sphereMeasure3 : ℝ) : ℂ)) by
      ring]
  congr 1
  have hof : (((∫ ξ : UnitSphere3, (2 * (n : ℝ) + 1) *
      ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) ∂sphereMeasure3 : ℝ) : ℂ)) =
      ∫ ξ : UnitSphere3, (((2 * (n : ℝ) + 1) *
        ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) : ℝ) : ℂ) ∂sphereMeasure3 :=
    integral_ofReal.symm
  have hcongr : (fun ξ : UnitSphere3 ↦ (((4 * Real.pi)⁻¹ : ℝ) : ℂ) *
      (((2 * (n : ℝ) + 1) *
        ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ) : ℝ) : ℂ)) =
      fun ξ : UnitSphere3 ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        sphericalHarmonicSphere n m η * ((f ξ : ℂ) * star (sphericalHarmonicSphere n m ξ)) := by
    ext ξ
    have h4pi : (4 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
    have h2n1 : (2 * (n : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * (n : ℝ) + 1) ≠ 0)
    have hadd' : (((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1) *
        (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          sphericalHarmonicSphere n m η * star (sphericalHarmonicSphere n m ξ) := by
      rw [Complex.ofReal_mul, legendre_inner_eq_sum_sphericalHarmonicSphere n η ξ]
      push_cast; field_simp [h4pi, h2n1]
    rw [Complex.ofReal_mul (2 * (n : ℝ) + 1) _,
      Complex.ofReal_mul ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) (f ξ),
      show (((4 * Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * (n : ℝ) + 1 : ℝ) : ℂ) *
          ((((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ : ℝ) : ℂ) * (f ξ : ℂ))) =
        (((4 * Real.pi)⁻¹ * (2 * (n : ℝ) + 1) *
          (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ : ℝ) : ℂ) * (f ξ : ℂ) by
        push_cast; ring,
      hadd', Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hof, ← integral_const_mul, hcongr, integral_finsetSum (Finset.Icc (-(n : ℤ)) n)
    (f := fun m (ξ : UnitSphere3) ↦
      sphericalHarmonicSphere n m η * ((f ξ : ℂ) * star (sphericalHarmonicSphere n m ξ)))
    fun m _ ↦ (integrable_sphere_real_mul (continuous_sphericalHarmonicSphere n m).star
      hf).const_mul _]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul, fourierLaplaceCoeff_def, mul_comm]

/-- Agreement between `sphericalHarmonicProjFun` and `fourierLaplacePartialSumSphere`. -/
theorem sphericalHarmonicProjFun_eq_fourierLaplacePartialSumSphere (N : ℕ)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3) (η : UnitSphere3) :
    (sphericalHarmonicProjFun N f η : ℂ) =
      fourierLaplacePartialSumSphere (fun ξ ↦ (f ξ : ℂ)) N η := by
  rw [sphericalHarmonicProjFun_apply,
    integral_truncatedPoissonKernel_mul_eq_sum_fourierLaplace N 1 hf η,
    fourierLaplacePartialSumSphere_def]
  simp only [Complex.ofReal_one, one_pow, one_mul]

/-- Angular coordinate form of `sphericalHarmonicProjFun_eq_fourierLaplacePartialSumSphere`
for $\theta \in [0, \pi]$. -/
theorem sphericalHarmonicProjFun_sphericalDir_eq_fourierLaplacePartialSum (N : ℕ)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    (sphericalHarmonicProjFun N f (sphericalDir θ φ) : ℂ) =
      fourierLaplacePartialSum (fun ξ ↦ (f ξ : ℂ)) N θ φ := by
  rw [sphericalHarmonicProjFun_eq_fourierLaplacePartialSumSphere N hf,
    fourierLaplacePartialSum_eq_sphere _ _ hθ φ]

/-! ### Section 2: Inexact Local Solver $\Delta_1^{-1} P_N^1$ and Lemma `lemma:fmv` -/

/-- The inexact local Dirichlet solution operator $\Delta_1^{-1} P_N^1 f$ on
$B_1 \subset \mathbb{R}^3$, defined as the Poisson integral of `sphericalHarmonicProjFun N f`. -/
def inexactUnitBallSol (N : ℕ) (f : UnitSphere3 → ℝ) (x : E3) : ℝ :=
  TauCeti.ballPoissonIntegral (sphericalHarmonicProjFun N f) x

lemma inexactUnitBallSol_def (N : ℕ) (f : UnitSphere3 → ℝ) (x : E3) :
    inexactUnitBallSol N f x =
      TauCeti.ballPoissonIntegral (sphericalHarmonicProjFun N f) x := rfl

@[simp, grind =]
lemma inexactUnitBallSol_apply (N : ℕ) (f : UnitSphere3 → ℝ) (x : E3) :
    inexactUnitBallSol N f x =
      TauCeti.ballPoissonIntegral (sphericalHarmonicProjFun N f) x := rfl

/-- Boundary-continuous extension of $\Delta_1^{-1} P_N^1 f$ to all of $\mathbb{R}^3$, taking
the value `sphericalHarmonicProjFun N f ⟨x, hx⟩` on $\partial B_1$ and `inexactUnitBallSol N f x`
elsewhere. -/
def inexactUnitBallSolExt (N : ℕ) (f : UnitSphere3 → ℝ) (x : E3) : ℝ :=
  let _ := Classical.propDecidable
  if hx : x ∈ Metric.sphere (0 : E3) 1 then sphericalHarmonicProjFun N f ⟨x, hx⟩
  else inexactUnitBallSol N f x

lemma inexactUnitBallSolExt_def (N : ℕ) (f : UnitSphere3 → ℝ) (x : E3) :
    inexactUnitBallSolExt N f x =
      let _ := Classical.propDecidable
      if hx : x ∈ Metric.sphere (0 : E3) 1 then sphericalHarmonicProjFun N f ⟨x, hx⟩
      else inexactUnitBallSol N f x := rfl

@[simp, grind =]
lemma inexactUnitBallSolExt_apply (N : ℕ) (f : UnitSphere3 → ℝ) (x : E3) :
    inexactUnitBallSolExt N f x =
      let _ := Classical.propDecidable
      if hx : x ∈ Metric.sphere (0 : E3) 1 then sphericalHarmonicProjFun N f ⟨x, hx⟩
      else inexactUnitBallSol N f x := rfl

/-- On $\mathbb{S}^2$, `inexactUnitBallSolExt N f` equals `sphericalHarmonicProjFun N f`. -/
theorem eq_sphericalHarmonicProjFun_on_sphere_inexactUnitBallSolExt (N : ℕ)
    (f : UnitSphere3 → ℝ) (ξ : UnitSphere3) :
    inexactUnitBallSolExt N f ξ = sphericalHarmonicProjFun N f ξ := by
  classical
  rw [inexactUnitBallSolExt_apply]
  exact dite_eq_left ξ.2

/-- On the open unit ball `unitBall3`, `inexactUnitBallSolExt N f` agrees with
`inexactUnitBallSol N f`. -/
theorem eq_inexactUnitBallSol_on_unitBall3 (N : ℕ) (f : UnitSphere3 → ℝ) :
    Set.EqOn (inexactUnitBallSolExt N f) (inexactUnitBallSol N f) unitBall3 := by
  classical
  intro x hx; rw [inexactUnitBallSolExt_apply]
  exact dite_eq_right fun hs ↦ ((mem_unitBall3_iff x).mp hx).ne (mem_sphere_zero_iff_norm.mp hs)

/-- `inexactUnitBallSolExt N f` is harmonic on `unitBall3`. -/
theorem harmonicOnNhd_inexactUnitBallSolExt (N : ℕ) (f : UnitSphere3 → ℝ) :
    InnerProductSpace.HarmonicOnNhd (inexactUnitBallSolExt N f) unitBall3 := by
  have hharm := harmonicOnNhd_ballPoissonIntegral_unitBall3 (sphericalHarmonicProjFun N f)
  intro x hx
  have hnhds : inexactUnitBallSolExt N f =ᶠ[𝓝 x] inexactUnitBallSol N f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (by rwa [← unitBall3_def]))
      (eq_inexactUnitBallSol_on_unitBall3 N f)
  exact (InnerProductSpace.harmonicAt_congr_nhds hnhds).2 (hharm x hx)

/-- `inexactUnitBallSolExt N f` is continuous on `Metric.closedBall 0 1` whenever `f` is
integrable on $\mathbb{S}^2$. -/
theorem continuousOn_closedBall_inexactUnitBallSolExt (N : ℕ) {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) :
    ContinuousOn (inexactUnitBallSolExt N f) (Metric.closedBall 0 1) := by
  have hcont_proj := continuous_sphericalHarmonicProjFun N hf
  have hharm := harmonicOnNhd_inexactUnitBallSolExt N f
  have heq_ball : Set.EqOn (inexactUnitBallSolExt N f) (inexactUnitBallSol N f) (Metric.ball 0 1) :=
    fun x hx ↦ eq_inexactUnitBallSol_on_unitBall3 N f (by rwa [unitBall3_def])
  rw [← Metric.ball_union_sphere]
  intro x hx
  rcases hx with hx | hx
  · exact (hharm x (by rwa [unitBall3_def])).1.continuousAt.continuousWithinAt
  · refine continuousWithinAt_union.2 ⟨?_, ?_⟩
    · rw [ContinuousWithinAt,
        eq_sphericalHarmonicProjFun_on_sphere_inexactUnitBallSolExt N f ⟨x, hx⟩]
      exact (TauCeti.tendsto_ballPoissonIntegral hcont_proj ⟨x, hx⟩).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (heq_ball hy).symm)
    · have hres : (Metric.sphere (0 : E3) 1).domRestrict (inexactUnitBallSolExt N f) =
          sphericalHarmonicProjFun N f :=
        funext fun z ↦ eq_sphericalHarmonicProjFun_on_sphere_inexactUnitBallSolExt N f z
      exact (continuousOn_iff_continuous_domRestrict.2 (hres ▸ hcont_proj)) x hx

/-- Truncated Poisson integral operator on $\mathbb{S}^2$:
$$\frac{1}{4\pi} \int_{\mathbb{S}^2} K_N(r, \langle \eta, \xi \rangle) f(\xi)\,d\sigma(\xi).$$ -/
def truncatedPoissonIntegral (N : ℕ) (f : UnitSphere3 → ℝ) (r : ℝ) (η : UnitSphere3) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ ξ : UnitSphere3, truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ ∂sphereMeasure3

lemma truncatedPoissonIntegral_def (N : ℕ) (f : UnitSphere3 → ℝ) (r : ℝ) (η : UnitSphere3) :
    truncatedPoissonIntegral N f r η =
      (4 * Real.pi)⁻¹ * ∫ ξ : UnitSphere3,
        truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ ∂sphereMeasure3 := rfl

@[simp, grind =]
lemma truncatedPoissonIntegral_apply (N : ℕ) (f : UnitSphere3 → ℝ) (r : ℝ) (η : UnitSphere3) :
    truncatedPoissonIntegral N f r η =
      (4 * Real.pi)⁻¹ * ∫ ξ : UnitSphere3,
        truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ * f ξ ∂sphereMeasure3 := rfl

/-- At radius $r = 1$, `truncatedPoissonIntegral` reduces to `sphericalHarmonicProjFun`. -/
theorem truncatedPoissonIntegral_one (N : ℕ) (f : UnitSphere3 → ℝ) (η : UnitSphere3) :
    truncatedPoissonIntegral N f 1 η = sphericalHarmonicProjFun N f η := by
  rw [truncatedPoissonIntegral_apply, sphericalHarmonicProjFun_apply]

/-- **Kernel-shift representation (`lemma:fmv`)**: for any integrable boundary data $f$,
$0 \le r < 1$, and $\eta \in \mathbb{S}^2$,
$(\Delta_1^{-1} P_N^1 f)(r\eta) =
  \frac{1}{4\pi} \int_{\mathbb{S}^2} K_N(r, \langle \eta, \xi \rangle) f(\xi)\,d\sigma(\xi)$. -/
theorem inexactUnitBallSol_eq_truncatedPoissonIntegral (N : ℕ) {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (η : UnitSphere3) :
    inexactUnitBallSol N f (r • (η : E3)) = truncatedPoissonIntegral N f r η := by
  let g : UnitSphere3 → ℝ :=
    fun ξ ↦ 4 * Real.pi * TauCeti.ballPoissonKernel 3 (r • (η : E3)) (ξ : E3)
  have hg_int : Integrable g sphereMeasure3 :=
    (continuous_const.mul (TauCeti.continuous_ballPoissonKernel_on_sphere
      (r • (η : E3)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hLHS : inexactUnitBallSol N f (r • (η : E3)) =
      (4 * Real.pi)⁻¹ *
        ∫ ξ : UnitSphere3, sphericalHarmonicProjFun N f ξ * g ξ ∂sphereMeasure3 := by
    rw [inexactUnitBallSol_apply, TauCeti.ballPoissonIntegral_def, ← sphereMeasure3_def,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [g]; field_simp [(by positivity : (4 * Real.pi) ≠ 0)]
  rw [hLHS, sphericalHarmonicProjFun_self_adjoint N hf hg_int, truncatedPoissonIntegral_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [g]
  rw [sphericalHarmonicProjFun_four_pi_mul_ballPoissonKernel N hr0 hr1 η ξ, mul_comm]

/-- **Lemma `lemma:fmv` (general integrable form)**: a function $w$ harmonic on $B_1$ and
continuous on $\overline{B_1}$ satisfies $w = P_N^1 f$ on $\partial B_1$ iff
$w(r\eta) = \frac{1}{4\pi} \int_{\mathbb{S}^2} K_N(r, \langle \eta, \xi \rangle)
  f(\xi)\,d\sigma(\xi)$
for all $r \in [0, 1)$ and $\eta \in \mathbb{S}^2$. -/
theorem harmonic_iff_eq_truncatedPoissonIntegral_of_integrable (N : ℕ)
    {w : E3 → ℝ} (hw_harm : InnerProductSpace.HarmonicOnNhd w unitBall3)
    (hw_cont : ContinuousOn w (Metric.closedBall 0 1))
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3) :
    (∀ ξ : UnitSphere3, w ξ = sphericalHarmonicProjFun N f ξ) ↔
      (∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ η : UnitSphere3,
        w (r • (η : E3)) = truncatedPoissonIntegral N f r η) := by
  constructor
  · intro hbdry r hr η
    have hrep := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (n := 3) (by decide)
      hw_cont (by simpa only [unitBall3_def] using hw_harm)
    have hr_norm : ‖r • (η : E3)‖ < 1 := by
      rw [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hr.1]; exact hr.2
    rw [hrep (mem_ball_zero_iff.mpr hr_norm),
      show (fun y : UnitSphere3 ↦ w y) = sphericalHarmonicProjFun N f from funext hbdry]
    exact inexactUnitBallSol_eq_truncatedPoissonIntegral N hf hr.1 hr.2 η
  · intro hint ξ
    have heq_ext : Set.EqOn w (inexactUnitBallSolExt N f) (Metric.ball 0 1) := by
      intro x hx
      obtain ⟨r, hr0, hr1, η, rfl⟩ :
          ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ η : UnitSphere3, r • (η : E3) = x := by
        rcases eq_or_ne x 0 with rfl | hx0
        · exact ⟨0, le_rfl, zero_lt_one, sphericalDir 0 0, zero_smul _ _⟩
        · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
          exact ⟨‖x‖, norm_nonneg x, mem_ball_zero_iff.mp hx,
            ⟨‖x‖⁻¹ • x, by simp [norm_smul, hnorm]⟩, by simp [smul_smul, hnorm]⟩
      rw [hint r ⟨hr0, hr1⟩ η,
        ← inexactUnitBallSol_eq_truncatedPoissonIntegral N hf hr0 hr1 η,
        ← eq_inexactUnitBallSol_on_unitBall3 N f (by rwa [unitBall3_def])]
    have htend_ray : Tendsto (fun r : ℝ ↦ r • (ξ : E3)) (𝓝[<] (1 : ℝ))
        (𝓝[Metric.closedBall 0 1] (ξ : E3)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hlim : Tendsto (fun r : ℝ ↦ r • (ξ : E3)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) • (ξ : E3))) :=
          (continuous_id.smul continuous_const).tendsto 1
        simpa only [one_smul] using hlim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
          Real.norm_of_nonneg hr.1.le]
        exact hr.2.le
    have hw_lim := (hw_cont _ (Metric.sphere_subset_closedBall ξ.2)).tendsto.comp htend_ray
    have hext_lim := ((continuousOn_closedBall_inexactUnitBallSolExt N hf) _
      (Metric.sphere_subset_closedBall ξ.2)).tendsto.comp htend_ray
    have hev : (fun r : ℝ ↦ w (r • (ξ : E3))) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r : ℝ ↦ inexactUnitBallSolExt N f (r • (ξ : E3)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine heq_ext (mem_ball_zero_iff.mpr ?_)
      rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1.le]; exact hr.2
    rw [← eq_sphericalHarmonicProjFun_on_sphere_inexactUnitBallSolExt N f ξ]
    exact tendsto_nhds_unique (hw_lim.congr' hev) hext_lim

/-- **Lemma `lemma:fmv` (piecewise-continuous form for $f \in \mathcal{C}_D$)**:
for $f$ piecewise continuous on $\mathbb{S}^2$ and $w$ harmonic on $B_1$ and continuous on
$\overline{B_1}$, $w|_{\partial B_1} = P_N^1 f$ iff $w(r\eta) = \frac{1}{4\pi} \int_{\mathbb{S}^2}
K_N(r, \langle \eta, \xi \rangle) f(\xi)\,d\sigma(\xi)$ for all $r \in [0, 1)$,
$\eta \in \mathbb{S}^2$. -/
theorem harmonic_iff_eq_truncatedPoissonIntegral (N : ℕ)
    {w : E3 → ℝ} (hw_harm : InnerProductSpace.HarmonicOnNhd w unitBall3)
    (hw_cont : ContinuousOn w (Metric.closedBall 0 1))
    {f : UnitSphere3 → ℝ} {D : Finset UnitSphere3} (hf : IsPiecewiseContOnSphere f D) :
    (∀ ξ : UnitSphere3, w ξ = sphericalHarmonicProjFun N f ξ) ↔
      (∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ η : UnitSphere3,
        w (r • (η : E3)) = truncatedPoissonIntegral N f r η) :=
  harmonic_iff_eq_truncatedPoissonIntegral_of_integrable N hw_harm hw_cont hf.integrable

/-- Equivalence between agreeing with `inexactUnitBallSolExt N f` on $\overline{B_1}$ and
agreeing with $P_N^1 f$ on $\mathbb{S}^2$. -/
theorem eqOn_closedBall_inexactUnitBallSolExt_iff_eqOn_sphere (N : ℕ)
    {w : E3 → ℝ} (hw_harm : InnerProductSpace.HarmonicOnNhd w unitBall3)
    (hw_cont : ContinuousOn w (Metric.closedBall 0 1)) (f : UnitSphere3 → ℝ) :
    Set.EqOn w (inexactUnitBallSolExt N f) (Metric.closedBall 0 1) ↔
      (∀ ξ : UnitSphere3, w ξ = sphericalHarmonicProjFun N f ξ) := by
  refine ⟨fun heq ξ ↦ (heq (Metric.sphere_subset_closedBall ξ.2)).trans
    (eq_sphericalHarmonicProjFun_on_sphere_inexactUnitBallSolExt N f ξ), fun hbdry x hx ↦ ?_⟩
  rw [← Metric.ball_union_sphere] at hx
  rcases hx with hx | hx
  · have hrep := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (n := 3) (by decide)
      hw_cont (by simpa only [unitBall3_def] using hw_harm) hx
    rw [hrep, show (fun y : UnitSphere3 ↦ w y) = sphericalHarmonicProjFun N f from funext hbdry,
      ← inexactUnitBallSol_apply, eq_inexactUnitBallSol_on_unitBall3 N f (by rwa [unitBall3_def])]
  · rw [hbdry ⟨x, hx⟩]
    exact (eq_sphericalHarmonicProjFun_on_sphere_inexactUnitBallSolExt N f ⟨x, hx⟩).symm

/-- Closed-ball equivalence form of `lemma:fmv`: `w` agrees with `inexactUnitBallSolExt N f` on
$\overline{B_1}$ iff `w (r • η) = truncatedPoissonIntegral N f r η` for all $r \in [0, 1)$ and
$\eta \in \mathbb{S}^2$. -/
theorem eqOn_closedBall_inexactUnitBallSolExt_iff (N : ℕ)
    {w : E3 → ℝ} (hw_harm : InnerProductSpace.HarmonicOnNhd w unitBall3)
    (hw_cont : ContinuousOn w (Metric.closedBall 0 1))
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3) :
    Set.EqOn w (inexactUnitBallSolExt N f) (Metric.closedBall 0 1) ↔
      (∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ η : UnitSphere3,
        w (r • (η : E3)) = truncatedPoissonIntegral N f r η) :=
  (eqOn_closedBall_inexactUnitBallSolExt_iff_eqOn_sphere N hw_harm hw_cont f).trans
    (harmonic_iff_eq_truncatedPoissonIntegral_of_integrable N hw_harm hw_cont hf)

/-- Fourier–Laplace expansion of `inexactUnitBallSol` (`main.tex` line 343):
$$(\Delta_1^{-1} P_N^1 f)(r\eta) = \sum_{n=0}^N r^n \sum_{m=-n}^n a_{nm}(f) Y_n^m(\eta).$$ -/
theorem inexactUnitBallSol_eq_sum_fourierLaplace (N : ℕ) {f : UnitSphere3 → ℝ}
    (hf : Integrable f sphereMeasure3) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (η : UnitSphere3) :
    ((inexactUnitBallSol N f (r • (η : E3)) : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), (r : ℂ) ^ n * ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff (fun ξ ↦ (f ξ : ℂ)) n m * sphericalHarmonicSphere n m η := by
  rw [inexactUnitBallSol_eq_truncatedPoissonIntegral N hf hr0 hr1 η,
    truncatedPoissonIntegral_apply]
  exact integral_truncatedPoissonKernel_mul_eq_sum_fourierLaplace N r hf η

/-! ### Section 3: Positivity Subball $B_1^+(N)$ and Maximum Principle (`thm:nmp`) -/

/-- The concentric subball $B_1^+(N) = \{x \in \mathbb{R}^3 \mid \|x\| \le r_N\}$ on which the
truncated 3D Poisson kernel $K_N$ is nonnegative for all $N \ge 4$. -/
def positiveKernelSubball (N : ℕ) : Set E3 :=
  Metric.closedBall 0 (theoreticalRadius N)

lemma positiveKernelSubball_def (N : ℕ) :
    positiveKernelSubball N = Metric.closedBall (0 : E3) (theoreticalRadius N) := rfl

@[simp, grind =]
theorem mem_positiveKernelSubball_iff (N : ℕ) (x : E3) :
    x ∈ positiveKernelSubball N ↔ ‖x‖ ≤ theoreticalRadius N :=
  mem_closedBall_zero_iff

/-- Every positivity subball $B_1^+(N)$ is contained in the open unit ball $B_1$. -/
theorem positiveKernelSubball_subset_unitBall3 (N : ℕ) :
    positiveKernelSubball N ⊆ unitBall3 := fun x hx ↦
  (mem_unitBall3_iff x).mpr ((mem_positiveKernelSubball_iff N x).mp hx |>.trans_lt
    (theoreticalRadius_lt_one N))

/-- Radial membership criterion for `positiveKernelSubball N`: for $r \ge 0$ and
$\eta \in \mathbb{S}^2$, $r\eta \in B_1^+(N)$ iff $r \le r_N$. -/
theorem smul_mem_positiveKernelSubball_iff (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (η : UnitSphere3) :
    r • (η : E3) ∈ positiveKernelSubball N ↔ r ≤ theoreticalRadius N := by
  rw [mem_positiveKernelSubball_iff, norm_smul, norm_eq_of_mem_sphere η, mul_one,
    Real.norm_of_nonneg hr0]

/-- Polar decomposition characterization of `positiveKernelSubball N`. -/
theorem mem_positiveKernelSubball_iff_exists {N : ℕ} {x : E3} :
    x ∈ positiveKernelSubball N ↔
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ theoreticalRadius N ∧ ∃ η : UnitSphere3, r • (η : E3) = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr0, hr, η, hEq⟩ ↦
    hEq ▸ (smul_mem_positiveKernelSubball_iff N hr0 η).mpr hr⟩
  rw [mem_positiveKernelSubball_iff] at hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, le_rfl, by simpa using hx, sphericalDir 0 0, zero_smul _ _⟩
  · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    exact ⟨‖x‖, norm_nonneg x, hx, ⟨‖x‖⁻¹ • x, by simp [norm_smul, hnorm]⟩,
      by simp [smul_smul, hnorm]⟩

/-- The origin $0$ lies in $B_1^+(N)$ for every $N \ge 4$. -/
theorem zero_mem_positiveKernelSubball_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    (0 : E3) ∈ positiveKernelSubball N := by
  rw [mem_positiveKernelSubball_iff, norm_zero]
  exact (theoreticalRadius_pos_of_four_le hN).le

/-- Nonemptiness of $B_1^+(N)$ for every $N \ge 4$. -/
theorem positiveKernelSubball_nonempty_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    (positiveKernelSubball N).Nonempty :=
  ⟨0, zero_mem_positiveKernelSubball_of_four_le hN⟩

/-- **Kernel nonnegativity on $B_1^+(N)$ (`eqn:ptk`)**: for $N \ge 4$, $r \ge 0$, and
$\eta, \xi \in \mathbb{S}^2$ with $r\eta \in B_1^+(N)$,
$K_N(r, \langle \eta, \xi \rangle) \ge 0$. -/
theorem truncatedPoissonKernel_nonneg_of_mem_positiveKernelSubball {N : ℕ} (hN : 4 ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) {η : UnitSphere3} (hx : r • (η : E3) ∈ positiveKernelSubball N)
    (ξ : UnitSphere3) :
    0 ≤ truncatedPoissonKernel N r ⟪(η : E3), (ξ : E3)⟫_ℝ :=
  (truncatedPoissonKernel_pos_of_le_theoreticalRadius hN hr0
    ((smul_mem_positiveKernelSubball_iff N hr0 η).mp hx) (inner_mem_Icc_unitSphere3 η ξ)).le

/-- Constant preservation of `inexactUnitBallSol` on the open unit ball $B_1$. -/
theorem inexactUnitBallSol_const (N : ℕ) (c : ℝ) {x : E3} (hx : ‖x‖ < 1) :
    inexactUnitBallSol N (fun _ : UnitSphere3 ↦ c) x = c := by
  rw [inexactUnitBallSol_apply,
    show sphericalHarmonicProjFun N (fun _ : UnitSphere3 ↦ c) = fun _ ↦ c from
      funext (sphericalHarmonicProjFun_const N c)]
  exact TauCeti.ballPoissonIntegral_const (n := 3) (by decide) hx c

/-- **Comparison principle on $B_1^+(N)$**: for $N \ge 4$, if $f, f' \in L^1(\mathbb{S}^2)$
satisfy $f \le f'$ a.e. on $\mathbb{S}^2$, then
$(\Delta_1^{-1} P_N^1 f)(x) \le (\Delta_1^{-1} P_N^1 f')(x)$ for all $x \in B_1^+(N)$. -/
theorem inexactUnitBallSol_le_of_ae_le_of_mem_positiveKernelSubball {N : ℕ} (hN : 4 ≤ N)
    {f f' : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3)
    (hf' : Integrable f' sphereMeasure3) (hle : f ≤ᵐ[sphereMeasure3] f')
    {x : E3} (hx : x ∈ positiveKernelSubball N) :
    inexactUnitBallSol N f x ≤ inexactUnitBallSol N f' x := by
  obtain ⟨r, hr0, hr, η, rfl⟩ := mem_positiveKernelSubball_iff_exists.mp hx
  have hr1 : r < 1 := hr.trans_lt (theoreticalRadius_lt_one N)
  rw [inexactUnitBallSol_eq_truncatedPoissonIntegral N hf hr0 hr1 η,
    inexactUnitBallSol_eq_truncatedPoissonIntegral N hf' hr0 hr1 η,
    truncatedPoissonIntegral_apply, truncatedPoissonIntegral_apply]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_truncatedPoissonKernel_mul N r η hf)
    (integrable_truncatedPoissonKernel_mul N r η hf') ?_) (by positivity)
  have hrx : r • (η : E3) ∈ positiveKernelSubball N :=
    (smul_mem_positiveKernelSubball_iff N hr0 η).mpr hr
  filter_upwards [hle] with ξ hξ
  exact mul_le_mul_of_nonneg_left hξ
    (truncatedPoissonKernel_nonneg_of_mem_positiveKernelSubball hN hr0 hrx ξ)

/-- Pointwise comparison on $B_1^+(N)$: if $f \le f'$ everywhere on $\mathbb{S}^2$, then
$(\Delta_1^{-1} P_N^1 f)(x) \le (\Delta_1^{-1} P_N^1 f')(x)$ for all $x \in B_1^+(N)$. -/
theorem inexactUnitBallSol_le_of_le_of_mem_positiveKernelSubball {N : ℕ} (hN : 4 ≤ N)
    {f f' : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3)
    (hf' : Integrable f' sphereMeasure3) (hle : f ≤ f')
    {x : E3} (hx : x ∈ positiveKernelSubball N) :
    inexactUnitBallSol N f x ≤ inexactUnitBallSol N f' x :=
  inexactUnitBallSol_le_of_ae_le_of_mem_positiveKernelSubball hN hf hf' (ae_of_all _ hle) hx

/-- Triangle inequality on $B_1^+(N)$: $|(\Delta_1^{-1} P_N^1 f)(x)| \le
(\Delta_1^{-1} P_N^1 |f|)(x)$ for all $x \in B_1^+(N)$. -/
theorem abs_inexactUnitBallSol_le_inexactUnitBallSol_abs {N : ℕ} (hN : 4 ≤ N)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3)
    {x : E3} (hx : x ∈ positiveKernelSubball N) :
    |inexactUnitBallSol N f x| ≤ inexactUnitBallSol N (fun ξ ↦ |f ξ|) x := by
  have hneg_sol : inexactUnitBallSol N (fun ξ : UnitSphere3 ↦ -|f ξ|) x =
      -inexactUnitBallSol N (fun ξ : UnitSphere3 ↦ |f ξ|) x := by
    rw [inexactUnitBallSol_apply, inexactUnitBallSol_apply]
    have hfun : sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦ -|f ξ|) =
        (-1 : ℝ) • sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦ |f ξ|) := by
      ext η
      rw [show (fun ξ : UnitSphere3 ↦ -|f ξ|) = (-1 : ℝ) • fun ξ : UnitSphere3 ↦ |f ξ| from
        funext fun _ ↦ by simp, sphericalHarmonicProjFun_smul]
      simp
    rw [hfun, TauCeti.ballPoissonIntegral_smul]; simp
  refine abs_le.mpr ⟨?_, inexactUnitBallSol_le_of_le_of_mem_positiveKernelSubball hN hf hf.abs
    (fun ξ ↦ le_abs_self (f ξ)) hx⟩
  rw [← hneg_sol]
  exact inexactUnitBallSol_le_of_le_of_mem_positiveKernelSubball hN hf.abs.neg hf
    (fun ξ ↦ neg_abs_le (f ξ)) hx

/-- Almost-everywhere $L^\infty$ bound on $B_1^+(N)$: if $|f| \le C$ a.e. on $\mathbb{S}^2$,
then $|(\Delta_1^{-1} P_N^1 f)(x)| \le C$ for all $x \in B_1^+(N)$. -/
theorem abs_inexactUnitBallSol_le_of_ae_le_of_mem_positiveKernelSubball {N : ℕ} (hN : 4 ≤ N)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3) {C : ℝ}
    (hC : ∀ᵐ ξ ∂sphereMeasure3, |f ξ| ≤ C) {x : E3} (hx : x ∈ positiveKernelSubball N) :
    |inexactUnitBallSol N f x| ≤ C := by
  have hx1 : ‖x‖ < 1 := (mem_unitBall3_iff x).mp (positiveKernelSubball_subset_unitBall3 N hx)
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc -C = inexactUnitBallSol N (fun _ : UnitSphere3 ↦ -C) x :=
          (inexactUnitBallSol_const N (-C) hx1).symm
      _ ≤ inexactUnitBallSol N f x :=
          inexactUnitBallSol_le_of_ae_le_of_mem_positiveKernelSubball hN (integrable_const _) hf
            (hC.mono fun ξ hξ ↦ (abs_le.mp hξ).1) hx
  · calc inexactUnitBallSol N f x
        ≤ inexactUnitBallSol N (fun _ : UnitSphere3 ↦ C) x :=
          inexactUnitBallSol_le_of_ae_le_of_mem_positiveKernelSubball hN hf (integrable_const _)
            (hC.mono fun ξ hξ ↦ (abs_le.mp hξ).2) hx
      _ = C := inexactUnitBallSol_const N C hx1

/-- Uniform $L^\infty$ bound on $B_1^+(N)$: if $|f(\xi)| \le C$ for all $\xi \in \mathbb{S}^2$,
then $|(\Delta_1^{-1} P_N^1 f)(x)| \le C$ for all $x \in B_1^+(N)$. -/
theorem abs_inexactUnitBallSol_le_of_mem_positiveKernelSubball {N : ℕ} (hN : 4 ≤ N)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3) {C : ℝ}
    (hC : ∀ ξ : UnitSphere3, |f ξ| ≤ C) {x : E3} (hx : x ∈ positiveKernelSubball N) :
    |inexactUnitBallSol N f x| ≤ C :=
  abs_inexactUnitBallSol_le_of_ae_le_of_mem_positiveKernelSubball hN hf (ae_of_all _ hC) hx

/-- **Subball maximum principle (`eqn:ulbtk`) for bounded integrable data**: for $N \ge 4$ and
$x \in B_1^+(N)$,
$\inf_{\mathbb{S}^2} f \le (\Delta_1^{-1} P_N^1 f)(x) \le \sup_{\mathbb{S}^2} f$. -/
theorem inexactUnitBallSol_mem_Icc_of_bdd {N : ℕ} (hN : 4 ≤ N)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3)
    (hb_below : BddBelow (Set.range f)) (hb_above : BddAbove (Set.range f))
    {x : E3} (hx : x ∈ positiveKernelSubball N) :
    inexactUnitBallSol N f x ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) := by
  have hx1 : ‖x‖ < 1 := (mem_unitBall3_iff x).mp (positiveKernelSubball_subset_unitBall3 N hx)
  refine ⟨?_, ?_⟩
  · calc sInf (Set.range f)
        = inexactUnitBallSol N (fun _ : UnitSphere3 ↦ sInf (Set.range f)) x :=
          (inexactUnitBallSol_const N (sInf (Set.range f)) hx1).symm
      _ ≤ inexactUnitBallSol N f x :=
          inexactUnitBallSol_le_of_le_of_mem_positiveKernelSubball hN (integrable_const _) hf
            (fun ξ ↦ csInf_le hb_below ⟨ξ, rfl⟩) hx
  · calc inexactUnitBallSol N f x
        ≤ inexactUnitBallSol N (fun _ : UnitSphere3 ↦ sSup (Set.range f)) x :=
          inexactUnitBallSol_le_of_le_of_mem_positiveKernelSubball hN hf (integrable_const _)
            (fun ξ ↦ le_csSup hb_above ⟨ξ, rfl⟩) hx
      _ = sSup (Set.range f) := inexactUnitBallSol_const N (sSup (Set.range f)) hx1

/-- Polar form of `inexactUnitBallSol_mem_Icc_of_bdd` at $x = r\eta \in B_1^+(N)$. -/
theorem inexactUnitBallSol_smul_mem_Icc_of_bdd {N : ℕ} (hN : 4 ≤ N)
    {f : UnitSphere3 → ℝ} (hf : Integrable f sphereMeasure3)
    (hb_below : BddBelow (Set.range f)) (hb_above : BddAbove (Set.range f))
    {r : ℝ} {η : UnitSphere3} (hx : r • (η : E3) ∈ positiveKernelSubball N) :
    inexactUnitBallSol N f (r • (η : E3)) ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) :=
  inexactUnitBallSol_mem_Icc_of_bdd hN hf hb_below hb_above hx

/-- **Theorem `thm:nmp` (`eqn:ulbtk`) for piecewise-continuous data** ($N \ge 4$):
for $f \in \mathcal{C}_D$ and $x \in B_1^+(N)$,
$\inf_{\mathbb{S}^2} f \le (\Delta_1^{-1} P_N^1 f)(x) \le \sup_{\mathbb{S}^2} f$. -/
theorem inexactUnitBallSol_mem_Icc_of_isPiecewiseContOnSphere {N : ℕ} (hN : 4 ≤ N)
    {f : UnitSphere3 → ℝ} {D : Finset UnitSphere3} (hf : IsPiecewiseContOnSphere f D)
    {x : E3} (hx : x ∈ positiveKernelSubball N) :
    inexactUnitBallSol N f x ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) :=
  have hbdd := (isPiecewiseContOnSphere_iff f D).mp hf
  inexactUnitBallSol_mem_Icc_of_bdd hN hf.integrable hbdd.2.2 hbdd.2.1 hx

/-- Polar form of `inexactUnitBallSol_mem_Icc_of_isPiecewiseContOnSphere` at
$r\eta \in B_1^+(N)$. -/
theorem inexactUnitBallSol_smul_mem_Icc_of_isPiecewiseContOnSphere {N : ℕ} (hN : 4 ≤ N)
    {f : UnitSphere3 → ℝ} {D : Finset UnitSphere3} (hf : IsPiecewiseContOnSphere f D)
    {r : ℝ} {η : UnitSphere3} (hx : r • (η : E3) ∈ positiveKernelSubball N) :
    inexactUnitBallSol N f (r • (η : E3)) ∈ Set.Icc (sInf (Set.range f)) (sSup (Set.range f)) :=
  inexactUnitBallSol_mem_Icc_of_isPiecewiseContOnSphere hN hf hx

/-! ### Section 4: Non-Vacuity and Concrete Witnesses -/

private lemma integral_zonal_mul_coord_two (n : ℕ) (η : UnitSphere3) :
    ∫ ξ : UnitSphere3,
        ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) * (ξ : E3) 2
        ∂sphereMeasure3 =
      if n = 1 then 4 * Real.pi * (η : E3) 2 else 0 := by
  have hY : MvPolynomial.sphereEval (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 :=
    MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule
      (MvPolynomial.mem_harmonicSubmodule_iff.mpr
        ⟨MvPolynomial.isHomogeneous_X ℝ 2,
          (MvPolynomial.isHomogeneous_X ℝ 2).laplacian_eq_zero_of_le_one le_rfl⟩)
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) 1 := ⟨_, hY⟩
  have hfh := MvPolynomial.integral_toSphere_funkHecke_fin_three η
    ((Polynomial.legendre n).continuous.intervalIntegrable (-1) 1) Y
  have hY_apply (u : UnitSphere3) : (Y : C(UnitSphere3, ℝ)) u = (u : E3) 2 := by
    simp [Y, MvPolynomial.sphereEval_apply]
  simp_rw [hY_apply, ← sphereMeasure3_def] at hfh
  rw [show (fun ξ : UnitSphere3 ↦
        ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) * (ξ : E3) 2) =
      fun ξ : UnitSphere3 ↦ (2 * (n : ℝ) + 1) *
        ((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * (ξ : E3) 2) from
      funext fun _ ↦ by ring,
    integral_const_mul, hfh, MvPolynomial.funkHeckeEigenvalue_def,
    Polynomial.integral_legendre_mul_legendre]
  by_cases hn1 : n = 1
  · subst hn1; simp only [↓reduceIte]; ring
  · simp [hn1, Ne.symm hn1]

/-- Degree-`0` projection of the coordinate harmonic $\xi \mapsto \xi_2$ vanishes identically. -/
theorem sphericalHarmonicProjFun_zero_coord_two (η : UnitSphere3) :
    sphericalHarmonicProjFun 0 (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) η = 0 := by
  rw [sphericalHarmonicProjFun_apply,
    show (fun ξ : UnitSphere3 ↦
        truncatedPoissonKernel 0 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * (ξ : E3) 2) =
      fun ξ : UnitSphere3 ↦
        ((2 * ((0 : ℕ) : ℝ) + 1) * (Polynomial.legendre 0).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) *
          (ξ : E3) 2 from funext fun _ ↦ by simp [truncatedPoissonKernel_zero],
    integral_zonal_mul_coord_two 0 η]
  simp

/-- Degree $\ge 1$ projection reproduces the coordinate harmonic $\xi \mapsto \xi_2$ identically. -/
theorem sphericalHarmonicProjFun_coord_two {N : ℕ} (hN : 1 ≤ N) (η : UnitSphere3) :
    sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) η = (η : E3) 2 := by
  have hint (n : ℕ) : Integrable (fun ξ : UnitSphere3 ↦
      ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) * (ξ : E3) 2)
      sphereMeasure3 :=
    (by fun_prop : Continuous fun ξ : UnitSphere3 ↦ _).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hfun : (fun ξ : UnitSphere3 ↦
        truncatedPoissonKernel N 1 ⟪(η : E3), (ξ : E3)⟫_ℝ * (ξ : E3) 2) =
      fun ξ : UnitSphere3 ↦ ∑ n ∈ Finset.range (N + 1),
        ((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ) * (ξ : E3) 2 :=
    funext fun ξ ↦ by
      rw [truncatedPoissonKernel_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [one_pow, mul_one]
  rw [sphericalHarmonicProjFun_apply, hfun,
    integral_finsetSum (Finset.range (N + 1)) (fun n _ ↦ hint n)]
  simp_rw [integral_zonal_mul_coord_two _ η]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (by omega : 1 < N + 1), ↓reduceIte]
  field_simp [(by positivity : (4 * Real.pi) ≠ 0)]

/-- Degree-`0` (and arbitrary-degree) witness: $\Delta_1^{-1} P_N^1 1 = 1$ on $B_1$. -/
theorem inexactUnitBallSol_const_one (N : ℕ) {x : E3} (hx : ‖x‖ < 1) :
    inexactUnitBallSol N (fun _ : UnitSphere3 ↦ (1 : ℝ)) x = 1 :=
  inexactUnitBallSol_const N 1 hx

/-- Degree-`1` harmonic witness: for every $N \ge 1$ and $x \in B_1$,
$(\Delta_1^{-1} P_N^1 (\xi \mapsto \xi_2))(x) = x_2$. -/
theorem inexactUnitBallSol_coord_two {N : ℕ} (hN : 1 ≤ N) {x : E3} (hx : ‖x‖ < 1) :
    inexactUnitBallSol N (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) x = x 2 := by
  rw [inexactUnitBallSol_apply,
    show sphericalHarmonicProjFun N (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) =
      fun ξ : UnitSphere3 ↦ (ξ : E3) 2 from funext (sphericalHarmonicProjFun_coord_two hN)]
  exact ballPoissonIntegral_coord_two hx

/-- Degree-`0` truncation witness:
$\Delta_1^{-1} P_0^1 (\xi \mapsto \xi_2) = 0$ on $\mathbb{R}^3$. -/
theorem inexactUnitBallSol_zero_coord_two (x : E3) :
    inexactUnitBallSol 0 (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) x = 0 := by
  rw [inexactUnitBallSol_apply,
    show sphericalHarmonicProjFun 0 (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) = fun _ ↦ 0 from
      funext sphericalHarmonicProjFun_zero_coord_two,
    TauCeti.ballPoissonIntegral_zero]

/-- Concrete non-vacuous piecewise-continuous witness at odd degree $N = 5 \ge 4$: for the
non-continuous spike perturbation $g$ of $\xi \mapsto \xi_2$ at the north pole, $B_1^+(5)$
contains the nonzero point $r_5 \cdot \mathrm{sphericalDir}\,0\,0$, and on all of $B_1^+(5)$ the
inexact local solution satisfies
$(\Delta_1^{-1} P_5^1 g)(x) = x_2 \in [-1, 2] = [\inf_{\mathbb{S}^2} g, \sup_{\mathbb{S}^2} g]$. -/
theorem inexactUnitBallSol_five_spike_witness :
    let g : UnitSphere3 → ℝ :=
      fun ξ ↦ if ξ = sphericalDir 0 0 then (2 : ℝ) else (ξ : E3) 2
    IsPiecewiseContOnSphere g {sphericalDir 0 0} ∧ ¬ Continuous g ∧
      Odd (5 : ℕ) ∧ 4 ≤ (5 : ℕ) ∧
        theoreticalRadius 5 • (sphericalDir 0 0 : E3) ∈ positiveKernelSubball 5 ∧
          sInf (Set.range g) = -1 ∧ sSup (Set.range g) = 2 ∧
            ∀ x ∈ positiveKernelSubball 5,
              inexactUnitBallSol 5 g x = x 2 ∧
                inexactUnitBallSol 5 g x ∈ Set.Icc (sInf (Set.range g)) (sSup (Set.range g)) := by
  classical
  dsimp only
  let g : UnitSphere3 → ℝ := fun ξ ↦ if ξ = sphericalDir 0 0 then (2 : ℝ) else (ξ : E3) 2
  have hg_pc := isPiecewiseContOnSphere_spike_witness.1
  have hsub_pt : theoreticalRadius 5 • (sphericalDir 0 0 : E3) ∈ positiveKernelSubball 5 :=
    (smul_mem_positiveKernelSubball_iff 5 (theoreticalRadius_pos_of_four_le (by norm_num)).le
      (sphericalDir 0 0)).mpr le_rfl
  have hrange_bdd : BddBelow (Set.range g) ∧ BddAbove (Set.range g) :=
    let h := (isPiecewiseContOnSphere_iff g {sphericalDir 0 0}).mp hg_pc
    ⟨h.2.2, h.2.1⟩
  have hne_nonempty : (Set.range g).Nonempty := ⟨g (sphericalDir 0 0), sphericalDir 0 0, rfl⟩
  have hsInf_eq : sInf (Set.range g) = -1 := by
    have hsp_ne : sphericalDir Real.pi 0 ≠ sphericalDir 0 0 := fun h ↦ by
      have h2 := congrArg (fun ξ : UnitSphere3 ↦ (ξ : E3) 2) h
      simp only [sphericalDir_two, Real.cos_pi, Real.cos_zero] at h2; norm_num at h2
    refine le_antisymm ((csInf_le hrange_bdd.1 ⟨sphericalDir Real.pi 0, rfl⟩).trans_eq
      (by simp [g, hsp_ne, sphericalDir_two, Real.cos_pi])) (le_csInf hne_nonempty ?_)
    rintro _ ⟨ξ, rfl⟩
    dsimp only [g]; split_ifs
    · norm_num
    · exact neg_le_of_abs_le ((PiLp.norm_apply_le (ξ : E3) 2).trans_eq (norm_eq_of_mem_sphere ξ))
  have hsSup_eq : sSup (Set.range g) = 2 := by
    refine le_antisymm (csSup_le hne_nonempty ?_)
      ((by simp [g] : g (sphericalDir 0 0) = 2).symm.trans_le
        (le_csSup hrange_bdd.2 ⟨sphericalDir 0 0, rfl⟩))
    rintro _ ⟨ξ, rfl⟩
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact ((le_abs_self _).trans
        ((PiLp.norm_apply_le (ξ : E3) 2).trans_eq (norm_eq_of_mem_sphere ξ))).trans (by norm_num)
  have hae : g =ᵐ[sphereMeasure3] fun ξ : UnitSphere3 ↦ (ξ : E3) 2 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (sphereMeasure3_singleton (sphericalDir 0 0))]
      with ξ hξ
    simp [g, (by simpa using hξ : ξ ≠ sphericalDir 0 0)]
  have hproj : sphericalHarmonicProjFun 5 g = fun ξ : UnitSphere3 ↦ (ξ : E3) 2 :=
    (sphericalHarmonicProjFun_congr_ae hae).trans
      (funext (sphericalHarmonicProjFun_coord_two (by norm_num)))
  refine ⟨hg_pc, isPiecewiseContOnSphere_spike_witness.2, by decide, by decide,
    hsub_pt, hsInf_eq, hsSup_eq, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := (mem_unitBall3_iff x).mp (positiveKernelSubball_subset_unitBall3 5 hx)
  refine ⟨?_, inexactUnitBallSol_mem_Icc_of_isPiecewiseContOnSphere (by norm_num) hg_pc hx⟩
  rw [inexactUnitBallSol_apply, hproj]
  exact ballPoissonIntegral_coord_two hx1

end Papers.arxiv_2610_13793

end
