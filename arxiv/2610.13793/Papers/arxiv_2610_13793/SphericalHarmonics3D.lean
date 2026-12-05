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

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure

/-!
# Spherical Harmonics on $\mathbb{S}^2$, Fourier–Laplace Expansion, and $L^2$ Completeness

Formalizes the 3D unit-ball/sphere geometric carriers, surface measure, spherical harmonic addition
theorem, Fourier–Laplace expansion, and $L^2(\mathbb{S}^2)$ completeness from Section 2 of
Nibedita Ghosh, *Analysis of an inexact Schwarz domain decomposition method in 3D*
(`arXiv:2610.13793`, `main.tex`, lines 114–204).

## Main declarations

* `Papers.arxiv_2610_13793.E3`, `Papers.arxiv_2610_13793.unitBall3`,
  `Papers.arxiv_2610_13793.UnitSphere3`,
  `Papers.arxiv_2610_13793.sphereMeasure3`, `Papers.arxiv_2610_13793.sphereMeasure3_univ`,
  `Papers.arxiv_2610_13793.sphereMeasure3_real_univ`,
  `Papers.arxiv_2610_13793.sphereMeasure3_singleton`,
  `Papers.arxiv_2610_13793.sphericalDir`,
  `Papers.arxiv_2610_13793.inner_sphericalDir_eq_sphericalCos`,
  `Papers.arxiv_2610_13793.integral_sphereMeasure3_eq_sphericalDir`,
  `Papers.arxiv_2610_13793.IsPiecewiseContOnSphere`.
* `Papers.arxiv_2610_13793.sphericalHarmonicSphere`,
  `Papers.arxiv_2610_13793.sphericalHarmonicSphereLp`,
  `Papers.arxiv_2610_13793.integral_sphericalHarmonicSphere_mul_star`,
  `Papers.arxiv_2610_13793.orthonormal_sphericalHarmonicSphereLp`,
  `Papers.arxiv_2610_13793.legendre_inner_eq_sum_sphericalHarmonicSphere`,
  `Papers.arxiv_2610_13793.zonalHarmonic_eq_four_pi_mul_sum_sphericalHarmonicSphere`.
* `Papers.arxiv_2610_13793.fourierLaplaceCoeff`,
  `Papers.arxiv_2610_13793.fourierLaplacePartialSum`,
  `Papers.arxiv_2610_13793.fourierLaplacePartialSumSphere`,
  `Papers.arxiv_2610_13793.ae_eq_zero_of_forall_fourierLaplaceCoeff_eq_zero`,
  `Papers.arxiv_2610_13793.sphericalHarmonicHilbertBasis3`,
  `Papers.arxiv_2610_13793.tendsto_fourierLaplacePartialSum_lp`,
  `Papers.arxiv_2610_13793.zonalProjectionLp_eq_sum_sphericalHarmonicToSphereHilbertBasis`.

## Source correspondence

* `main.tex`:
  - Section 2 (`\label{sec:2}`,
    lines 114–204): `unitBall3`, `UnitSphere3`, `sphereMeasure3`, `sphericalDir`,
    `IsPiecewiseContOnSphere`, `sphericalHarmonicSphere`, `fourierLaplaceCoeff`,
    `fourierLaplacePartialSum`, `sphericalHarmonicHilbertBasis3`,
    `tendsto_fourierLaplacePartialSum_lp`,
    `zonalProjectionLp_eq_sum_sphericalHarmonicToSphereHilbertBasis`.

## Formalization Notes

None (Section 2's unnumbered pointwise-convergence remark at lines 196–198 is not formalized
here).
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter
open scoped Topology ENNReal Pointwise

namespace Papers.arxiv_2610_13793

/-! ### Section 1: 3D Unit Ball, Unit Sphere, Surface Measure, and Boundary Data -/

/-- Canonical 3D real Euclidean space $\mathbb{R}^3$. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The open unit ball $B = \{x \in \mathbb{R}^3 \mid \|x\| < 1\}$. -/
def unitBall3 : Set E3 := Metric.ball 0 1

/-- Definitional unfolding of `Papers.arxiv_2610_13793.unitBall3`. -/
lemma unitBall3_def : unitBall3 = Metric.ball (0 : E3) 1 := rfl

/-- Membership characterization for `Papers.arxiv_2610_13793.unitBall3`. -/
@[simp, grind =]
theorem mem_unitBall3_iff (x : E3) : x ∈ unitBall3 ↔ ‖x‖ < 1 := mem_ball_zero_iff

/-- The unit sphere $\partial B = \mathbb{S}^2 \subset \mathbb{R}^3$. -/
abbrev UnitSphere3 : Type := Metric.sphere (0 : E3) 1

/-- Surface measure on $\mathbb{S}^2 \subset \mathbb{R}^3$ induced by Lebesgue measure. -/
def sphereMeasure3 : Measure UnitSphere3 := (volume : Measure E3).toSphere

/-- Definitional unfolding of `Papers.arxiv_2610_13793.sphereMeasure3`. -/
lemma sphereMeasure3_def : sphereMeasure3 = (volume : Measure E3).toSphere := rfl

/-- `sphereMeasure3` is a finite measure. -/
instance instIsFiniteMeasureSphereMeasure3 : IsFiniteMeasure sphereMeasure3 :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure E3).toSphere)

/-- Total `ENNReal` surface measure of $\mathbb{S}^2$ is $4\pi$. -/
theorem sphereMeasure3_univ : sphereMeasure3 Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [sphereMeasure3_def, SphericalHarmonic.toSphere_volume_fin_three_univ]

/-- Total real surface area of $\mathbb{S}^2$ is $4\pi$. -/
theorem sphereMeasure3_real_univ : sphereMeasure3.real Set.univ = 4 * Real.pi := by
  rw [sphereMeasure3_def, SphericalHarmonic.toSphere_volume_fin_three_real_univ]

/-- Every singleton on $\mathbb{S}^2$ has zero surface measure. -/
theorem sphereMeasure3_singleton (x : UnitSphere3) : sphereMeasure3 {x} = 0 := by
  rw [sphereMeasure3_def, (volume : Measure E3).toSphere_apply' (measurableSet_singleton x)]
  let S : Submodule ℝ E3 := Submodule.span ℝ ({(x : E3)} : Set E3)
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    have hfr := congrArg (fun M : Submodule ℝ E3 ↦ Module.finrank ℝ M) htop
    rw [finrank_top, finrank_euclideanSpace_fin] at hfr
    have hle : Module.finrank ℝ S ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) (M := E3) ({(x : E3)} : Set E3)
    omega
  have hsub : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : UnitSphere3 → E3) '' {x}) ⊆ (S : Set E3) := by
    rintro _ ⟨t, _, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hy]
    exact Submodule.smul_mem S t (Submodule.subset_span (Set.mem_singleton (x : E3)))
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume S hS_ne_top), mul_zero]

/-- `sphereMeasure3` has no atoms (`NullSingletonClass`). -/
instance instNullSingletonClassSphereMeasure3 : NullSingletonClass sphereMeasure3 :=
  ⟨sphereMeasure3_singleton⟩

/-- Spherical coordinate parametrization of $\mathbb{S}^2$ by colatitude $\theta$ and azimuth
$\phi$: $(\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta)$. -/
def sphericalDir (θ φ : ℝ) : UnitSphere3 :=
  ⟨WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ], by
    rw [mem_sphere_zero_iff_norm, ← SphericalHarmonic.sphereParam_colatitude,
      SphericalHarmonic.norm_sphereParam]⟩

/-- Definitional unfolding of `Papers.arxiv_2610_13793.sphericalDir` as an element of `E3`. -/
lemma coe_sphericalDir (θ φ : ℝ) :
    (sphericalDir θ φ : E3) =
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := rfl

@[simp, grind =]
lemma sphericalDir_zero (θ φ : ℝ) : (sphericalDir θ φ : E3) 0 = Real.sin θ * Real.cos φ := rfl

@[simp, grind =]
lemma sphericalDir_one (θ φ : ℝ) : (sphericalDir θ φ : E3) 1 = Real.sin θ * Real.sin φ := rfl

@[simp, grind =]
lemma sphericalDir_two (θ φ : ℝ) : (sphericalDir θ φ : E3) 2 = Real.cos θ := rfl

/-- Bridge between colatitude–azimuth `sphericalDir θ φ` and `SphericalHarmonic.sphereParamSphere`
via latitude $\pi / 2 - \theta$. -/
theorem sphericalDir_eq_sphereParamSphere (θ φ : ℝ) :
    sphericalDir θ φ = SphericalHarmonic.sphereParamSphere φ (Real.pi / 2 - θ) :=
  Subtype.ext (SphericalHarmonic.sphereParam_colatitude φ θ).symm

/-- Continuity of `(θ, φ) ↦ sphericalDir θ φ`. -/
@[fun_prop]
theorem continuous_sphericalDir : Continuous (fun p : ℝ × ℝ ↦ sphericalDir p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ sphericalDir p.1 p.2) =
      fun p ↦ SphericalHarmonic.sphereParamSphere p.2 (Real.pi / 2 - p.1) :=
    funext fun p ↦ sphericalDir_eq_sphereParamSphere p.1 p.2
  rw [hfun]
  exact SphericalHarmonic.continuous_sphereParamSphere.comp
    (continuous_snd.prodMk (continuous_const.sub continuous_fst))

/-- Inner product of two spherical directions expressed via `SphericalHarmonic.sphericalCos`. -/
theorem inner_sphericalDir_eq_sphericalCos (θ φ θ' φ' : ℝ) :
    ⟪(sphericalDir θ φ : E3), (sphericalDir θ' φ' : E3)⟫_ℝ =
      SphericalHarmonic.sphericalCos φ θ φ' θ' := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, sphericalDir_zero,
    sphericalDir_one, sphericalDir_two, SphericalHarmonic.sphericalCos_def, Real.cos_sub]
  ring

/-- Surjectivity of `sphericalDir` from $[0, \pi] \times [-\pi, \pi]$ onto $\mathbb{S}^2$. -/
theorem exists_sphericalDir_eq (ξ : UnitSphere3) :
    ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ ∈ Set.Icc (-Real.pi) Real.pi, sphericalDir θ φ = ξ := by
  obtain ⟨φ, hφ, lat, hlat, hEq⟩ :=
    SphericalHarmonic.exists_sphereParam_eq (norm_eq_of_mem_sphere ξ)
  refine ⟨Real.pi / 2 - lat, ⟨by linarith [hlat.2], by linarith [hlat.1]⟩, φ, hφ, ?_⟩
  rw [sphericalDir_eq_sphereParamSphere, show Real.pi / 2 - (Real.pi / 2 - lat) = lat by ring]
  exact Subtype.ext hEq

/-- Surface integral over $\mathbb{S}^2$ written in colatitude $\theta \in [0, \pi]$ and azimuth
$\phi \in [0, 2\pi]$. -/
theorem integral_sphereMeasure3_eq_sphericalDir {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : UnitSphere3 → F} (hf : Integrable f sphereMeasure3) :
    ∫ ξ : UnitSphere3, f ξ ∂sphereMeasure3 =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
        f (sphericalDir θ φ) := by
  rw [sphereMeasure3_def] at hf ⊢
  rw [SphericalHarmonic.integral_toSphere_fin_three hf]
  have hazim (lat : ℝ) :
      ∫ φ in (-Real.pi)..Real.pi, f (SphericalHarmonic.sphereParamSphere φ lat) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f (SphericalHarmonic.sphereParamSphere φ lat) := by
    have hper : Function.Periodic (fun φ ↦ f (SphericalHarmonic.sphereParamSphere φ lat))
        (2 * Real.pi) := fun φ ↦ congrArg f <| Subtype.ext <| by
      ext i
      fin_cases i <;>
        simp [SphericalHarmonic.sphereParam_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      hper.intervalIntegral_add_eq (-Real.pi) 0
  simp_rw [hazim]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi)
    (fun lat : ℝ ↦ Real.cos lat •
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f (SphericalHarmonic.sphereParamSphere φ lat))
    (Real.pi / 2)
  rw [sub_zero, show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.cos_pi_div_two_sub]
  congr 1
  exact intervalIntegral.integral_congr fun φ _ ↦ by
    rw [sphericalDir_eq_sphereParamSphere]

/-- Piecewise-continuous boundary data on $\mathbb{S}^2$ with finite discontinuity set `D`:
`f` is continuous on `Dᶜ` and globally bounded. -/
def IsPiecewiseContOnSphere (f : UnitSphere3 → ℝ) (D : Finset UnitSphere3) : Prop :=
  ContinuousOn f ((D : Set UnitSphere3)ᶜ) ∧ BddAbove (Set.range f) ∧ BddBelow (Set.range f)

/-- Definitional unfolding of `Papers.arxiv_2610_13793.IsPiecewiseContOnSphere`. -/
lemma isPiecewiseContOnSphere_def (f : UnitSphere3 → ℝ) (D : Finset UnitSphere3) :
    IsPiecewiseContOnSphere f D =
      (ContinuousOn f ((D : Set UnitSphere3)ᶜ) ∧
        BddAbove (Set.range f) ∧ BddBelow (Set.range f)) := rfl

/-- Characterization of `Papers.arxiv_2610_13793.IsPiecewiseContOnSphere`. -/
@[simp, grind =]
theorem isPiecewiseContOnSphere_iff (f : UnitSphere3 → ℝ) (D : Finset UnitSphere3) :
    IsPiecewiseContOnSphere f D ↔
      ContinuousOn f ((D : Set UnitSphere3)ᶜ) ∧
        BddAbove (Set.range f) ∧ BddBelow (Set.range f) := Iff.rfl

/-- Every continuous function on $\mathbb{S}^2$ is piecewise continuous for any finite
discontinuity set `D`. -/
theorem isPiecewiseContOnSphere_of_continuous {f : UnitSphere3 → ℝ} (hf : Continuous f)
    (D : Finset UnitSphere3) : IsPiecewiseContOnSphere f D :=
  ⟨hf.continuousOn, (isCompact_univ.image hf).bddAbove.mono (by simp),
    (isCompact_univ.image hf).bddBelow.mono (by simp)⟩

/-- Monotonicity of `IsPiecewiseContOnSphere` under enlarging the discontinuity set. -/
theorem IsPiecewiseContOnSphere.mono {f : UnitSphere3 → ℝ} {D D' : Finset UnitSphere3}
    (hDD' : D ⊆ D') (hf : IsPiecewiseContOnSphere f D) : IsPiecewiseContOnSphere f D' :=
  ⟨hf.1.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hDD')), hf.2.1, hf.2.2⟩

/-- Measurability of piecewise-continuous functions on $\mathbb{S}^2$. -/
theorem IsPiecewiseContOnSphere.measurable {f : UnitSphere3 → ℝ} {D : Finset UnitSphere3}
    (hf : IsPiecewiseContOnSphere f D) : Measurable f :=
  hf.1.measurable_of_countable_compl (by
    rw [compl_compl]
    exact D.finite_toSet.countable)

/-- Every piecewise-continuous function on $\mathbb{S}^2$ lies in $L^\infty(\mathbb{S}^2)$. -/
theorem IsPiecewiseContOnSphere.memLp_top {f : UnitSphere3 → ℝ} {D : Finset UnitSphere3}
    (hf : IsPiecewiseContOnSphere f D) : MemLp f ∞ sphereMeasure3 := by
  obtain ⟨ub, hub⟩ := hf.2.1
  obtain ⟨lb, hlb⟩ := hf.2.2
  refine memLp_top_of_bound hf.measurable.aestronglyMeasurable (max |ub| |lb|)
    (ae_of_all _ fun ξ ↦ ?_)
  have h1 : f ξ ≤ ub := hub ⟨ξ, rfl⟩
  have h2 : lb ≤ f ξ := hlb ⟨ξ, rfl⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le lb, le_max_right |ub| |lb|],
    by linarith [le_abs_self ub, le_max_left |ub| |lb|]⟩

/-- Every piecewise-continuous function on $\mathbb{S}^2$ lies in $L^2(\mathbb{S}^2)$. -/
theorem IsPiecewiseContOnSphere.memLp_two {f : UnitSphere3 → ℝ} {D : Finset UnitSphere3}
    (hf : IsPiecewiseContOnSphere f D) : MemLp f 2 sphereMeasure3 :=
  hf.memLp_top.mono_exponent le_top

/-- Every piecewise-continuous function on $\mathbb{S}^2$ is integrable on $\mathbb{S}^2$. -/
theorem IsPiecewiseContOnSphere.integrable {f : UnitSphere3 → ℝ} {D : Finset UnitSphere3}
    (hf : IsPiecewiseContOnSphere f D) : Integrable f sphereMeasure3 :=
  memLp_one_iff_integrable.mp (hf.memLp_top.mono_exponent le_top)

/-! ### Section 2: Spherical Harmonics, Fourier–Laplace Expansion, and $L^2$ Completeness -/

/-- Cartesian polynomial representation of the Condon–Shortley complex spherical harmonic
$Y_n^m$ on $\mathbb{S}^2 \subset \mathbb{R}^3$, continuous across both poles. -/
def sphericalHarmonicSphere (n : ℕ) (m : ℤ) (ξ : UnitSphere3) : ℂ :=
  if |m| ≤ (n : ℤ) then
    let pv := ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval ((ξ : E3) 2)
    if 0 ≤ m then
      (((-1 : ℝ) ^ m.natAbs * SphericalHarmonic.normFactor n m * pv : ℝ) : ℂ) *
        (((ξ : E3) 0 : ℂ) + Complex.I * ((ξ : E3) 1 : ℂ)) ^ m.natAbs
    else
      ((SphericalHarmonic.normFactor n (m.natAbs : ℤ) * pv : ℝ) : ℂ) *
        (((ξ : E3) 0 : ℂ) - Complex.I * ((ξ : E3) 1 : ℂ)) ^ m.natAbs
  else 0

/-- Definitional unfolding of `Papers.arxiv_2610_13793.sphericalHarmonicSphere`. -/
lemma sphericalHarmonicSphere_def (n : ℕ) (m : ℤ) (ξ : UnitSphere3) :
    sphericalHarmonicSphere n m ξ =
      if |m| ≤ (n : ℤ) then
        let pv := ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval ((ξ : E3) 2)
        if 0 ≤ m then
          (((-1 : ℝ) ^ m.natAbs * SphericalHarmonic.normFactor n m * pv : ℝ) : ℂ) *
            (((ξ : E3) 0 : ℂ) + Complex.I * ((ξ : E3) 1 : ℂ)) ^ m.natAbs
        else
          ((SphericalHarmonic.normFactor n (m.natAbs : ℤ) * pv : ℝ) : ℂ) *
            (((ξ : E3) 0 : ℂ) - Complex.I * ((ξ : E3) 1 : ℂ)) ^ m.natAbs
      else 0 := rfl

/-- Vanishing of `sphericalHarmonicSphere n m` when `m < -n`. -/
@[simp, grind =]
theorem sphericalHarmonicSphere_eq_zero_of_lt {n : ℕ} {m : ℤ} (hm : m < -(n : ℤ))
    (ξ : UnitSphere3) : sphericalHarmonicSphere n m ξ = 0 := by
  simp [sphericalHarmonicSphere_def, show ¬|m| ≤ (n : ℤ) by rw [abs_le]; omega]

/-- Vanishing of `sphericalHarmonicSphere n m` when `n < m`. -/
@[simp, grind =]
theorem sphericalHarmonicSphere_eq_zero_of_gt {n : ℕ} {m : ℤ} (hm : (n : ℤ) < m)
    (ξ : UnitSphere3) : sphericalHarmonicSphere n m ξ = 0 := by
  simp [sphericalHarmonicSphere_def, show ¬|m| ≤ (n : ℤ) by rw [abs_le]; omega]

/-- Conjugation symmetry of `sphericalHarmonicSphere` under sign change of `m`. -/
theorem sphericalHarmonicSphere_neg (n : ℕ) (m : ℤ) (ξ : UnitSphere3) :
    sphericalHarmonicSphere n (-m) ξ = (-1 : ℂ) ^ m * star (sphericalHarmonicSphere n m ξ) := by
  have hpos_case (k : ℕ) :
      sphericalHarmonicSphere n (-((k + 1 : ℕ) : ℤ)) ξ =
        (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) * star (sphericalHarmonicSphere n ((k + 1 : ℕ) : ℤ) ξ) := by
    by_cases hm : |((k + 1 : ℕ) : ℤ)| ≤ (n : ℤ)
    · have hm' : |-((k + 1 : ℕ) : ℤ)| ≤ (n : ℤ) := by rwa [abs_neg]
      simp only [sphericalHarmonicSphere_def, hm, hm', Int.natCast_nonneg,
        show ¬(0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte, Int.natAbs_neg,
        Int.natAbs_natCast, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, map_add,
        map_mul, Complex.conj_I, neg_mul, zpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one]
      have hsq : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (SphericalHarmonic.normFactor n ((k + 1 : ℕ) : ℤ) : ℂ) *
        ((((Polynomial.derivative^[k + 1]) (Polynomial.legendre n)).eval ((ξ : E3) 2) : ℝ) : ℂ) *
        (((ξ : E3) 0 : ℂ) + -(Complex.I * ((ξ : E3) 1 : ℂ))) ^ (k + 1) * hsq.symm
    · have hm' : ¬|-((k + 1 : ℕ) : ℤ)| ≤ (n : ℤ) := by rwa [abs_neg]
      rw [sphericalHarmonicSphere_def, sphericalHarmonicSphere_def,
        ite_eq_right (fun h ↦ hm' h), ite_eq_right (fun h ↦ hm h), star_zero, mul_zero]
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    have h := congr_arg (fun z : ℂ ↦ (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * star z) (hpos_case k)
    have hsq : (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
    simp only [star_mul', star_star, star_zpow₀, star_neg, star_one, ← mul_assoc, hsq, one_mul]
      at h
    simpa only [neg_neg] using h.symm
  · simp [sphericalHarmonicSphere_def]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨m.toNat - 1, by omega⟩
    exact hpos_case k

/-- Evaluation of `sphericalHarmonicSphere n m` at `sphericalDir θ φ` matches
`SphericalHarmonic.sphericalHarmonic n m φ θ` for colatitude $\theta \in [0, \pi]$. -/
theorem sphericalHarmonicSphere_sphericalDir (n : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    sphericalHarmonicSphere n m (sphericalDir θ φ) =
      SphericalHarmonic.sphericalHarmonic n m φ θ := by
  have hnat (k : ℕ) :
      sphericalHarmonicSphere n (k : ℤ) (sphericalDir θ φ) =
        SphericalHarmonic.sphericalHarmonic n (k : ℤ) φ θ := by
    by_cases hk : |(k : ℤ)| ≤ (n : ℤ)
    · have hexp : (((Real.sin θ * Real.cos φ : ℝ) : ℂ) +
            Complex.I * ((Real.sin θ * Real.sin φ : ℝ) : ℂ)) ^ k =
          ((Real.sin θ ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) := by
        rw [show ((Real.sin θ * Real.cos φ : ℝ) : ℂ) +
              Complex.I * ((Real.sin θ * Real.sin φ : ℝ) : ℂ) =
            (Real.sin θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) by
              rw [Complex.exp_mul_I]; push_cast; ring, mul_pow, ← Complex.exp_nat_mul]
        push_cast
        congr 2
        ring
      simp only [sphericalHarmonicSphere_def, hk, Int.natCast_nonneg, ↓reduceIte,
        sphericalDir_zero, sphericalDir_one, sphericalDir_two, Int.natAbs_natCast]
      rw [hexp, SphericalHarmonic.sphericalHarmonic_def, Real.assocLegendre_cos n (k : ℤ) hθ]
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast]
      push_cast
      ring
    · simp only [sphericalHarmonicSphere_def, hk, ↓reduceIte]
      exact (SphericalHarmonic.sphericalHarmonic_eq_zero_of_gt (n := n) (m := (k : ℤ))
        (by simp at hk; omega) φ θ).symm
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hnat k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    rw [sphericalHarmonicSphere_neg, hnat (k + 1)]
    have hconj := congr_arg star
      (SphericalHarmonic.star_sphericalHarmonic_neg n ((k + 1 : ℕ) : ℤ) φ θ)
    simp only [star_star, star_mul', star_zpow₀, star_neg, star_one] at hconj
    rw [hconj]

/-- Continuity of `sphericalHarmonicSphere n m` on $\mathbb{S}^2$. -/
@[fun_prop]
theorem continuous_sphericalHarmonicSphere (n : ℕ) (m : ℤ) :
    Continuous (sphericalHarmonicSphere n m) := by
  have hc (i : Fin 3) : Continuous (fun ξ : UnitSphere3 ↦ (ξ : E3) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val
  have hfun : sphericalHarmonicSphere n m = fun ξ : UnitSphere3 ↦
      if |m| ≤ (n : ℤ) then
        let pv := ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval ((ξ : E3) 2)
        if 0 ≤ m then
          (((-1 : ℝ) ^ m.natAbs * SphericalHarmonic.normFactor n m * pv : ℝ) : ℂ) *
            (((ξ : E3) 0 : ℂ) + Complex.I * ((ξ : E3) 1 : ℂ)) ^ m.natAbs
        else
          ((SphericalHarmonic.normFactor n (m.natAbs : ℤ) * pv : ℝ) : ℂ) *
            (((ξ : E3) 0 : ℂ) - Complex.I * ((ξ : E3) 1 : ℂ)) ^ m.natAbs
      else 0 := funext (sphericalHarmonicSphere_def n m)
  rw [hfun]
  split_ifs
  · exact (Complex.continuous_ofReal.comp (continuous_const.mul
      (((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).continuous.comp
        (hc 2)))).mul
      (((Complex.continuous_ofReal.comp (hc 0)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hc 1)))).pow _)
  · exact (Complex.continuous_ofReal.comp (continuous_const.mul
      (((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).continuous.comp
        (hc 2)))).mul
      (((Complex.continuous_ofReal.comp (hc 0)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp (hc 1)))).pow _)
  · exact continuous_const

/-- Every spherical harmonic `sphericalHarmonicSphere n m` belongs to
$L^2(\mathbb{S}^2; \mathbb{C})$. -/
theorem memLp_sphericalHarmonicSphere (n : ℕ) (m : ℤ) :
    MemLp (sphericalHarmonicSphere n m) 2 sphereMeasure3 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphericalHarmonicSphere n m).continuousOn
  exact (memLp_top_of_bound (continuous_sphericalHarmonicSphere n m).aestronglyMeasurable C
    (ae_of_all _ fun ξ ↦ hC ξ (mem_univ ξ))).mono_exponent le_top

/-- The $(n, m)$-th complex spherical harmonic embedded in $L^2(\mathbb{S}^2; \mathbb{C})$. -/
def sphericalHarmonicSphereLp (n : ℕ) (m : ℤ) : Lp ℂ 2 sphereMeasure3 :=
  (memLp_sphericalHarmonicSphere n m).toLp (sphericalHarmonicSphere n m)

/-- Definitional unfolding of `Papers.arxiv_2610_13793.sphericalHarmonicSphereLp`. -/
lemma sphericalHarmonicSphereLp_def (n : ℕ) (m : ℤ) :
    sphericalHarmonicSphereLp n m =
      (memLp_sphericalHarmonicSphere n m).toLp (sphericalHarmonicSphere n m) := rfl

/-- Almost-everywhere evaluation of `sphericalHarmonicSphereLp n m`. -/
theorem coeFn_sphericalHarmonicSphereLp (n : ℕ) (m : ℤ) :
    (sphericalHarmonicSphereLp n m : UnitSphere3 → ℂ) =ᵐ[sphereMeasure3]
      sphericalHarmonicSphere n m :=
  (memLp_sphericalHarmonicSphere n m).coeFn_toLp

/-- Full $L^2(\mathbb{S}^2; \mathbb{C})$ orthonormality of `sphericalHarmonicSphere`. -/
theorem integral_sphericalHarmonicSphere_mul_star {n₁ n₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (n₁ : ℤ)) (hm₂ : |m₂| ≤ (n₂ : ℤ)) :
    ∫ ξ : UnitSphere3, sphericalHarmonicSphere n₁ m₁ ξ * star (sphericalHarmonicSphere n₂ m₂ ξ)
        ∂sphereMeasure3 =
      if (n₁, m₁) = (n₂, m₂) then 1 else 0 := by
  have hint : Integrable (fun ξ : UnitSphere3 ↦
      sphericalHarmonicSphere n₁ m₁ ξ * star (sphericalHarmonicSphere n₂ m₂ ξ)) sphereMeasure3 :=
    ((continuous_sphericalHarmonicSphere n₁ m₁).mul
      (continuous_sphericalHarmonicSphere n₂ m₂).star).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_sphereMeasure3_eq_sphericalDir hint]
  have hinner : ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          sphericalHarmonicSphere n₁ m₁ (sphericalDir θ φ) *
            star (sphericalHarmonicSphere n₂ m₂ (sphericalDir θ φ)) =
      SphericalHarmonic.sphericalInner
        (SphericalHarmonic.sphericalHarmonic n₁ m₁)
        (SphericalHarmonic.sphericalHarmonic n₂ m₂) := by
    rw [SphericalHarmonic.sphericalInner_def]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [Complex.real_smul, mul_comm (Real.sin θ : ℂ)]
    congr 1
    exact intervalIntegral.integral_congr fun φ _ ↦ by
      rw [sphericalHarmonicSphere_sphericalDir n₁ m₁ hθ φ,
        sphericalHarmonicSphere_sphericalDir n₂ m₂ hθ φ]
  rw [hinner, SphericalHarmonic.sphericalInner_sphericalHarmonic hm₁ hm₂]

/-- Orthonormality of `{sphericalHarmonicSphereLp n m | |m| ≤ n}` in
$L^2(\mathbb{S}^2; \mathbb{C})$. -/
theorem orthonormal_sphericalHarmonicSphereLp :
    Orthonormal ℂ (fun p : {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ)} ↦
      sphericalHarmonicSphereLp p.1.1 p.1.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨⟨n₁, m₁⟩, hm₁⟩ ⟨⟨n₂, m₂⟩, hm₂⟩
  rw [L2.inner_def]
  have hcongr : (fun ξ : UnitSphere3 ↦
        @inner ℂ _ _ (sphericalHarmonicSphereLp n₁ m₁ ξ) (sphericalHarmonicSphereLp n₂ m₂ ξ)) =ᵐ[
          sphereMeasure3]
      fun ξ ↦ sphericalHarmonicSphere n₂ m₂ ξ * star (sphericalHarmonicSphere n₁ m₁ ξ) := by
    filter_upwards [coeFn_sphericalHarmonicSphereLp n₁ m₁,
      coeFn_sphericalHarmonicSphereLp n₂ m₂] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply]
    rfl
  rw [integral_congr_ae hcongr, integral_sphericalHarmonicSphere_mul_star hm₂ hm₁]
  by_cases h : (n₁, m₁) = (n₂, m₂)
  · simp [h]
  · have h' : (n₂, m₂) ≠ (n₁, m₁) := fun heq ↦ h heq.symm
    simp [h, h']

/-- **Spherical harmonic addition theorem on $\mathbb{S}^2$**:
$P_n(\langle \eta, \xi \rangle) = \frac{4\pi}{2n+1} \sum_{m=-n}^n
Y_n^m(\eta)\overline{Y_n^m(\xi)}$. -/
theorem legendre_inner_eq_sum_sphericalHarmonicSphere (n : ℕ) (η ξ : UnitSphere3) :
    (((Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ : ℝ) : ℂ) =
      ((4 * Real.pi / (2 * (n : ℝ) + 1) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          sphericalHarmonicSphere n m η * star (sphericalHarmonicSphere n m ξ) := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_sphericalDir_eq η
  obtain ⟨θ', hθ', φ', _, rfl⟩ := exists_sphericalDir_eq ξ
  rw [inner_sphericalDir_eq_sphericalCos, SphericalHarmonic.legendre_sphericalCos n φ φ' hθ hθ']
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sphericalHarmonicSphere_sphericalDir n m hθ φ,
    sphericalHarmonicSphere_sphericalDir n m hθ' φ']

/-- Bridge between `MvPolynomial.zonalHarmonic n` on $\mathbb{S}^2$ and the complex spherical
harmonic addition kernel $4\pi \sum_{m=-n}^n Y_n^m(\eta)\overline{Y_n^m(\xi)}$. -/
theorem zonalHarmonic_eq_four_pi_mul_sum_sphericalHarmonicSphere (n : ℕ) (η ξ : UnitSphere3) :
    (((MvPolynomial.zonalHarmonic n η : C(UnitSphere3, ℝ)) ξ : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ)) *
        ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          sphericalHarmonicSphere n m η * star (sphericalHarmonicSphere n m ξ) := by
  rw [MvPolynomial.zonalHarmonic_fin_three_apply, Complex.ofReal_mul,
    legendre_inner_eq_sum_sphericalHarmonicSphere, ← mul_assoc]
  congr 1
  have h2n1 : (2 * (n : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * (n : ℝ) + 1) ≠ 0)
  push_cast
  field_simp [h2n1]

/-- Angular coordinate form of the zonal harmonic addition bridge on $\mathbb{S}^2$. -/
theorem zonalHarmonic_sphericalDir_eq (n : ℕ) {θ θ' : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hθ' : θ' ∈ Set.Icc 0 Real.pi) (φ φ' : ℝ) :
    (((MvPolynomial.zonalHarmonic n (sphericalDir θ φ) : C(UnitSphere3, ℝ))
        (sphericalDir θ' φ') : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ)) *
        ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
          SphericalHarmonic.sphericalHarmonic n m φ θ *
            star (SphericalHarmonic.sphericalHarmonic n m φ' θ') := by
  rw [zonalHarmonic_eq_four_pi_mul_sum_sphericalHarmonicSphere]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sphericalHarmonicSphere_sphericalDir n m hθ φ,
    sphericalHarmonicSphere_sphericalDir n m hθ' φ']

/-- Fourier–Laplace coefficient $a_{nm} = \langle f, Y_n^m \rangle_{L^2(\mathbb{S}^2)}$ of
boundary data $f : \mathbb{S}^2 \to \mathbb{C}$. -/
def fourierLaplaceCoeff (f : UnitSphere3 → ℂ) (n : ℕ) (m : ℤ) : ℂ :=
  ∫ ξ : UnitSphere3, f ξ * star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3

/-- Definitional unfolding of `Papers.arxiv_2610_13793.fourierLaplaceCoeff`. -/
lemma fourierLaplaceCoeff_def (f : UnitSphere3 → ℂ) (n : ℕ) (m : ℤ) :
    fourierLaplaceCoeff f n m =
      ∫ ξ : UnitSphere3, f ξ * star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3 := rfl

/-- Angular surface-integral formula for `fourierLaplaceCoeff` matching
$\int_0^\pi \int_0^{2\pi} f(\theta, \phi) \overline{Y_n^m(\theta, \phi)} \sin\theta\,d\phi\,d\theta$
with `SphericalHarmonic.sphericalHarmonic n m`. -/
theorem fourierLaplaceCoeff_eq_sphericalIntegral {f : UnitSphere3 → ℂ}
    (hf : Integrable f sphereMeasure3) (n : ℕ) (m : ℤ) :
    fourierLaplaceCoeff f n m =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        f (sphericalDir θ φ) * star (SphericalHarmonic.sphericalHarmonic n m φ θ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphericalHarmonicSphere n m).star.continuousOn
  have hint : Integrable (fun ξ : UnitSphere3 ↦ f ξ * star (sphericalHarmonicSphere n m ξ))
      sphereMeasure3 :=
    hf.mul_bdd (continuous_sphericalHarmonicSphere n m).star.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ hC ξ (mem_univ ξ))
  rw [fourierLaplaceCoeff_def, integral_sphereMeasure3_eq_sphericalDir hint]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  rw [Complex.real_smul]
  congr 1
  exact intervalIntegral.integral_congr fun φ _ ↦ by
    rw [sphericalHarmonicSphere_sphericalDir n m hθ φ]

/-- Inner-product expression for `fourierLaplaceCoeff` on $L^2(\mathbb{S}^2; \mathbb{C})$. -/
theorem fourierLaplaceCoeff_eq_inner (f : Lp ℂ 2 sphereMeasure3) (n : ℕ) (m : ℤ) :
    fourierLaplaceCoeff f n m = ⟪sphericalHarmonicSphereLp n m, f⟫_ℂ := by
  rw [fourierLaplaceCoeff_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sphericalHarmonicSphereLp n m] with ξ hξ
  rw [hξ, RCLike.inner_apply, Complex.star_def, mul_comm]

/-- Degree-$N$ Fourier–Laplace partial sum
$S_N(\theta, \phi) = \sum_{n=0}^N \sum_{m=-n}^n a_{nm} Y_n^m(\theta, \phi)$. -/
def fourierLaplacePartialSum (f : UnitSphere3 → ℂ) (N : ℕ) (θ φ : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
    fourierLaplaceCoeff f n m * SphericalHarmonic.sphericalHarmonic n m φ θ

/-- Definitional unfolding of `Papers.arxiv_2610_13793.fourierLaplacePartialSum`. -/
lemma fourierLaplacePartialSum_def (f : UnitSphere3 → ℂ) (N : ℕ) (θ φ : ℝ) :
    fourierLaplacePartialSum f N θ φ =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff f n m * SphericalHarmonic.sphericalHarmonic n m φ θ := rfl

/-- Degree-$N$ Fourier–Laplace partial sum evaluated directly on $\mathbb{S}^2$. -/
def fourierLaplacePartialSumSphere (f : UnitSphere3 → ℂ) (N : ℕ) (η : UnitSphere3) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
    fourierLaplaceCoeff f n m * sphericalHarmonicSphere n m η

/-- Definitional unfolding of `Papers.arxiv_2610_13793.fourierLaplacePartialSumSphere`. -/
lemma fourierLaplacePartialSumSphere_def (f : UnitSphere3 → ℂ) (N : ℕ) (η : UnitSphere3) :
    fourierLaplacePartialSumSphere f N η =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff f n m * sphericalHarmonicSphere n m η := rfl

/-- On $\theta \in [0, \pi]$, `fourierLaplacePartialSum` agrees with
`fourierLaplacePartialSumSphere` at `sphericalDir θ φ`. -/
theorem fourierLaplacePartialSum_eq_sphere (f : UnitSphere3 → ℂ) (N : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    fourierLaplacePartialSum f N θ φ = fourierLaplacePartialSumSphere f N (sphericalDir θ φ) := by
  rw [fourierLaplacePartialSum_def, fourierLaplacePartialSumSphere_def]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sphericalHarmonicSphere_sphericalDir n m hθ φ]

/-- Pointwise a.e. integral formula for `MvPolynomial.zonalProjectionLp` in dimension 3 with
respect to `sphereMeasure3`. -/
theorem zonalProjectionLp_fin_three_coeFn (n : ℕ) (g : Lp ℝ 2 sphereMeasure3) :
    (MvPolynomial.zonalProjectionLp 3 2 (by decide) n g : UnitSphere3 → ℝ) =ᵐ[sphereMeasure3]
      fun η ↦ (4 * Real.pi)⁻¹ *
        ∫ ξ : UnitSphere3, (2 * (n : ℝ) + 1) *
          (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * g ξ ∂sphereMeasure3 := by
  refine (MvPolynomial.coeFn_zonalProjectionLp (n := 3) (p := 2) (by decide) n g).trans ?_
  refine ae_of_all _ fun η ↦ ?_
  set φ : UnitSphere3 → ℝ := (g : UnitSphere3 → ℝ)
  have hmeas : (volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure E3 := by
    rw [MvPolynomial.toSphere_eq_smul_uniformSphereMeasure (n := 3) (by decide),
      ← MvPolynomial.toSphere_volume_real_univ (n := 3) (by decide),
      SphericalHarmonic.toSphere_volume_fin_three_real_univ]
  have hint_unif :
      ∫ ξ : UnitSphere3,
          (MvPolynomial.zonalHarmonic n η : C(UnitSphere3, ℝ)) ξ * φ ξ ∂sphereMeasure3 =
        (4 * Real.pi) *
          ∫ ξ : UnitSphere3, (MvPolynomial.zonalHarmonic n η : C(UnitSphere3, ℝ)) ξ * φ ξ
            ∂TauCeti.Probability.uniformSphereMeasure E3 := by
    rw [sphereMeasure3_def, hmeas, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul]
  have hinv :
      ∫ ξ : UnitSphere3, (MvPolynomial.zonalHarmonic n η : C(UnitSphere3, ℝ)) ξ * φ ξ
          ∂TauCeti.Probability.uniformSphereMeasure E3 =
        (4 * Real.pi)⁻¹ *
          ∫ ξ : UnitSphere3,
            (MvPolynomial.zonalHarmonic n η : C(UnitSphere3, ℝ)) ξ * φ ξ ∂sphereMeasure3 := by
    rw [hint_unif, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  change ∫ ξ : UnitSphere3, (MvPolynomial.zonalHarmonic n η : C(UnitSphere3, ℝ)) ξ * φ ξ
      ∂TauCeti.Probability.uniformSphereMeasure E3 = _
  rw [hinv]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
    dsimp only; rw [MvPolynomial.zonalHarmonic_fin_three_apply])

/-- Product of an integrable real function and a continuous complex function on $\mathbb{S}^2$ is
integrable. -/
theorem integrable_sphere_real_mul {h : UnitSphere3 → ℂ} (hh : Continuous h)
    {g : UnitSphere3 → ℝ} (hg : Integrable g sphereMeasure3) :
    Integrable (fun ξ : UnitSphere3 ↦ (g ξ : ℂ) * h ξ) sphereMeasure3 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  exact hg.ofReal.mul_bdd hh.aestronglyMeasurable (ae_of_all _ fun ξ ↦ hC ξ (mem_univ ξ))

private lemma real_eq_zero_of_forall_fourierLaplaceCoeff_eq_zero {g : Lp ℝ 2 sphereMeasure3}
    (hg : ∀ (n : ℕ) (m : ℤ), |m| ≤ (n : ℤ) →
      fourierLaplaceCoeff (fun ξ ↦ ((g ξ : ℝ) : ℂ)) n m = 0) : g = 0 := by
  refine MvPolynomial.eq_zero_of_forall_zonalProjectionLp_eq_zero (n := 3) (p := 2) (by decide)
    fun n ↦ Lp.ext ((zonalProjectionLp_fin_three_coeFn n g).trans ?_)
  refine Filter.EventuallyEq.trans (ae_of_all _ fun η ↦ ?_)
    (Lp.coeFn_zero ℝ 2 sphereMeasure3).symm
  have hg_int : Integrable (g : UnitSphere3 → ℝ) sphereMeasure3 :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent one_le_two)
  have hsum_zero :
      ((∫ ξ : UnitSphere3, (2 * (n : ℝ) + 1) *
          (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * g ξ ∂sphereMeasure3 : ℝ) : ℂ) =
        0 := by
    have hcongr :
        (fun ξ : UnitSphere3 ↦
            (((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ *
              g ξ : ℝ) : ℂ)) =
          fun ξ ↦ (4 * (Real.pi : ℂ)) * ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
            sphericalHarmonicSphere n m η * ((g ξ : ℂ) * star (sphericalHarmonicSphere n m ξ)) := by
      ext ξ
      have hadd := zonalHarmonic_eq_four_pi_mul_sum_sphericalHarmonicSphere n η ξ
      rw [MvPolynomial.zonalHarmonic_fin_three_apply] at hadd
      rw [Complex.ofReal_mul, hadd, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hof :
        ((∫ ξ : UnitSphere3, (2 * (n : ℝ) + 1) *
            (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * g ξ ∂sphereMeasure3 : ℝ) : ℂ) =
          ∫ ξ : UnitSphere3,
            (((2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ *
              g ξ : ℝ) : ℂ) ∂sphereMeasure3 := integral_ofReal.symm
    rw [hof, hcongr, integral_const_mul,
      integral_finsetSum (Finset.Icc (-(n : ℤ)) n)
        (f := fun m (ξ : UnitSphere3) ↦ sphericalHarmonicSphere n m η *
          ((g ξ : ℂ) * star (sphericalHarmonicSphere n m ξ)))
        fun m _ ↦ (integrable_sphere_real_mul (continuous_sphericalHarmonicSphere n m).star
          hg_int).const_mul _]
    simp_rw [integral_const_mul]
    have hsum : ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        sphericalHarmonicSphere n m η *
          fourierLaplaceCoeff (fun ξ ↦ ((g ξ : ℝ) : ℂ)) n m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [hg n m (abs_le.mpr (Finset.mem_Icc.mp hm)), mul_zero]
    rw [show (∑ m ∈ Finset.Icc (-(n : ℤ)) n, sphericalHarmonicSphere n m η *
          ∫ ξ : UnitSphere3, (g ξ : ℂ) * star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3) =
        ∑ m ∈ Finset.Icc (-(n : ℤ)) n, sphericalHarmonicSphere n m η *
          fourierLaplaceCoeff (fun ξ ↦ ((g ξ : ℝ) : ℂ)) n m from rfl, hsum, mul_zero]
  have hreal_zero :
      ∫ ξ : UnitSphere3, (2 * (n : ℝ) + 1) *
        (Polynomial.legendre n).eval ⟪(η : E3), (ξ : E3)⟫_ℝ * g ξ ∂sphereMeasure3 = 0 :=
    Complex.ofReal_injective hsum_zero
  dsimp only; rw [hreal_zero, mul_zero]; rfl

/-- **$L^2(\mathbb{S}^2)$ completeness of spherical harmonics**: if all Fourier–Laplace
coefficients of $f \in L^2(\mathbb{S}^2; \mathbb{C})$ vanish, then $f = 0$ in
$L^2(\mathbb{S}^2; \mathbb{C})$. -/
theorem ae_eq_zero_of_forall_fourierLaplaceCoeff_eq_zero {f : Lp ℂ 2 sphereMeasure3}
    (hf : ∀ (n : ℕ) (m : ℤ), |m| ≤ (n : ℤ) → fourierLaplaceCoeff f n m = 0) : f = 0 := by
  have hmemRe : MemLp (fun ξ ↦ (f ξ).re) 2 sphereMeasure3 :=
    Complex.reCLM.comp_memLp' (Lp.memLp f)
  have hmemIm : MemLp (fun ξ ↦ (f ξ).im) 2 sphereMeasure3 :=
    Complex.imCLM.comp_memLp' (Lp.memLp f)
  let fRe : Lp ℝ 2 sphereMeasure3 := hmemRe.toLp (fun ξ ↦ (f ξ).re)
  let fIm : Lp ℝ 2 sphereMeasure3 := hmemIm.toLp (fun ξ ↦ (f ξ).im)
  have hf_int : Integrable (f : UnitSphere3 → ℂ) sphereMeasure3 :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)
  have hsplit (n : ℕ) (m : ℤ) (hm : |m| ≤ (n : ℤ)) :
      fourierLaplaceCoeff (fun ξ ↦ ((fRe ξ : ℝ) : ℂ)) n m = 0 ∧
        fourierLaplaceCoeff (fun ξ ↦ ((fIm ξ : ℝ) : ℂ)) n m = 0 := by
    have h1 : fourierLaplaceCoeff f n m = 0 := hf n m hm
    have h2 : fourierLaplaceCoeff f n (-m) = 0 := hf n (-m) (by rwa [abs_neg])
    have hconj :
        (-1 : ℂ) ^ m * star (fourierLaplaceCoeff f n (-m)) =
          ∫ ξ : UnitSphere3, (((f ξ).re : ℂ) - Complex.I * ((f ξ).im : ℂ)) *
            star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3 := by
      rw [fourierLaplaceCoeff_def, Complex.star_def, ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [← Complex.star_def, star_mul', star_star, sphericalHarmonicSphere_neg]
      have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_zpow]; norm_num
      have hfξ : star (f ξ) = ((f ξ).re : ℂ) - Complex.I * ((f ξ).im : ℂ) := by
        rw [Complex.star_def]; apply Complex.ext <;> simp
      rw [hfξ]
      linear_combination ((((f ξ).re : ℂ) - Complex.I * ((f ξ).im : ℂ)) *
        star (sphericalHarmonicSphere n m ξ)) * hsq
    have hplus :
        fourierLaplaceCoeff f n m =
          ∫ ξ : UnitSphere3, (((f ξ).re : ℂ) + Complex.I * ((f ξ).im : ℂ)) *
            star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3 := by
      rw [fourierLaplaceCoeff_def]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only; conv_lhs => rw [← Complex.re_add_im (f ξ), mul_comm _ Complex.I]
    have hintRe : Integrable (fun ξ : UnitSphere3 ↦ ((f ξ).re : ℂ) *
        star (sphericalHarmonicSphere n m ξ)) sphereMeasure3 :=
      integrable_sphere_real_mul (continuous_sphericalHarmonicSphere n m).star hf_int.re
    have hintIm : Integrable (fun ξ : UnitSphere3 ↦ Complex.I * ((f ξ).im : ℂ) *
        star (sphericalHarmonicSphere n m ξ)) sphereMeasure3 :=
      ((integrable_sphere_real_mul (continuous_sphericalHarmonicSphere n m).star
        hf_int.im).const_mul Complex.I).congr (ae_of_all _ fun ξ ↦ by
          change Complex.I * (((f ξ).im : ℂ) * star (sphericalHarmonicSphere n m ξ)) = _; ring)
    have hadd := congr_arg₂ (· + ·) hplus hconj
    rw [h1, h2, star_zero, mul_zero, add_zero] at hadd
    simp_rw [add_mul, sub_mul] at hadd
    rw [integral_add hintRe hintIm, integral_sub hintRe hintIm] at hadd
    have hre0 : ∫ ξ : UnitSphere3, ((f ξ).re : ℂ) *
        star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3 = 0 := by
      have h2re : (2 : ℂ) * ∫ ξ : UnitSphere3, ((f ξ).re : ℂ) *
          star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3 = 0 := by linear_combination -hadd
      exact (mul_eq_zero.mp h2re).resolve_left (by norm_num)
    have hsub := congr_arg₂ (· - ·) hplus hconj
    rw [h1, h2, star_zero, mul_zero, sub_zero] at hsub
    simp_rw [add_mul, sub_mul] at hsub
    rw [integral_add hintRe hintIm, integral_sub hintRe hintIm] at hsub
    have him0 : ∫ ξ : UnitSphere3, ((f ξ).im : ℂ) *
        star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3 = 0 := by
      have hI :
          ∫ ξ : UnitSphere3, Complex.I * ((f ξ).im : ℂ) * star (sphericalHarmonicSphere n m ξ)
            ∂sphereMeasure3 =
          Complex.I * ∫ ξ : UnitSphere3, ((f ξ).im : ℂ) * star (sphericalHarmonicSphere n m ξ)
            ∂sphereMeasure3 := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; ring)
      rw [hI] at hsub
      have h2im : (2 : ℂ) * Complex.I * ∫ ξ : UnitSphere3, ((f ξ).im : ℂ) *
          star (sphericalHarmonicSphere n m ξ) ∂sphereMeasure3 = 0 := by linear_combination -hsub
      exact (mul_eq_zero.mp h2im).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    refine ⟨?_, ?_⟩
    · rw [fourierLaplaceCoeff_def, ← hre0]
      refine integral_congr_ae (hmemRe.coeFn_toLp.mono fun ξ hξ ↦ ?_)
      dsimp only at hξ ⊢
      rw [hξ]
    · rw [fourierLaplaceCoeff_def, ← him0]
      refine integral_congr_ae (hmemIm.coeFn_toLp.mono fun ξ hξ ↦ ?_)
      dsimp only at hξ ⊢
      rw [hξ]
  have hfRe0 : fRe = 0 :=
    real_eq_zero_of_forall_fourierLaplaceCoeff_eq_zero fun n m hm ↦ (hsplit n m hm).1
  have hfIm0 : fIm = 0 :=
    real_eq_zero_of_forall_fourierLaplaceCoeff_eq_zero fun n m hm ↦ (hsplit n m hm).2
  have hfRe_ae : (fRe : UnitSphere3 → ℝ) =ᵐ[sphereMeasure3] fun ξ ↦ (f ξ).re := hmemRe.coeFn_toLp
  have hfIm_ae : (fIm : UnitSphere3 → ℝ) =ᵐ[sphereMeasure3] fun ξ ↦ (f ξ).im := hmemIm.coeFn_toLp
  have hRe_ae : (fun ξ ↦ (f ξ).re) =ᵐ[sphereMeasure3] 0 :=
    hfRe_ae.symm.trans (by rw [hfRe0]; exact Lp.coeFn_zero ℝ 2 sphereMeasure3)
  have hIm_ae : (fun ξ ↦ (f ξ).im) =ᵐ[sphereMeasure3] 0 :=
    hfIm_ae.symm.trans (by rw [hfIm0]; exact Lp.coeFn_zero ℝ 2 sphereMeasure3)
  refine Lp.ext (Filter.EventuallyEq.trans ((hRe_ae.and hIm_ae).mono fun ξ ⟨hr, hi⟩ ↦ ?_)
    (Lp.coeFn_zero ℂ 2 sphereMeasure3).symm)
  dsimp only at hr hi ⊢; rw [← Complex.re_add_im (f ξ), hr, hi]; simp

/-- Complete orthonormal `HilbertBasis` of $L^2(\mathbb{S}^2; \mathbb{C})$ formed by the
complex spherical harmonics $Y_n^m$ ($n \in \mathbb{N}$, $|m| \le n$). -/
def sphericalHarmonicHilbertBasis3 :
    HilbertBasis {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ)} ℂ (Lp ℂ 2 sphereMeasure3) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sphericalHarmonicSphereLp <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    refine ae_eq_zero_of_forall_fourierLaplaceCoeff_eq_zero fun n m hm ↦ ?_
    rw [fourierLaplaceCoeff_eq_inner]
    exact hf (sphericalHarmonicSphereLp n m) (Submodule.subset_span ⟨⟨(n, m), hm⟩, rfl⟩)

/-- Coercion of `sphericalHarmonicHilbertBasis3` recovers `sphericalHarmonicSphereLp`. -/
@[simp]
theorem coe_sphericalHarmonicHilbertBasis3 (p : {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ)}) :
    sphericalHarmonicHilbertBasis3 p = sphericalHarmonicSphereLp p.1.1 p.1.2 := by
  rw [sphericalHarmonicHilbertBasis3, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- **$L^2(\mathbb{S}^2)$ convergence of the Fourier–Laplace expansion**: for every
$f \in L^2(\mathbb{S}^2; \mathbb{C})$, the partial sums $S_N$ converge to $f$ in
$L^2(\mathbb{S}^2; \mathbb{C})$. -/
theorem tendsto_fourierLaplacePartialSum_lp (f : Lp ℂ 2 sphereMeasure3) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        fourierLaplaceCoeff f n m • sphericalHarmonicSphereLp n m)
      atTop (𝓝 f) := by
  have hsum := sphericalHarmonicHilbertBasis3.hasSum_repr f
  simp_rw [HilbertBasis.repr_apply_apply, coe_sphericalHarmonicHilbertBasis3,
    ← fourierLaplaceCoeff_eq_inner] at hsum
  rw [HasSum] at hsum
  let S (N : ℕ) : Finset {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ)} :=
    ((Finset.range (N + 1)) ×ˢ (Finset.Icc (-(N : ℤ)) N)).subtype (fun p ↦ |p.2| ≤ (p.1 : ℤ))
  have hS_tendsto : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop]; intro s
    refine ⟨s.sup (fun p ↦ p.1.1), fun N hN p hp ↦ ?_⟩
    have hp_le : p.1.1 ≤ N := (Finset.le_sup (f := fun q : {p : ℕ × ℤ // |p.2| ≤ (p.1 : ℤ)} ↦
      q.1.1) hp).trans hN
    have hp_abs : |p.1.2| ≤ (N : ℤ) := p.2.trans (Int.ofNat_le.mpr hp_le)
    simp only [S, Finset.mem_subtype, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨by omega, abs_le.mp hp_abs⟩
  refine (hsum.comp hS_tendsto).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have hbij :
      ∑ p ∈ S N, fourierLaplaceCoeff f p.1.1 p.1.2 • sphericalHarmonicSphereLp p.1.1 p.1.2 =
        ∑ q ∈ (Finset.range (N + 1)).sigma (fun n ↦ Finset.Icc (-(n : ℤ)) n),
          fourierLaplaceCoeff f q.1 q.2 • sphericalHarmonicSphereLp q.1 q.2 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.1, p.1.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [S, Finset.mem_subtype, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      exact ⟨hp.1, abs_le.mp p.2⟩
    · intro p₁ _ p₂ _ heq
      exact Subtype.ext (Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq))
    · rintro ⟨n, m⟩ hnm
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hnm
      refine ⟨⟨(n, m), abs_le.mpr hnm.2⟩, ?_, rfl⟩
      simp only [S, Finset.mem_subtype, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨hnm.1, by omega, by omega⟩
  rw [hbij, Finset.sum_sigma]

private lemma inner_zonalProjectionLp_eq {k d : ℕ} {Y : C(UnitSphere3, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k)
    (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    ⟪ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ Y,
        MvPolynomial.zonalProjectionLp 3 2 le_rfl d f⟫_ℝ =
      if k = d then
        ⟪ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ Y, f⟫_ℝ
      else 0 := by
  set φ : UnitSphere3 → ℝ := (f : UnitSphere3 → ℝ)
  have hf_int : Integrable φ (volume : Measure E3).toSphere :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent one_le_two)
  have hmeas : (volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure E3 := by
    rw [MvPolynomial.toSphere_eq_smul_uniformSphereMeasure (n := 3) (by decide),
      ← MvPolynomial.toSphere_volume_real_univ (n := 3) (by decide),
      SphericalHarmonic.toSphere_volume_fin_three_real_univ]
  have hf_unif : Integrable φ (TauCeti.Probability.uniformSphereMeasure E3) := by
    rw [hmeas] at hf_int
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top).mp hf_int
  have hZ_cont : Continuous (fun q : UnitSphere3 × UnitSphere3 ↦
      (MvPolynomial.zonalHarmonic d q.1 : C(UnitSphere3, ℝ)) q.2) := by
    have hfun : (fun q : UnitSphere3 × UnitSphere3 ↦
          (MvPolynomial.zonalHarmonic d q.1 : C(UnitSphere3, ℝ)) q.2) =
        fun q ↦ (2 * (d : ℝ) + 1) *
          (Polynomial.legendre d).eval ⟪(q.1 : E3), (q.2 : E3)⟫_ℝ :=
      funext fun q ↦ MvPolynomial.zonalHarmonic_fin_three_apply d q.1 q.2
    rw [hfun]; fun_prop
  have hjoint : Integrable (Function.uncurry fun x y : UnitSphere3 ↦
      Y x * ((MvPolynomial.zonalHarmonic d x : C(UnitSphere3, ℝ)) y * φ y))
      (((volume : Measure E3).toSphere).prod (TauCeti.Probability.uniformSphereMeasure E3)) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((Y.continuous.comp continuous_fst).mul hZ_cont).continuousOn
    have hbd : Integrable (fun q : UnitSphere3 × UnitSphere3 ↦ max M 0 * ‖φ q.2‖)
        (((volume : Measure E3).toSphere).prod (TauCeti.Probability.uniformSphereMeasure E3)) :=
      ((integrable_const (1 : ℝ)).mul_prod hf_unif.norm).const_mul (max M 0) |>.congr
        (ae_of_all _ fun q ↦ by simp)
    refine hbd.mono' ((((Y.continuous.comp continuous_fst).mul hZ_cont).aestronglyMeasurable.mul
      hf_unif.aestronglyMeasurable.comp_snd).congr (ae_of_all _ fun q ↦ by
        dsimp only [Function.comp_apply, Pi.mul_apply, Function.uncurry]; ring))
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.uncurry]; rw [← mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM q (mem_univ q)).trans (le_max_left _ _)) (norm_nonneg _)
  have hLHS : ⟪ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ Y,
        MvPolynomial.zonalProjectionLp 3 2 le_rfl d f⟫_ℝ =
      ∫ x : UnitSphere3, Y x *
        (∫ y : UnitSphere3, (MvPolynomial.zonalHarmonic d x : C(UnitSphere3, ℝ)) y * φ y
          ∂TauCeti.Probability.uniformSphereMeasure E3) ∂(volume : Measure E3).toSphere := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ) Y,
      MvPolynomial.coeFn_zonalProjectionLp (n := 3) (p := 2) le_rfl d f] with x hx1 hx2
    rw [hx1, hx2, real_inner_comm]; rfl
  rw [hLHS, show ∫ x : UnitSphere3, Y x *
        (∫ y : UnitSphere3, (MvPolynomial.zonalHarmonic d x : C(UnitSphere3, ℝ)) y * φ y
          ∂TauCeti.Probability.uniformSphereMeasure E3) ∂(volume : Measure E3).toSphere =
      ∫ y : UnitSphere3, (∫ x : UnitSphere3, Y x *
        ((MvPolynomial.zonalHarmonic d x : C(UnitSphere3, ℝ)) y * φ y)
        ∂(volume : Measure E3).toSphere) ∂TauCeti.Probability.uniformSphereMeasure E3 by
    simp_rw [← integral_const_mul]; exact integral_integral_swap hjoint]
  have hinner_y (y : UnitSphere3) :
      ∫ x : UnitSphere3, Y x * ((MvPolynomial.zonalHarmonic d x : C(UnitSphere3, ℝ)) y * φ y)
          ∂(volume : Measure E3).toSphere =
        if k = d then (4 * Real.pi) * (Y y * φ y) else 0 := by
    rw [show (fun x : UnitSphere3 ↦
          Y x * ((MvPolynomial.zonalHarmonic d x : C(UnitSphere3, ℝ)) y * φ y)) =
        fun x ↦ ((MvPolynomial.zonalHarmonic d y : C(UnitSphere3, ℝ)) x * Y x) * φ y from
      funext fun x ↦ by rw [MvPolynomial.zonalHarmonic_symm d x y]; ring,
      integral_mul_const, hmeas, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul]
    split_ifs with hkd
    · subst hkd
      rw [MvPolynomial.integral_zonalHarmonic_mul k y ⟨Y, hY⟩]
      dsimp only; rw [mul_assoc]
    · rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (MvPolynomial.zonalHarmonic d y).2 with ⟨p₁, hp₁, hp₁eq⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p₂, hp₂, hp₂eq⟩
      rw [← hp₁eq, ← hp₂eq,
        MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp₁ hp₂
          (Ne.symm hkd), mul_zero, zero_mul]
  simp_rw [hinner_y]
  split_ifs with hkd
  · subst hkd
    rw [integral_const_mul, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4 * Real.pi),
      ← smul_eq_mul, ← integral_smul_measure, ← hmeas, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ) Y]
      with y hy
    rw [hy, real_inner_comm]; rfl
  · simp

/-- Bridge between the degree-$d$ zonal projection `MvPolynomial.zonalProjectionLp` and the
degree-$d$ component of `MvPolynomial.sphericalHarmonicToSphereHilbertBasis` on
$L^2(\mathbb{S}^2; \mathbb{R})$. -/
theorem zonalProjectionLp_eq_sum_sphericalHarmonicToSphereHilbertBasis (d : ℕ)
    (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    MvPolynomial.zonalProjectionLp 3 2 le_rfl d f =
      ∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d)),
        ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨d, j⟩, f⟫_ℝ •
          MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨d, j⟩ := by
  refine (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).repr.injective ?_
  ext ⟨k, i⟩
  simp only [HilbertBasis.repr_apply_apply, inner_sum, inner_smul_right]
  have hrhs :
      (∑ j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) d)),
          ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨d, j⟩, f⟫_ℝ *
            ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨k, i⟩,
              MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨d, j⟩⟫_ℝ) =
        if k = d then
          ⟪MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3) ⟨k, i⟩, f⟫_ℝ
        else 0 := by
    have horth := (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)).orthonormal
    by_cases hkd : k = d
    · subst hkd; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [horth.2 (i := ⟨k, i⟩) (j := ⟨k, j⟩)
          (fun h ↦ hji (eq_of_heq (Sigma.ext_iff.mp h).2).symm), mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        real_inner_self_eq_norm_sq, horth.1 ⟨k, i⟩, one_pow, mul_one]
    · simp only [hkd, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [horth.2 (i := ⟨k, i⟩) (j := ⟨d, j⟩) (fun h ↦ hkd (congrArg Sigma.fst h)), mul_zero]
  rw [hrhs]
  rcases MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin 3) ⟨k, i⟩)
    with ⟨Y, hY, hYeq⟩
  rw [← hYeq]
  exact inner_zonalProjectionLp_eq hY f

end Papers.arxiv_2610_13793

end
