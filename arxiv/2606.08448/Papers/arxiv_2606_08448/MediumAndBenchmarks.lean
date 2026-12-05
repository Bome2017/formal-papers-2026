module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin You, Zhenli Xu, Wei Cai, "Multiscale
   Fourier Neural Operator for Inverse Wave Scattering in Highly Oscillatory Media",
   arXiv:2606.08448, https://arxiv.org/abs/2606.08448v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08448.DiffusionPrior
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Disk-Supported Fourier Media, Observation Geometry, and Multiscale Benchmarks

This module formalizes in Lean with standard Lean axioms the two-dimensional medium model,
circular source/receiver geometry, limited-aperture and diagonal sector geometry, and multiscale
frequency schedules studied in the numerical experiments:

1. **Disk-supported truncated 2D Fourier medium**:
   The perturbation $\alpha(x, y)$ supported on the closed disk of radius $1/4$ centered at
   $(1/2, 1/2)$ inside $[0, 1]^2$, defined inside the disk as a truncated two-dimensional
   sine--cosine Fourier expansion of order $N_{\mathrm{modes}}$ (with $N_{\mathrm{modes}} = 10$
   and amplitude $\xi = 0.02$). We prove exterior vanishing, containment of the support disk
   inside $[1/4, 3/4]^2 \subset [0, 1]^2$, uniform amplitude bounds under $[-1, 1]$ coefficient
   ranges, strict positivity of the refractive index $1 + \alpha(x)$ whenever
   $4 \xi (N_{\mathrm{modes}} + 1)^2 < 1$, and global $C^\infty$ smoothness of the interior
   expansion.

2. **Source/receiver observation circle and geometric separation**:
   Points $(1/2 + (3/10) \cos \theta, 1/2 + (3/10) \sin \theta)$ on the concentric circle of
   radius $3/10$, proving exact radius $3/10$, strict containment in the interior $(0, 1)^2$ of
   the unit square, vanishing of $\alpha$ at every observation point, and a uniform Euclidean
   separation of at least $1/20$ from the support disk.

3. **Limited-aperture and diagonal sector geometry**:
   Contiguous angular intervals $[\theta_0, \theta_0 + \Delta\theta]$ and opposing two-sided
   diagonal sectors $[\theta_0, \theta_0 + \Delta\theta] \cup [\theta_0 + \pi, \theta_0 + \pi +
   \Delta\theta]$, proving exact Lebesgue measures $\Delta\theta$ and $2\Delta\theta$ (for
   $0 \le \Delta\theta \le \pi$), concrete $90^\circ$ and $180^\circ$ diagonal coverage
   identities, existence of antipodal pairs on the observation circle for every diagonal sector,
   and non-existence of antipodal pairs inside any contiguous sector of aperture strictly less
   than $\pi$.

4. **Adaptive MscaleFNO scale schedules, learned scales, and FWI/EDM benchmark parameters**:
   The wavenumber-adaptive four-branch scale schedule for $k \le 20$, $20 < k \le 40$, and
   $k > 40$, strict positivity and ordering across all wavenumbers, stability of the learned
   $k = 60$ scales $\{2.99, 91.80, 491.73, 1991.79\}$ relative to $\{1, 100, 500, 2000\}$, and
   verification of the repaired Karras contraction schedule under the experimental parameters.

## Main declarations

* `Papers.arxiv_2606_08448.mediumCenter2D`, `Papers.arxiv_2606_08448.mediumDiskRadius`,
  `Papers.arxiv_2606_08448.obsCircleRadius`, `Papers.arxiv_2606_08448.MediumFourierCoeffs`,
  `Papers.arxiv_2606_08448.truncatedFourierSeries2D`,
  `Papers.arxiv_2606_08448.diskSupportedMedium`: disk-supported 2D truncated Fourier medium.
* `Papers.arxiv_2606_08448.closedBall_mediumDisk_subset_unitSquare`,
  `Papers.arxiv_2606_08448.abs_diskSupportedMedium_le`,
  `Papers.arxiv_2606_08448.one_add_diskSupportedMedium_pos`,
  `Papers.arxiv_2606_08448.contDiff_truncatedFourierSeries2D`: support geometry, uniform bounds,
  strict ellipticity, and smoothness.
* `Papers.arxiv_2606_08448.obsCirclePoint`,
  `Papers.arxiv_2606_08448.norm_obsCirclePoint_sub_center`,
  `Papers.arxiv_2606_08448.obsCirclePoint_mem_interior_unitSquare`,
  `Papers.arxiv_2606_08448.diskSupportedMedium_obsCirclePoint_eq_zero`,
  `Papers.arxiv_2606_08448.le_dist_obsCirclePoint_of_mem_mediumDisk`: circular observation
  geometry and separation from the medium support.
* `Papers.arxiv_2606_08448.contiguousSector`, `Papers.arxiv_2606_08448.diagonalSector`,
  `Papers.arxiv_2606_08448.volume_real_contiguousSector`,
  `Papers.arxiv_2606_08448.volume_real_diagonalSector`,
  `Papers.arxiv_2606_08448.no_antipodal_pair_in_contiguousSector`: sector Lebesgue measures and
  antipodal spatial diversity.
* `Papers.arxiv_2606_08448.adaptiveMscaleFactors`, `Papers.arxiv_2606_08448.learnedScalesK60`,
  `Papers.arxiv_2606_08448.isEDMNoiseSchedule_benchmarkKarras`: adaptive multiscale frequency
  schedules, learned high-wavenumber scales, and benchmark EDM contraction verification.

## Source correspondence

* `arXiv:2606.08448`, Section 4 (`\label{sec:experiment setup}`, Eqs. (31)–(32), lines 602–624):
  `mediumCenter2D`, `mediumDiskRadius`, `obsCircleRadius`, `MediumFourierCoeffs`,
  `BoundedUniformCoeffs`, `truncatedFourierSeries2D`, `diskSupportedMedium`,
  `closedBall_mediumDisk_subset_unitSquare`, `abs_diskSupportedMedium_le`,
  `one_add_diskSupportedMedium_pos`, `contDiff_truncatedFourierSeries2D`, `obsCirclePoint`,
  `norm_obsCirclePoint_sub_center`, `obsCirclePoint_mem_interior_unitSquare`,
  `diskSupportedMedium_obsCirclePoint_eq_zero`, `le_dist_obsCirclePoint_of_mem_mediumDisk`.
* `arXiv:2606.08448`, Section 4.1 (lines 723–728):
  `adaptiveMscaleFactors`, `initialMscaleWeights`, `adaptiveMscaleFactors_pos`,
  `adaptiveMscaleFactors_strictMono`, `adaptiveMscaleFactors_mono_wavenumber`.
* `arXiv:2606.08448`, Section 4.2 (lines 748–790, 874–1011, Figure 8, Table 1):
  `contiguousSector`, `diagonalSector`, `volume_real_contiguousSector`,
  `volume_real_diagonalSector`, `volume_real_diagonalSector_pi_div_four`,
  `volume_real_diagonalSector_pi_div_two`, `obsCirclePoint_antipodal_of_mem_contiguousSector`,
  `no_antipodal_pair_in_contiguousSector`, `isEDMNoiseSchedule_benchmarkKarras`.
* `arXiv:2606.08448`, Section 4.3.1 (line 1194, Figure 11):
  `initialScalesK60`, `learnedScalesK60`, `learnedScalesK60_pos`, `learnedScalesK60_strictMono`,
  `learnedScalesK60_stability`.

## Formalization Notes

None (see `DiffusionPrior.lean` for the Section 4.2 Karras schedule index orientation).
-/

@[expose] public section

namespace Papers.arxiv_2606_08448

open InnerProductSpace MeasureTheory
open scoped Topology

/-! ### Disk-Supported Truncated 2D Fourier Medium -/

section DiskFourierMedium

/-- Center $(1/2, 1/2)$ of the circular medium support and observation curve in $[0, 1]^2$. -/
noncomputable def mediumCenter2D : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

theorem mediumCenter2D_def :
    mediumCenter2D = WithLp.toLp 2 ![1 / 2, 1 / 2] :=
  rfl

@[simp, grind =]
theorem mediumCenter2D_apply_zero : mediumCenter2D 0 = 1 / 2 :=
  rfl

@[simp, grind =]
theorem mediumCenter2D_apply_one : mediumCenter2D 1 = 1 / 2 :=
  rfl

/-- Radius $1/4 = 0.25$ of the circular support of the medium perturbation $\alpha(x, y)$. -/
noncomputable def mediumDiskRadius : ℝ := 1 / 4

theorem mediumDiskRadius_def : mediumDiskRadius = 1 / 4 := rfl

/-- Radius $3/10 = 0.3$ of the concentric circle on which sources and receivers are placed. -/
noncomputable def obsCircleRadius : ℝ := 3 / 10

theorem obsCircleRadius_def : obsCircleRadius = 3 / 10 := rfl

/-- Four-family grid of 2D Fourier coefficients $(a_{mn}, b_{mn}, c_{mn}, d_{mn})$ indexed by
$0 \le m, n \le N_{\mathrm{modes}}$. -/
@[ext]
structure MediumFourierCoeffs (N_modes : ℕ := 10) where
  /-- Sine--sine modal coefficients $a_{mn}$. -/
  a : Fin (N_modes + 1) → Fin (N_modes + 1) → ℝ
  /-- Sine--cosine modal coefficients $b_{mn}$. -/
  b : Fin (N_modes + 1) → Fin (N_modes + 1) → ℝ
  /-- Cosine--sine modal coefficients $c_{mn}$. -/
  c : Fin (N_modes + 1) → Fin (N_modes + 1) → ℝ
  /-- Cosine--cosine modal coefficients $d_{mn}$. -/
  d : Fin (N_modes + 1) → Fin (N_modes + 1) → ℝ

/-- Identically zero Fourier coefficient table. -/
def MediumFourierCoeffs.zero (N_modes : ℕ := 10) : MediumFourierCoeffs N_modes where
  a _ _ := 0
  b _ _ := 0
  c _ _ := 0
  d _ _ := 0

@[simp]
theorem MediumFourierCoeffs.zero_a {N_modes : ℕ} (m n : Fin (N_modes + 1)) :
    (MediumFourierCoeffs.zero N_modes).a m n = 0 :=
  rfl

@[simp]
theorem MediumFourierCoeffs.zero_b {N_modes : ℕ} (m n : Fin (N_modes + 1)) :
    (MediumFourierCoeffs.zero N_modes).b m n = 0 :=
  rfl

@[simp]
theorem MediumFourierCoeffs.zero_c {N_modes : ℕ} (m n : Fin (N_modes + 1)) :
    (MediumFourierCoeffs.zero N_modes).c m n = 0 :=
  rfl

@[simp]
theorem MediumFourierCoeffs.zero_d {N_modes : ℕ} (m n : Fin (N_modes + 1)) :
    (MediumFourierCoeffs.zero N_modes).d m n = 0 :=
  rfl

/-- Support condition $a_{mn}, b_{mn}, c_{mn}, d_{mn} \in [-1, 1]$ satisfied almost surely by
independent $\mathrm{Uniform}(-1, 1)$ modal draws. -/
def BoundedUniformCoeffs {N_modes : ℕ} (coeffs : MediumFourierCoeffs N_modes) : Prop :=
  ∀ m n : Fin (N_modes + 1),
    coeffs.a m n ∈ Set.Icc (-1 : ℝ) 1 ∧
      coeffs.b m n ∈ Set.Icc (-1 : ℝ) 1 ∧
      coeffs.c m n ∈ Set.Icc (-1 : ℝ) 1 ∧
      coeffs.d m n ∈ Set.Icc (-1 : ℝ) 1

theorem boundedUniformCoeffs_def {N_modes : ℕ} (coeffs : MediumFourierCoeffs N_modes) :
    BoundedUniformCoeffs coeffs =
      (∀ m n : Fin (N_modes + 1),
        coeffs.a m n ∈ Set.Icc (-1 : ℝ) 1 ∧
          coeffs.b m n ∈ Set.Icc (-1 : ℝ) 1 ∧
          coeffs.c m n ∈ Set.Icc (-1 : ℝ) 1 ∧
          coeffs.d m n ∈ Set.Icc (-1 : ℝ) 1) :=
  rfl

@[simp, grind =]
theorem boundedUniformCoeffs_iff {N_modes : ℕ} (coeffs : MediumFourierCoeffs N_modes) :
    BoundedUniformCoeffs coeffs ↔
      ∀ m n : Fin (N_modes + 1),
        coeffs.a m n ∈ Set.Icc (-1 : ℝ) 1 ∧
          coeffs.b m n ∈ Set.Icc (-1 : ℝ) 1 ∧
          coeffs.c m n ∈ Set.Icc (-1 : ℝ) 1 ∧
          coeffs.d m n ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- The zero coefficient table satisfies `BoundedUniformCoeffs`. -/
theorem boundedUniformCoeffs_zero (N_modes : ℕ := 10) :
    BoundedUniformCoeffs (MediumFourierCoeffs.zero N_modes) := by
  intro _ _
  simp [MediumFourierCoeffs.zero]

/-- Interior truncated two-dimensional Fourier series expansion
$\xi \sum_{m,n=0}^{N_{\mathrm{modes}}} [a_{mn}\sin(2\pi m x_0)\sin(2\pi n x_1) + \cdots +
d_{mn}\cos(2\pi m x_0)\cos(2\pi n x_1)]$. -/
noncomputable def truncatedFourierSeries2D {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ξ * ∑ m : Fin (N_modes + 1), ∑ n : Fin (N_modes + 1),
    (coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
        Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
      coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
        Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
      coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
        Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
      coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
        Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1))

theorem truncatedFourierSeries2D_def {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) :
    truncatedFourierSeries2D ξ coeffs = fun x ↦
      ξ * ∑ m : Fin (N_modes + 1), ∑ n : Fin (N_modes + 1),
        (coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)) :=
  rfl

@[simp, grind =]
theorem truncatedFourierSeries2D_apply {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) (x : EuclideanSpace ℝ (Fin 2)) :
    truncatedFourierSeries2D ξ coeffs x =
      ξ * ∑ m : Fin (N_modes + 1), ∑ n : Fin (N_modes + 1),
        (coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)) :=
  rfl

@[simp]
theorem truncatedFourierSeries2D_zero_amp {N_modes : ℕ}
    (coeffs : MediumFourierCoeffs N_modes) :
    truncatedFourierSeries2D 0 coeffs = 0 := by
  ext x
  simp

@[simp]
theorem truncatedFourierSeries2D_zero_coeffs (ξ : ℝ) (N_modes : ℕ := 10) :
    truncatedFourierSeries2D ξ (MediumFourierCoeffs.zero N_modes) = 0 := by
  ext x
  simp

/-- Disk-supported relative medium perturbation $\alpha(x)$ equal to
`truncatedFourierSeries2D ξ coeffs x` on the closed disk $\|x - (1/2, 1/2)\| \le 1/4$ and zero
outside. -/
noncomputable def diskSupportedMedium {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x - mediumCenter2D‖ ≤ mediumDiskRadius then truncatedFourierSeries2D ξ coeffs x else 0

theorem diskSupportedMedium_def {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) :
    diskSupportedMedium ξ coeffs = fun x ↦
      if ‖x - mediumCenter2D‖ ≤ mediumDiskRadius then truncatedFourierSeries2D ξ coeffs x else 0 :=
  rfl

@[simp, grind =]
theorem diskSupportedMedium_apply {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) (x : EuclideanSpace ℝ (Fin 2)) :
    diskSupportedMedium ξ coeffs x =
      if ‖x - mediumCenter2D‖ ≤ mediumDiskRadius then truncatedFourierSeries2D ξ coeffs x else 0 :=
  rfl

@[simp]
theorem diskSupportedMedium_zero_amp {N_modes : ℕ}
    (coeffs : MediumFourierCoeffs N_modes) :
    diskSupportedMedium 0 coeffs = 0 := by
  ext x
  simp

@[simp]
theorem diskSupportedMedium_zero_coeffs (ξ : ℝ) (N_modes : ℕ := 10) :
    diskSupportedMedium ξ (MediumFourierCoeffs.zero N_modes) = 0 := by
  ext x
  simp

/-- Inside the closed support disk $\|x - (1/2, 1/2)\| \le 1/4$, `diskSupportedMedium` agrees
with the truncated Fourier expansion. -/
theorem diskSupportedMedium_eq_of_le {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - mediumCenter2D‖ ≤ mediumDiskRadius) :
    diskSupportedMedium ξ coeffs x = truncatedFourierSeries2D ξ coeffs x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Outside the closed disk of radius $1/4$, `diskSupportedMedium` vanishes identically. -/
theorem diskSupportedMedium_eq_zero_of_gt {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : mediumDiskRadius < ‖x - mediumCenter2D‖) :
    diskSupportedMedium ξ coeffs x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- Coordinatewise distance to `mediumCenter2D` is bounded by the Euclidean norm
`‖x - mediumCenter2D‖`. -/
theorem abs_coord_sub_center_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i - mediumCenter2D i| ≤ ‖x - mediumCenter2D‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - mediumCenter2D) i

/-- Every point of the closed support disk lies in $[1/4, 3/4]^2$. -/
theorem closedBall_mediumDisk_subset_innerSquare :
    Metric.closedBall mediumCenter2D mediumDiskRadius ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧ x 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, mediumDiskRadius_def] at hx
  have h0 : |x 0 - 1 / 2| ≤ 1 / 4 := by
    simpa using (abs_coord_sub_center_le_norm x 0).trans hx
  have h1 : |x 1 - 1 / 2| ≤ 1 / 4 := by
    simpa using (abs_coord_sub_center_le_norm x 1).trans hx
  rw [abs_sub_le_iff] at h0 h1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The closed medium support disk of radius $1/4$ around $(1/2, 1/2)$ lies strictly inside the
unit square $[0, 1]^2$. -/
theorem closedBall_mediumDisk_subset_unitSquare :
    Metric.closedBall mediumCenter2D mediumDiskRadius ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} := by
  intro x hx
  obtain ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ := closedBall_mediumDisk_subset_innerSquare hx
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Outside the unit square $[0, 1]^2$, the disk-supported medium perturbation vanishes
identically. -/
theorem diskSupportedMedium_eq_zero_of_not_mem_unitSquare {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ¬ (x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1)) :
    diskSupportedMedium ξ coeffs x = 0 := by
  apply diskSupportedMedium_eq_zero_of_gt
  by_contra hle
  push Not at hle
  have hmem : x ∈ Metric.closedBall mediumCenter2D mediumDiskRadius := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hle
  exact hx (closedBall_mediumDisk_subset_unitSquare hmem)

private theorem abs_trig_prod_le_one {c t₁ t₂ : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) :
    |c * t₁ * t₂| ≤ 1 := by
  have hc_abs : |c| ≤ 1 := abs_le.mpr hc
  calc |c * t₁ * t₂|
      = |c| * |t₁| * |t₂| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by ring

/-- Pointwise amplitude bound on the truncated 2D Fourier expansion when $0 \le \xi$ and all modal
coefficients lie in $[-1, 1]$. -/
theorem abs_truncatedFourierSeries2D_le {N_modes : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {coeffs : MediumFourierCoeffs N_modes} (hcoeffs : BoundedUniformCoeffs coeffs)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |truncatedFourierSeries2D ξ coeffs x| ≤ ξ * 4 * (N_modes + 1 : ℝ) ^ 2 := by
  rw [truncatedFourierSeries2D_apply, abs_mul, abs_of_nonneg hξ]
  have hterm : ∀ m n : Fin (N_modes + 1),
      |coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
        coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
        coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
        coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)| ≤ 4 := by
    intro m n
    obtain ⟨ha, hb, hc, hd⟩ := hcoeffs m n
    have ha1 := abs_trig_prod_le_one ha (Real.abs_sin_le_one (2 * Real.pi * ((m : ℕ) : ℝ) * x 0))
      (Real.abs_sin_le_one (2 * Real.pi * ((n : ℕ) : ℝ) * x 1))
    have hb1 := abs_trig_prod_le_one hb (Real.abs_sin_le_one (2 * Real.pi * ((m : ℕ) : ℝ) * x 0))
      (Real.abs_cos_le_one (2 * Real.pi * ((n : ℕ) : ℝ) * x 1))
    have hc1 := abs_trig_prod_le_one hc (Real.abs_cos_le_one (2 * Real.pi * ((m : ℕ) : ℝ) * x 0))
      (Real.abs_sin_le_one (2 * Real.pi * ((n : ℕ) : ℝ) * x 1))
    have hd1 := abs_trig_prod_le_one hd (Real.abs_cos_le_one (2 * Real.pi * ((m : ℕ) : ℝ) * x 0))
      (Real.abs_cos_le_one (2 * Real.pi * ((n : ℕ) : ℝ) * x 1))
    have htri : |coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
        coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
        coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
        coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)| ≤
        |coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)| +
        |coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)| +
        |coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)| +
        |coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
          Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)| :=
      (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    linarith
  have hsum :
      |∑ m : Fin (N_modes + 1), ∑ n : Fin (N_modes + 1),
        (coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1))| ≤
      4 * (N_modes + 1 : ℝ) ^ 2 := by
    calc |∑ m : Fin (N_modes + 1), ∑ n : Fin (N_modes + 1), _|
        ≤ ∑ m : Fin (N_modes + 1), |∑ n : Fin (N_modes + 1), _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin (N_modes + 1), ∑ n : Fin (N_modes + 1),
            |coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
                Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
              coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
                Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
              coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
                Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
              coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
                Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1)| :=
          Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin (N_modes + 1), ∑ _n : Fin (N_modes + 1), (4 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hterm m n
      _ = 4 * (N_modes + 1 : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]
          ring
  calc ξ * |∑ m : Fin (N_modes + 1), ∑ n : Fin (N_modes + 1), _|
      ≤ ξ * (4 * (N_modes + 1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum hξ
    _ = ξ * 4 * (N_modes + 1 : ℝ) ^ 2 := by ring

/-- Pointwise amplitude bound on `diskSupportedMedium` when $0 \le \xi$ and all modal coefficients
lie in $[-1, 1]$. -/
theorem abs_diskSupportedMedium_le {N_modes : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {coeffs : MediumFourierCoeffs N_modes} (hcoeffs : BoundedUniformCoeffs coeffs)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |diskSupportedMedium ξ coeffs x| ≤ ξ * 4 * (N_modes + 1 : ℝ) ^ 2 := by
  rw [diskSupportedMedium_apply]
  split_ifs with hx
  · exact abs_truncatedFourierSeries2D_le hξ hcoeffs x
  · rw [abs_zero]
    positivity

/-- Concrete amplitude bound $| \alpha(x) | \le 968 / 100$ for the benchmark medium parameters
$\xi = 2 / 100$ and $N_{\mathrm{modes}} = 10$. -/
theorem abs_diskSupportedMedium_benchmark_le {coeffs : MediumFourierCoeffs 10}
    (hcoeffs : BoundedUniformCoeffs coeffs) (x : EuclideanSpace ℝ (Fin 2)) :
    |diskSupportedMedium (2 / 100) coeffs x| ≤ 968 / 100 := by
  have h := abs_diskSupportedMedium_le (by norm_num : (0 : ℝ) ≤ 2 / 100) hcoeffs x
  exact h.trans (by norm_num)

/-- Strict ellipticity / non-degeneracy of the refractive index $1 + \alpha(x)$: whenever
$0 \le \xi$, all modal coefficients lie in $[-1, 1]$, and $\xi \cdot 4 (N_{\mathrm{modes}} + 1)^2
< 1$, we have $1 + \alpha(x) \in (0, 2)$ everywhere on $\mathbb{R}^2$. -/
theorem one_add_diskSupportedMedium_mem_Ioo {N_modes : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {coeffs : MediumFourierCoeffs N_modes} (hcoeffs : BoundedUniformCoeffs coeffs)
    (hsmall : ξ * 4 * (N_modes + 1 : ℝ) ^ 2 < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    1 + diskSupportedMedium ξ coeffs x ∈ Set.Ioo (0 : ℝ) 2 := by
  have habs := (abs_diskSupportedMedium_le hξ hcoeffs x).trans_lt hsmall
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity $0 < 1 + \alpha(x)$ everywhere on $\mathbb{R}^2$ in the small-contrast
regime $\xi \cdot 4 (N_{\mathrm{modes}} + 1)^2 < 1$. -/
theorem one_add_diskSupportedMedium_pos {N_modes : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {coeffs : MediumFourierCoeffs N_modes} (hcoeffs : BoundedUniformCoeffs coeffs)
    (hsmall : ξ * 4 * (N_modes + 1 : ℝ) ^ 2 < 1) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < 1 + diskSupportedMedium ξ coeffs x :=
  (one_add_diskSupportedMedium_mem_Ioo hξ hcoeffs hsmall x).1

/-- Global $C^\infty$ smoothness of the interior truncated 2D Fourier expansion on
$\mathbb{R}^2$. -/
theorem contDiff_truncatedFourierSeries2D {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) :
    ContDiff ℝ ⊤ (truncatedFourierSeries2D ξ coeffs) := by
  have hcoord : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hsin : ∀ (k : ℕ) (i : Fin 2),
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.sin (2 * Real.pi * (k : ℝ) * x i)) :=
    fun k i ↦ Real.contDiff_sin.comp (contDiff_const.mul (hcoord i))
  have hcos : ∀ (k : ℕ) (i : Fin 2),
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.cos (2 * Real.pi * (k : ℝ) * x i)) :=
    fun k i ↦ Real.contDiff_cos.comp (contDiff_const.mul (hcoord i))
  have hsum : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ m : Fin (N_modes + 1), ∑ n : Fin (N_modes + 1),
        (coeffs.a m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.b m n * Real.sin (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.c m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.sin (2 * Real.pi * ((n : ℕ) : ℝ) * x 1) +
          coeffs.d m n * Real.cos (2 * Real.pi * ((m : ℕ) : ℝ) * x 0) *
            Real.cos (2 * Real.pi * ((n : ℕ) : ℝ) * x 1))) := by
    refine ContDiff.sum fun m _ ↦ ContDiff.sum fun n _ ↦ ?_
    have ha := ((contDiff_const (c := coeffs.a m n)).mul (hsin m 0)).mul (hsin n 1)
    have hb := ((contDiff_const (c := coeffs.b m n)).mul (hsin m 0)).mul (hcos n 1)
    have hc := ((contDiff_const (c := coeffs.c m n)).mul (hcos m 0)).mul (hsin n 1)
    have hd := ((contDiff_const (c := coeffs.d m n)).mul (hcos m 0)).mul (hcos n 1)
    exact ((ha.add hb).add hc).add hd
  exact contDiff_const.mul hsum

end DiskFourierMedium

/-! ### Source/Receiver Observation Circle and Geometric Separation -/

section ObservationCircle

/-- Point at angle $\theta \in \mathbb{R}$ on the observation circle of radius $3/10$ centered at
`mediumCenter2D = (1/2, 1/2)`. -/
noncomputable def obsCirclePoint (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mediumCenter2D + obsCircleRadius • WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem obsCirclePoint_def :
    obsCirclePoint = fun θ ↦
      mediumCenter2D + obsCircleRadius • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] :=
  rfl

@[simp, grind =]
theorem obsCirclePoint_apply_zero (θ : ℝ) :
    obsCirclePoint θ 0 = 1 / 2 + (3 / 10) * Real.cos θ :=
  rfl

@[simp, grind =]
theorem obsCirclePoint_apply_one (θ : ℝ) :
    obsCirclePoint θ 1 = 1 / 2 + (3 / 10) * Real.sin θ :=
  rfl

/-- $2\pi$-periodicity of `obsCirclePoint`. -/
@[simp]
theorem obsCirclePoint_add_two_pi (θ : ℝ) :
    obsCirclePoint (θ + 2 * Real.pi) = obsCirclePoint θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Half-turn antipodal symmetry: adding $\pi$ negates the displacement vector from
`mediumCenter2D`. -/
theorem obsCirclePoint_add_pi_sub_center (θ : ℝ) :
    obsCirclePoint (θ + Real.pi) - mediumCenter2D = -(obsCirclePoint θ - mediumCenter2D) := by
  ext i
  fin_cases i
  · simp [Real.cos_add_pi]
  · simp [Real.sin_add_pi]

private theorem norm_unitTrigVec (θ : ℝ) :
    ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq :
      ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))]

/-- Every point `obsCirclePoint θ` lies at exact Euclidean distance $3/10$ from
`mediumCenter2D`. -/
@[simp]
theorem norm_obsCirclePoint_sub_center (θ : ℝ) :
    ‖obsCirclePoint θ - mediumCenter2D‖ = 3 / 10 := by
  have hdiff : obsCirclePoint θ - mediumCenter2D =
      obsCircleRadius • (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) :=
    add_sub_cancel_left _ _
  rw [hdiff, norm_smul, obsCircleRadius_def, Real.norm_of_nonneg (by norm_num),
    norm_unitTrigVec, mul_one]

/-- Every point `obsCirclePoint θ` lies strictly inside the open unit square $(0, 1)^2$. -/
theorem obsCirclePoint_mem_interior_unitSquare (θ : ℝ) :
    obsCirclePoint θ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ obsCirclePoint θ 1 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcos_l : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_u : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin_l : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
  have hsin_u : Real.sin θ ≤ 1 := Real.sin_le_one θ
  rw [obsCirclePoint_apply_zero, obsCirclePoint_apply_one]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every point `obsCirclePoint θ` lies outside the support disk of radius $1/4$, so
`diskSupportedMedium` vanishes identically along the entire observation circle. -/
theorem diskSupportedMedium_obsCirclePoint_eq_zero {N_modes : ℕ} (ξ : ℝ)
    (coeffs : MediumFourierCoeffs N_modes) (θ : ℝ) :
    diskSupportedMedium ξ coeffs (obsCirclePoint θ) = 0 := by
  apply diskSupportedMedium_eq_zero_of_gt
  rw [norm_obsCirclePoint_sub_center, mediumDiskRadius_def]
  norm_num

/-- Minimum Euclidean separation $3/10 - 1/4 = 1/20$ between any point on the observation
circle and any point in the closed medium support disk. -/
theorem le_dist_obsCirclePoint_of_mem_mediumDisk (θ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall mediumCenter2D mediumDiskRadius) :
    1 / 20 ≤ dist (obsCirclePoint θ) x := by
  rw [Metric.mem_closedBall, dist_eq_norm, mediumDiskRadius_def] at hx
  rw [dist_eq_norm]
  have htri :
      ‖obsCirclePoint θ - mediumCenter2D‖ - ‖x - mediumCenter2D‖ ≤
        ‖(obsCirclePoint θ - mediumCenter2D) - (x - mediumCenter2D)‖ :=
    norm_sub_norm_le _ _
  have heq : (obsCirclePoint θ - mediumCenter2D) - (x - mediumCenter2D) =
      obsCirclePoint θ - x :=
    sub_sub_sub_cancel_right _ _ _
  rw [heq, norm_obsCirclePoint_sub_center] at htri
  linarith

/-- Discrete array of points along the observation circle indexed by an angular grid. -/
noncomputable def obsCircleArray {K : ℕ} (θs : Fin K → ℝ) :
    Fin K → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ obsCirclePoint (θs i)

theorem obsCircleArray_def {K : ℕ} (θs : Fin K → ℝ) :
    obsCircleArray θs = fun i ↦ obsCirclePoint (θs i) :=
  rfl

@[simp, grind =]
theorem obsCircleArray_apply {K : ℕ} (θs : Fin K → ℝ) (i : Fin K) :
    obsCircleArray θs i = obsCirclePoint (θs i) :=
  rfl

/-- Every source or receiver in an `obsCircleArray` lies strictly in $(0, 1)^2$ and at distance
at least $1/20$ from the medium support disk. -/
theorem obsCircleArray_mem_interior_and_separated {K : ℕ} (θs : Fin K → ℝ) (i : Fin K) :
    (obsCircleArray θs i 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      obsCircleArray θs i 1 ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ x ∈ Metric.closedBall mediumCenter2D mediumDiskRadius,
      1 / 20 ≤ dist (obsCircleArray θs i) x :=
  ⟨obsCirclePoint_mem_interior_unitSquare (θs i),
    fun _ hx ↦ le_dist_obsCirclePoint_of_mem_mediumDisk (θs i) hx⟩

end ObservationCircle

/-! ### Limited-Aperture and Diagonal Sector Geometry -/

section LimitedApertureSectors

/-- Contiguous angular aperture $[\theta_0, \theta_0 + \Delta\theta] \subset \mathbb{R}$. -/
def contiguousSector (θ₀ Δθ : ℝ) : Set ℝ :=
  Set.Icc θ₀ (θ₀ + Δθ)

theorem contiguousSector_def (θ₀ Δθ : ℝ) :
    contiguousSector θ₀ Δθ = Set.Icc θ₀ (θ₀ + Δθ) :=
  rfl

@[simp, grind =]
theorem mem_contiguousSector_iff (θ₀ Δθ θ : ℝ) :
    θ ∈ contiguousSector θ₀ Δθ ↔ θ₀ ≤ θ ∧ θ ≤ θ₀ + Δθ :=
  Iff.rfl

/-- Two-sided diagonal angular aperture
$[\theta_0, \theta_0 + \Delta\theta] \cup [\theta_0 + \pi, \theta_0 + \pi + \Delta\theta]$
placing two equal sectors of span $\Delta\theta$ on opposite sides of the circle. -/
noncomputable def diagonalSector (θ₀ Δθ : ℝ) : Set ℝ :=
  Set.Icc θ₀ (θ₀ + Δθ) ∪ Set.Icc (θ₀ + Real.pi) (θ₀ + Real.pi + Δθ)

theorem diagonalSector_def (θ₀ Δθ : ℝ) :
    diagonalSector θ₀ Δθ =
      Set.Icc θ₀ (θ₀ + Δθ) ∪ Set.Icc (θ₀ + Real.pi) (θ₀ + Real.pi + Δθ) :=
  rfl

@[simp, grind =]
theorem mem_diagonalSector_iff (θ₀ Δθ θ : ℝ) :
    θ ∈ diagonalSector θ₀ Δθ ↔
      (θ₀ ≤ θ ∧ θ ≤ θ₀ + Δθ) ∨ (θ₀ + Real.pi ≤ θ ∧ θ ≤ θ₀ + Real.pi + Δθ) :=
  Iff.rfl

/-- Decomposition of `diagonalSector` as the union of two antipodal contiguous sectors. -/
theorem diagonalSector_eq_union_contiguousSector (θ₀ Δθ : ℝ) :
    diagonalSector θ₀ Δθ = contiguousSector θ₀ Δθ ∪ contiguousSector (θ₀ + Real.pi) Δθ :=
  rfl

/-- When $\Delta\theta < \pi$, the two opposing sectors forming `diagonalSector θ₀ Δθ` are
strictly disjoint. -/
theorem disjoint_contiguousSector_add_pi (θ₀ : ℝ) {Δθ : ℝ} (hΔ : Δθ < Real.pi) :
    Disjoint (contiguousSector θ₀ Δθ) (contiguousSector (θ₀ + Real.pi) Δθ) := by
  rw [Set.disjoint_left]
  intro θ h₁ h₂
  rw [mem_contiguousSector_iff] at h₁ h₂
  linarith

private theorem volume_contiguousSector_ne_top (θ₀ Δθ : ℝ) :
    MeasureTheory.volume (contiguousSector θ₀ Δθ) ≠ ⊤ := by
  rw [contiguousSector_def, Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- Exact Lebesgue measure (`volume.real`) of a contiguous sector $[\theta_0, \theta_0 +
\Delta\theta]$ with $0 \le \Delta\theta$. -/
theorem volume_real_contiguousSector (θ₀ : ℝ) {Δθ : ℝ} (hΔ : 0 ≤ Δθ) :
    MeasureTheory.volume.real (contiguousSector θ₀ Δθ) = Δθ := by
  rw [contiguousSector_def, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left hΔ]

/-- Exact Lebesgue measure (`volume.real`) of a diagonal sector with $0 \le \Delta\theta \le \pi$:
splitting into two opposite sectors of span $\Delta\theta$ yields total angular measure
$2 \Delta\theta$. -/
theorem volume_real_diagonalSector (θ₀ : ℝ) {Δθ : ℝ} (hΔ0 : 0 ≤ Δθ) (hΔπ : Δθ ≤ Real.pi) :
    MeasureTheory.volume.real (diagonalSector θ₀ Δθ) = 2 * Δθ := by
  rcases lt_or_eq_of_le hΔπ with hlt | rfl
  · rw [diagonalSector_eq_union_contiguousSector,
      measureReal_union (disjoint_contiguousSector_add_pi θ₀ hlt) measurableSet_Icc
        (volume_contiguousSector_ne_top θ₀ Δθ)
        (volume_contiguousSector_ne_top (θ₀ + Real.pi) Δθ),
      volume_real_contiguousSector θ₀ hΔ0, volume_real_contiguousSector (θ₀ + Real.pi) hΔ0]
    ring
  · have hunion : diagonalSector θ₀ Real.pi = Set.Icc θ₀ (θ₀ + 2 * Real.pi) := by
      rw [diagonalSector_def]
      have h1 : θ₀ ≤ θ₀ + Real.pi := by linarith [Real.pi_pos]
      have h2 : θ₀ + Real.pi ≤ θ₀ + Real.pi + Real.pi := by linarith [Real.pi_pos]
      convert Set.Icc_union_Icc_eq_Icc h1 h2 using 2
      ring
    rw [hunion, Real.volume_real_Icc, add_sub_cancel_left,
      max_eq_left (mul_nonneg (by norm_num) Real.pi_pos.le)]

/-- A diagonal configuration with single-sector span $\Delta\theta = \pi / 4$ ($45^\circ$) has
exact total angular coverage $\pi / 2$ ($90^\circ$), matching the contiguous $90^\circ$ sector. -/
theorem volume_real_diagonalSector_pi_div_four (θ₀ : ℝ) :
    MeasureTheory.volume.real (diagonalSector θ₀ (Real.pi / 4)) = Real.pi / 2 ∧
      MeasureTheory.volume.real (diagonalSector θ₀ (Real.pi / 4)) =
        MeasureTheory.volume.real (contiguousSector θ₀ (Real.pi / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiag : MeasureTheory.volume.real (diagonalSector θ₀ (Real.pi / 4)) = 2 * (Real.pi / 4) :=
    volume_real_diagonalSector θ₀ (by linarith) (by linarith)
  have hcont : MeasureTheory.volume.real (contiguousSector θ₀ (Real.pi / 2)) = Real.pi / 2 :=
    volume_real_contiguousSector θ₀ (by linarith)
  refine ⟨by linarith, by linarith⟩

/-- A diagonal configuration with single-sector span $\Delta\theta = \pi / 2$ ($90^\circ$) has
exact total angular coverage $\pi$ ($180^\circ$), matching the contiguous $180^\circ$ sector. -/
theorem volume_real_diagonalSector_pi_div_two (θ₀ : ℝ) :
    MeasureTheory.volume.real (diagonalSector θ₀ (Real.pi / 2)) = Real.pi ∧
      MeasureTheory.volume.real (diagonalSector θ₀ (Real.pi / 2)) =
        MeasureTheory.volume.real (contiguousSector θ₀ Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiag : MeasureTheory.volume.real (diagonalSector θ₀ (Real.pi / 2)) = 2 * (Real.pi / 2) :=
    volume_real_diagonalSector θ₀ (by linarith) (by linarith)
  have hcont : MeasureTheory.volume.real (contiguousSector θ₀ Real.pi) = Real.pi :=
    volume_real_contiguousSector θ₀ hpi.le
  refine ⟨by linarith, by linarith⟩

/-- Every angle $\theta$ in the primary sector $[\theta_0, \theta_0 + \Delta\theta]$ has its
antipodal partner $\theta + \pi$ inside `diagonalSector θ₀ Δθ`. -/
theorem add_pi_mem_diagonalSector_of_mem_contiguousSector {θ₀ Δθ θ : ℝ}
    (hθ : θ ∈ contiguousSector θ₀ Δθ) :
    θ + Real.pi ∈ diagonalSector θ₀ Δθ := by
  rw [mem_contiguousSector_iff] at hθ
  rw [mem_diagonalSector_iff]
  right
  exact ⟨by linarith, by linarith⟩

/-- Antipodal spatial diversity on the observation circle: for every angle $\theta \in
\mathrm{contiguousSector}\,\theta_0\,\Delta\theta$, `diagonalSector θ₀ Δθ` contains both
$\theta$ and $\theta + \pi$, whose observation vectors from `mediumCenter2D` are exact
negatives of one another. -/
theorem obsCirclePoint_antipodal_of_mem_contiguousSector {θ₀ Δθ θ : ℝ}
    (hθ : θ ∈ contiguousSector θ₀ Δθ) :
    θ ∈ diagonalSector θ₀ Δθ ∧
      θ + Real.pi ∈ diagonalSector θ₀ Δθ ∧
      obsCirclePoint (θ + Real.pi) - mediumCenter2D = -(obsCirclePoint θ - mediumCenter2D) :=
  ⟨Or.inl hθ, add_pi_mem_diagonalSector_of_mem_contiguousSector hθ,
    obsCirclePoint_add_pi_sub_center θ⟩

/-- Whenever $0 \le \Delta\theta < \pi$, no contiguous sector $[\theta_0, \theta_0 + \Delta\theta]$
contains an antipodal angle pair $\theta, \theta + \pi$, nor any two angles whose observation
vectors from `mediumCenter2D` are antipodal in $\mathbb{R}^2$. -/
theorem no_antipodal_pair_in_contiguousSector {θ₀ Δθ : ℝ} (_hΔ0 : 0 ≤ Δθ) (hΔπ : Δθ < Real.pi) :
    (∀ θ ∈ contiguousSector θ₀ Δθ, θ + Real.pi ∉ contiguousSector θ₀ Δθ) ∧
      (∀ θ₁ ∈ contiguousSector θ₀ Δθ, ∀ θ₂ ∈ contiguousSector θ₀ Δθ,
        obsCirclePoint θ₂ - mediumCenter2D ≠ -(obsCirclePoint θ₁ - mediumCenter2D)) := by
  refine ⟨fun θ h₁ h₂ ↦ ?_, fun θ₁ h₁ θ₂ h₂ hanti ↦ ?_⟩
  · rw [mem_contiguousSector_iff] at h₁ h₂
    linarith
  · rw [mem_contiguousSector_iff] at h₁ h₂
    have h0 : (obsCirclePoint θ₂ - mediumCenter2D) 0 =
        -(obsCirclePoint θ₁ - mediumCenter2D) 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hanti
      simpa using this
    have h1 : (obsCirclePoint θ₂ - mediumCenter2D) 1 =
        -(obsCirclePoint θ₁ - mediumCenter2D) 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hanti
      simpa using this
    simp only [PiLp.sub_apply, obsCirclePoint_apply_zero, obsCirclePoint_apply_one,
      mediumCenter2D_apply_zero, mediumCenter2D_apply_one, add_sub_cancel_left] at h0 h1
    have hcos_eq : Real.cos θ₂ = -Real.cos θ₁ := by linarith
    have hsin_eq : Real.sin θ₂ = -Real.sin θ₁ := by linarith
    have hcos_diff : Real.cos (θ₂ - θ₁) = -1 := by
      rw [Real.cos_sub, hcos_eq, hsin_eq]
      have hpyth := Real.cos_sq_add_sin_sq θ₁
      nlinarith
    have hdiff_lt : θ₂ - θ₁ < Real.pi := by linarith
    have hneg_lt : -Real.pi < θ₂ - θ₁ := by linarith
    have hcos_gt : -1 < Real.cos (θ₂ - θ₁) := by
      rcases le_total 0 (θ₂ - θ₁) with hnonneg | hneg
      · have hlt := Real.strictAntiOn_cos ⟨hnonneg, hdiff_lt.le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ hdiff_lt
        rwa [Real.cos_pi] at hlt
      · have hlt := Real.strictAntiOn_cos ⟨neg_nonneg.mpr hneg, (neg_lt.mpr hneg_lt).le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ (neg_lt.mpr hneg_lt)
        rw [Real.cos_neg, Real.cos_pi] at hlt
        exact hlt
    linarith

end LimitedApertureSectors

/-! ### Adaptive MscaleFNO Scale Schedules, Learned Scales, and Benchmark Parameters -/

section MscaleSchedulesAndBenchmarks

/-- Wavenumber-adaptive four-branch scaling factors $\bm{c} = \{c_0, c_1, c_2, c_3\}$ for
MscaleFNO: $\{10, 50, 100, 200\}$ for $k \le 20$, $\{10, 50, 200, 1000\}$ for $20 < k \le 40$,
and $\{10, 100, 500, 2000\}$ for $k > 40$. -/
def adaptiveMscaleFactors (k : ℕ) : Fin 4 → ℝ :=
  if k ≤ 20 then ![10, 50, 100, 200]
  else if k ≤ 40 then ![10, 50, 200, 1000]
  else ![10, 100, 500, 2000]

/-- Initial uniform branch combination weights $\gamma_i = 1$ ($i = 0, 1, 2, 3$) for MscaleFNO. -/
def initialMscaleWeights : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- Low-frequency regime ($k \le 20$): `adaptiveMscaleFactors k = ![10, 50, 100, 200]`. -/
theorem adaptiveMscaleFactors_of_le_twenty {k : ℕ} (hk : k ≤ 20) :
    adaptiveMscaleFactors k = ![10, 50, 100, 200] :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

/-- Intermediate-frequency regime ($20 < k \le 40$):
`adaptiveMscaleFactors k = ![10, 50, 200, 1000]`. -/
theorem adaptiveMscaleFactors_of_twenty_lt_le_forty {k : ℕ} (hk1 : 20 < k) (hk2 : k ≤ 40) :
    adaptiveMscaleFactors k = ![10, 50, 200, 1000] := by
  rw [adaptiveMscaleFactors, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hk1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hk2 h)]

/-- High-frequency regime ($40 < k$): `adaptiveMscaleFactors k = ![10, 100, 500, 2000]`. -/
theorem adaptiveMscaleFactors_of_forty_lt {k : ℕ} (hk : 40 < k) :
    adaptiveMscaleFactors k = ![10, 100, 500, 2000] := by
  have hk20 : ¬ k ≤ 20 := by omega
  have hk40 : ¬ k ≤ 40 := by omega
  rw [adaptiveMscaleFactors, ite_eq_right_iff.mpr (fun h ↦ absurd h hk20),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk40)]

/-- Exact scale schedules at the six benchmark wavenumbers $k \in \{10, 20, 30, 40, 50, 60\}$. -/
theorem adaptiveMscaleFactors_benchmark_values :
    adaptiveMscaleFactors 10 = ![10, 50, 100, 200] ∧
      adaptiveMscaleFactors 20 = ![10, 50, 100, 200] ∧
      adaptiveMscaleFactors 30 = ![10, 50, 200, 1000] ∧
      adaptiveMscaleFactors 40 = ![10, 50, 200, 1000] ∧
      adaptiveMscaleFactors 50 = ![10, 100, 500, 2000] ∧
      adaptiveMscaleFactors 60 = ![10, 100, 500, 2000] :=
  ⟨adaptiveMscaleFactors_of_le_twenty (by decide),
    adaptiveMscaleFactors_of_le_twenty (by decide),
    adaptiveMscaleFactors_of_twenty_lt_le_forty (by decide) (by decide),
    adaptiveMscaleFactors_of_twenty_lt_le_forty (by decide) (by decide),
    adaptiveMscaleFactors_of_forty_lt (by decide),
    adaptiveMscaleFactors_of_forty_lt (by decide)⟩

/-- Strict positivity of every multiscale branch factor for every wavenumber $k \in \mathbb{N}$. -/
theorem adaptiveMscaleFactors_pos (k : ℕ) (i : Fin 4) :
    0 < adaptiveMscaleFactors k i := by
  unfold adaptiveMscaleFactors
  split_ifs <;> fin_cases i <;> norm_num

/-- Strict ordering $c_0 < c_1 < c_2 < c_3$ of the four adaptive scale factors for every
wavenumber $k \in \mathbb{N}$. -/
theorem adaptiveMscaleFactors_strictMono (k : ℕ) :
    StrictMono (adaptiveMscaleFactors k) := by
  intro i j hij
  unfold adaptiveMscaleFactors
  split_ifs <;> fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Branchwise monotonicity in the wavenumber $k$: increasing $k$ never decreases any MscaleFNO
branch scale factor. -/
theorem adaptiveMscaleFactors_mono_wavenumber {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin 4) :
    adaptiveMscaleFactors k₁ i ≤ adaptiveMscaleFactors k₂ i := by
  unfold adaptiveMscaleFactors
  split_ifs with h1_20 h2_20 h2_40 h1_40 h2_20' h2_40' h2_20'' h2_40''
  · exact le_rfl
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · omega
  · exact le_rfl
  · fin_cases i <;> norm_num
  · omega
  · omega
  · exact le_rfl

/-- Initial trainable branch scales $\{1, 100, 500, 2000\}$ used in the $k = 60$ spectral
ablation study. -/
def initialScalesK60 : Fin 4 → ℝ :=
  ![1, 100, 500, 2000]

/-- Converged trainable branch scales $\{2.99, 91.80, 491.73, 1991.79\}$ learned by MscaleFNO at
$k = 60$. -/
noncomputable def learnedScalesK60 : Fin 4 → ℝ :=
  ![299 / 100, 9180 / 100, 49173 / 100, 199179 / 100]

/-- Strict positivity of every learned branch scale in `learnedScalesK60`. -/
theorem learnedScalesK60_pos (i : Fin 4) : 0 < learnedScalesK60 i := by
  fin_cases i <;> norm_num [learnedScalesK60]

/-- Strict ordering $2.99 < 91.80 < 491.73 < 1991.79$ across the four learned branch scales at
$k = 60$. -/
theorem learnedScalesK60_strictMono : StrictMono learnedScalesK60 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [learnedScalesK60] <;> norm_num

/-- Uniform relative-deviation stability bound $|c_i^{\mathrm{learned}} - c_i^{\mathrm{init}}| /
c_i^{\mathrm{init}} < 2$ across all four branches at $k = 60$, together with tight $< 9\%$,
$< 2\%$, and $< 0.5\%$ relative shifts on the three high-frequency branches. -/
theorem learnedScalesK60_stability :
    (∀ i : Fin 4, |learnedScalesK60 i - initialScalesK60 i| / initialScalesK60 i < 2) ∧
      |learnedScalesK60 1 - initialScalesK60 1| / initialScalesK60 1 < 9 / 100 ∧
      |learnedScalesK60 2 - initialScalesK60 2| / initialScalesK60 2 < 2 / 100 ∧
      |learnedScalesK60 3 - initialScalesK60 3| / initialScalesK60 3 < 5 / 1000 := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [learnedScalesK60, initialScalesK60]
  · norm_num [learnedScalesK60, initialScalesK60]
  · norm_num [learnedScalesK60, initialScalesK60]
  · norm_num [learnedScalesK60, initialScalesK60]

/-- Benchmark number of point sources $M = 50$ in the Section 4.2 inversion experiments. -/
def benchmarkNumSources : ℕ := 50
/-- Benchmark number of receivers $N = 240$ in the Section 4.2 inversion experiments. -/
def benchmarkNumReceivers : ℕ := 240
/-- Benchmark total Adam optimization iterations $I = 1000$. -/
def benchmarkTotalIters : ℕ := 1000
/-- Benchmark EDM prior application period $T = 30$. -/
def benchmarkDenoisingPeriod : ℕ := 30
/-- Benchmark warm-up iteration count $200$ before the first EDM prior step. -/
def benchmarkWarmupIters : ℕ := 200
/-- Benchmark number of EDM denoising steps $S = 4$. -/
def benchmarkEDMSteps : ℕ := 4
/-- Benchmark Karras schedule curvature exponent $\rho = 7$. -/
def benchmarkKarrasRho : ℝ := 7
/-- Benchmark minimum EDM noise level $\sigma_{\min} = 0.002$. -/
noncomputable def benchmarkSigmaMin : ℝ := 2 / 1000
/-- Benchmark initial maximum EDM noise level $\sigma_{\max}^{\mathrm{init}} = 0.3$. -/
noncomputable def benchmarkSigmaMaxInit : ℝ := 3 / 10
/-- Benchmark final maximum EDM noise level $\sigma_{\max}^{\mathrm{final}} = 0.01$. -/
noncomputable def benchmarkSigmaMaxFinal : ℝ := 1 / 100

/-- For every inversion iteration $i < I = 1000$ under the benchmark hyperparameters, the repaired
reverse-indexed Karras noise schedule forms a valid positive decreasing-in-time
`IsEDMNoiseSchedule` and contracts off-manifold residuals in `edmSampler` strictly by
$\sigma_{\min} / \sigma_{\max}^{\mathrm{now}}(i) \le 1 / 5$. -/
theorem isEDMNoiseSchedule_benchmarkKarras {i : ℕ} (hi : i < benchmarkTotalIters) :
    let σ_max_now :=
      adaptiveSigmaMax benchmarkSigmaMaxInit benchmarkSigmaMaxFinal benchmarkTotalIters i
    let σ_sched :=
      repairedKarrasSigma σ_max_now benchmarkSigmaMin benchmarkKarrasRho benchmarkEDMSteps
    IsEDMNoiseSchedule benchmarkEDMSteps σ_sched ∧
      σ_sched 0 / σ_sched benchmarkEDMSteps ≤ 1 / 5 ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → E},
        IsIdempotentRayProj P → ∀ {z : E}, z ≠ P z →
          ‖edmSampler (fun x _ ↦ P x) σ_sched benchmarkEDMSteps z - P z‖ < ‖z - P z‖ := by
  intro σ_max_now σ_sched
  have hmem := adaptiveSigmaMax_mem_Ico (σ_init := benchmarkSigmaMaxInit)
    (σ_final := benchmarkSigmaMaxFinal)
    (by norm_num [benchmarkSigmaMaxInit, benchmarkSigmaMaxFinal]) hi
  have hge : (1 / 100 : ℝ) ≤ σ_max_now := hmem.1
  have hlt : benchmarkSigmaMin < σ_max_now := by
    rw [benchmarkSigmaMin]
    linarith
  have hsched : IsEDMNoiseSchedule benchmarkEDMSteps σ_sched :=
    isEDMNoiseSchedule_repairedKarrasSigma (by decide : 0 < benchmarkEDMSteps)
      (by norm_num [benchmarkKarrasRho]) (by norm_num [benchmarkSigmaMin]) hlt
  have hrat : σ_sched 0 / σ_sched benchmarkEDMSteps ≤ 1 / 5 := by
    have h0 : σ_sched 0 = benchmarkSigmaMin :=
      repairedKarrasSigma_zero σ_max_now benchmarkEDMSteps
        (by norm_num [benchmarkKarrasRho]) (by norm_num [benchmarkSigmaMin])
    have hmin_pos : (0 : ℝ) < benchmarkSigmaMin := by norm_num [benchmarkSigmaMin]
    have hmax_nn : 0 ≤ σ_max_now := by linarith
    have hS : σ_sched benchmarkEDMSteps = σ_max_now :=
      repairedKarrasSigma_last benchmarkSigmaMin (by decide : 0 < benchmarkEDMSteps)
        (by norm_num [benchmarkKarrasRho]) hmax_nn
    rw [h0, hS, benchmarkSigmaMin]
    have hpos_max : 0 < σ_max_now := by linarith
    rw [div_le_div_iff₀ hpos_max (by norm_num)]
    linarith
  refine ⟨hsched, hrat, ?_⟩
  intro E _ _ P hP z hz
  exact norm_edmSampler_rayProj_sub_proj_lt hP hsched (by decide : 1 ≤ benchmarkEDMSteps) hz

end MscaleSchedulesAndBenchmarks

end Papers.arxiv_2606_08448
