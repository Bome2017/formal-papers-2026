module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.ParabolicSPDE.RatioEstimator
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Triangular-Wave Perturbed Even Polygons and Continuum Limit

Formalizes Section 5 (`sec:unif_lower_bnd`) of `arXiv:2603.07088`:
- Triangular wave `tri`, circular distance `circDist`, and perturbation `gPerturb` (`lem:gprops`).
- Perturbed even $n$-gon `pertConfig n` ($n \ge 8$), antipodal pairs, and diameter-2 feasibility
  (`lem:diameter`).
- Quotient kernel `pertRho` (`‖pertRho n i j‖ ≤ 4`, `lem:rhoBound`), exact factorization of
  `normalizedDiscProd`, complex log Taylor bound (`lem:taylor`), linear cancellation for even
  $n$ (`lem:linearCancel`), and logarithmic expansion (`lem:logAsym`).
- Continuum kernel `continuumRho`, `continuumF`, constant `JConst`, and Riemann limit
  (`lem:Riemann`).

## Main declarations

- `Papers.arxiv_2603_07088.tri`, `circDist`, `gPerturb`: triangular wave and perturbation
- `Papers.arxiv_2603_07088.pertAmp`, `pertAngle`, `pertConfig`, `isDiamTwoFeasible_pertConfig`:
  perturbed $n$-gon and diameter bound
- `Papers.arxiv_2603_07088.pertRho`, `norm_pertRho_le`, `abs_log_norm_one_add_sub_le`,
  `sum_pertRho_eq_zero`, `tendsto_log_normalizedDiscProd_add_quad`: second-order expansion
- `Papers.arxiv_2603_07088.continuumRho`, `continuumF`, `JConst`, `tendsto_quad_sum_pertRho`:
  continuum limit

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`: Section 5 (`lem:gprops`,
  `lem:diameter`, `lem:rhoBound`, `lem:taylor`, `lem:linearCancel`, `lem:logAsym`, `lem:Riemann`).

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Triangular Wave, Circular Distance, and Perturbation Profile (`lem:gprops`) -/

/-- The $2\pi$-periodic triangular wave $\mathrm{tri}(x) = 1 - \frac{2}{\pi} \arccos(\cos x)$. -/
noncomputable def tri (x : ℝ) : ℝ :=
  1 - 2 / Real.pi * Real.arccos (Real.cos x)

theorem tri_def (x : ℝ) : tri x = 1 - 2 / Real.pi * Real.arccos (Real.cos x) := by rfl

/-- Values of `tri` lie in `[-1, 1]`. -/
theorem tri_apply_mem_Icc (x : ℝ) : tri x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [tri_def]
  have h0 : 0 ≤ Real.arccos (Real.cos x) := Real.arccos_nonneg _
  have hpi : Real.arccos (Real.cos x) ≤ Real.pi := Real.arccos_le_pi _
  have h1 : 0 ≤ 2 / Real.pi * Real.arccos (Real.cos x) := by positivity
  have h2 : 2 / Real.pi * Real.arccos (Real.cos x) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hpi (by positivity)).trans_eq (div_mul_cancel₀ 2 Real.pi_ne_zero)
  exact ⟨by linarith, by linarith⟩

theorem abs_tri_le_one (x : ℝ) : |tri x| ≤ 1 := abs_le.mpr (tri_apply_mem_Icc x)

@[simp] theorem tri_neg (x : ℝ) : tri (-x) = tri x := by simp [tri_def, Real.cos_neg]

theorem tri_add_two_pi (x : ℝ) : tri (x + 2 * Real.pi) = tri x := by
  simp [tri_def, Real.cos_add_two_pi]

theorem tri_add_int_mul_two_pi (x : ℝ) (k : ℤ) :
    tri (x + k * (2 * Real.pi)) = tri x := by simp [tri_def, Real.cos_add_int_mul_two_pi]

theorem tri_add_pi (x : ℝ) : tri (x + Real.pi) = -tri x := by
  rw [tri_def, tri_def, Real.cos_add_pi, Real.arccos_neg]
  have h : 2 / Real.pi * (Real.pi - Real.arccos (Real.cos x)) =
      2 - 2 / Real.pi * Real.arccos (Real.cos x) := by field_simp [Real.pi_ne_zero]
  linarith

theorem tri_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    tri x = 1 - 2 / Real.pi * |x| := by
  rw [tri_def]
  have hcos : Real.cos x = Real.cos |x| := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_nonpos hx0, Real.cos_neg]
  rw [hcos, Real.arccos_cos (abs_nonneg x) (abs_le.mpr hx)]

theorem continuous_tri : Continuous tri := by
  rw [show tri = fun x : ℝ ↦ 1 - 2 / Real.pi * Real.arccos (Real.cos x) from funext tri_def]
  fun_prop

/-- Circular distance on `ℝ / 2πℤ`, defined via `Real.arccos (Real.cos (x - y))`. -/
noncomputable def circDist (x y : ℝ) : ℝ :=
  Real.arccos (Real.cos (x - y))

theorem circDist_def (x y : ℝ) : circDist x y = Real.arccos (Real.cos (x - y)) := by rfl
theorem circDist_nonneg (x y : ℝ) : 0 ≤ circDist x y := Real.arccos_nonneg _
theorem circDist_le_pi (x y : ℝ) : circDist x y ≤ Real.pi := Real.arccos_le_pi _
theorem circDist_mem_Icc (x y : ℝ) : circDist x y ∈ Set.Icc 0 Real.pi :=
  ⟨circDist_nonneg x y, circDist_le_pi x y⟩
@[simp] theorem circDist_self (x : ℝ) : circDist x x = 0 := by simp [circDist_def]
theorem circDist_comm (x y : ℝ) : circDist x y = circDist y x := by
  rw [circDist_def, circDist_def, ← Real.cos_neg (x - y), neg_sub]
theorem circDist_add_right (x y t : ℝ) : circDist (x + t) (y + t) = circDist x y := by
  simp [circDist_def]
theorem circDist_sub_right (x y t : ℝ) : circDist (x - t) (y - t) = circDist x y := by
  simp [circDist_def]
theorem circDist_add_int_mul_two_pi_left (x y : ℝ) (k : ℤ) :
    circDist (x + k * (2 * Real.pi)) y = circDist x y := by
  rw [circDist_def, circDist_def, add_sub_right_comm, Real.cos_add_int_mul_two_pi]
theorem circDist_add_int_mul_two_pi_right (x y : ℝ) (k : ℤ) :
    circDist x (y + k * (2 * Real.pi)) = circDist x y := by
  rw [circDist_comm, circDist_add_int_mul_two_pi_left, circDist_comm]
theorem cos_circDist (x y : ℝ) : Real.cos (circDist x y) = Real.cos (x - y) :=
  Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)
theorem continuous_circDist : Continuous (fun p : ℝ × ℝ ↦ circDist p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ circDist p.1 p.2) =
      fun p : ℝ × ℝ ↦ Real.arccos (Real.cos (p.1 - p.2)) from funext fun _ ↦ circDist_def _ _]
  fun_prop

/-- Vanishing of `circDist x y` is equivalent to `exp (x * I) = exp (y * I)`. -/
theorem circDist_eq_zero_iff (x y : ℝ) :
    circDist x y = 0 ↔ Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
  rw [circDist_def, Real.arccos_eq_zero,
    show (1 ≤ Real.cos (x - y) ↔ Real.cos (x - y) = 1) from
      ⟨fun h ↦ le_antisymm (Real.cos_le_one _) h, fun h ↦ h.ge⟩,
    Real.cos_eq_one_iff, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    have hxy : (x : ℂ) = (y : ℂ) + (n : ℂ) * (2 * Real.pi) := by exact_mod_cast (by linarith)
    linear_combination Complex.I * hxy
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    have hI : (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (((x - y : ℝ) : ℂ)) * Complex.I := by push_cast; linear_combination -hn
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)

/-- Every circular distance is realized by some integer shift `|x - y + k * 2π|`. -/
theorem exists_int_circDist_eq (x y : ℝ) :
    ∃ k : ℤ, circDist x y = |x - y + k * (2 * Real.pi)| := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (x - y) (-Real.pi)
  refine ⟨k, ?_⟩
  rw [Set.mem_Ioc, zsmul_eq_mul] at hk
  have habs_le : |x - y + k * (2 * Real.pi)| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hcos : Real.cos (x - y) = Real.cos |x - y + k * (2 * Real.pi)| := by
    rcases le_total 0 (x - y + k * (2 * Real.pi)) with h0 | h0
    · rw [abs_of_nonneg h0, Real.cos_add_int_mul_two_pi]
    · rw [abs_of_nonpos h0, Real.cos_neg, Real.cos_add_int_mul_two_pi]
  rw [circDist_def, hcos, Real.arccos_cos (abs_nonneg _) habs_le]

/-- Every integer shift bounds `circDist x y` from above. -/
theorem circDist_le_abs_add_int (x y : ℝ) (k : ℤ) :
    circDist x y ≤ |x - y + k * (2 * Real.pi)| := by
  by_cases hle : |x - y + k * (2 * Real.pi)| ≤ Real.pi
  · have hcos : Real.cos (x - y) = Real.cos |x - y + k * (2 * Real.pi)| := by
      rcases le_total 0 (x - y + k * (2 * Real.pi)) with h0 | h0
      · rw [abs_of_nonneg h0, Real.cos_add_int_mul_two_pi]
      · rw [abs_of_nonpos h0, Real.cos_neg, Real.cos_add_int_mul_two_pi]
    rw [circDist_def, hcos, Real.arccos_cos (abs_nonneg _) hle]
  · exact (circDist_le_pi x y).trans (le_of_not_ge hle)

theorem circDist_le_abs_sub (x y : ℝ) : circDist x y ≤ |x - y| := by
  simpa using circDist_le_abs_add_int x y 0

/-- Triangle inequality for `circDist`. -/
theorem circDist_triangle (x y z : ℝ) : circDist x z ≤ circDist x y + circDist y z := by
  obtain ⟨k₁, hk₁⟩ := exists_int_circDist_eq x y
  obtain ⟨k₂, hk₂⟩ := exists_int_circDist_eq y z
  calc circDist x z ≤ |x - z + (k₁ + k₂ : ℤ) * (2 * Real.pi)| :=
        circDist_le_abs_add_int x z (k₁ + k₂)
    _ = |(x - y + k₁ * (2 * Real.pi)) + (y - z + k₂ * (2 * Real.pi))| := by
        congr 1; push_cast; ring
    _ ≤ |x - y + k₁ * (2 * Real.pi)| + |y - z + k₂ * (2 * Real.pi)| := abs_add_le _ _
    _ = circDist x y + circDist y z := by rw [← hk₁, ← hk₂]

/-- Scaling by a natural factor satisfies `circDist (m * x) (m * y) ≤ m * circDist x y`. -/
theorem circDist_natCast_mul_le (m : ℕ) (x y : ℝ) :
    circDist ((m : ℝ) * x) ((m : ℝ) * y) ≤ (m : ℝ) * circDist x y := by
  obtain ⟨k, hk⟩ := exists_int_circDist_eq x y
  calc circDist ((m : ℝ) * x) ((m : ℝ) * y)
      ≤ |(m : ℝ) * x - (m : ℝ) * y + (((m : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi)| :=
        circDist_le_abs_add_int _ _ ((m : ℤ) * k)
    _ = (m : ℝ) * |x - y + k * (2 * Real.pi)| := by
        rw [show (m : ℝ) * x - (m : ℝ) * y + (((m : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) =
            (m : ℝ) * (x - y + k * (2 * Real.pi)) by push_cast; ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    _ = (m : ℝ) * circDist x y := by rw [← hk]

/-- Chord distance on the unit circle:
`‖exp (x * I) - exp (y * I)‖ = 2 * sin (circDist x y / 2)`. -/
theorem norm_exp_I_sub_exp_I (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ =
      2 * Real.sin (circDist x y / 2) := by
  have hexp : Complex.exp ((y : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) = Complex.exp ((x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hfactor : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, hexp]
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hsq : Real.sin (circDist x y / 2) ^ 2 = Real.sin ((x - y) / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero,
      mul_div_cancel₀ _ two_ne_zero, cos_circDist]
  have hnonneg : 0 ≤ Real.sin (circDist x y / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [circDist_nonneg x y]) (by linarith [Real.pi_pos, circDist_le_pi x y])
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rw [abs_of_nonneg hnonneg] at habs; rw [← habs]

/-- `tri` is `(2 / π)`-Lipschitz with respect to `circDist`. -/
theorem abs_tri_sub_le (x y : ℝ) : |tri x - tri y| ≤ 2 / Real.pi * circDist x y := by
  have hdiff : tri x - tri y = 2 / Real.pi * (circDist y 0 - circDist x 0) := by
    rw [tri_def, tri_def, circDist_def, circDist_def, sub_zero, sub_zero]; ring
  have htri1 : circDist y 0 - circDist x 0 ≤ circDist x y := by
    linarith [circDist_triangle y x 0, circDist_comm y x]
  have htri2 : -(circDist x y) ≤ circDist y 0 - circDist x 0 := by
    linarith [circDist_triangle x y 0]
  rw [hdiff, abs_mul, abs_of_nonneg (show 0 ≤ 2 / Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨htri2, htri1⟩) (by positivity)

theorem abs_tri_sub_le_abs (x y : ℝ) : |tri x - tri y| ≤ 2 / Real.pi * |x - y| :=
  (abs_tri_sub_le x y).trans (mul_le_mul_of_nonneg_left (circDist_le_abs_sub x y) (by positivity))

/-- The $3$-fold triangular wave perturbation $g(\theta) = \mathrm{tri}(3\theta)$. -/
noncomputable def gPerturb (θ : ℝ) : ℝ := tri (3 * θ)

theorem gPerturb_def (θ : ℝ) : gPerturb θ = tri (3 * θ) := by rfl
theorem abs_gPerturb_le_one (θ : ℝ) : |gPerturb θ| ≤ 1 := by
  rw [gPerturb_def]; exact abs_tri_le_one (3 * θ)
@[simp] theorem gPerturb_neg (θ : ℝ) : gPerturb (-θ) = gPerturb θ := by
  rw [gPerturb_def, gPerturb_def, mul_neg, tri_neg]
theorem gPerturb_add_pi (θ : ℝ) : gPerturb (θ + Real.pi) = -gPerturb θ := by
  rw [gPerturb_def, gPerturb_def,
    show 3 * (θ + Real.pi) = (3 * θ + Real.pi) + 2 * Real.pi by ring, tri_add_two_pi, tri_add_pi]
theorem gPerturb_add_two_pi (θ : ℝ) : gPerturb (θ + 2 * Real.pi) = gPerturb θ := by
  rw [gPerturb_def, gPerturb_def,
    show 3 * (θ + 2 * Real.pi) = 3 * θ + ((3 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    tri_add_int_mul_two_pi]
theorem gPerturb_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    gPerturb (θ + k * (2 * Real.pi)) = gPerturb θ := by
  rw [gPerturb_def, gPerturb_def,
    show 3 * (θ + k * (2 * Real.pi)) = 3 * θ + ((3 * k : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring,
    tri_add_int_mul_two_pi]
theorem abs_gPerturb_sub_le (θ φ : ℝ) :
    |gPerturb θ - gPerturb φ| ≤ (6 / Real.pi) * circDist θ φ := by
  rw [gPerturb_def, gPerturb_def]
  calc |tri (3 * θ) - tri (3 * φ)|
      ≤ 2 / Real.pi * circDist ((3 : ℕ) * θ) ((3 : ℕ) * φ) := by
        simpa using abs_tri_sub_le (3 * θ) (3 * φ)
    _ ≤ 2 / Real.pi * ((3 : ℕ) * circDist θ φ) :=
        mul_le_mul_of_nonneg_left (circDist_natCast_mul_le 3 θ φ) (by positivity)
    _ = (6 / Real.pi) * circDist θ φ := by norm_num; ring
theorem continuous_gPerturb : Continuous gPerturb := by
  rw [show gPerturb = fun θ ↦ tri (3 * θ) from funext gPerturb_def]
  exact continuous_tri.comp (continuous_const.mul continuous_id)

/-! ### 2. Perturbed Even `n`-gon and Diameter Control (`lem:diameter`) -/

/-- Radial perturbation amplitude $t_n = \frac{\pi^2}{12n}\left(1 - \frac{1}{n}\right)$. -/
noncomputable def pertAmp (n : ℕ) : ℝ :=
  Real.pi ^ 2 / (12 * n) * (1 - 1 / (n : ℝ))

theorem pertAmp_def (n : ℕ) :
    pertAmp n = Real.pi ^ 2 / (12 * n) * (1 - 1 / (n : ℝ)) := by rfl

theorem pertAmp_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ pertAmp n := by
  rw [pertAmp_def]
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)))

theorem pertAmp_le {n : ℕ} (hn : 1 ≤ n) : pertAmp n ≤ Real.pi ^ 2 / (12 * n) := by
  rw [pertAmp_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by positivity)).trans_eq
    (mul_one _)

theorem tendsto_natCast_mul_pertAmp :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * pertAmp n) atTop (𝓝 (Real.pi ^ 2 / 12)) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.pi ^ 2 / 12 * (1 - 1 / (n : ℝ)))
      atTop (𝓝 (Real.pi ^ 2 / 12 * (1 - 0))) :=
    (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).const_mul _
  simp only [sub_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pertAmp_def]; field_simp [hn0]

/-- Angular coordinate $\theta_k = \frac{2\pi k}{n}$ of the $k$-th vertex. -/
noncomputable def pertAngle (n : ℕ) (k : Fin n) : ℝ :=
  2 * Real.pi * (k : ℕ) / n

theorem pertAngle_def (n : ℕ) (k : Fin n) : pertAngle n k = 2 * Real.pi * (k : ℕ) / n := by rfl

theorem rootsOfUnity_eq_exp_pertAngle (n : ℕ) (k : Fin n) :
    rootsOfUnity n k = Complex.exp ((pertAngle n k : ℂ) * Complex.I) := by
  rw [rootsOfUnity_def, pertAngle_def]; congr 1; push_cast; ring

/-- The perturbed $n$-gon configuration $z_k = (1 + t_n g(\theta_k)) \zeta_k$. -/
noncomputable def pertConfig (n : ℕ) (k : Fin n) : ℂ :=
  ((1 + pertAmp n * gPerturb (pertAngle n k) : ℝ) : ℂ) * rootsOfUnity n k

theorem pertConfig_def (n : ℕ) (k : Fin n) :
    pertConfig n k =
      ((1 + pertAmp n * gPerturb (pertAngle n k) : ℝ) : ℂ) * rootsOfUnity n k := by rfl

private theorem pertAngle_antipodal {n : ℕ} (heven : Even n) (k : Fin n) :
    ∃ q : ℤ, pertAngle n ⟨(k.val + n / 2) % n, Nat.mod_lt _ (Fin.pos k)⟩ =
      (pertAngle n k + Real.pi) + q * (2 * Real.pi) := by
  obtain ⟨m, hm_eq⟩ := heven
  have hm_pos : 0 < m := by have := Fin.pos k; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos k)
  let q : ℕ := (k.val + n / 2) / n
  refine ⟨-(q : ℤ), ?_⟩
  have hdiv_nat : (k.val + n / 2) % n + n * q = k.val + m := by
    have h1 := Nat.mod_add_div (k.val + n / 2) n; dsimp [q]; omega
  have hcast : (((k.val + n / 2) % n : ℕ) : ℝ) = (k.val : ℝ) + m - (q : ℝ) * (n : ℝ) := by
    have h1 : (((k.val + n / 2) % n : ℕ) : ℝ) + (n : ℝ) * (q : ℝ) = (k.val : ℝ) + m := by
      exact_mod_cast hdiv_nat
    linarith
  rw [pertAngle_def, pertAngle_def]; simp only []; rw [hcast]
  have hnm : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : n = 2 * m)
  push_cast; field_simp [hn_pos.ne']; rw [hnm]; ring

/-- For even `n`, antipodal roots of unity satisfy `ζ_{k + n/2} = -ζ_k`. -/
theorem rootsOfUnity_antipodal {n : ℕ} (heven : Even n) (k : Fin n) :
    rootsOfUnity n ⟨(k.val + n / 2) % n, Nat.mod_lt _ (Fin.pos k)⟩ = -rootsOfUnity n k := by
  obtain ⟨q, hq⟩ := pertAngle_antipodal heven k
  rw [rootsOfUnity_eq_exp_pertAngle, rootsOfUnity_eq_exp_pertAngle, hq,
    show ((pertAngle n k + Real.pi + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      ((pertAngle n k : ℂ) * Complex.I + Real.pi * Complex.I) +
        (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- For even `n`, `g(θ_{k + n/2}) = -g(θ_k)`. -/
theorem gPerturb_pertAngle_antipodal {n : ℕ} (heven : Even n) (k : Fin n) :
    gPerturb (pertAngle n ⟨(k.val + n / 2) % n, Nat.mod_lt _ (Fin.pos k)⟩) =
      -gPerturb (pertAngle n k) := by
  obtain ⟨q, hq⟩ := pertAngle_antipodal heven k
  rw [hq, gPerturb_add_int_mul_two_pi, gPerturb_add_pi]

/-- Lemma (`lem:diameter`, antipodal distance): every antipodal pair is at distance `2`. -/
theorem pertConfig_antipodal_norm_sub {n : ℕ} (heven : Even n) (k : Fin n) :
    ‖pertConfig n k - pertConfig n ⟨(k.val + n / 2) % n, Nat.mod_lt _ (Fin.pos k)⟩‖ = 2 := by
  rw [pertConfig_def, pertConfig_def, gPerturb_pertAngle_antipodal heven k,
    rootsOfUnity_antipodal heven k,
    show ((1 + pertAmp n * gPerturb (pertAngle n k) : ℝ) : ℂ) * rootsOfUnity n k -
        ((1 + pertAmp n * (-gPerturb (pertAngle n k)) : ℝ) : ℂ) * (-rootsOfUnity n k) =
      (2 : ℂ) * rootsOfUnity n k by push_cast; ring,
    norm_mul, Complex.norm_ofNat, norm_rootsOfUnity, mul_one]

private theorem norm_sq_pertConfig_sub (n : ℕ) (i j : Fin n) :
    ‖pertConfig n i - pertConfig n j‖ ^ 2 =
      (1 + pertAmp n * gPerturb (pertAngle n i)) ^ 2 +
        (1 + pertAmp n * gPerturb (pertAngle n j)) ^ 2 -
      2 * (1 + pertAmp n * gPerturb (pertAngle n i)) *
        (1 + pertAmp n * gPerturb (pertAngle n j)) *
        Real.cos (circDist (pertAngle n i) (pertAngle n j)) := by
  set r₁ := 1 + pertAmp n * gPerturb (pertAngle n i)
  set r₂ := 1 + pertAmp n * gPerturb (pertAngle n j)
  set θ₁ := pertAngle n i; set θ₂ := pertAngle n j
  rw [pertConfig_def, pertConfig_def, rootsOfUnity_eq_exp_pertAngle,
    rootsOfUnity_eq_exp_pertAngle, cos_circDist θ₁ θ₂]
  have hfactor : ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) -
        (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) =
      Complex.exp ((θ₂ : ℂ) * Complex.I) *
        ((r₁ : ℂ) * Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) - (r₂ : ℂ)) := by
    rw [mul_sub, mul_left_comm, ← Complex.exp_add,
      show (θ₂ : ℂ) * Complex.I + ((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I = (θ₁ : ℂ) * Complex.I
        by push_cast; ring]
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
    Complex.sub_im, Complex.mul_im, add_zero]
  linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq (θ₁ - θ₂)

private theorem neg_four_sin_sq_half_le {α : ℝ} (hα : 0 ≤ α) :
    -4 * Real.sin (α / 2) ^ 2 ≤ -α ^ 2 + α ^ 4 / 12 := by
  set x := α / 2; have hx : 0 ≤ x := by positivity
  suffices h : x ^ 2 - x ^ 4 / 3 ≤ Real.sin x ^ 2 by rw [show α = 2 * x by ring]; linarith
  rcases le_or_gt x 2 with hx2 | hx2
  · have hxsq : x ^ 2 ≤ 6 := by nlinarith
    have hnonneg : 0 ≤ x - x ^ 3 / 6 := by nlinarith
    have hsq := pow_le_pow_left₀ hnonneg (Real.sin_ge_sub_cube hx) 2
    have hx6 : 0 ≤ x ^ 6 / 36 := by positivity
    linarith [show (x - x ^ 3 / 6) ^ 2 = x ^ 2 - x ^ 4 / 3 + x ^ 6 / 36 by ring]
  · have hxsq : 3 ≤ x ^ 2 := by nlinarith
    exact (show x ^ 2 - x ^ 4 / 3 ≤ 0 by nlinarith [sq_nonneg x]).trans (sq_nonneg _)

private theorem circDist_pertAngle_eq {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    let δ : ℕ := if (i : ℕ) ≤ (j : ℕ) then (j : ℕ) - (i : ℕ) else (i : ℕ) - (j : ℕ)
    let s : ℕ := min δ (n - δ)
    circDist (pertAngle n i) (pertAngle n j) = 2 * Real.pi * (s : ℝ) / n ∧ s ≤ n / 2 := by
  intro δ s
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_le : s ≤ n / 2 := by dsimp [s]; omega
  have hθ : |pertAngle n i - pertAngle n j| = 2 * Real.pi * (δ : ℝ) / n := by
    rw [pertAngle_def, pertAngle_def,
      show 2 * Real.pi * (i : ℕ) / n - 2 * Real.pi * (j : ℕ) / n =
        2 * Real.pi * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / n by ring,
      abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hn_pos]
    congr 2; dsimp [δ]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub, Nat.cast_sub h]
    · have hj : (j : ℕ) ≤ (i : ℕ) := by omega
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)), Nat.cast_sub hj]
  have hcos : Real.cos (pertAngle n i - pertAngle n j) =
      Real.cos (2 * Real.pi * (s : ℝ) / n) := by
    have hcos_abs : Real.cos (pertAngle n i - pertAngle n j) =
        Real.cos |pertAngle n i - pertAngle n j| := by
      rcases le_total 0 (pertAngle n i - pertAngle n j) with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, Real.cos_neg]
    rw [hcos_abs, hθ]
    by_cases hδ : δ ≤ n - δ
    · dsimp [s]; rw [min_eq_left hδ]
    · have hδ_le : δ ≤ n := by have := i.isLt; have := j.isLt; dsimp [δ]; split_ifs <;> omega
      dsimp [s]; rw [min_eq_right (le_of_not_ge hδ), Nat.cast_sub hδ_le,
        show 2 * Real.pi * ((n : ℝ) - δ) / n = -(2 * Real.pi * (δ : ℝ) / n) + 2 * Real.pi by
          field_simp [hn_pos.ne']; ring, Real.cos_add_two_pi, Real.cos_neg]
  refine ⟨?_, hs_le⟩
  rw [circDist_def, hcos, Real.arccos_cos (by positivity) ?_]
  rw [div_le_iff₀ hn_pos]
  have h2s : 2 * (s : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * s ≤ n)
  nlinarith [Real.pi_pos]

private theorem diameter_E_nl_le_zero {n ℓ : ℕ} (hn : 8 ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓ4 : 4 * ℓ < n) :
    -(4 * Real.pi ^ 2 / (n : ℝ) ^ 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) + (ℓ : ℝ) / n) +
      (Real.pi ^ 4 / (n : ℝ) ^ 4) *
        (4 / 3 * (ℓ : ℝ) ^ 4 + (Real.pi ^ 2 + 36) / 36 * (ℓ : ℝ) ^ 2) ≤ 0 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2_gt : 9 < Real.pi ^ 2 := by nlinarith
  have hpi2_lt : Real.pi ^ 2 < 10 := by nlinarith
  rcases eq_or_lt_of_le hℓ1 with rfl | hℓ2
  · simp only [Nat.cast_one, sub_self, mul_zero, zero_add, one_pow, mul_one]
    rw [show -(4 * Real.pi ^ 2 / (n : ℝ) ^ 2) * (1 / (n : ℝ)) +
        Real.pi ^ 4 / (n : ℝ) ^ 4 * (4 / 3 + (Real.pi ^ 2 + 36) / 36) =
        Real.pi ^ 2 / (n : ℝ) ^ 4 * (-(4 * (n : ℝ)) + Real.pi ^ 2 * (7 / 3 + Real.pi ^ 2 / 36)) by
        field_simp [hn_pos.ne']; ring]
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
  · have hℓ_real : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
    have hquad1 : (ℓ : ℝ) ^ 2 / 2 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) + (ℓ : ℝ) / n := by
      have : 0 ≤ (ℓ : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      nlinarith
    have h4ℓ : (4 : ℝ) * ℓ ≤ n := by exact_mod_cast hℓ4.le
    have hℓ4_le : (ℓ : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 2 * (n : ℝ) ^ 2 / 16 := by
      have hsq : (ℓ : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 16 := by nlinarith
      nlinarith [sq_nonneg (ℓ : ℝ)]
    have hstep1 : -(4 * Real.pi ^ 2 / (n : ℝ) ^ 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) + (ℓ : ℝ) / n) ≤
        -(2 * Real.pi ^ 2 * (ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      calc -(4 * Real.pi ^ 2 / (n : ℝ) ^ 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) + (ℓ : ℝ) / n)
          = -(4 * Real.pi ^ 2 / (n : ℝ) ^ 2 * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) + (ℓ : ℝ) / n)) := by ring
        _ ≤ -(4 * Real.pi ^ 2 / (n : ℝ) ^ 2 * ((ℓ : ℝ) ^ 2 / 2)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hquad1 (by positivity))
        _ = -(2 * Real.pi ^ 2 * (ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
    have hstep2 : (Real.pi ^ 4 / (n : ℝ) ^ 4) *
          (4 / 3 * (ℓ : ℝ) ^ 4 + (Real.pi ^ 2 + 36) / 36 * (ℓ : ℝ) ^ 2) ≤
        (Real.pi ^ 4 / (n : ℝ) ^ 4) *
          ((n : ℝ) ^ 2 / 12 * (ℓ : ℝ) ^ 2 + (Real.pi ^ 2 + 36) / 36 * (ℓ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hcomb : -(2 * Real.pi ^ 2 * (ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) +
          (Real.pi ^ 4 / (n : ℝ) ^ 4) *
            ((n : ℝ) ^ 2 / 12 * (ℓ : ℝ) ^ 2 + (Real.pi ^ 2 + 36) / 36 * (ℓ : ℝ) ^ 2) =
        ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 4) *
          ((n : ℝ) ^ 2 * Real.pi ^ 2 * (Real.pi ^ 2 / 12 - 2) +
            Real.pi ^ 4 * (Real.pi ^ 2 + 36) / 36) := by
      field_simp [hn_pos.ne']; ring
    have hn8_real : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hn64 : (64 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hbr : (n : ℝ) ^ 2 * Real.pi ^ 2 * (Real.pi ^ 2 / 12 - 2) +
        Real.pi ^ 4 * (Real.pi ^ 2 + 36) / 36 ≤ 0 := by
      have h1 : Real.pi ^ 2 / 12 - 2 < -(7 / 6 : ℝ) := by linarith
      have h2 : (n : ℝ) ^ 2 * Real.pi ^ 2 ≥ 64 * 9 := by nlinarith
      have h3 : (n : ℝ) ^ 2 * Real.pi ^ 2 * (Real.pi ^ 2 / 12 - 2) ≤ 576 * (-(7 / 6 : ℝ)) := by
        nlinarith
      have h4 : Real.pi ^ 4 < 100 := by nlinarith
      have h5 : Real.pi ^ 4 * (Real.pi ^ 2 + 36) / 36 < 100 * 46 / 36 := by
        nlinarith [sq_nonneg Real.pi]
      linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (ℓ : ℝ) ^ 2 / (n : ℝ) ^ 4) hbr]

/-- Lemma (`lem:diameter`): for every even `n ≥ 8`, `pertConfig n` is diameter-`2` feasible. -/
theorem isDiamTwoFeasible_pertConfig {n : ℕ} (heven : Even n) (hn : 8 ≤ n) :
    IsDiamTwoFeasible (pertConfig n) := by
  rw [isDiamTwoFeasible_iff]
  intro i j
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn1 : 1 ≤ n := by omega
  have ht_nonneg : 0 ≤ pertAmp n := pertAmp_nonneg hn1
  have ht_le : pertAmp n ≤ Real.pi ^ 2 / (12 * n) := pertAmp_le hn1
  have ht_sixth : pertAmp n ≤ 1 / 6 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : Real.pi ^ 2 / (12 * (n : ℝ)) ≤ 16 / (12 * 8) := by gcongr; nlinarith [Real.pi_pos]
    linarith
  have hd_prop := circDist_pertAngle_eq hn_pos i j
  dsimp only at hd_prop
  set δ : ℕ := if (i : ℕ) ≤ (j : ℕ) then (j : ℕ) - (i : ℕ) else (i : ℕ) - (j : ℕ)
  set s : ℕ := min δ (n - δ)
  rcases hd_prop with ⟨hd_eq, hs_le⟩
  obtain ⟨m, hm_eq⟩ := heven
  have hm_half : n / 2 = m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases hs_antipodal : s = m
  · have hδm : δ = m := by dsimp [s] at hs_antipodal; omega
    have hj_eq : j = ⟨(i.val + n / 2) % n, Nat.mod_lt _ (Fin.pos i)⟩ := by
      apply Fin.ext; dsimp only; dsimp [δ] at hδm; rw [hm_half]
      split_ifs at hδm with hle
      · rw [show i.val + m = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      · rw [show i.val + m = j.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [hj_eq, pertConfig_antipodal_norm_sub ⟨m, hm_eq⟩ i]
  · suffices hsq : ‖pertConfig n i - pertConfig n j‖ ^ 2 ≤ 4 by
      have h2 : ‖pertConfig n i - pertConfig n j‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
      exact ((sq_le_sq.mp h2).trans (by norm_num)).trans'
        (by rw [abs_of_nonneg (norm_nonneg _)])
    rw [norm_sq_pertConfig_sub]
    set a := gPerturb (pertAngle n i)
    set r₁ := 1 + pertAmp n * a
    set r₂ := 1 + pertAmp n * gPerturb (pertAngle n j)
    have hr1_bd : |a| ≤ 1 := abs_gPerturb_le_one _
    have hr2_bd : |gPerturb (pertAngle n j)| ≤ 1 := abs_gPerturb_le_one _
    have hr1_pos : 0 ≤ r₁ := by nlinarith [(abs_le.mp hr1_bd).1]
    have hr2_pos : 0 ≤ r₂ := by nlinarith [(abs_le.mp hr2_bd).1]
    have hr1_le : r₁ ≤ 7 / 6 := by nlinarith [(abs_le.mp hr1_bd).2]
    have hr2_le : r₂ ≤ 7 / 6 := by nlinarith [(abs_le.mp hr2_bd).2]
    by_cases h2s : 2 * s ≤ m
    · have hd_le_half : circDist (pertAngle n i) (pertAngle n j) ≤ Real.pi / 2 := by
        rw [hd_eq, div_le_iff₀ hn_real]
        have h2s_real : 2 * (s : ℝ) ≤ m := by exact_mod_cast h2s
        have hnm : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : n = 2 * m)
        rw [hnm]; nlinarith [Real.pi_pos]
      have hcos_nonneg : 0 ≤ Real.cos (circDist (pertAngle n i) (pertAngle n j)) :=
        Real.cos_nonneg_of_mem_Icc
          ⟨(circDist_nonneg _ _).trans' (by linarith [Real.pi_pos]), hd_le_half⟩
      have hprod_nn : 0 ≤ 2 * r₁ * r₂ * Real.cos (circDist (pertAngle n i) (pertAngle n j)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr1_pos) hr2_pos) hcos_nonneg
      nlinarith
    · set ℓ : ℕ := m - s
      have hℓ1 : 1 ≤ ℓ := by omega
      have hℓ4 : 4 * ℓ < n := by omega
      set ψ : ℝ := pertAngle n j - Real.pi
      set b := gPerturb ψ
      have hgj : gPerturb (pertAngle n j) = -b := by
        dsimp [b, ψ]
        conv_lhs => rw [show pertAngle n j = (pertAngle n j - Real.pi) + Real.pi by ring]
        exact gPerturb_add_pi _
      set α : ℝ := Real.pi - circDist (pertAngle n i) (pertAngle n j)
      have hα_eq : α = 2 * Real.pi * (ℓ : ℝ) / (n : ℝ) := by
        dsimp [α]; rw [hd_eq, Nat.cast_sub (by omega : s ≤ m)]
        have hnm : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : n = 2 * m)
        rw [hnm]; field_simp [hm_pos.ne']
      have hα_nonneg : 0 ≤ α := by rw [hα_eq]; positivity
      have hα_le_pi : α ≤ Real.pi := by
        dsimp [α]; linarith [circDist_nonneg (pertAngle n i) (pertAngle n j)]
      have hcos_d : Real.cos (circDist (pertAngle n i) (pertAngle n j)) = -Real.cos α := by
        rw [show circDist (pertAngle n i) (pertAngle n j) = Real.pi - α by dsimp [α]; ring,
          Real.cos_pi_sub]
      have hcirc_psi : circDist (pertAngle n i) ψ = α := by
        rw [circDist_def]
        have hcos_psi : Real.cos (pertAngle n i - ψ) = Real.cos α := by
          rw [show pertAngle n i - ψ = (pertAngle n i - pertAngle n j) + Real.pi
              by dsimp [ψ]; ring,
            Real.cos_add_pi, ← cos_circDist, hcos_d, neg_neg]
        rw [hcos_psi, Real.arccos_cos hα_nonneg hα_le_pi]
      have hab_lip : |a - b| ≤ (6 / Real.pi) * α := by
        dsimp [a, b]; simpa [hcirc_psi] using abs_gPerturb_sub_le (pertAngle n i) ψ
      have hb_bd : |b| ≤ 1 := abs_gPerturb_le_one ψ
      have hr2_eq : r₂ = 1 - pertAmp n * b := by dsimp [r₂]; rw [hgj]; ring
      have hexpand : r₁ ^ 2 + r₂ ^ 2 -
            2 * r₁ * r₂ * Real.cos (circDist (pertAngle n i) (pertAngle n j)) - 4 =
          -4 * Real.sin (α / 2) ^ 2 + 2 * pertAmp n * (a - b) * (1 + Real.cos α) +
            pertAmp n ^ 2 * ((a - b) ^ 2 + 2 * (1 - Real.cos α) * (a * b)) := by
        rw [hcos_d, hr2_eq]; dsimp [r₁]
        have hsin2 : 4 * Real.sin (α / 2) ^ 2 = 2 * (1 - Real.cos α) := by
          rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]; ring
        linarith [show (1 + pertAmp n * a) ^ 2 + (1 - pertAmp n * b) ^ 2 -
            2 * (1 + pertAmp n * a) * (1 - pertAmp n * b) * (-Real.cos α) - 4 =
            -2 * (1 - Real.cos α) + 2 * pertAmp n * (a - b) * (1 + Real.cos α) +
            pertAmp n ^ 2 * ((a - b) ^ 2 + 2 * (1 - Real.cos α) * (a * b)) by ring]
      have hterm1 : -4 * Real.sin (α / 2) ^ 2 ≤ -α ^ 2 + α ^ 4 / 12 :=
        neg_four_sin_sq_half_le hα_nonneg
      have hterm2 : 2 * pertAmp n * (a - b) * (1 + Real.cos α) ≤
          4 * pertAmp n * ((6 / Real.pi) * α) := by
        have hcos1 : 0 ≤ 1 + Real.cos α := by linarith [Real.neg_one_le_cos α]
        have hcos2 : 1 + Real.cos α ≤ 2 := by linarith [Real.cos_le_one α]
        have h1 : 2 * pertAmp n * (a - b) * (1 + Real.cos α) ≤
            2 * pertAmp n * ((6 / Real.pi) * α) * (1 + Real.cos α) := by
          gcongr; exact (le_abs_self _).trans hab_lip
        have h2 : 2 * pertAmp n * ((6 / Real.pi) * α) * (1 + Real.cos α) ≤
            2 * pertAmp n * ((6 / Real.pi) * α) * 2 := by gcongr
        linarith
      have hterm3 : (a - b) ^ 2 + 2 * (1 - Real.cos α) * (a * b) ≤
          ((6 / Real.pi) ^ 2 + 1) * α ^ 2 := by
        have hsq_ab : (a - b) ^ 2 ≤ ((6 / Real.pi) * α) ^ 2 := by
          rw [← sq_abs (a - b)]; exact pow_le_pow_left₀ (abs_nonneg _) hab_lip 2
        have h1_cos_nn : 0 ≤ 1 - Real.cos α := sub_nonneg.mpr (Real.cos_le_one α)
        have h1_cos_le : 1 - Real.cos α ≤ α ^ 2 / 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := α)]
        have hab1 : a * b ≤ 1 := (le_abs_self _).trans
          ((abs_mul a b).symm ▸ (mul_le_mul hr1_bd hb_bd (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1))
        have hprod : 2 * (1 - Real.cos α) * (a * b) ≤ α ^ 2 :=
          (mul_le_mul_of_nonneg_left hab1 (by positivity)).trans (by linarith)
        linarith [show ((6 / Real.pi) * α) ^ 2 = (6 / Real.pi) ^ 2 * α ^ 2 by ring]
      have hE_bound : -α ^ 2 + α ^ 4 / 12 + 4 * pertAmp n * ((6 / Real.pi) * α) +
            pertAmp n ^ 2 * (((6 / Real.pi) ^ 2 + 1) * α ^ 2) ≤
          -(4 * Real.pi ^ 2 / (n : ℝ) ^ 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) + (ℓ : ℝ) / n) +
            (Real.pi ^ 4 / (n : ℝ) ^ 4) *
              (4 / 3 * (ℓ : ℝ) ^ 4 + (Real.pi ^ 2 + 36) / 36 * (ℓ : ℝ) ^ 2) := by
        have hlin : -α ^ 2 + 4 * pertAmp n * ((6 / Real.pi) * α) =
            -(4 * Real.pi ^ 2 / (n : ℝ) ^ 2) * ((ℓ : ℝ) * ((ℓ : ℝ) - 1) + (ℓ : ℝ) / n) := by
          rw [hα_eq, pertAmp_def]; field_simp [hn_real.ne', Real.pi_ne_zero]; ring
        have hquart : α ^ 4 / 12 = (Real.pi ^ 4 / (n : ℝ) ^ 4) * (4 / 3 * (ℓ : ℝ) ^ 4) := by
          rw [hα_eq]; ring
        have hquad_t : pertAmp n ^ 2 * (((6 / Real.pi) ^ 2 + 1) * α ^ 2) ≤
            (Real.pi ^ 4 / (n : ℝ) ^ 4) * ((Real.pi ^ 2 + 36) / 36 * (ℓ : ℝ) ^ 2) :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht_nonneg ht_le 2)
            (by positivity)).trans_eq
            (by rw [hα_eq]; field_simp [hn_real.ne', Real.pi_ne_zero]; ring)
        linarith
      have hE_neg := diameter_E_nl_le_zero hn hℓ1 hℓ4
      have ht_sq : pertAmp n ^ 2 * ((a - b) ^ 2 + 2 * (1 - Real.cos α) * (a * b)) ≤
          pertAmp n ^ 2 * (((6 / Real.pi) ^ 2 + 1) * α ^ 2) :=
        mul_le_mul_of_nonneg_left hterm3 (sq_nonneg _)
      linarith

/-! ### 3. Factorization, Bounds, Taylor Expansion, and Linear Cancellation -/

/-- The discrete perturbation quotient
$\rho_{ij} = \frac{g(\theta_i)\zeta_i - g(\theta_j)\zeta_j}{\zeta_i - \zeta_j}$
(set to `0` on the diagonal `i = j`). -/
noncomputable def pertRho (n : ℕ) (i j : Fin n) : ℂ :=
  if i = j then 0
  else ((gPerturb (pertAngle n i) : ℂ) * rootsOfUnity n i -
      (gPerturb (pertAngle n j) : ℂ) * rootsOfUnity n j) /
    (rootsOfUnity n i - rootsOfUnity n j)

theorem pertRho_def (n : ℕ) (i j : Fin n) :
    pertRho n i j =
      if i = j then 0
      else ((gPerturb (pertAngle n i) : ℂ) * rootsOfUnity n i -
          (gPerturb (pertAngle n j) : ℂ) * rootsOfUnity n j) /
        (rootsOfUnity n i - rootsOfUnity n j) := by rfl

@[simp] theorem pertRho_self (n : ℕ) (i : Fin n) : pertRho n i i = 0 := by simp [pertRho_def]

theorem pertRho_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pertRho n i j =
      ((gPerturb (pertAngle n i) : ℂ) * rootsOfUnity n i -
          (gPerturb (pertAngle n j) : ℂ) * rootsOfUnity n j) /
        (rootsOfUnity n i - rootsOfUnity n j) := by
  rw [pertRho_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

/-- Continuum perturbation quotient $\rho(x, y)$ (set to `0` when `circDist x y = 0`). -/
noncomputable def continuumRho (x y : ℝ) : ℂ :=
  if circDist x y = 0 then 0
  else ((gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) -
      (gPerturb y : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) /
    (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))

theorem continuumRho_def (x y : ℝ) :
    continuumRho x y =
      if circDist x y = 0 then 0
      else ((gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) -
          (gPerturb y : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) /
        (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)) := by rfl

@[simp] theorem continuumRho_self (x : ℝ) : continuumRho x x = 0 := by simp [continuumRho_def]

theorem pertRho_eq_continuumRho (n : ℕ) (i j : Fin n) :
    pertRho n i j = continuumRho (pertAngle n i) (pertAngle n j) := by
  rw [pertRho_def, continuumRho_def, rootsOfUnity_eq_exp_pertAngle, rootsOfUnity_eq_exp_pertAngle]
  by_cases hij : i = j
  · subst hij; simp
  · have hcd_ne : circDist (pertAngle n i) (pertAngle n j) ≠ 0 := by
      rw [ne_eq, circDist_eq_zero_iff, ← rootsOfUnity_eq_exp_pertAngle,
        ← rootsOfUnity_eq_exp_pertAngle]
      exact (rootsOfUnity_injective n).ne hij
    simp [hij, hcd_ne]

/-- Uniform bound `‖continuumRho x y‖ ≤ 4`. -/
theorem norm_continuumRho_le (x y : ℝ) : ‖continuumRho x y‖ ≤ 4 := by
  rw [continuumRho_def]
  split_ifs with hcd
  · norm_num
  · have hcd_pos : 0 < circDist x y := lt_of_le_of_ne (circDist_nonneg x y) (Ne.symm hcd)
    have hcd_le : circDist x y ≤ Real.pi := circDist_le_pi x y
    have hsub_ne : Complex.exp ((x : ℂ) * Complex.I) -
        Complex.exp ((y : ℂ) * Complex.I) ≠ 0 :=
      fun h0 ↦ hcd ((circDist_eq_zero_iff x y).mpr (sub_eq_zero.mp h0))
    have hsplit : ((gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) -
          (gPerturb y : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) /
          (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)) =
        (gPerturb x : ℂ) + ((gPerturb x - gPerturb y : ℝ) : ℂ) *
          Complex.exp ((y : ℂ) * Complex.I) /
          (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)) := by
      rw [div_eq_iff hsub_ne, add_mul, div_mul_cancel₀ _ hsub_ne]; push_cast; ring
    have hjordan : circDist x y / Real.pi ≤ Real.sin (circDist x y / 2) := by
      have h := Real.mul_le_sin (x := circDist x y / 2) (by linarith) (by linarith)
      linarith [show 2 / Real.pi * (circDist x y / 2) = circDist x y / Real.pi by ring]
    have hden : 2 * (circDist x y / Real.pi) ≤
        ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ := by
      rw [norm_exp_I_sub_exp_I]; linarith
    have hfrac : |gPerturb x - gPerturb y| /
        ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ 3 :=
      (div_le_div₀ (by positivity) (abs_gPerturb_sub_le x y) (by positivity) hden).trans_eq
        (by field_simp [hcd_pos.ne', Real.pi_ne_zero]; norm_num)
    rw [hsplit]
    calc ‖(gPerturb x : ℂ) + ((gPerturb x - gPerturb y : ℝ) : ℂ) *
            Complex.exp ((y : ℂ) * Complex.I) /
            (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))‖
        ≤ ‖(gPerturb x : ℂ)‖ + ‖((gPerturb x - gPerturb y : ℝ) : ℂ) *
            Complex.exp ((y : ℂ) * Complex.I) /
            (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))‖ :=
          norm_add_le _ _
      _ = |gPerturb x| + |gPerturb x - gPerturb y| /
            ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ := by
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ 1 + 3 := add_le_add (abs_gPerturb_le_one x) hfrac
      _ = 4 := by norm_num

/-- Lemma (`lem:rhoBound`): for all `i, j : Fin n`, `‖pertRho n i j‖ ≤ 4`. -/
theorem norm_pertRho_le (n : ℕ) (i j : Fin n) : ‖pertRho n i j‖ ≤ 4 := by
  rw [pertRho_eq_continuumRho]; exact norm_continuumRho_le _ _

/-- Product factorization of `normalizedDiscProd (pertConfig n)`. -/
theorem normalizedDiscProd_pertConfig_eq (n : ℕ) :
    normalizedDiscProd (pertConfig n) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        ‖1 + (pertAmp n : ℂ) * pertRho n i j‖ := by
  rcases n with _ | m
  · simp [normalizedDiscProd_zero]
  · set N := m + 1
    have hfac : discProd (pertConfig N) = discProd (rootsOfUnity N) *
        ∏ i : Fin N, ∏ j ∈ Finset.univ.erase i, ‖1 + (pertAmp N : ℂ) * pertRho N i j‖ := by
      rw [discProd_def, discProd_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hzeta : rootsOfUnity N i - rootsOfUnity N j ≠ 0 :=
        sub_ne_zero.mpr ((rootsOfUnity_injective N).ne hij)
      have heq : pertConfig N i - pertConfig N j =
          (rootsOfUnity N i - rootsOfUnity N j) * (1 + (pertAmp N : ℂ) * pertRho N i j) := by
        rw [pertConfig_def, pertConfig_def, pertRho_of_ne hij]
        field_simp [hzeta]; push_cast; ring
      rw [heq, norm_mul]
    rw [normalizedDiscProd_def, hfac, discProd_rootsOfUnity, mul_comm,
      mul_div_cancel_right₀ _ (by positivity)]

/-- Lemma (`lem:taylor`): for `‖u‖ ≤ 1 / 2`,
`|Real.log ‖1 + u‖ - (u - u ^ 2 / 2).re| ≤ 2 / 3 * ‖u‖ ^ 3`. -/
theorem abs_log_norm_one_add_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    |Real.log ‖1 + u‖ - (u - u ^ 2 / 2).re| ≤ 2 / 3 * ‖u‖ ^ 3 := by
  have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu one_half_lt_one
  have htay : Complex.logTaylor (2 + 1) u = u - u ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]; ring
  have hdiff : |Real.log ‖1 + u‖ - (u - u ^ 2 / 2).re| ≤
      ‖Complex.log (1 + u) - Complex.logTaylor (2 + 1) u‖ := by
    rw [← Complex.log_re (1 + u), htay, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h3 : ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / ((2 : ℝ) + 1) ≤ 2 / 3 * ‖u‖ ^ 3 := by
    rw [show ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / ((2 : ℝ) + 1) = ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ / 3
      by norm_num]
    calc ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ / 3 ≤ ‖u‖ ^ 3 * 2 / 3 := by gcongr
      _ = 2 / 3 * ‖u‖ ^ 3 := by ring
  exact hdiff.trans ((Complex.norm_log_sub_logTaylor_le 2 hu1).trans h3)

/-- Lemma (`lem:linearCancel`): for even `n`, $\sum_{i \ne j} \rho_{ij} = 0$. -/
theorem sum_pertRho_eq_zero {n : ℕ} (heven : Even n) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, pertRho n i j = 0 := by
  rcases n with _ | k
  · simp
  · set N := k + 1
    let half : Fin N := ⟨N / 2, Nat.div_lt_self (Nat.succ_pos k) one_lt_two⟩
    let σ : Equiv.Perm (Fin N) := Equiv.addRight half
    have hσ_val : ∀ i : Fin N,
        σ i = ⟨(i.val + N / 2) % N, Nat.mod_lt _ (Fin.pos i)⟩ := fun i ↦ by
      ext; simp [σ, Fin.val_add, half]
    have hanti : ∀ i j : Fin N, pertRho N (σ i) (σ j) = -pertRho N i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [pertRho_of_ne (σ.injective.ne hij), pertRho_of_ne hij, hσ_val i, hσ_val j,
          gPerturb_pertAngle_antipodal heven i, gPerturb_pertAngle_antipodal heven j,
          rootsOfUnity_antipodal heven i, rootsOfUnity_antipodal heven j,
          show ((-gPerturb (pertAngle N i) : ℝ) : ℂ) * -rootsOfUnity N i -
              ((-gPerturb (pertAngle N j) : ℝ) : ℂ) * -rootsOfUnity N j =
            (gPerturb (pertAngle N i) : ℂ) * rootsOfUnity N i -
              (gPerturb (pertAngle N j) : ℂ) * rootsOfUnity N j by push_cast; ring,
          show -rootsOfUnity N i - -rootsOfUnity N j =
            -(rootsOfUnity N i - rootsOfUnity N j) by ring, div_neg]
    set S : ℂ := ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pertRho N i j
    have hinner : ∀ i : Fin N,
        ∑ j ∈ Finset.univ.erase (σ i), pertRho N (σ i) j =
          ∑ j ∈ Finset.univ.erase i, pertRho N (σ i) (σ j) := fun i ↦
      (Finset.sum_bij (fun j _ ↦ σ j)
        (fun _ hj ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun l hl ↦ ⟨σ.symm l, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (by simpa using congr_arg σ h), Finset.mem_univ _⟩,
          σ.apply_symm_apply l⟩)
        (fun _ _ ↦ rfl)).symm
    have hS : S = -S := by
      calc S = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase (σ i), pertRho N (σ i) j := by
            dsimp [S]; exact (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
        _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, pertRho N (σ i) (σ j) :=
            Finset.sum_congr rfl fun i _ ↦ hinner i
        _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (-pertRho N i j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hanti i j
        _ = -S := by simp only [Finset.sum_neg_distrib, S]
    exact (mul_eq_zero.mp (show (2 : ℂ) * S = 0 by linear_combination hS)).resolve_left
      two_ne_zero

private theorem abs_log_normalizedDiscProd_add_quad_le {n : ℕ} (heven : Even n) (hn : 8 ≤ n) :
    |Real.log (normalizedDiscProd (pertConfig n)) +
      (pertAmp n) ^ 2 / 2 *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((pertRho n i j) ^ 2).re| ≤
      128 / (3 * (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have ht_nonneg : 0 ≤ pertAmp n := pertAmp_nonneg hn1
  have ht_inv_n : pertAmp n ≤ 1 / (n : ℝ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_pos]
    exact (pertAmp_le hn1).trans ((div_le_div_of_nonneg_right hpi2 (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']))
  have hu_bound : ∀ i j : Fin n, ‖(pertAmp n : ℂ) * pertRho n i j‖ ≤ 1 / 2 := fun i j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg]
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
    calc pertAmp n * ‖pertRho n i j‖
        ≤ (1 / (n : ℝ)) * 4 := mul_le_mul ht_inv_n (norm_pertRho_le n i j)
          (norm_nonneg _) (by positivity)
      _ ≤ (1 / 8) * 4 := by gcongr
      _ = 1 / 2 := by norm_num
  have hterm_ne : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      ‖1 + (pertAmp n : ℂ) * pertRho n i j‖ ≠ 0 := fun i j _ ↦ by
    have hsub := norm_sub_norm_le 1 (-((pertAmp n : ℂ) * pertRho n i j))
    simp only [sub_neg_eq_add, norm_neg, norm_one] at hsub
    linarith [hu_bound i j]
  have hlog_eq : Real.log (normalizedDiscProd (pertConfig n)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        Real.log ‖1 + (pertAmp n : ℂ) * pertRho n i j‖ := by
    rw [normalizedDiscProd_pertConfig_eq,
      Real.log_prod fun i _ ↦ Finset.prod_ne_zero_iff.mpr (hterm_ne i)]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_prod (hterm_ne i)
  have hlin0 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ((pertAmp n : ℂ) * pertRho n i j).re = 0 := by
    have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((pertAmp n : ℂ) * pertRho n i j).re) =
        ((pertAmp n : ℂ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, pertRho n i j).re := by
      simp_rw [Finset.mul_sum]; simp [Complex.re_sum]
    rw [h1, sum_pertRho_eq_zero heven, mul_zero, Complex.zero_re]
  have hquad_eq : (pertAmp n) ^ 2 / 2 *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((pertRho n i j) ^ 2).re =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (((pertAmp n : ℂ) * pertRho n i j) ^ 2 / 2).re := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (((pertAmp n : ℂ) * pertRho n i j) ^ 2 / 2) =
        (((pertAmp n) ^ 2 / 2 : ℝ) : ℂ) * (pertRho n i j) ^ 2 by push_cast; ring,
      Complex.re_ofReal_mul]
  let err : Fin n → Fin n → ℝ := fun i j ↦
    Real.log ‖1 + (pertAmp n : ℂ) * pertRho n i j‖ -
      ((pertAmp n : ℂ) * pertRho n i j - ((pertAmp n : ℂ) * pertRho n i j) ^ 2 / 2).re
  have hcomb : Real.log (normalizedDiscProd (pertConfig n)) +
        (pertAmp n) ^ 2 / 2 *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((pertRho n i j) ^ 2).re =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, err i j := by
    rw [hlog_eq, hquad_eq]
    have hinner : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.erase i, err i j =
          (∑ j ∈ Finset.univ.erase i, Real.log ‖1 + (pertAmp n : ℂ) * pertRho n i j‖) -
          (∑ j ∈ Finset.univ.erase i, ((pertAmp n : ℂ) * pertRho n i j).re) +
          (∑ j ∈ Finset.univ.erase i, (((pertAmp n : ℂ) * pertRho n i j) ^ 2 / 2).re) :=
      fun i ↦ by simp only [err, Complex.sub_re, Finset.sum_sub_distrib]; ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, hlin0, sub_zero]
  rw [hcomb]
  have hterm_le : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      |err i j| ≤ 2 / 3 * (4 / (n : ℝ)) ^ 3 := fun i j _ ↦ by
    refine (abs_log_norm_one_add_sub_le (hu_bound i j)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 3) (by positivity))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg]
    exact (mul_le_mul ht_inv_n (norm_pertRho_le n i j) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  calc |∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, err i j|
      ≤ ∑ i : Fin n, |∑ j ∈ Finset.univ.erase i, err i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |err i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j ∈ Finset.univ.erase _i, (2 / 3 * (4 / (n : ℝ)) ^ 3) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hterm_le i j hj
    _ ≤ (n : ℝ) * ((n : ℝ) * (2 / 3 * (4 / (n : ℝ)) ^ 3)) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul]
        have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hpos : 0 ≤ 2 / 3 * (4 / (n : ℝ)) ^ 3 := by positivity
        gcongr
    _ = 128 / (3 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring

/-- Lemma (`lem:logAsym`): along even `n = 2 * m → ∞`,
$\log \overline{\Delta}(z) + \frac{t_n^2}{2} \sum_{i \ne j} \Re(\rho_{ij}^2) \to 0$. -/
theorem tendsto_log_normalizedDiscProd_add_quad :
    Tendsto
      (fun m : ℕ ↦ Real.log (normalizedDiscProd (pertConfig (2 * m))) +
        (pertAmp (2 * m)) ^ 2 / 2 *
          ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, ((pertRho (2 * m) i j) ^ 2).re)
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun m : ℕ ↦ (64 : ℝ) / (3 * (m : ℝ))) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (64 / 3 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).congr fun m ↦ by ring
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hzero (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hbd := abs_log_normalizedDiscProd_add_quad_le (n := 2 * m) ⟨m, by omega⟩ (by omega)
  rw [Real.norm_eq_abs]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hbd.trans_eq (by push_cast; field_simp [hm0]; ring)

/-! ### 4. Continuum Kernel `continuumF`, Constant `JConst`, and Riemann Limit (`lem:Riemann`) -/

/-- The continuum integrand $F(x, y) = \Re(\rho(x, y)^2)$ (set to `0` when `circDist x y = 0`). -/
noncomputable def continuumF (x y : ℝ) : ℝ :=
  if circDist x y = 0 then 0
  else (((((gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) -
      (gPerturb y : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) /
    (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))) ^ 2)).re

theorem continuumF_def (x y : ℝ) :
    continuumF x y =
      if circDist x y = 0 then 0
      else (((((gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) -
          (gPerturb y : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) /
        (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))) ^ 2)).re := by
  rfl

@[simp] theorem continuumF_self (x : ℝ) : continuumF x x = 0 := by simp [continuumF_def]

theorem continuumF_eq_re_sq_continuumRho (x y : ℝ) :
    continuumF x y = ((continuumRho x y) ^ 2).re := by
  rw [continuumF_def, continuumRho_def]; split_ifs <;> simp

theorem re_sq_pertRho_eq_continuumF (n : ℕ) (i j : Fin n) :
    ((pertRho n i j) ^ 2).re = continuumF (pertAngle n i) (pertAngle n j) := by
  rw [pertRho_eq_continuumRho, continuumF_eq_re_sq_continuumRho]

/-- Uniform bound `|continuumF x y| ≤ 16`. -/
theorem abs_continuumF_le (x y : ℝ) : |continuumF x y| ≤ 16 := by
  rw [continuumF_eq_re_sq_continuumRho]
  calc |((continuumRho x y) ^ 2).re|
      ≤ ‖(continuumRho x y) ^ 2‖ := Complex.abs_re_le_norm _
    _ = ‖continuumRho x y‖ ^ 2 := norm_pow _ 2
    _ ≤ 4 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_continuumRho_le x y) 2
    _ = 16 := by norm_num

/-- Continuity of `continuumRho` away from the circular diagonal `{circDist p.1 p.2 > 0}`. -/
theorem continuousOn_continuumRho :
    ContinuousOn (fun p : ℝ × ℝ ↦ continuumRho p.1 p.2)
      {p : ℝ × ℝ | 0 < circDist p.1 p.2} := by
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ continuumRho p.1 p.2)
      (fun p : ℝ × ℝ ↦
        ((gPerturb p.1 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I) -
          (gPerturb p.2 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) /
        (Complex.exp ((p.1 : ℂ) * Complex.I) - Complex.exp ((p.2 : ℂ) * Complex.I)))
      {p : ℝ × ℝ | 0 < circDist p.1 p.2} := fun p hp ↦ by
    dsimp only; rw [continuumRho_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hp))]
  refine ContinuousOn.congr ?_ heq
  have hg : Continuous (fun x : ℝ ↦ (gPerturb x : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_gPerturb
  have he : Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  refine ContinuousOn.div
    (((hg.comp continuous_fst).mul (he.comp continuous_fst)).sub
      ((hg.comp continuous_snd).mul (he.comp continuous_snd))).continuousOn
    ((he.comp continuous_fst).sub (he.comp continuous_snd)).continuousOn fun p hp h0 ↦
    (ne_of_gt hp) ((circDist_eq_zero_iff p.1 p.2).mpr (sub_eq_zero.mp h0))

/-- Continuity of `continuumF` away from the circular diagonal `{circDist p.1 p.2 > 0}`. -/
theorem continuousOn_continuumF :
    ContinuousOn (fun p : ℝ × ℝ ↦ continuumF p.1 p.2)
      {p : ℝ × ℝ | 0 < circDist p.1 p.2} := by
  rw [show (fun p : ℝ × ℝ ↦ continuumF p.1 p.2) =
      fun p : ℝ × ℝ ↦ ((continuumRho p.1 p.2) ^ 2).re from
    funext fun _ ↦ continuumF_eq_re_sq_continuumRho _ _]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_continuumRho.pow 2)

/-- The limiting continuum constant
$J = \frac{1}{4\pi^2} \int_0^{2\pi}\int_0^{2\pi} F(x, y)\,dx\,dy$. -/
noncomputable def JConst : ℝ :=
  (1 / (4 * Real.pi ^ 2)) *
    ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y

theorem JConst_def :
    JConst = (1 / (4 * Real.pi ^ 2)) *
      ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y := by rfl

private noncomputable def cutoffF (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  min 1 (circDist p.1 p.2 / ε) * continuumF p.1 p.2

private theorem continuous_cutoffF {ε : ℝ} (hε : 0 < ε) : Continuous (cutoffF ε) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hpos : 0 < circDist p.1 p.2
  · exact ((continuous_const.min (continuous_circDist.div_const ε)).continuousOn.mul
        continuousOn_continuumF).continuousAt
      ((isOpen_lt continuous_const continuous_circDist).mem_nhds hpos)
  · have hcd0 : circDist p.1 p.2 = 0 :=
      le_antisymm (le_of_not_gt hpos) (circDist_nonneg p.1 p.2)
    rw [ContinuousAt, show cutoffF ε p = 0 by simp [cutoffF, hcd0], Metric.tendsto_nhds_nhds]
    intro δ hδ
    obtain ⟨η, hη, hη_spec⟩ := Metric.continuousAt_iff.mp
      (continuous_circDist.continuousAt (x := p)) (δ * ε / 16) (by positivity)
    refine ⟨η, hη, fun {q} hq ↦ ?_⟩
    have hq_cd : circDist q.1 q.2 < δ * ε / 16 := by
      simpa [hcd0, Real.dist_eq, abs_of_nonneg (circDist_nonneg q.1 q.2)] using hη_spec hq
    have hmin_nn : 0 ≤ min (1 : ℝ) (circDist q.1 q.2 / ε) :=
      le_min zero_le_one (div_nonneg (circDist_nonneg q.1 q.2) hε.le)
    rw [Real.dist_eq, sub_zero, cutoffF, abs_mul, abs_of_nonneg hmin_nn]
    calc min 1 (circDist q.1 q.2 / ε) * |continuumF q.1 q.2|
        ≤ (circDist q.1 q.2 / ε) * 16 := mul_le_mul (min_le_right _ _)
          (abs_continuumF_le q.1 q.2) (abs_nonneg _) (div_nonneg (circDist_nonneg _ _) hε.le)
      _ < ((δ * ε / 16) / ε) * 16 := by gcongr
      _ = δ := by field_simp [hε.ne']

private theorem measurable_continuumF_slice (y : ℝ) :
    Measurable (fun x : ℝ ↦ continuumF x y) := by
  rw [show (fun x : ℝ ↦ continuumF x y) = fun x : ℝ ↦ if circDist x y = 0 then 0 else
      (((((gPerturb x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) -
          (gPerturb y : ℂ) * Complex.exp ((y : ℂ) * Complex.I)) /
        (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I))) ^ 2)).re
    from funext fun x ↦ continuumF_def x y]
  have hcd : Measurable (fun x : ℝ ↦ circDist x y) :=
    (continuous_circDist.comp (continuous_id.prodMk continuous_const)).measurable
  have hg : Measurable (fun x : ℝ ↦ (gPerturb x : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_gPerturb).measurable
  have he : Measurable (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable
  exact Measurable.ite (hcd (MeasurableSet.singleton 0)) measurable_const
    (Complex.continuous_re.measurable.comp
      ((((hg.mul he).sub measurable_const).div (he.sub measurable_const)).pow_const 2))

/-- For every `y`, the slice `x ↦ continuumF x y` is interval integrable on `[0, 2π]`. -/
theorem intervalIntegrable_continuumF (y : ℝ) :
    IntervalIntegrable (fun x ↦ continuumF x y) MeasureTheory.volume 0 (2 * Real.pi) := by
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  refine MeasureTheory.IntegrableOn.of_bound
    (by rw [Set.uIcc_of_le Real.two_pi_pos.le, Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (measurable_continuumF_slice y).aestronglyMeasurable 16 ?_
  filter_upwards with x; rw [Real.norm_eq_abs]; exact abs_continuumF_le x y

private theorem abs_continuumF_sub_cutoffF_le {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |continuumF x y - cutoffF ε (x, y)| ≤ if circDist x y < ε then 16 else 0 := by
  split_ifs with hlt
  · have hmin1 : min (1 : ℝ) (circDist x y / ε) ≤ 1 := min_le_left _ _
    have hmin0 : 0 ≤ min (1 : ℝ) (circDist x y / ε) :=
      le_min zero_le_one (div_nonneg (circDist_nonneg x y) hε.le)
    rw [show continuumF x y - cutoffF ε (x, y) = (1 - min 1 (circDist x y / ε)) * continuumF x y
        by dsimp [cutoffF]; ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hmin1)]
    exact (mul_le_mul (by linarith) (abs_continuumF_le x y) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 16)
  · rw [cutoffF, min_eq_left ((one_le_div hε).mpr (le_of_not_gt hlt)), one_mul, sub_self,
      abs_zero]

private theorem exists_int_mem_three_of_circDist_lt {ε : ℝ} (hε_le : ε ≤ Real.pi)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) (hy : y ∈ Set.Icc 0 (2 * Real.pi))
    (hcd : circDist x y < ε) :
    ∃ k ∈ ({-1, 0, 1} : Finset ℤ), |x - y + (k : ℝ) * (2 * Real.pi)| < ε := by
  obtain ⟨k, hk⟩ := exists_int_circDist_eq x y
  have hk_abs : |x - y + (k : ℝ) * (2 * Real.pi)| < ε := hk ▸ hcd
  have hxy_abs : |x - y| ≤ 2 * Real.pi :=
    abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hk2 : |(k : ℝ)| * (2 * Real.pi) < 3 * Real.pi := by
    have heq : |(k : ℝ) * (2 * Real.pi)| = |(x - y + (k : ℝ) * (2 * Real.pi)) + (-(x - y))| := by
      congr 1; ring
    have h1 := heq ▸ abs_add_le (x - y + (k : ℝ) * (2 * Real.pi)) (-(x - y))
    rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_neg] at h1
    linarith
  have hk_lt : |(k : ℝ)| < 2 := by nlinarith [Real.pi_pos]
  have hk_int : |k| < 2 :=
    Int.cast_lt.mp (by simpa [Int.cast_abs] using hk_lt : ((|k| : ℤ) : ℝ) < (2 : ℤ))
  have ⟨_, _⟩ := abs_lt.mp hk_int
  have hk_mem : k ∈ ({-1, 0, 1} : Finset ℤ) := by
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl <;> simp
  exact ⟨k, hk_mem, hk_abs⟩

private theorem integral_cutoffF_sub_le {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ Real.pi)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (2 * Real.pi)) :
    |(∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y) -
      (∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y))| ≤ 96 * ε := by
  have hint_F := intervalIntegrable_continuumF y
  have hint_cut : IntervalIntegrable (fun x ↦ cutoffF ε (x, y))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((continuous_cutoffF hε).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  let K : Finset ℤ := {-1, 0, 1}
  let seg : ℤ → Set ℝ := fun k ↦
    Set.Icc (y - (k : ℝ) * (2 * Real.pi) - ε) (y - (k : ℝ) * (2 * Real.pi) + ε)
  let g : ℝ → ℝ := fun x ↦ ∑ k ∈ K, (seg k).indicator (fun _ ↦ (16 : ℝ)) x
  have hterm_int : ∀ k : ℤ,
      MeasureTheory.Integrable ((seg k).indicator (fun _ ↦ (16 : ℝ))) MeasureTheory.volume :=
    fun k ↦ (MeasureTheory.integrableOn_const
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    MeasureTheory.integrable_finsetSum K fun k _ ↦ hterm_int k
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦
    Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hpt : ∀ x ∈ Set.Icc 0 (2 * Real.pi), |continuumF x y - cutoffF ε (x, y)| ≤ g x := by
    intro x hx
    refine (abs_continuumF_sub_cutoffF_le hε x y).trans ?_
    split_ifs with hcd_lt
    · obtain ⟨k, hk_mem, hk_abs⟩ := exists_int_mem_three_of_circDist_lt hε_le hx hy hcd_lt
      have h := abs_lt.mp hk_abs
      have hx_in : x ∈ seg k := ⟨by linarith, by linarith⟩
      calc (16 : ℝ) = (seg k).indicator (fun _ ↦ (16 : ℝ)) x := by
            rw [Set.indicator_of_mem hx_in]
        _ ≤ g x := Finset.single_le_sum (f := fun m : ℤ ↦ (seg m).indicator (fun _ ↦ (16 : ℝ)) x)
            (fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x) hk_mem
    · exact hg_nn x
  calc |(∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y) -
          (∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y))|
      = ‖∫ x in (0 : ℝ)..(2 * Real.pi), (continuumF x y - cutoffF ε (x, y))‖ := by
        rw [← intervalIntegral.integral_sub hint_F hint_cut, Real.norm_eq_abs]
    _ ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), ‖continuumF x y - cutoffF ε (x, y)‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
    _ ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hint_F.sub hint_cut).norm hg_int.intervalIntegrable fun x hx ↦ ?_
        rw [Real.norm_eq_abs]; exact hpt x hx
    _ = ∫ x in Set.Ioc 0 (2 * Real.pi), g x := intervalIntegral.integral_of_le Real.two_pi_pos.le
    _ ≤ ∫ x : ℝ, g x := MeasureTheory.setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)
    _ = ∑ k ∈ K, ∫ x : ℝ, (seg k).indicator (fun _ ↦ (16 : ℝ)) x :=
        MeasureTheory.integral_finsetSum K fun k _ ↦ hterm_int k
    _ = 96 * ε := by
        have hterm : ∀ k : ℤ, ∫ x : ℝ, (seg k).indicator (fun _ ↦ (16 : ℝ)) x = 32 * ε :=
          fun k ↦ by
            rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]
            ring
        have hcard : K.card = 3 := by decide
        simp_rw [hterm, Finset.sum_const, hcard]; norm_num; ring

/-- Continuity of `y ↦ ∫ x in 0..(2π), continuumF x y` on `[0, 2π]`. -/
theorem continuousOn_integral_continuumF :
    ContinuousOn (fun y ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y)
      (Set.Icc 0 (2 * Real.pi)) := by
  let F : ℕ → ℝ → ℝ := fun k y ↦
    ∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF (1 / ((k : ℝ) + 1)) (x, y)
  have hcont : ∃ᶠ k in atTop, ContinuousOn (F k) (Set.Icc 0 (2 * Real.pi)) := by
    refine Frequently.of_forall fun k ↦ ?_
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x ↦ cutoffF (1 / ((k : ℝ) + 1)) (x, y))
      ((continuous_cutoffF hk_pos).comp continuous_swap) 0 (2 * Real.pi)).continuousOn
  have hunif : TendstoUniformlyOn F
      (fun y ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y) atTop
      (Set.Icc 0 (2 * Real.pi)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (96 / δ)
    filter_upwards [eventually_ge_atTop N] with k hk y hy
    have hε_le : 1 / ((k : ℝ) + 1) ≤ Real.pi :=
      (div_le_one_of_le₀ (by linarith) (by positivity)).trans (by linarith [Real.two_le_pi])
    have hk_real : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h96 : 96 * (1 / ((k : ℝ) + 1)) < δ := by
      have h1 : 96 / δ < (k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hδ] at h1
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    dsimp only [F]; rw [Real.dist_eq]
    exact (integral_cutoffF_sub_le (by positivity) hε_le hy).trans_lt h96
  exact hunif.continuousOn hcont

theorem intervalIntegrable_integral_continuumF :
    IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  continuousOn_integral_continuumF.intervalIntegrable_of_Icc Real.two_pi_pos.le

private theorem card_bad_pairs_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ Real.pi) :
    ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ ↦
        circDist (2 * Real.pi * (p.1 : ℝ) / n) (2 * Real.pi * (p.2 : ℝ) / n) < ε)).card ≤
      3 * n * (2 * Nat.floor (n * ε / (2 * Real.pi)) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℕ := Nat.floor (n * ε / (2 * Real.pi))
  have hrow : ∀ i ∈ Finset.range n,
      ((Finset.range n).filter (fun j : ℕ ↦
        circDist (2 * Real.pi * (i : ℝ) / n) (2 * Real.pi * (j : ℝ) / n) < ε)).card ≤
      3 * (2 * M + 1) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    let K : Finset ℤ := {-1, 0, 1}
    let B : Finset ℤ := K.biUnion fun k ↦
      Finset.Icc ((i : ℤ) + k * n - M) ((i : ℤ) + k * n + M)
    have hmap : ∀ j ∈ (Finset.range n).filter (fun j : ℕ ↦
          circDist (2 * Real.pi * (i : ℝ) / n) (2 * Real.pi * (j : ℝ) / n) < ε),
        (j : ℤ) ∈ B := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hj_lt, hcd⟩ := hj
      have hi_le : (i : ℝ) ≤ n := Nat.cast_le.mpr hi_lt.le
      have hj_le : (j : ℝ) ≤ n := Nat.cast_le.mpr hj_lt.le
      have hi_mem : 2 * Real.pi * (i : ℝ) / n ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨by positivity, (div_le_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
      have hj_mem : 2 * Real.pi * (j : ℝ) / n ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨by positivity, (div_le_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
      obtain ⟨k, hk_mem, hk_abs⟩ := exists_int_mem_three_of_circDist_lt hε_le hi_mem hj_mem hcd
      have hscaled : |((j : ℤ) - (i + k * n) : ℝ)| < n * ε / (2 * Real.pi) := by
        have hpos : 0 < (n : ℝ) / (2 * Real.pi) := by positivity
        have heq : (n : ℝ) / (2 * Real.pi) *
              |2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (j : ℝ) / n + k * (2 * Real.pi)| =
            |((j : ℤ) - (i + k * n) : ℝ)| := by
          rw [← abs_of_pos hpos, ← abs_mul,
            show (n : ℝ) / (2 * Real.pi) *
              (2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (j : ℝ) / n + k * (2 * Real.pi)) =
              -(((j : ℤ) - (i + k * n) : ℝ)) by
                push_cast; field_simp [hn_pos.ne', Real.pi_ne_zero]; ring,
            abs_neg]
        exact (heq ▸ mul_lt_mul_of_pos_left hk_abs hpos).trans_eq (by ring)
      have hj_diff : |(j : ℤ) - (i + k * n)| ≤ M := by
        have h2 : |((j : ℤ) - (i + k * n) : ℝ)| < (M : ℝ) + 1 :=
          hscaled.trans (Nat.lt_floor_add_one _)
        have h3 : |((j : ℤ) - (i + k * n))| < (M : ℤ) + 1 :=
          Int.cast_lt.mp (by simpa [Int.cast_abs] using h2 :
            ((|(j : ℤ) - (i + k * n)| : ℤ) : ℝ) < ((M : ℤ) + 1 : ℤ))
        omega
      obtain ⟨hlo, hhi⟩ := abs_le.mp hj_diff
      exact Finset.mem_biUnion.mpr ⟨k, hk_mem, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hB_le : B.card ≤ 3 * (2 * M + 1) := by
      have hK : K.card = 3 := by decide
      calc B.card
          ≤ ∑ k ∈ K, (Finset.Icc ((i : ℤ) + k * n - M) ((i : ℤ) + k * n + M)).card :=
            Finset.card_biUnion_le
        _ = ∑ _k ∈ K, (2 * M + 1) := Finset.sum_congr rfl fun k _ ↦ by rw [Int.card_Icc]; omega
        _ = 3 * (2 * M + 1) := by rw [Finset.sum_const, hK, smul_eq_mul]
    exact (Finset.card_le_card_of_injOn Int.ofNat hmap
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)).trans hB_le
  have hsub : (Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ ↦
        circDist (2 * Real.pi * (p.1 : ℝ) / n) (2 * Real.pi * (p.2 : ℝ) / n) < ε) ⊆
      ((Finset.range n).sigma (fun i ↦ (Finset.range n).filter (fun j : ℕ ↦
        circDist (2 * Real.pi * (i : ℝ) / n) (2 * Real.pi * (j : ℝ) / n) < ε))).map
        ⟨fun x : Σ _ : ℕ, ℕ ↦ (x.1, x.2), fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h ↦ by cases h; rfl⟩ := by
    intro ⟨i, j⟩ hp; rw [Finset.mem_filter, Finset.mem_product] at hp; rw [Finset.mem_map]
    exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_filter.mpr ⟨hp.1.2, hp.2⟩⟩, rfl⟩
  calc ((Finset.range n ×ˢ Finset.range n).filter _).card
      ≤ _ := Finset.card_le_card hsub
    _ = ∑ i ∈ Finset.range n, ((Finset.range n).filter _).card := by
        rw [Finset.card_map, Finset.card_sigma]
    _ ≤ ∑ _i ∈ Finset.range n, (3 * (2 * M + 1)) := Finset.sum_le_sum hrow
    _ = 3 * n * (2 * M + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- Lemma (`lem:Riemann`): convergence of the normalized quadratic sum
$\frac{1}{n^2} \sum_{i \ne j} \Re(\rho_{ij}^2) \to J$. -/
theorem tendsto_quad_sum_pertRho :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2 *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((pertRho n i j) ^ 2).re)
      atTop (𝓝 JConst) := by
  have hsum_eq : ∀ n : ℕ,
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((pertRho n i j) ^ 2).re =
        (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
          continuumF (2 * Real.pi * (i : ℝ) / n) (2 * Real.pi * (j : ℝ) / n) := by
    intro n; congr 1
    have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((pertRho n i j) ^ 2).re) =
        ∑ i : Fin n, ∑ j : Fin n, continuumF (pertAngle n i) (pertAngle n j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hadd := Finset.sum_erase_add Finset.univ
        (fun j : Fin n ↦ continuumF (pertAngle n i) (pertAngle n j)) (Finset.mem_univ i)
      rw [continuumF_self, add_zero] at hadd
      rw [← hadd]; exact Finset.sum_congr rfl fun j _ ↦ re_sq_pertRho_eq_continuumF n i j
    rw [h1, Finset.sum_comm]; simp_rw [← Fin.sum_univ_eq_sum_range]; rfl
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min Real.pi (δ * Real.pi / 192)
  have hε_pos : 0 < ε := lt_min Real.pi_pos (by positivity)
  have hε_le_pi : ε ≤ Real.pi := min_le_left _ _
  have hε_le_delta : ε ≤ δ * Real.pi / 192 := min_le_right _ _
  have hriem := (ProbabilityTheory.tendsto_riemannSum_rect_of_shift
    (a := 0) (b := 2 * Real.pi) (c := 0) (d := 2 * Real.pi) (θ₁ := 0) (θ₂ := 0)
    Real.two_pi_pos.le Real.two_pi_pos.le ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    (continuous_cutoffF hε_pos).continuousOn).comp (Filter.tendsto_id.prodMk Filter.tendsto_id)
  have hriem_scaled := (tendsto_const_nhds (x := 1 / (4 * Real.pi ^ 2))).mul hriem
  rw [Metric.tendsto_atTop] at hriem_scaled
  obtain ⟨N₁, hN₁⟩ := hriem_scaled (δ / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (576 / δ)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let ang : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / n
  have hriem_n : |((n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
        cutoffF ε (ang i, ang j)) -
      (1 / (4 * Real.pi ^ 2)) *
        ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi),
          cutoffF ε (x, y)| < δ / 3 := by
    have hpi4 : 1 / (4 * Real.pi ^ 2) * ((2 * Real.pi - 0) / (n : ℝ) *
        ((2 * Real.pi - 0) / (n : ℝ))) = (n : ℝ)⁻¹ ^ 2 := by
      field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
    have heq_sum : (1 / (4 * Real.pi ^ 2)) *
          ((2 * Real.pi - 0) / (n : ℝ) * ((2 * Real.pi - 0) / (n : ℝ)) *
            ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
              cutoffF ε (0 + ((i : ℝ) + 0) * ((2 * Real.pi - 0) / (n : ℝ)),
                0 + ((j : ℝ) + 0) * ((2 * Real.pi - 0) / (n : ℝ)))) =
        (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, cutoffF ε (ang i, ang j) := by
      simp_rw [show ∀ k : ℕ, 0 + ((k : ℝ) + 0) * ((2 * Real.pi - 0) / (n : ℝ)) = ang k
        from fun k ↦ by dsimp [ang]; ring]
      rw [← mul_assoc, hpi4]
    simpa only [Real.dist_eq, Function.comp_apply, id_eq, heq_sum] using hN₁ n hnN1
  have hint_diff : |((1 / (4 * Real.pi ^ 2)) *
        ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y)) -
      JConst| ≤ δ / 4 := by
    rw [JConst_def, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hint1 : IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x ↦ cutoffF ε (x, y))
        ((continuous_cutoffF hε_pos).comp continuous_swap) 0 (2 * Real.pi)).intervalIntegrable _ _
    have hint2 := intervalIntegrable_integral_continuumF
    have hy_bd : |(∫ y in (0 : ℝ)..(2 * Real.pi),
          ∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y)) -
        (∫ y in (0 : ℝ)..(2 * Real.pi),
          ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y)| ≤ 2 * Real.pi * (96 * ε) := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        (f := fun y ↦ (∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y)) -
          ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y) Real.two_pi_pos.le
      simp only [Real.norm_eq_abs] at hnorm
      calc |∫ y in (0 : ℝ)..(2 * Real.pi),
              ((∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y)) -
                ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y)|
          ≤ ∫ y in (0 : ℝ)..(2 * Real.pi),
              |(∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y)) -
                ∫ x in (0 : ℝ)..(2 * Real.pi), continuumF x y| := hnorm
        _ ≤ ∫ _y in (0 : ℝ)..(2 * Real.pi), (96 * ε) := by
            refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
              (hint1.sub hint2).abs intervalIntegrable_const fun y hy ↦ ?_
            rw [abs_sub_comm]; exact integral_cutoffF_sub_le hε_pos hε_le_pi hy
        _ = 2 * Real.pi * (96 * ε) := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc (1 / (4 * Real.pi ^ 2)) * _ ≤ (1 / (4 * Real.pi ^ 2)) * (2 * Real.pi * (96 * ε)) := by
          gcongr
      _ = 48 * ε / Real.pi := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ 48 * (δ * Real.pi / 192) / Real.pi := by gcongr
      _ = δ / 4 := by field_simp [Real.pi_ne_zero]; norm_num
  have hsum_diff : |((n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
          continuumF (ang i) (ang j)) -
        ((n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
          cutoffF ε (ang i, ang j))| < δ / 3 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    let bad := (Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ ↦ circDist (ang p.1) (ang p.2) < ε)
    rw [(Finset.sum_product_right' _ _ _).symm]
    have hfilt_sum : |∑ p ∈ Finset.range n ×ˢ Finset.range n,
          (continuumF (ang p.1) (ang p.2) - cutoffF ε (ang p.1, ang p.2))| ≤
        ∑ _p ∈ bad, (16 : ℝ) := by
      calc |∑ p ∈ Finset.range n ×ˢ Finset.range n,
              (continuumF (ang p.1) (ang p.2) - cutoffF ε (ang p.1, ang p.2))|
          ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n,
              |continuumF (ang p.1) (ang p.2) - cutoffF ε (ang p.1, ang p.2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n,
              if circDist (ang p.1) (ang p.2) < ε then (16 : ℝ) else 0 :=
            Finset.sum_le_sum fun p _ ↦ abs_continuumF_sub_cutoffF_le hε_pos _ _
        _ = ∑ _p ∈ bad, (16 : ℝ) := by rw [← Finset.sum_filter]
    have hcard_real : (bad.card : ℝ) ≤
        3 * (n : ℝ) * (2 * ((n : ℝ) * ε / (2 * Real.pi)) + 1) := by
      have h1 : (bad.card : ℝ) ≤
          ((3 * n * (2 * Nat.floor ((n : ℝ) * ε / (2 * Real.pi)) + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_bad_pairs_le hn1 hε_pos hε_le_pi)
      have hfl := Nat.floor_le (show 0 ≤ (n : ℝ) * ε / (2 * Real.pi) by positivity)
      push_cast at h1; nlinarith
    have hbad_bound : (n : ℝ)⁻¹ ^ 2 * (bad.card : ℝ) * 16 < δ / 3 := by
      have hfl_simp : (n : ℝ)⁻¹ ^ 2 *
            (3 * (n : ℝ) * (2 * ((n : ℝ) * ε / (2 * Real.pi)) + 1)) * 16 =
          48 * ε / Real.pi + 48 / (n : ℝ) := by field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
      have h1 : 48 * ε / Real.pi ≤ δ / 4 := by
        calc 48 * ε / Real.pi ≤ 48 * (δ * Real.pi / 192) / Real.pi := by gcongr
          _ = δ / 4 := by field_simp [Real.pi_ne_zero]; norm_num
      have h2 : 48 / (n : ℝ) < δ / 12 := by
        have h576 : 576 / δ < n := hN₂.trans_le (Nat.cast_le.mpr hnN2)
        rw [div_lt_iff₀ hδ] at h576
        rw [div_lt_div_iff₀ hn_pos (by norm_num)]; nlinarith
      calc (n : ℝ)⁻¹ ^ 2 * (bad.card : ℝ) * 16
          ≤ (n : ℝ)⁻¹ ^ 2 * (3 * (n : ℝ) * (2 * ((n : ℝ) * ε / (2 * Real.pi)) + 1)) * 16 := by
            gcongr
        _ = 48 * ε / Real.pi + 48 / (n : ℝ) := hfl_simp
        _ < δ / 4 + δ / 12 := add_lt_add_of_le_of_lt h1 h2
        _ = δ / 3 := by ring
    calc (n : ℝ)⁻¹ ^ 2 * |∑ p ∈ Finset.range n ×ˢ Finset.range n, _|
        ≤ (n : ℝ)⁻¹ ^ 2 * (∑ _p ∈ bad, (16 : ℝ)) := by gcongr
      _ = (n : ℝ)⁻¹ ^ 2 * (bad.card : ℝ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < δ / 3 := hbad_bound
  rw [Real.dist_eq, hsum_eq n]
  have htri1 := abs_sub_le
    ((n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, continuumF (ang i) (ang j))
    ((n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, cutoffF ε (ang i, ang j))
    JConst
  have htri2 := abs_sub_le
    ((n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, cutoffF ε (ang i, ang j))
    ((1 / (4 * Real.pi ^ 2)) *
      ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), cutoffF ε (x, y))
    JConst
  linarith

/-- Corollary of `lem:logAsym` and `lem:Riemann`:
$\log \overline{\Delta}(z^{(2m)}) \to -\frac{\pi^4}{288} J$. -/
theorem tendsto_log_normalizedDiscProd_pertConfig :
    Tendsto (fun m : ℕ ↦ Real.log (normalizedDiscProd (pertConfig (2 * m))))
      atTop (𝓝 (-(Real.pi ^ 4 / 288) * JConst)) := by
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hprod : Tendsto (fun m : ℕ ↦
        (pertAmp (2 * m)) ^ 2 / 2 *
          ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, ((pertRho (2 * m) i j) ^ 2).re)
      atTop (𝓝 ((Real.pi ^ 4 / 288) * JConst)) := by
    have hmul := (((tendsto_natCast_mul_pertAmp.comp h2m).pow 2).div_const 2).mul
      (tendsto_quad_sum_pertRho.comp h2m)
    rw [show (Real.pi ^ 2 / 12) ^ 2 / 2 * JConst = (Real.pi ^ 4 / 288) * JConst by ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, inv_pow]; field_simp [hm0]
  have hdiff := tendsto_log_normalizedDiscProd_add_quad.sub hprod
  rw [zero_sub, show -((Real.pi ^ 4 / 288) * JConst) = -(Real.pi ^ 4 / 288) * JConst by ring]
    at hdiff
  exact hdiff.congr (fun m ↦ by simp)

/-- Corollary of `lem:logAsym` and `lem:Riemann`:
$\overline{\Delta}(z^{(2m)}) \to \exp\left(-\frac{\pi^4}{288} J\right)$. -/
theorem tendsto_normalizedDiscProd_pertConfig_of_JConst :
    Tendsto (fun m : ℕ ↦ normalizedDiscProd (pertConfig (2 * m)))
      atTop (𝓝 (Real.exp (-(Real.pi ^ 4 / 288) * JConst))) := by
  have hexp := (Real.continuous_exp.tendsto _).comp tendsto_log_normalizedDiscProd_pertConfig
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with m hm
  have ht_nonneg : 0 ≤ pertAmp (2 * m) := pertAmp_nonneg (by omega)
  have h4t_le : 4 * pertAmp (2 * m) ≤ 1 / 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_pos]
    have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have ht_le : pertAmp (2 * m) ≤ Real.pi ^ 2 / (12 * (2 * m)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using pertAmp_le (n := 2 * m) (by omega)
    calc 4 * pertAmp (2 * m) ≤ 4 * (Real.pi ^ 2 / (12 * (2 * m))) := by linarith
      _ ≤ 4 * (12 / (12 * (2 * 4))) := by gcongr
      _ = 1 / 2 := by norm_num
  have hpos : 0 < normalizedDiscProd (pertConfig (2 * m)) := by
    rw [normalizedDiscProd_pertConfig_eq]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
    have hsub := norm_sub_norm_le 1 (-((pertAmp (2 * m) : ℂ) * pertRho (2 * m) i j))
    simp only [sub_neg_eq_add, norm_neg, norm_one] at hsub
    have hu : ‖(pertAmp (2 * m) : ℂ) * pertRho (2 * m) i j‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg]
      exact (mul_le_mul_of_nonneg_left (norm_pertRho_le _ _ _) ht_nonneg).trans (by linarith)
    linarith
  exact Real.exp_log hpos

end Papers.arxiv_2603_07088
