module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmed Abbas Jaber Al-Furaiji, Ghorbanali Haghighatdoost, and Mustafa Bazghandi,
"Lie symmetry analysis of a (2+1)-dimensional flux-limited Keller--Segel system",
arXiv:2606.25113 (2026-06-23), https://arxiv.org/abs/2606.25113.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2606_25113.System
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Travelling-Wave Reduction, First Integral, and Exact Solutions for `\chi = 0`

This module formalizes Section 5.4 ( and ) of
`arXiv:2606.25113` (2026-06-23) for `y`-independent travelling waves `(U(x - ct), V(x - ct))`
of the (2+1)-dimensional flux-limited Keller--Segel (FLKS) system `\eqref{eq:FLKS}`, including the
equivalence with the 1D travelling-wave ODE system `(27)`, its first integral, and the repaired
exact solution family at `\chi = 0` with parameter uniqueness and asymptotic decay criteria.

## Main declarations

* Travelling-wave reduction and first integral:
  * `Papers.arxiv_2606_25113.isFLKSSolutionOn_tw_iff`,
    `Papers.arxiv_2606_25113.tw1d_firstIntegral`.
* Exact travelling waves at `\chi = 0` (Theorem 2, repaired):
  * `Papers.arxiv_2606_25113.twCharRoot1`, `Papers.arxiv_2606_25113.twCharRoot2`,
    `Papers.arxiv_2606_25113.twChi0U`, `Papers.arxiv_2606_25113.twChi0V`,
    `Papers.arxiv_2606_25113.twChi0_solves_ode`,
    `Papers.arxiv_2606_25113.twChi0_isFLKSSolutionOn`,
    `Papers.arxiv_2606_25113.twChi0_isFLKSSolutionOn_flksDomain`,
    `Papers.arxiv_2606_25113.twChi0_generalSolution_iff`,
    `Papers.arxiv_2606_25113.twChi0_isFLKSSolutionOn_iff`,
    `Papers.arxiv_2606_25113.twChi0_generalSolution_zero_iff`,
    `Papers.arxiv_2606_25113.twChi0_params_unique`,
    `Papers.arxiv_2606_25113.twChi0_generalSolution_existsUnique`,
    `Papers.arxiv_2606_25113.twChi0_tendsto_atTop_iff`,
    `Papers.arxiv_2606_25113.twChi0_tendsto_zero_atTop_iff`,
    `Papers.arxiv_2606_25113.twChi0_nontrivial_witness`.

## Source correspondence

* Section 4.4.1 / Section 5.4, eq. (27) (, lines 559--570, 830--857, 902--906):
  `isFLKSSolutionOn_tw_iff`, `tw1d_firstIntegral`.
* Section 5.4.1, Theorem 2 (, lines 862--896):
  `twCharRoot1`, `twCharRoot2`, `twChi0U`, `twChi0V`, `twChi0_solves_ode`,
  `twChi0_isFLKSSolutionOn`, `twChi0_generalSolution_iff`, `twChi0_isFLKSSolutionOn_iff`,
  `twChi0_generalSolution_zero_iff`, `twChi0_params_unique`,
  `twChi0_generalSolution_existsUnique`, `twChi0_tendsto_atTop_iff`,
  `twChi0_tendsto_zero_atTop_iff`, `twChi0_nontrivial_witness`.

## Formalization Notes

* Section 5.4.1, Theorem 2 (, lines 876, 890--891): the particular-solution
  coefficient of $e^{-c\xi}$ in $V(\xi)$ is printed as $A_1 / (c^2 + c + 1)$, which fails to
  solve $V'' + c V' - V = -U$ whenever $A_1 \neq 0$ and $c \notin \{0, -1\}$ because substituting
  $e^{-c\xi}$ into $V'' + c V' - V$ yields $((-c)^2 + c(-c) - 1)e^{-c\xi} = -e^{-c\xi}$ rather
  than $-(c^2 + c + 1)e^{-c\xi}$. Replacing $A_1 / (c^2 + c + 1)$ by $A_1$ (corresponding to
  $V_p = U$) yields a genuine exact solution family for all $c, A_0, A_1, B_1, B_2 \in \mathbb{R}$
  (`twChi0_isFLKSSolutionOn`, `twChi0_generalSolution_iff`). Also line 876 writes $A_0 = A_1 / c$
  from $U' + c U = A_1$, conflating the first-integral constant $A$ (where $A_0 = A / c$) with
  the homogeneous amplitude $A_1$.
-/

@[expose] public section

namespace Papers.arxiv_2606_25113

open Filter Set
open scoped ContDiff Topology

/-! ### Travelling-wave reduction and first integral (eq. (27)) -/

/-- Derivative of the 1D chemotactic flux `U' - χ U V' / √(1 + V'²)`. -/
theorem hasDerivAt_flux1D {χ : ℝ} {U V : ℝ → ℝ} {ξ : ℝ}
    (hU : DifferentiableAt ℝ U ξ) (hdU : DifferentiableAt ℝ (deriv U) ξ)
    (hdV : DifferentiableAt ℝ (deriv V) ξ) :
    let Q := Real.sqrt (1 + deriv V ξ ^ 2)
    HasDerivAt (fun s ↦ deriv U s - χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2))
      (deriv (deriv U) ξ - χ * (deriv U ξ * deriv V ξ / Q +
        U ξ * deriv (deriv V) ξ / Q ^ 3)) ξ := by
  have hpos : 0 < 1 + deriv V ξ ^ 2 := by positivity
  have hQne : Real.sqrt (1 + deriv V ξ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq_has : HasDerivAt (fun s ↦ 1 + deriv V s ^ 2)
      (2 * deriv V ξ * deriv (deriv V) ξ) ξ := by
    have h1 := (hasDerivAt_const ξ (1 : ℝ)).fun_add (hdV.hasDerivAt.pow 2)
    simpa [mul_comm, mul_assoc] using h1
  have hQ_has : HasDerivAt (fun s ↦ Real.sqrt (1 + deriv V s ^ 2))
      ((2 * deriv V ξ * deriv (deriv V) ξ) / (2 * Real.sqrt (1 + deriv V ξ ^ 2))) ξ :=
    hsq_has.sqrt hpos.ne'
  have hnum_has : HasDerivAt (fun s ↦ χ * U s * deriv V s)
      (χ * deriv U ξ * deriv V ξ + χ * U ξ * deriv (deriv V) ξ) ξ := by
    simpa [mul_assoc] using (hU.hasDerivAt.const_mul χ).fun_mul hdV.hasDerivAt
  have hfull := hdU.hasDerivAt.fun_sub (hnum_has.fun_div hQ_has hQne)
  refine hfull.congr_deriv ?_
  have hQsq : Real.sqrt (1 + deriv V ξ ^ 2) ^ 2 = 1 + deriv V ξ ^ 2 :=
    Real.sq_sqrt hpos.le
  field_simp [hQne]
  rw [show Real.sqrt (1 + deriv V ξ ^ 2) ^ 3 =
      Real.sqrt (1 + deriv V ξ ^ 2) ^ 2 * Real.sqrt (1 + deriv V ξ ^ 2) by ring, hQsq]
  ring

private lemma partialX_tw {f : ℝ → ℝ} (c x y t : ℝ) (hf : DifferentiableAt ℝ f (x - c * t)) :
    partialX (fun pt ↦ f (pt.1 0 - c * pt.2)) (vec2 x y, t) = deriv f (x - c * t) := by
  rw [partialX_vec2]
  simp only [vec2_zero_apply]
  have hderiv := (hf.hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))).deriv
  exact hderiv.trans (mul_one _)

private lemma partialY_tw {f : ℝ → ℝ} (c x y t : ℝ) :
    partialY (fun pt ↦ f (pt.1 0 - c * pt.2)) (vec2 x y, t) = 0 := by
  simp [partialY_vec2]

private lemma partialT_tw {f : ℝ → ℝ} (c x y t : ℝ) (hf : DifferentiableAt ℝ f (x - c * t)) :
    partialT (fun pt ↦ f (pt.1 0 - c * pt.2)) (vec2 x y, t) = -c * deriv f (x - c * t) := by
  rw [partialT_vec2]
  simp only [vec2_zero_apply]
  have harg : HasDerivAt (fun s ↦ x - c * s) (-c) t :=
    ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  exact ((hf.hasDerivAt.comp t harg).deriv).trans (mul_comm _ _)

/-- Equivalence between a `C²` travelling wave `(U(x - ct), V(x - ct))` solving the full
(2+1)-dimensional FLKS PDE on `ℝ² × ℝ` and the 1D travelling-wave ODE system. -/
theorem isFLKSSolutionOn_tw_iff (χ c : ℝ) (U V : ℝ → ℝ) :
    IsFLKSSolutionOn χ (fun pt ↦ U (pt.1 0 - c * pt.2))
      (fun pt ↦ V (pt.1 0 - c * pt.2)) univ ↔
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      ∀ ξ : ℝ,
        -c * deriv U ξ = deriv (fun s ↦ deriv U s -
          χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) ξ ∧
        -c * deriv V ξ = deriv (deriv V) ξ + U ξ - V ξ := by
  have hproj : ContDiff ℝ 2 (fun pt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ pt.1 0 - c * pt.2) := by
    have hp : (fun pt : EuclideanSpace ℝ (Fin 2) × ℝ ↦ pt.1 0 - c * pt.2) =
        fun pt ↦ (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) pt.1 -
          c * pt.2 :=
      rfl
    rw [hp]
    exact ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_fst).sub
      (contDiff_const.mul contDiff_snd)
  have hslice : ContDiff ℝ 2 (fun ξ : ℝ ↦ (vec2 ξ 0, (0 : ℝ))) := by
    have hs : (fun ξ : ℝ ↦ (vec2 ξ 0, (0 : ℝ))) = fun ξ ↦ (ξ • vec2 1 0, (0 : ℝ)) := by
      ext ξ i
      · fin_cases i <;> simp
      · rfl
    rw [hs]
    exact (contDiff_id.smul contDiff_const).prodMk contDiff_const
  constructor
  · intro hsol
    rw [isFLKSSolutionOn_iff_coords isOpen_univ] at hsol
    have hU : ContDiff ℝ 2 U := by
      rw [← contDiffOn_univ]
      exact (hsol.1.comp hslice.contDiffOn (mapsTo_univ _ _)).congr fun ξ _ ↦ by simp
    have hV : ContDiff ℝ 2 V := by
      rw [← contDiffOn_univ]
      exact (hsol.2.1.comp hslice.contDiffOn (mapsTo_univ _ _)).congr fun ξ _ ↦ by simp
    refine ⟨hU, hV, fun ξ ↦ ?_⟩
    have hc := hsol.2.2 ξ 0 0 (mem_univ _)
    have hU_diff : Differentiable ℝ U := hU.differentiable (by norm_num)
    have hV_diff : Differentiable ℝ V := hV.differentiable (by norm_num)
    have hdU_diff : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
    have hdV_diff : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
    have hux : ∀ s, partialX (fun pt ↦ U (pt.1 0 - c * pt.2)) (vec2 s 0, 0) = deriv U s :=
      fun s ↦ by simp [partialX_tw c s 0 0 (by simpa using hU_diff s)]
    have hvx : ∀ s, partialX (fun pt ↦ V (pt.1 0 - c * pt.2)) (vec2 s 0, 0) = deriv V s :=
      fun s ↦ by simp [partialX_tw c s 0 0 (by simpa using hV_diff s)]
    have huy : ∀ s, partialY (fun pt ↦ U (pt.1 0 - c * pt.2)) (vec2 s 0, 0) = 0 :=
      fun s ↦ partialY_tw c s 0 0
    have hvy : ∀ s, partialY (fun pt ↦ V (pt.1 0 - c * pt.2)) (vec2 s 0, 0) = 0 :=
      fun s ↦ partialY_tw c s 0 0
    have huxx : partialX (partialX (fun pt ↦ U (pt.1 0 - c * pt.2))) (vec2 ξ 0, 0) =
        deriv (deriv U) ξ := by
      rw [partialX_vec2]
      simp only [hux]
    have hvxx : partialX (partialX (fun pt ↦ V (pt.1 0 - c * pt.2))) (vec2 ξ 0, 0) =
        deriv (deriv V) ξ := by
      rw [partialX_vec2]
      simp only [hvx]
    have huyy : partialY (partialY (fun pt ↦ U (pt.1 0 - c * pt.2))) (vec2 ξ 0, 0) = 0 := by
      rw [partialY_vec2]
      simp
    have hvyy : partialY (partialY (fun pt ↦ V (pt.1 0 - c * pt.2))) (vec2 ξ 0, 0) = 0 := by
      rw [partialY_vec2]
      simp
    have hvxy : partialX (partialY (fun pt ↦ V (pt.1 0 - c * pt.2))) (vec2 ξ 0, 0) = 0 := by
      rw [partialX_vec2]
      simp
    have hut := partialT_tw c ξ 0 0 (by simpa using hU_diff ξ)
    have hvt := partialT_tw c ξ 0 0 (by simpa using hV_diff ξ)
    dsimp only at hc
    rw [hut, hvt, hux ξ, huy ξ, hvx ξ, hvy ξ, huxx, huyy, hvxx, hvxy, hvyy] at hc
    simp only [vec2_zero_apply, sub_zero, mul_zero, add_zero, zero_pow two_ne_zero, one_mul] at hc
    have hflux_d := (hasDerivAt_flux1D (χ := χ) (hU_diff ξ) (hdU_diff ξ) (hdV_diff ξ)).deriv
    rw [hflux_d]
    exact hc
  · rintro ⟨hU, hV, hode⟩
    rw [isFLKSSolutionOn_iff_coords isOpen_univ]
    have hu_cd : ContDiffOn ℝ 2 (fun pt : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        U (pt.1 0 - c * pt.2)) univ := (hU.comp hproj).contDiffOn
    have hv_cd : ContDiffOn ℝ 2 (fun pt : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        V (pt.1 0 - c * pt.2)) univ := (hV.comp hproj).contDiffOn
    refine ⟨hu_cd, hv_cd, fun x y t _ ↦ ?_⟩
    have hU_diff : Differentiable ℝ U := hU.differentiable (by norm_num)
    have hV_diff : Differentiable ℝ V := hV.differentiable (by norm_num)
    have hdU_diff : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
    have hdV_diff : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
    have hux : ∀ s, partialX (fun pt ↦ U (pt.1 0 - c * pt.2)) (vec2 s y, t) =
        deriv U (s - c * t) := fun s ↦ partialX_tw c s y t (hU_diff _)
    have hvx : ∀ s, partialX (fun pt ↦ V (pt.1 0 - c * pt.2)) (vec2 s y, t) =
        deriv V (s - c * t) := fun s ↦ partialX_tw c s y t (hV_diff _)
    have huxx : partialX (partialX (fun pt ↦ U (pt.1 0 - c * pt.2))) (vec2 x y, t) =
        deriv (deriv U) (x - c * t) := by
      rw [partialX_vec2]
      have heq : (fun s ↦ partialX (fun pt ↦ U (pt.1 0 - c * pt.2)) (vec2 s y, t)) =
          fun s ↦ deriv U (s - c * t) := funext hux
      rw [heq]
      simpa [sub_eq_add_neg] using deriv_comp_add_const (deriv U) (-(c * t)) x
    have hvxx : partialX (partialX (fun pt ↦ V (pt.1 0 - c * pt.2))) (vec2 x y, t) =
        deriv (deriv V) (x - c * t) := by
      rw [partialX_vec2]
      have heq : (fun s ↦ partialX (fun pt ↦ V (pt.1 0 - c * pt.2)) (vec2 s y, t)) =
          fun s ↦ deriv V (s - c * t) := funext hvx
      rw [heq]
      simpa [sub_eq_add_neg] using deriv_comp_add_const (deriv V) (-(c * t)) x
    have huyy : partialY (partialY (fun pt ↦ U (pt.1 0 - c * pt.2))) (vec2 x y, t) = 0 := by
      rw [partialY_vec2]
      simp
    have hvyy : partialY (partialY (fun pt ↦ V (pt.1 0 - c * pt.2))) (vec2 x y, t) = 0 := by
      rw [partialY_vec2]
      simp
    have hvxy : partialX (partialY (fun pt ↦ V (pt.1 0 - c * pt.2))) (vec2 x y, t) = 0 := by
      rw [partialX_vec2]
      simp
    have hflux_d := (hasDerivAt_flux1D (χ := χ) (hU_diff (x - c * t))
      (hdU_diff (x - c * t)) (hdV_diff (x - c * t))).deriv
    have ho := hode (x - c * t)
    dsimp only
    rw [partialT_tw c x y t (hU_diff _), partialT_tw c x y t (hV_diff _),
      hux x, partialY_tw, hvx x, partialY_tw, huxx, huyy, hvxx, hvxy, hvyy]
    simp only [vec2_zero_apply, mul_zero, add_zero, zero_pow two_ne_zero, one_mul]
    rw [ho.1, ho.2, hflux_d]
    exact ⟨by ring, by ring⟩

/-- **First integral of eq. (27).** Every `C²` solution of the first 1D travelling-wave ODE
`-c U' = (U' - χ U V' / √(1 + V'²))'` on `ℝ` satisfies
`U' - χ U V' / √(1 + V'²) + c U = A` for a constant `A : ℝ`. -/
theorem tw1d_firstIntegral {χ c : ℝ} {U V : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hode : ∀ ξ : ℝ, -c * deriv U ξ = deriv (fun s ↦ deriv U s -
      χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) ξ) :
    ∃ A : ℝ, ∀ ξ : ℝ,
      deriv U ξ - χ * U ξ * deriv V ξ / Real.sqrt (1 + deriv V ξ ^ 2) + c * U ξ = A := by
  let F : ℝ → ℝ := fun ξ ↦
    deriv U ξ - χ * U ξ * deriv V ξ / Real.sqrt (1 + deriv V ξ ^ 2) + c * U ξ
  have hU_diff : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hdU_diff : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
  have hdV_diff : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
  have hF_diff : Differentiable ℝ F := fun ξ ↦
    (hasDerivAt_flux1D (χ := χ) (hU_diff ξ) (hdU_diff ξ) (hdV_diff ξ)).differentiableAt.add
      ((hU_diff ξ).const_mul c)
  have hF_deriv : ∀ ξ, deriv F ξ = 0 := by
    intro ξ
    have hfl := (hasDerivAt_flux1D (χ := χ) (hU_diff ξ) (hdU_diff ξ) (hdV_diff ξ)).differentiableAt
    have hcU : DifferentiableAt ℝ (fun s ↦ c * U s) ξ := (hU_diff ξ).const_mul c
    change deriv ((fun s ↦ deriv U s - χ * U s * deriv V s / Real.sqrt (1 + deriv V s ^ 2)) +
      (fun s ↦ c * U s)) ξ = 0
    rw [deriv_add hfl hcU, deriv_const_mul c (hU_diff ξ), ← hode ξ]
    ring
  refine ⟨F 0, fun ξ ↦ is_const_of_deriv_eq_zero hF_diff hF_deriv ξ 0⟩

/-! ### Exact travelling waves for `χ = 0` (Theorem 2, repaired) -/

/-- Larger characteristic root `λ₁ = (-c + √(c² + 4)) / 2` of `r² + c r - 1 = 0`. -/
noncomputable def twCharRoot1 (c : ℝ) : ℝ :=
  (-c + Real.sqrt (c ^ 2 + 4)) / 2

/-- Smaller characteristic root `λ₂ = (-c - √(c² + 4)) / 2` of `r² + c r - 1 = 0`. -/
noncomputable def twCharRoot2 (c : ℝ) : ℝ :=
  (-c - Real.sqrt (c ^ 2 + 4)) / 2

theorem twCharRoot1_def (c : ℝ) : twCharRoot1 c = (-c + Real.sqrt (c ^ 2 + 4)) / 2 := rfl

theorem twCharRoot2_def (c : ℝ) : twCharRoot2 c = (-c - Real.sqrt (c ^ 2 + 4)) / 2 := rfl

@[simp]
theorem twCharRoot1_zero : twCharRoot1 0 = 1 := by
  simp [twCharRoot1, show (4 : ℝ) = 2 ^ 2 by norm_num]

@[simp]
theorem twCharRoot2_zero : twCharRoot2 0 = -1 := by
  simp [twCharRoot2, show (4 : ℝ) = 2 ^ 2 by norm_num]

private lemma abs_lt_sqrt_sq_add_four (c : ℝ) : |c| < Real.sqrt (c ^ 2 + 4) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)

/-- The first characteristic root `twCharRoot1 c` is strictly positive for all `c : ℝ`. -/
theorem twCharRoot1_pos (c : ℝ) : 0 < twCharRoot1 c := by
  have h := (abs_lt.mp (abs_lt_sqrt_sq_add_four c)).2
  rw [twCharRoot1_def]
  linarith

/-- The second characteristic root `twCharRoot2 c` is strictly negative for all `c : ℝ`. -/
theorem twCharRoot2_neg (c : ℝ) : twCharRoot2 c < 0 := by
  have h := (abs_lt.mp (abs_lt_sqrt_sq_add_four c)).1
  rw [twCharRoot2_def]
  linarith

/-- The two characteristic roots are distinct for all `c : ℝ`. -/
theorem twCharRoot1_ne_twCharRoot2 (c : ℝ) : twCharRoot1 c ≠ twCharRoot2 c :=
  ((twCharRoot2_neg c).trans (twCharRoot1_pos c)).ne'

/-- Sum of characteristic roots: `twCharRoot1 c + twCharRoot2 c = -c`. -/
theorem twCharRoot1_add_twCharRoot2 (c : ℝ) : twCharRoot1 c + twCharRoot2 c = -c := by
  rw [twCharRoot1_def, twCharRoot2_def]
  ring

/-- Product of characteristic roots: `twCharRoot1 c * twCharRoot2 c = -1`. -/
theorem twCharRoot1_mul_twCharRoot2 (c : ℝ) : twCharRoot1 c * twCharRoot2 c = -1 := by
  rw [twCharRoot1_def, twCharRoot2_def]
  have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc
    (-c + Real.sqrt (c ^ 2 + 4)) / 2 * ((-c - Real.sqrt (c ^ 2 + 4)) / 2)
      = (c ^ 2 - Real.sqrt (c ^ 2 + 4) ^ 2) / 4 := by ring
    _ = -1 := by rw [hsq]; ring

/-- First characteristic equation `r₁² + c r₁ - 1 = 0`. -/
theorem twCharRoot1_sq (c : ℝ) : twCharRoot1 c ^ 2 + c * twCharRoot1 c - 1 = 0 := by
  rw [twCharRoot1_def]
  have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc
    ((-c + Real.sqrt (c ^ 2 + 4)) / 2) ^ 2 + c * ((-c + Real.sqrt (c ^ 2 + 4)) / 2) - 1
      = (Real.sqrt (c ^ 2 + 4) ^ 2 - (c ^ 2 + 4)) / 4 := by ring
    _ = 0 := by rw [hsq]; ring

/-- Second characteristic equation `r₂² + c r₂ - 1 = 0`. -/
theorem twCharRoot2_sq (c : ℝ) : twCharRoot2 c ^ 2 + c * twCharRoot2 c - 1 = 0 := by
  rw [twCharRoot2_def]
  have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
  calc
    ((-c - Real.sqrt (c ^ 2 + 4)) / 2) ^ 2 + c * ((-c - Real.sqrt (c ^ 2 + 4)) / 2) - 1
      = (Real.sqrt (c ^ 2 + 4) ^ 2 - (c ^ 2 + 4)) / 4 := by ring
    _ = 0 := by rw [hsq]; ring

/-- Travelling-wave cell density profile `U(ξ) = A₀ + A₁ e^{-cξ}` for `χ = 0`. -/
noncomputable def twChi0U (c A₀ A₁ ξ : ℝ) : ℝ :=
  A₀ + A₁ * Real.exp (-c * ξ)

/-- Repaired travelling-wave chemoattractant profile
`V(ξ) = A₀ + A₁ e^{-cξ} + B₁ e^{λ₁ ξ} + B₂ e^{λ₂ ξ}` for `χ = 0` (correcting the printed
particular-solution coefficient `A₁ / (c² + c + 1)` to `A₁`). -/
noncomputable def twChi0V (c A₀ A₁ B₁ B₂ ξ : ℝ) : ℝ :=
  A₀ + A₁ * Real.exp (-c * ξ) + B₁ * Real.exp (twCharRoot1 c * ξ) +
    B₂ * Real.exp (twCharRoot2 c * ξ)

theorem twChi0U_def (c A₀ A₁ ξ : ℝ) : twChi0U c A₀ A₁ ξ = A₀ + A₁ * Real.exp (-c * ξ) := rfl

theorem twChi0V_def (c A₀ A₁ B₁ B₂ ξ : ℝ) :
    twChi0V c A₀ A₁ B₁ B₂ ξ =
      A₀ + A₁ * Real.exp (-c * ξ) + B₁ * Real.exp (twCharRoot1 c * ξ) +
        B₂ * Real.exp (twCharRoot2 c * ξ) :=
  rfl

@[simp]
theorem twChi0U_eval_zero (c A₀ A₁ : ℝ) : twChi0U c A₀ A₁ 0 = A₀ + A₁ := by
  simp [twChi0U]

@[simp]
theorem twChi0U_const (c A₀ ξ : ℝ) : twChi0U c A₀ 0 ξ = A₀ := by
  simp [twChi0U]

@[simp]
theorem twChi0V_eval_zero (c A₀ A₁ B₁ B₂ : ℝ) :
    twChi0V c A₀ A₁ B₁ B₂ 0 = A₀ + A₁ + B₁ + B₂ := by
  simp [twChi0V]

@[simp]
theorem twChi0V_const (c A₀ ξ : ℝ) : twChi0V c A₀ 0 0 0 ξ = A₀ := by
  simp [twChi0V]

private lemma contDiff_twChi0U (c A₀ A₁ : ℝ) : ContDiff ℝ 2 (twChi0U c A₀ A₁) :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))

private lemma contDiff_twChi0V (c A₀ A₁ B₁ B₂ : ℝ) : ContDiff ℝ 2 (twChi0V c A₀ A₁ B₁ B₂) :=
  ((contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id)))).add (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id)))).add (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id)))

private lemma hasDerivAt_const_mul_exp (a k ξ : ℝ) :
    HasDerivAt (fun s ↦ a * Real.exp (k * s)) (a * k * Real.exp (k * ξ)) ξ := by
  have hexp := ((hasDerivAt_id' ξ).const_mul k).exp
  exact (hexp.const_mul a).congr_deriv (by ring)

private lemma deriv_twChi0U_eq (c A₀ A₁ ξ : ℝ) :
    deriv (twChi0U c A₀ A₁) ξ = -c * A₁ * Real.exp (-c * ξ) := by
  have hfun : twChi0U c A₀ A₁ = fun s ↦ A₀ + A₁ * Real.exp (-c * s) :=
    funext (twChi0U_def c A₀ A₁)
  rw [hfun, ((hasDerivAt_const_mul_exp A₁ (-c) ξ).const_add A₀).deriv]
  ring

private lemma deriv_deriv_twChi0U_eq (c A₀ A₁ ξ : ℝ) :
    deriv (deriv (twChi0U c A₀ A₁)) ξ = c ^ 2 * A₁ * Real.exp (-c * ξ) := by
  have hfun : deriv (twChi0U c A₀ A₁) = fun s ↦ (-c * A₁) * Real.exp (-c * s) :=
    funext (deriv_twChi0U_eq c A₀ A₁)
  rw [hfun]
  exact ((hasDerivAt_const_mul_exp (-c * A₁) (-c) ξ).congr_deriv (by ring)).deriv

private lemma deriv_twChi0V_eq (c A₀ A₁ B₁ B₂ ξ : ℝ) :
    deriv (twChi0V c A₀ A₁ B₁ B₂) ξ =
      -c * A₁ * Real.exp (-c * ξ) +
        twCharRoot1 c * B₁ * Real.exp (twCharRoot1 c * ξ) +
        twCharRoot2 c * B₂ * Real.exp (twCharRoot2 c * ξ) := by
  have hd1 := (hasDerivAt_const_mul_exp A₁ (-c) ξ).const_add A₀
  have hd2 := hd1.fun_add (hasDerivAt_const_mul_exp B₁ (twCharRoot1 c) ξ)
  have hd3 := hd2.fun_add (hasDerivAt_const_mul_exp B₂ (twCharRoot2 c) ξ)
  have heq : twChi0V c A₀ A₁ B₁ B₂ = fun s ↦ A₀ + A₁ * Real.exp (-c * s) +
      B₁ * Real.exp (twCharRoot1 c * s) + B₂ * Real.exp (twCharRoot2 c * s) :=
    funext (twChi0V_def c A₀ A₁ B₁ B₂)
  rw [heq, hd3.deriv]
  ring

private lemma deriv_deriv_twChi0V_eq (c A₀ A₁ B₁ B₂ ξ : ℝ) :
    deriv (deriv (twChi0V c A₀ A₁ B₁ B₂)) ξ =
      c ^ 2 * A₁ * Real.exp (-c * ξ) +
        twCharRoot1 c ^ 2 * B₁ * Real.exp (twCharRoot1 c * ξ) +
        twCharRoot2 c ^ 2 * B₂ * Real.exp (twCharRoot2 c * ξ) := by
  have hfun : deriv (twChi0V c A₀ A₁ B₁ B₂) = fun s ↦
      (-c * A₁) * Real.exp (-c * s) +
        (twCharRoot1 c * B₁) * Real.exp (twCharRoot1 c * s) +
        (twCharRoot2 c * B₂) * Real.exp (twCharRoot2 c * s) :=
    funext (deriv_twChi0V_eq c A₀ A₁ B₁ B₂)
  rw [hfun]
  have hd := ((hasDerivAt_const_mul_exp (-c * A₁) (-c) ξ).fun_add
    (hasDerivAt_const_mul_exp (twCharRoot1 c * B₁) (twCharRoot1 c) ξ)).fun_add
    (hasDerivAt_const_mul_exp (twCharRoot2 c * B₂) (twCharRoot2 c) ξ)
  rw [hd.deriv]
  ring

/-- The repaired travelling-wave family `(twChi0U, twChi0V)` solves the 1D ODEs `(27)` at
`χ = 0` for all parameters `c, A₀, A₁, B₁, B₂ : ℝ`. -/
theorem twChi0_solves_ode (c A₀ A₁ B₁ B₂ ξ : ℝ) :
    -c * deriv (twChi0U c A₀ A₁) ξ = deriv (deriv (twChi0U c A₀ A₁)) ξ ∧
    -c * deriv (twChi0V c A₀ A₁ B₁ B₂) ξ =
      deriv (deriv (twChi0V c A₀ A₁ B₁ B₂)) ξ +
        twChi0U c A₀ A₁ ξ - twChi0V c A₀ A₁ B₁ B₂ ξ := by
  rw [deriv_twChi0U_eq, deriv_deriv_twChi0U_eq, deriv_twChi0V_eq, deriv_deriv_twChi0V_eq,
    twChi0U_def, twChi0V_def]
  refine ⟨by ring, ?_⟩
  have h1 := twCharRoot1_sq c
  have h2 := twCharRoot2_sq c
  linear_combination
    (-B₁ * Real.exp (twCharRoot1 c * ξ)) * h1 + (-B₂ * Real.exp (twCharRoot2 c * ξ)) * h2

/-- **Global FLKS solution at `χ = 0` (repaired particular coefficient).** For arbitrary
parameters `c, A₀, A₁, B₁, B₂ : ℝ`, the travelling wave `(twChi0U, twChi0V)` gives a global
classical solution of the (2+1)-dimensional FLKS system at `χ = 0` on `Set.univ`. -/
theorem twChi0_isFLKSSolutionOn (c A₀ A₁ B₁ B₂ : ℝ) :
    IsFLKSSolutionOn 0
      (fun pt ↦ twChi0U c A₀ A₁ (pt.1 0 - c * pt.2))
      (fun pt ↦ twChi0V c A₀ A₁ B₁ B₂ (pt.1 0 - c * pt.2)) univ := by
  rw [isFLKSSolutionOn_tw_iff]
  refine ⟨contDiff_twChi0U c A₀ A₁, contDiff_twChi0V c A₀ A₁ B₁ B₂, fun ξ ↦ ?_⟩
  have hode := twChi0_solves_ode c A₀ A₁ B₁ B₂ ξ
  simp only [zero_mul, zero_div, sub_zero]
  exact hode

/-- The repaired travelling-wave family `(twChi0U, twChi0V)` solves the (2+1)-dimensional FLKS
system at `χ = 0` on the canonical space--time domain `flksDomain`. -/
theorem twChi0_isFLKSSolutionOn_flksDomain (c A₀ A₁ B₁ B₂ : ℝ) :
    IsFLKSSolutionOn 0
      (fun pt ↦ twChi0U c A₀ A₁ (pt.1 0 - c * pt.2))
      (fun pt ↦ twChi0V c A₀ A₁ B₁ B₂ (pt.1 0 - c * pt.2)) flksDomain :=
  (twChi0_isFLKSSolutionOn c A₀ A₁ B₁ B₂).mono (subset_univ _)

private lemma eq_tw_homog_of_second_order {c : ℝ} {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (hode : ∀ ξ : ℝ, deriv (deriv W) ξ + c * deriv W ξ - W ξ = 0) :
    ∃ B₁ B₂ : ℝ, ∀ ξ : ℝ,
      W ξ = B₁ * Real.exp (twCharRoot1 c * ξ) + B₂ * Real.exp (twCharRoot2 c * ξ) := by
  let r₁ := twCharRoot1 c
  let r₂ := twCharRoot2 c
  let Z : ℝ → ℝ := fun ξ ↦ deriv W ξ - r₁ * W ξ
  have hW_diff : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hdW_diff : Differentiable ℝ (deriv W) := hW.differentiable_deriv_two
  have hZ_has : ∀ ξ, HasDerivAt Z (r₂ * Z ξ) ξ := by
    intro ξ
    have h1 := (hdW_diff ξ).hasDerivAt.sub ((hW_diff ξ).hasDerivAt.const_mul r₁)
    refine h1.congr_deriv ?_
    have ho := hode ξ
    have hsum := twCharRoot1_add_twCharRoot2 c
    have hmul := twCharRoot1_mul_twCharRoot2 c
    change deriv (deriv W) ξ - r₁ * deriv W ξ = r₂ * (deriv W ξ - r₁ * W ξ)
    linear_combination ho + (-deriv W ξ) * hsum + (W ξ) * hmul
  have hZ_exp : ∀ ξ, Z ξ = Z 0 * Real.exp (r₂ * ξ) := by
    intro ξ
    have hconst : ∀ s, HasDerivAt (fun t ↦ Real.exp (-r₂ * t) * Z t) 0 s := fun s ↦ by
      have hd1 := ((hasDerivAt_id s).const_mul (-r₂)).exp
      exact (hd1.mul (hZ_has s)).congr_deriv (by simp only [id_eq]; ring)
    have h0 := is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
      (fun s ↦ (hconst s).deriv) ξ 0
    simp only [mul_zero, Real.exp_zero, one_mul] at h0
    calc
      Z ξ = Real.exp (r₂ * ξ) * (Real.exp (-r₂ * ξ) * Z ξ) := by
        rw [← mul_assoc, ← Real.exp_add, show r₂ * ξ + -r₂ * ξ = 0 by ring, Real.exp_zero,
          one_mul]
      _ = Z 0 * Real.exp (r₂ * ξ) := by rw [h0, mul_comm]
  have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (twCharRoot1_ne_twCharRoot2 c).symm
  let B₂ : ℝ := Z 0 / (r₂ - r₁)
  let Q : ℝ → ℝ := fun ξ ↦ Real.exp (-r₁ * ξ) * W ξ - B₂ * Real.exp ((r₂ - r₁) * ξ)
  have hQ_has : ∀ ξ, HasDerivAt Q 0 ξ := by
    intro ξ
    have h1 := ((hasDerivAt_id ξ).const_mul (-r₁)).exp.fun_mul (hW_diff ξ).hasDerivAt
    have h2 := hasDerivAt_const_mul_exp B₂ (r₂ - r₁) ξ
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [id_eq]
    have hZξ := hZ_exp ξ
    have hmul1 : Real.exp (-r₁ * ξ) * (deriv W ξ - r₁ * W ξ) =
        Z 0 * Real.exp ((r₂ - r₁) * ξ) := by
      change Real.exp (-r₁ * ξ) * Z ξ = _
      rw [hZξ, show Real.exp (-r₁ * ξ) * (Z 0 * Real.exp (r₂ * ξ)) =
          Z 0 * (Real.exp (-r₁ * ξ) * Real.exp (r₂ * ξ)) by ring, ← Real.exp_add]
      congr 2
      ring
    have hmul2 : B₂ * (r₂ - r₁) = Z 0 := div_mul_cancel₀ (Z 0) hne
    have hsplit : Real.exp (-r₁ * ξ) * (-r₁ * 1) * W ξ + Real.exp (-r₁ * ξ) * deriv W ξ -
        B₂ * (r₂ - r₁) * Real.exp ((r₂ - r₁) * ξ) =
        Real.exp (-r₁ * ξ) * (deriv W ξ - r₁ * W ξ) -
          (B₂ * (r₂ - r₁)) * Real.exp ((r₂ - r₁) * ξ) := by ring
    rw [hsplit, hmul1, hmul2, sub_self]
  let B₁ : ℝ := Q 0
  refine ⟨B₁, B₂, fun ξ ↦ ?_⟩
  have hQξ : Q ξ = B₁ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hQ_has s).differentiableAt) (fun s ↦ (hQ_has s).deriv) ξ 0
  dsimp only [Q] at hQξ
  have hQ_eq : Real.exp (-r₁ * ξ) * W ξ = B₁ + B₂ * Real.exp ((r₂ - r₁) * ξ) := by
    linarith
  calc
    W ξ = Real.exp (r₁ * ξ) * (Real.exp (-r₁ * ξ) * W ξ) := by
      rw [← mul_assoc, ← Real.exp_add, show r₁ * ξ + -r₁ * ξ = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (r₁ * ξ) * (B₁ + B₂ * Real.exp ((r₂ - r₁) * ξ)) := by rw [hQ_eq]
    _ = B₁ * Real.exp (r₁ * ξ) + B₂ * (Real.exp (r₁ * ξ) * Real.exp ((r₂ - r₁) * ξ)) := by ring
    _ = B₁ * Real.exp (r₁ * ξ) + B₂ * Real.exp (r₂ * ξ) := by
      rw [← Real.exp_add, show r₁ * ξ + (r₂ - r₁) * ξ = r₂ * ξ by ring]

/-- **General solution characterization of eq. (27) at `χ = 0` for `c ≠ 0`.** A `C²` pair
`(U, V)` solves `-c U' = U''`, `-c V' = V'' + U - V` on `ℝ` if and only if
`U = twChi0U c A₀ A₁` and `V = twChi0V c A₀ A₁ B₁ B₂` for some `A₀, A₁, B₁, B₂ : ℝ`. -/
theorem twChi0_generalSolution_iff {c : ℝ} (hc : c ≠ 0) {U V : ℝ → ℝ} :
    (ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      ∀ ξ : ℝ, -c * deriv U ξ = deriv (deriv U) ξ ∧
        -c * deriv V ξ = deriv (deriv V) ξ + U ξ - V ξ) ↔
    ∃ A₀ A₁ B₁ B₂ : ℝ, U = twChi0U c A₀ A₁ ∧ V = twChi0V c A₀ A₁ B₁ B₂ := by
  constructor
  · rintro ⟨hU, hV, hode⟩
    have hU_diff : Differentiable ℝ U := hU.differentiable (by norm_num)
    have hdU_diff : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
    have hfirst_deriv : ∀ ξ, deriv (fun s ↦ deriv U s + c * U s) ξ = 0 := by
      intro ξ
      change deriv (deriv U + fun s ↦ c * U s) ξ = 0
      rw [deriv_add (hdU_diff ξ) ((hU_diff ξ).const_mul c), deriv_const_mul c (hU_diff ξ),
        ← (hode ξ).1]
      ring
    have hfirst_diff : Differentiable ℝ (fun s ↦ deriv U s + c * U s) := fun s ↦
      (hdU_diff s).add ((hU_diff s).const_mul c)
    let C : ℝ := deriv U 0 + c * U 0
    have hfirst_const : ∀ ξ, deriv U ξ + c * U ξ = C := fun ξ ↦
      is_const_of_deriv_eq_zero hfirst_diff hfirst_deriv ξ 0
    let A₀ : ℝ := C / c
    let A₁ : ℝ := U 0 - A₀
    have hU_exp : ∀ ξ, HasDerivAt (fun s ↦ Real.exp (c * s) * (U s - A₀)) 0 ξ := by
      intro ξ
      have h1 := ((hasDerivAt_id ξ).const_mul c).exp
      have h2 := (hU_diff ξ).hasDerivAt.sub_const A₀
      refine (h1.mul h2).congr_deriv ?_
      simp only [id_eq]
      have hC := hfirst_const ξ
      have hcA : c * A₀ = C := mul_div_cancel₀ C hc
      linear_combination Real.exp (c * ξ) * (hC - hcA)
    have hU_eq : ∀ ξ, U ξ = twChi0U c A₀ A₁ ξ := by
      intro ξ
      have h0 := is_const_of_deriv_eq_zero (fun s ↦ (hU_exp s).differentiableAt)
        (fun s ↦ (hU_exp s).deriv) ξ 0
      simp only [mul_zero, Real.exp_zero, one_mul] at h0
      have hsub : U ξ - A₀ = A₁ * Real.exp (-c * ξ) := by
        calc
          U ξ - A₀ = Real.exp (-c * ξ) * (Real.exp (c * ξ) * (U ξ - A₀)) := by
            rw [← mul_assoc, ← Real.exp_add, show -c * ξ + c * ξ = 0 by ring, Real.exp_zero,
              one_mul]
          _ = A₁ * Real.exp (-c * ξ) := by rw [h0]; ring
      rw [twChi0U_def]
      linarith
    let W : ℝ → ℝ := fun ξ ↦ V ξ - U ξ
    have hW_cd : ContDiff ℝ 2 W := hV.sub hU
    have hV_diff : Differentiable ℝ V := hV.differentiable (by norm_num)
    have hdV_diff : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
    have hW_ode : ∀ ξ, deriv (deriv W) ξ + c * deriv W ξ - W ξ = 0 := by
      intro ξ
      have hdW : deriv W = deriv V - deriv U := funext fun s ↦ deriv_sub (hV_diff s) (hU_diff s)
      have hddW : deriv (deriv W) ξ = deriv (deriv V) ξ - deriv (deriv U) ξ := by
        rw [hdW]
        exact deriv_sub (hdV_diff ξ) (hdU_diff ξ)
      have hdWξ : deriv W ξ = deriv V ξ - deriv U ξ := deriv_sub (hV_diff ξ) (hU_diff ξ)
      rw [hddW, hdWξ]
      have ho := hode ξ
      dsimp only [W]
      linear_combination -ho.2 + ho.1
    obtain ⟨B₁, B₂, hW_eq⟩ := eq_tw_homog_of_second_order hW_cd hW_ode
    refine ⟨A₀, A₁, B₁, B₂, funext hU_eq, funext fun ξ ↦ ?_⟩
    rw [twChi0V_def]
    have hWU := hW_eq ξ
    have hUξ := hU_eq ξ
    rw [twChi0U_def] at hUξ
    dsimp only [W] at hWU
    linarith
  · rintro ⟨A₀, A₁, B₁, B₂, rfl, rfl⟩
    exact ⟨contDiff_twChi0U c A₀ A₁, contDiff_twChi0V c A₀ A₁ B₁ B₂,
      twChi0_solves_ode c A₀ A₁ B₁ B₂⟩

/-- Characterization of all `C²` travelling-wave solutions of the full (2+1)-dimensional FLKS
PDE at `χ = 0` and wave speed `c ≠ 0` on `ℝ² × ℝ`. -/
theorem twChi0_isFLKSSolutionOn_iff {c : ℝ} (hc : c ≠ 0) (U V : ℝ → ℝ) :
    IsFLKSSolutionOn 0 (fun pt ↦ U (pt.1 0 - c * pt.2))
      (fun pt ↦ V (pt.1 0 - c * pt.2)) univ ↔
      ∃ A₀ A₁ B₁ B₂ : ℝ, U = twChi0U c A₀ A₁ ∧ V = twChi0V c A₀ A₁ B₁ B₂ := by
  rw [isFLKSSolutionOn_tw_iff]
  simp only [zero_mul, zero_div, sub_zero]
  exact twChi0_generalSolution_iff hc

/-- Uniqueness of parameters `(A₀, A₁, B₁, B₂)` for `twChi0V` when `c ≠ 0`. -/
theorem twChi0_params_unique {c : ℝ} (hc : c ≠ 0) {A₀ A₁ B₁ B₂ A₀' A₁' B₁' B₂' : ℝ}
    (hV : twChi0V c A₀ A₁ B₁ B₂ = twChi0V c A₀' A₁' B₁' B₂') :
    A₀ = A₀' ∧ A₁ = A₁' ∧ B₁ = B₁' ∧ B₂ = B₂' := by
  let δ₀ := A₀ - A₀'
  let δ₁ := A₁ - A₁'
  let b₁ := B₁ - B₁'
  let b₂ := B₂ - B₂'
  let g : ℝ → ℝ := twChi0V c δ₀ δ₁ b₁ b₂
  have hg_zero : ∀ ξ, g ξ = 0 := fun ξ ↦ by
    have hξ := congrFun hV ξ
    simp only [g, twChi0V_def, δ₀, δ₁, b₁, b₂] at hξ ⊢
    linarith
  have hgd : ∀ ξ, deriv g ξ = 0 := fun ξ ↦ by
    rw [show g = fun _ ↦ 0 from funext hg_zero, deriv_const']
  have hgdd : ∀ ξ, deriv (deriv g) ξ = 0 := fun ξ ↦ by
    rw [show deriv g = fun _ ↦ 0 from funext hgd, deriv_const']
  have hU_zero : ∀ ξ, twChi0U c δ₀ δ₁ ξ = 0 := fun ξ ↦ by
    have ho := (twChi0_solves_ode c δ₀ δ₁ b₁ b₂ ξ).2
    have h0 := hg_zero ξ
    have h1 := hgd ξ
    have h2 := hgdd ξ
    dsimp only [g] at h0 h1 h2
    rw [h0, h1, h2] at ho
    linarith
  have hdU_zero : deriv (twChi0U c δ₀ δ₁) 0 = 0 := by
    rw [show twChi0U c δ₀ δ₁ = fun _ ↦ 0 from funext hU_zero, deriv_const']
  rw [deriv_twChi0U_eq] at hdU_zero
  simp only [mul_zero, Real.exp_zero, mul_one, neg_mul, neg_eq_zero, mul_eq_zero] at hdU_zero
  have hδ₁ : δ₁ = 0 := hdU_zero.resolve_left hc
  have hδ₀ : δ₀ = 0 := by
    have h0 := hU_zero 0
    simp only [twChi0U_def, hδ₁, zero_mul, add_zero] at h0
    exact h0
  have hb_zero : ∀ ξ, b₁ * Real.exp (twCharRoot1 c * ξ) +
      b₂ * Real.exp (twCharRoot2 c * ξ) = 0 := fun ξ ↦ by
    have h := hg_zero ξ
    simp only [g, twChi0V_def, hδ₀, hδ₁, zero_mul, add_zero, zero_add] at h
    exact h
  have hb_0 := hb_zero 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hb_0
  have hdb_0 : deriv (fun ξ ↦ b₁ * Real.exp (twCharRoot1 c * ξ) +
      b₂ * Real.exp (twCharRoot2 c * ξ)) 0 = 0 := by
    rw [show (fun ξ ↦ b₁ * Real.exp (twCharRoot1 c * ξ) +
      b₂ * Real.exp (twCharRoot2 c * ξ)) = fun _ ↦ 0 from funext hb_zero, deriv_const']
  have hdb_has := (hasDerivAt_const_mul_exp b₁ (twCharRoot1 c) 0).fun_add
    (hasDerivAt_const_mul_exp b₂ (twCharRoot2 c) 0)
  rw [hdb_has.deriv] at hdb_0
  simp only [mul_zero, Real.exp_zero, mul_one] at hdb_0
  have hb₁_eq : (twCharRoot1 c - twCharRoot2 c) * b₁ = 0 := by
    linear_combination hdb_0 - twCharRoot2 c * hb_0
  have hb₁ : b₁ = 0 :=
    (mul_eq_zero.mp hb₁_eq).resolve_left (sub_ne_zero.mpr (twCharRoot1_ne_twCharRoot2 c))
  have hb₂ : b₂ = 0 := by linarith
  exact ⟨sub_eq_zero.mp hδ₀, sub_eq_zero.mp hδ₁, sub_eq_zero.mp hb₁, sub_eq_zero.mp hb₂⟩

/-- Existence and uniqueness of the parameter tuple `(A₀, A₁, B₁, B₂)` representing a
solution of the 1D travelling-wave ODE system at `χ = 0` when `c ≠ 0`. -/
theorem twChi0_generalSolution_existsUnique {c : ℝ} (hc : c ≠ 0) {U V : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hode : ∀ ξ : ℝ, -c * deriv U ξ = deriv (deriv U) ξ ∧
      -c * deriv V ξ = deriv (deriv V) ξ + U ξ - V ξ) :
    ∃! p : ℝ × ℝ × ℝ × ℝ,
      U = twChi0U c p.1 p.2.1 ∧ V = twChi0V c p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨A₀, A₁, B₁, B₂, hUeq, hVeq⟩ :=
    (twChi0_generalSolution_iff hc).mp ⟨hU, hV, hode⟩
  refine ⟨(A₀, A₁, B₁, B₂), ⟨hUeq, hVeq⟩, ?_⟩
  rintro ⟨A₀', A₁', B₁', B₂'⟩ ⟨_, hVeq'⟩
  obtain ⟨h1, h2, h3, h4⟩ := twChi0_params_unique hc (hVeq'.symm.trans hVeq)
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- General `c = 0` travelling-wave solution characterization at `χ = 0`:
`U(ξ) = A₀ + A₁ ξ` and `V(ξ) = A₀ + A₁ ξ + B₁ e^ξ + B₂ e^{-ξ}`. -/
theorem twChi0_generalSolution_zero_iff {U V : ℝ → ℝ} :
    (ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      ∀ ξ : ℝ, (0 : ℝ) = deriv (deriv U) ξ ∧ (0 : ℝ) = deriv (deriv V) ξ + U ξ - V ξ) ↔
    ∃ A₀ A₁ B₁ B₂ : ℝ,
      U = (fun ξ ↦ A₀ + A₁ * ξ) ∧
      V = (fun ξ ↦ A₀ + A₁ * ξ + B₁ * Real.exp ξ + B₂ * Real.exp (-ξ)) := by
  constructor
  · rintro ⟨hU, hV, hode⟩
    have hU_diff : Differentiable ℝ U := hU.differentiable (by norm_num)
    have hdU_diff : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
    let A₁ : ℝ := deriv U 0
    have hdU_const : ∀ ξ, deriv U ξ = A₁ := fun ξ ↦
      is_const_of_deriv_eq_zero hdU_diff (fun s ↦ (hode s).1.symm) ξ 0
    have hU_lin_deriv : ∀ ξ, deriv (fun s ↦ U s - A₁ * s) ξ = 0 := by
      intro ξ
      have hlin : HasDerivAt (fun s ↦ U s - A₁ * s) (deriv U ξ - A₁) ξ :=
        (hU_diff ξ).hasDerivAt.fun_sub (((hasDerivAt_id' ξ).const_mul A₁).congr_deriv (by ring))
      rw [hlin.deriv, hdU_const ξ, sub_self]
    have hU_lin_diff : Differentiable ℝ (fun s ↦ U s - A₁ * s) := fun s ↦
      (hU_diff s).sub (differentiableAt_id.const_mul A₁)
    let A₀ : ℝ := U 0
    have hU_eq : U = fun ξ ↦ A₀ + A₁ * ξ := funext fun ξ ↦ by
      have h0 := is_const_of_deriv_eq_zero hU_lin_diff hU_lin_deriv ξ 0
      simp only [mul_zero, sub_zero] at h0
      linarith
    let W : ℝ → ℝ := fun ξ ↦ V ξ - U ξ
    have hW_cd : ContDiff ℝ 2 W := hV.sub hU
    have hV_diff : Differentiable ℝ V := hV.differentiable (by norm_num)
    have hdV_diff : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
    have hW_ode : ∀ ξ, deriv (deriv W) ξ + 0 * deriv W ξ - W ξ = 0 := by
      intro ξ
      have hdW : deriv W = deriv V - deriv U := funext fun s ↦ deriv_sub (hV_diff s) (hU_diff s)
      have hddW : deriv (deriv W) ξ = deriv (deriv V) ξ - deriv (deriv U) ξ := by
        rw [hdW]
        exact deriv_sub (hdV_diff ξ) (hdU_diff ξ)
      rw [hddW, zero_mul, add_zero]
      have ho := hode ξ
      dsimp only [W]
      linear_combination -ho.2 + ho.1
    obtain ⟨B₁, B₂, hW_eq⟩ := eq_tw_homog_of_second_order hW_cd hW_ode
    refine ⟨A₀, A₁, B₁, B₂, hU_eq, funext fun ξ ↦ ?_⟩
    have hWξ := hW_eq ξ
    simp only [twCharRoot1_zero, one_mul, twCharRoot2_zero, neg_one_mul] at hWξ
    have hUξ := congrFun hU_eq ξ
    dsimp only [W] at hWξ
    linarith
  · rintro ⟨A₀, A₁, B₁, B₂, rfl, rfl⟩
    have hU_cd : ContDiff ℝ 2 (fun ξ : ℝ ↦ A₀ + A₁ * ξ) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hV_cd : ContDiff ℝ 2 (fun ξ : ℝ ↦ A₀ + A₁ * ξ + B₁ * Real.exp ξ + B₂ * Real.exp (-ξ)) :=
      ((hU_cd.add (contDiff_const.mul Real.contDiff_exp)).add
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)))
    refine ⟨hU_cd, hV_cd, fun ξ ↦ ?_⟩
    have hdU : deriv (fun s : ℝ ↦ A₀ + A₁ * s) = fun _ ↦ A₁ := funext fun s ↦ by
      simp
    have hddU : deriv (deriv (fun s : ℝ ↦ A₀ + A₁ * s)) ξ = 0 := by
      rw [hdU, deriv_const']
    have hdV : deriv (fun s : ℝ ↦ A₀ + A₁ * s + B₁ * Real.exp s + B₂ * Real.exp (-s)) =
        fun s ↦ A₁ + B₁ * Real.exp s - B₂ * Real.exp (-s) := funext fun s ↦ by
      have h1 := ((hasDerivAt_id' s).const_mul A₁).const_add A₀
      have h2 := h1.fun_add (hasDerivAt_const_mul_exp B₁ 1 s)
      have h3 := h2.fun_add (hasDerivAt_const_mul_exp B₂ (-1) s)
      have hd := h3.deriv
      simp only [one_mul, neg_mul, mul_one, mul_neg] at hd ⊢
      linarith
    have hddV : deriv (deriv (fun s : ℝ ↦
        A₀ + A₁ * s + B₁ * Real.exp s + B₂ * Real.exp (-s))) ξ =
        B₁ * Real.exp ξ + B₂ * Real.exp (-ξ) := by
      rw [hdV]
      have h1 := (hasDerivAt_const_mul_exp B₁ 1 ξ).const_add A₁
      have h2 := h1.fun_sub (hasDerivAt_const_mul_exp B₂ (-1) ξ)
      have hd := h2.deriv
      simp only [one_mul, neg_mul, mul_one, mul_neg, sub_neg_eq_add] at hd ⊢
      exact hd
    rw [hddU, hddV]
    exact ⟨rfl, by ring⟩

private lemma tendsto_exp_neg_mul_atTop {k : ℝ} (hk : k < 0) :
    Tendsto (fun ξ : ℝ ↦ Real.exp (k * ξ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hk)

private lemma tendsto_twChi0V_decayPart {c : ℝ} (hc : 0 < c) (A₀ A₁ B₂ : ℝ) :
    Tendsto (fun ξ ↦ A₀ + A₁ * Real.exp (-c * ξ) + B₂ * Real.exp (twCharRoot2 c * ξ))
      atTop (𝓝 A₀) := by
  have h1 : Tendsto (fun ξ ↦ A₁ * Real.exp (-c * ξ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_exp_neg_mul_atTop (neg_lt_zero.mpr hc))
  have h2 : Tendsto (fun ξ ↦ B₂ * Real.exp (twCharRoot2 c * ξ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_exp_neg_mul_atTop (twCharRoot2_neg c))
  simpa using (tendsto_const_nhds.add h1).add h2

/-- **Asymptotic limit of `twChi0V` at `+∞`.** When `c > 0`, `twChi0V c A₀ A₁ B₁ B₂ ξ → A₀`
as `ξ → +∞` if and only if the unstable coefficient `B₁` vanishes. -/
theorem twChi0_tendsto_atTop_iff {c : ℝ} (hc : 0 < c) (A₀ A₁ B₁ B₂ : ℝ) :
    Tendsto (twChi0V c A₀ A₁ B₁ B₂) atTop (𝓝 A₀) ↔ B₁ = 0 := by
  have hdec := tendsto_twChi0V_decayPart hc A₀ A₁ B₂
  constructor
  · intro hV
    have hB₁ : Tendsto (fun ξ ↦ B₁ * Real.exp (twCharRoot1 c * ξ)) atTop (𝓝 0) := by
      have hsub := hV.sub hdec
      simpa [twChi0V_def, sub_self] using hsub.congr fun ξ ↦ by
        simp only [twChi0V_def]; ring
    by_contra hne
    have hexp : Tendsto (fun ξ ↦ Real.exp (twCharRoot1 c * ξ)) atTop (𝓝 0) := by
      have hm := hB₁.const_mul B₁⁻¹
      rw [mul_zero] at hm
      exact hm.congr fun ξ ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have htop : Tendsto (fun ξ ↦ Real.exp (twCharRoot1 c * ξ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (twCharRoot1_pos c) tendsto_id)
    exact not_tendsto_nhds_of_tendsto_atTop htop 0 hexp
  · rintro rfl
    change Tendsto (fun ξ ↦ twChi0V c A₀ A₁ 0 B₂ ξ) atTop (𝓝 A₀)
    simpa [twChi0V_def] using hdec

/-- **Asymptotic vanishing of `twChi0V` at `+∞`.** When `c > 0`, `twChi0V c A₀ A₁ B₁ B₂ ξ → 0`
as `ξ → +∞` if and only if `A₀ = 0` and `B₁ = 0`. -/
theorem twChi0_tendsto_zero_atTop_iff {c : ℝ} (hc : 0 < c) (A₀ A₁ B₁ B₂ : ℝ) :
    Tendsto (twChi0V c A₀ A₁ B₁ B₂) atTop (𝓝 0) ↔ A₀ = 0 ∧ B₁ = 0 := by
  have hdec := tendsto_twChi0V_decayPart hc A₀ A₁ B₂
  constructor
  · intro hV
    have hB₁_lim : Tendsto (fun ξ ↦ B₁ * Real.exp (twCharRoot1 c * ξ)) atTop (𝓝 (-A₀)) := by
      have hsub := hV.sub hdec
      simpa [zero_sub] using hsub.congr fun ξ ↦ by
        simp only [twChi0V_def]; ring
    have hB₁ : B₁ = 0 := by
      by_contra hne
      have hexp : Tendsto (fun ξ ↦ Real.exp (twCharRoot1 c * ξ)) atTop (𝓝 (B₁⁻¹ * (-A₀))) := by
        exact (hB₁_lim.const_mul B₁⁻¹).congr fun ξ ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have htop : Tendsto (fun ξ ↦ Real.exp (twCharRoot1 c * ξ)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (twCharRoot1_pos c) tendsto_id)
      exact not_tendsto_nhds_of_tendsto_atTop htop _ hexp
    refine ⟨?_, hB₁⟩
    rw [hB₁] at hV
    have hV' : Tendsto (twChi0V c A₀ A₁ 0 B₂) atTop (𝓝 A₀) :=
      (twChi0_tendsto_atTop_iff hc A₀ A₁ 0 B₂).mpr rfl
    exact tendsto_nhds_unique hV' hV
  · rintro ⟨rfl, rfl⟩
    exact (twChi0_tendsto_atTop_iff hc 0 A₁ 0 B₂).mpr rfl

/-- **Non-trivial decaying travelling-wave witness at `χ = 0`.** At `c = 1, A₀ = 0, A₁ = 1,
B₁ = 0, B₂ = 1`, `(twChi0U, twChi0V)` yields a non-constant classical solution of the
(2+1)-dimensional FLKS system on `flksDomain` that decays to `0` as `ξ → +∞`. -/
theorem twChi0_nontrivial_witness :
    let u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun pt ↦ twChi0U 1 0 1 (pt.1 0 - pt.2)
    let v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
      fun pt ↦ twChi0V 1 0 1 0 1 (pt.1 0 - pt.2)
    IsFLKSSolutionOn 0 u v flksDomain ∧
    (∃ p₁ ∈ flksDomain, ∃ p₂ ∈ flksDomain, u p₁ ≠ u p₂ ∧ v p₁ ≠ v p₂) ∧
    Tendsto (twChi0U 1 0 1) atTop (𝓝 0) ∧
    Tendsto (twChi0V 1 0 1 0 1) atTop (𝓝 0) := by
  have hsol : IsFLKSSolutionOn 0
      (fun pt ↦ twChi0U 1 0 1 (pt.1 0 - pt.2))
      (fun pt ↦ twChi0V 1 0 1 0 1 (pt.1 0 - pt.2)) flksDomain := by
    simpa only [one_mul] using twChi0_isFLKSSolutionOn_flksDomain 1 0 1 0 1
  have hu_tend : Tendsto (twChi0U 1 0 1) atTop (𝓝 0) := by
    change Tendsto (fun ξ ↦ twChi0U 1 0 1 ξ) atTop (𝓝 0)
    have hexp : Tendsto (fun ξ ↦ Real.exp ((-1 : ℝ) * ξ)) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_atTop (by norm_num)
    simpa [twChi0U_def] using (tendsto_const_nhds (x := (0 : ℝ))).add hexp
  have hv_tend : Tendsto (twChi0V 1 0 1 0 1) atTop (𝓝 0) :=
    (twChi0_tendsto_zero_atTop_iff zero_lt_one 0 1 0 1).mpr ⟨rfl, rfl⟩
  refine ⟨hsol, ⟨(vec2 0 0, 1), ?_, (vec2 1 0, 1), ?_, ?_, ?_⟩, hu_tend, hv_tend⟩
  · simp [mem_flksDomain_iff]
  · simp [mem_flksDomain_iff]
  · simp only [vec2_zero_apply, zero_sub, twChi0U_def, zero_add, one_mul, mul_neg, mul_one,
      neg_neg, sub_self, mul_zero, Real.exp_zero]
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  · simp only [vec2_zero_apply, zero_sub, twChi0V_def, zero_add, one_mul, zero_mul, add_zero,
      mul_neg, mul_one, neg_neg, sub_self, mul_zero, Real.exp_zero]
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hexp2 : 1 < Real.exp (-twCharRoot2 1) :=
      Real.one_lt_exp_iff.mpr (neg_pos.mpr (twCharRoot2_neg 1))
    linarith

end Papers.arxiv_2606_25113
