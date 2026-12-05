module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.InverseVariation
import Papers.arxiv_2610_40312.SmoothApproximation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Inverse Taylor Expansion and Uniform $C^1$ Remainder Bound

This module formalizes the higher parameter and mixed derivatives of the inverse perturbation
family $F_g(t, \cdot) = (E - t g)^{-1}$, the second-order Taylor expansion
$F_g(t, \cdot) = E + t g + t^2 g g' + R_g(t, \cdot)$, the integral remainder representation,
and the uniform $C^1$ remainder bound on compact parameter intervals.

## Main declarations

* `Papers.arxiv_2610_40312.invThirdParamDeriv` and
  `Papers.arxiv_2610_40312.invMixedParamDeriv`: the third parameter derivative
  $\partial_t^3 F_g(s, y)$ and mixed derivative $\partial_y \partial_t^3 F_g(s, y)$ given by the
  rational recurrence formulas $P_{ttt}(s, F_g(s, y))$ and $P_{ttty}(s, F_g(s, y))$.
* `Papers.arxiv_2610_40312.normC1`: the $C^1$ norm
  $\|f\|_{C^1} = \max\{\|f\|_\infty, \|f'\|_\infty\}$.
* `Papers.arxiv_2610_40312.invRemainder`: the second-order Taylor remainder
  $R_g(t, \cdot) = F_g(t, \cdot) - (E + t g + t^2 g g')$.
* `Papers.arxiv_2610_40312.invRemainderConst` and
  `Papers.arxiv_2610_40312.invRemainderConstSymm`: the uniform remainder constants $C(g, K)$ and
  $C(g, \rho) = C(g, [-\rho, \rho])$.
* `Papers.arxiv_2610_40312.normC1_invRemainder_le`,
  `Papers.arxiv_2610_40312.normC1_invRemainder_le_symm`, and
  `Papers.arxiv_2610_40312.abs_apply_invRemainder_le`: uniform $C^1$ and scalar remainder bounds.

## Source correspondence

* Subsection 3.4, Lemma 2 (`\label{lem:inverse-variation}`, lines 1843–1885 and 2008–2309):
  * Rational recurrence and Taylor coefficients at zero
    (`\label{eq:inverse-derivative-recurrence}`,
    lines 2008–2138): `invParamCoeff1`, `invParamCoeff2`, `invParamCoeff3`,
    `invSpatialCoeff1`, `invSpatialCoeff2`, `invParamCoeff3Spatial`,
    `invFirstParamDeriv`, `invSecondParamDeriv`, `invThirdParamDeriv`, `invMixedParamDeriv`.
  * Second-order Taylor expansion, integral remainder, and uniform $C^1$ remainder estimate
    (`\label{eq:inverse-taylor}`,
    lines 1843–1885 and 2149–2309): `normC1`, `invRemainder`, `invPerturb_eq_taylor`,
    `invRemainder_mem_smoothDirection`, `invRemainder_eq_integral`,
    `derivIcc_invRemainder_eq_integral`, `invRemainderConst`, `invRemainderConstSymm`,
    `normC1_invRemainder_le`, `normC1_invRemainder_le_symm`, `abs_apply_invRemainder_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open scoped unitInterval Topology ContDiff

/-! ### 5. Higher parameter and mixed derivatives from the rational recurrence -/

/-- The first parameter derivative rational coefficient $P_t(t, x) = \frac{g(x)}{\Delta_g(t, x)}$
from `\eqref{eq:inverse-derivative-recurrence}`. -/
noncomputable def invParamCoeff1 (g : C(unitInterval, ℝ)) (t x : ℝ) : ℝ :=
  iteratedDerivIcc 0 g x / deltaSlope g t x

/-- The second parameter derivative rational coefficient
$P_{tt}(t, x) = \frac{2 g(x) g'(x) \Delta_g(t, x) + t g(x)^2 g''(x)}{\Delta_g(t, x)^3}$
from `\eqref{eq:inverse-derivative-recurrence}`. -/
noncomputable def invParamCoeff2 (g : C(unitInterval, ℝ)) (t x : ℝ) : ℝ :=
  (2 * iteratedDerivIcc 0 g x * iteratedDerivIcc 1 g x * deltaSlope g t x +
    t * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 2 g x) / deltaSlope g t x ^ 3

/-- The third parameter derivative rational coefficient $P_{ttt}(t, x)$ from
`\eqref{eq:inverse-derivative-recurrence}`. -/
noncomputable def invParamCoeff3 (g : C(unitInterval, ℝ)) (t x : ℝ) : ℝ :=
  (6 * iteratedDerivIcc 0 g x * iteratedDerivIcc 1 g x ^ 2 * deltaSlope g t x ^ 2 +
    3 * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 2 g x * deltaSlope g t x ^ 2 +
    9 * t * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 1 g x *
      iteratedDerivIcc 2 g x * deltaSlope g t x +
    t * iteratedDerivIcc 0 g x ^ 3 * iteratedDerivIcc 3 g x * deltaSlope g t x +
    3 * t ^ 2 * iteratedDerivIcc 0 g x ^ 3 * iteratedDerivIcc 2 g x ^ 2) /
    deltaSlope g t x ^ 5

/-- The mixed derivative rational coefficient $P_{ty}(t, x)$ from
`\eqref{eq:inverse-derivative-recurrence}`. -/
noncomputable def invSpatialCoeff1 (g : C(unitInterval, ℝ)) (t x : ℝ) : ℝ :=
  (iteratedDerivIcc 1 g x * deltaSlope g t x +
    t * iteratedDerivIcc 0 g x * iteratedDerivIcc 2 g x) / deltaSlope g t x ^ 3

/-- The mixed derivative rational coefficient $P_{tty}(t, x)$ from
`\eqref{eq:inverse-derivative-recurrence}`. -/
noncomputable def invSpatialCoeff2 (g : C(unitInterval, ℝ)) (t x : ℝ) : ℝ :=
  (2 * iteratedDerivIcc 1 g x ^ 2 * deltaSlope g t x ^ 2 +
    2 * iteratedDerivIcc 0 g x * iteratedDerivIcc 2 g x * deltaSlope g t x ^ 2 +
    6 * t * iteratedDerivIcc 0 g x * iteratedDerivIcc 1 g x *
      iteratedDerivIcc 2 g x * deltaSlope g t x +
    t * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 3 g x * deltaSlope g t x +
    3 * t ^ 2 * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 2 g x ^ 2) /
    deltaSlope g t x ^ 5

/-- The fourth mixed derivative rational coefficient $P_{ttty}(t, x)$ from
`\eqref{eq:inverse-derivative-recurrence}`. -/
noncomputable def invParamCoeff3Spatial (g : C(unitInterval, ℝ)) (t x : ℝ) : ℝ :=
  (6 * iteratedDerivIcc 1 g x ^ 3 * deltaSlope g t x ^ 3 +
    18 * iteratedDerivIcc 0 g x * iteratedDerivIcc 1 g x *
      iteratedDerivIcc 2 g x * deltaSlope g t x ^ 3 +
    3 * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 3 g x * deltaSlope g t x ^ 3 +
    36 * t * iteratedDerivIcc 0 g x * iteratedDerivIcc 1 g x ^ 2 *
      iteratedDerivIcc 2 g x * deltaSlope g t x ^ 2 +
    18 * t * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 2 g x ^ 2 * deltaSlope g t x ^ 2 +
    12 * t * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 1 g x *
      iteratedDerivIcc 3 g x * deltaSlope g t x ^ 2 +
    t * iteratedDerivIcc 0 g x ^ 3 * iteratedDerivIcc 4 g x * deltaSlope g t x ^ 2 +
    45 * t ^ 2 * iteratedDerivIcc 0 g x ^ 2 * iteratedDerivIcc 1 g x *
      iteratedDerivIcc 2 g x ^ 2 * deltaSlope g t x +
    10 * t ^ 2 * iteratedDerivIcc 0 g x ^ 3 * iteratedDerivIcc 2 g x *
      iteratedDerivIcc 3 g x * deltaSlope g t x +
    15 * t ^ 3 * iteratedDerivIcc 0 g x ^ 3 * iteratedDerivIcc 2 g x ^ 3) /
    deltaSlope g t x ^ 7

/-- The first parameter derivative $\partial_t F_g(s, y) = P_t(s, F_g(s, y))$. -/
noncomputable def invFirstParamDeriv (g : C(unitInterval, ℝ)) (s y : ℝ) : ℝ :=
  invParamCoeff1 g s (extendIcc (invPerturb g s) y)

/-- The second parameter derivative $\partial_t^2 F_g(s, y) = P_{tt}(s, F_g(s, y))$. -/
noncomputable def invSecondParamDeriv (g : C(unitInterval, ℝ)) (s y : ℝ) : ℝ :=
  invParamCoeff2 g s (extendIcc (invPerturb g s) y)

/-- The third parameter derivative $\partial_t^3 F_g(s, y) = P_{ttt}(s, F_g(s, y))$. -/
noncomputable def invThirdParamDeriv (g : C(unitInterval, ℝ)) (s y : ℝ) : ℝ :=
  invParamCoeff3 g s (extendIcc (invPerturb g s) y)

/-- The mixed derivative $\partial_y \partial_t^3 F_g(s, y) = P_{ttty}(s, F_g(s, y))$. -/
noncomputable def invMixedParamDeriv (g : C(unitInterval, ℝ)) (s y : ℝ) : ℝ :=
  invParamCoeff3Spatial g s (extendIcc (invPerturb g s) y)

@[simp]
theorem invFirstParamDeriv_zero (g : C(unitInterval, ℝ)) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    invFirstParamDeriv g 0 y = extendIcc g y := by
  simp [invFirstParamDeriv, invParamCoeff1, extendIcc_equalityCurve_of_mem hy]

@[simp]
theorem invSecondParamDeriv_zero (g : C(unitInterval, ℝ)) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    invSecondParamDeriv g 0 y = 2 * extendIcc g y * derivIcc g y := by
  simp [invSecondParamDeriv, invParamCoeff2, extendIcc_equalityCurve_of_mem hy]

private theorem hasDerivAt_iteratedDerivIcc_comp_invPerturb {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {t : ℝ} (ht : t ∈ invParamDomain g)
    {y : ℝ} (hy : y ∈ Set.Icc 0 1) (k : ℕ) :
    HasDerivAt (fun s : ℝ ↦ iteratedDerivIcc k g (extendIcc (invPerturb g s) y))
      (iteratedDerivIcc (k + 1) g (extendIcc (invPerturb g t) y) *
        (iteratedDerivIcc 0 g (extendIcc (invPerturb g t) y) /
          deltaSlope g t (extendIcc (invPerturb g t) y))) t := by
  have h1 := hasDerivWithinAt_iteratedDerivIcc k hg.1 (extendIcc_invPerturb_mem_Icc g t y)
  have h2 := (hasDerivAt_extendIcc_invPerturb_param hg ht hy).hasDerivWithinAt (s := Set.univ)
  rw [iteratedDerivIcc_zero]
  exact (h1.comp t h2 (fun s _ ↦ extendIcc_invPerturb_mem_Icc g s y)).hasDerivAt Filter.univ_mem

private theorem hasDerivAt_deltaSlope_comp_invPerturb {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {t : ℝ} (ht : t ∈ invParamDomain g)
    {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivAt (fun s : ℝ ↦ deltaSlope g s (extendIcc (invPerturb g s) y))
      (-(iteratedDerivIcc 1 g (extendIcc (invPerturb g t) y) +
        t * (iteratedDerivIcc 2 g (extendIcc (invPerturb g t) y) *
          (iteratedDerivIcc 0 g (extendIcc (invPerturb g t) y) /
            deltaSlope g t (extendIcc (invPerturb g t) y))))) t := by
  have h1 := (hasDerivAt_id t).mul (hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 1)
  have h2 := (hasDerivAt_const t (1 : ℝ)).fun_sub h1
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by dsimp; ring)
  filter_upwards with s; simp [deltaSlope_def, iteratedDerivIcc_one]

private theorem deltaSlope_invPerturb_ne_zero {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) (y : ℝ) :
    deltaSlope g t (extendIcc (invPerturb g t) y) ≠ 0 :=
  deltaSlope_ne_zero hg.1 ht (extendIcc_invPerturb_mem_Icc g t y)

theorem hasDerivAt_invFirstParamDeriv {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivAt (fun s : ℝ ↦ invFirstParamDeriv g s y) (invSecondParamDeriv g t y) t := by
  have hd_ne := deltaSlope_invPerturb_ne_zero hg ht y
  have h0 := hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 0
  have hd := hasDerivAt_deltaSlope_comp_invPerturb hg ht hy
  refine (h0.div hd hd_ne).congr_deriv ?_
  dsimp [invSecondParamDeriv, invParamCoeff2]; field_simp [hd_ne]; ring

theorem hasDerivAt_invSecondParamDeriv {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivAt (fun s : ℝ ↦ invSecondParamDeriv g s y) (invThirdParamDeriv g t y) t := by
  have hd_ne := deltaSlope_invPerturb_ne_zero hg ht y
  have hd := hasDerivAt_deltaSlope_comp_invPerturb hg ht hy
  have hnum :=
    ((((hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 0).const_mul 2).mul
      (hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 1)).mul hd).add
      (((hasDerivAt_id t).mul ((hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 0).pow 2)).mul
        (hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 2))
  refine (hnum.div (hd.pow 3) (pow_ne_zero 3 hd_ne)).congr_deriv ?_
  dsimp [invThirdParamDeriv, invParamCoeff3]; field_simp [hd_ne]; ring

private theorem hasDerivAt_invSpatialCoeff0 {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivAt (fun s : ℝ ↦ 1 / deltaSlope g s (extendIcc (invPerturb g s) y))
      (invSpatialCoeff1 g t (extendIcc (invPerturb g t) y)) t := by
  have hd_ne := deltaSlope_invPerturb_ne_zero hg ht y
  have hd := hasDerivAt_deltaSlope_comp_invPerturb hg ht hy
  refine ((hasDerivAt_const t (1 : ℝ)).div hd hd_ne).congr_deriv ?_
  dsimp [invSpatialCoeff1]; field_simp [hd_ne]; ring

private theorem hasDerivAt_invSpatialCoeff1 {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivAt (fun s : ℝ ↦ invSpatialCoeff1 g s (extendIcc (invPerturb g s) y))
      (invSpatialCoeff2 g t (extendIcc (invPerturb g t) y)) t := by
  have hd_ne := deltaSlope_invPerturb_ne_zero hg ht y
  have hd := hasDerivAt_deltaSlope_comp_invPerturb hg ht hy
  have hnum :=
    ((hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 1).mul hd).add
      (((hasDerivAt_id t).mul (hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 0)).mul
        (hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 2))
  refine (hnum.div (hd.pow 3) (pow_ne_zero 3 hd_ne)).congr_deriv ?_
  dsimp [invSpatialCoeff2]; field_simp [hd_ne]; ring

private theorem hasDerivAt_invSpatialCoeff2 {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivAt (fun s : ℝ ↦ invSpatialCoeff2 g s (extendIcc (invPerturb g s) y))
      (invMixedParamDeriv g t y) t := by
  have hd_ne := deltaSlope_invPerturb_ne_zero hg ht y
  have h0 := hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 0
  have h1 := hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 1
  have h2 := hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 2
  have h3 := hasDerivAt_iteratedDerivIcc_comp_invPerturb hg ht hy 3
  have hd := hasDerivAt_deltaSlope_comp_invPerturb hg ht hy
  have ht1 := hasDerivAt_id t
  have hterm1 := ((h1.pow 2).const_mul 2).mul (hd.pow 2)
  have hterm2 := ((h0.const_mul 2).mul h2).mul (hd.pow 2)
  have hterm3 := ((((ht1.const_mul 6).mul h0).mul h1).mul h2).mul hd
  have hterm4 := ((ht1.mul (h0.pow 2)).mul h3).mul hd
  have hterm5 := (((ht1.pow 2).const_mul 3).mul (h0.pow 2)).mul (h2.pow 2)
  have hnum := (((hterm1.add hterm2).add hterm3).add hterm4).add hterm5
  refine (hnum.div (hd.pow 5) (pow_ne_zero 5 hd_ne)).congr_deriv ?_
  dsimp [invMixedParamDeriv, invParamCoeff3Spatial]; field_simp [hd_ne]; ring

private theorem hasDerivWithinAt_iteratedDerivIcc_comp_invPerturb {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {t : ℝ} (ht : t ∈ invParamDomain g)
    {y : ℝ} (hy : y ∈ Set.Icc 0 1) (k : ℕ) :
    HasDerivWithinAt (fun z : ℝ ↦ iteratedDerivIcc k g (extendIcc (invPerturb g t) z))
      (iteratedDerivIcc (k + 1) g (extendIcc (invPerturb g t) y) *
        (1 / deltaSlope g t (extendIcc (invPerturb g t) y)))
      (Set.Icc 0 1) y :=
  (hasDerivWithinAt_iteratedDerivIcc k hg.1 (extendIcc_invPerturb_mem_Icc g t y)).comp y
    (hasDerivWithinAt_extendIcc_invPerturb hg ht hy)
    (fun z _ ↦ extendIcc_invPerturb_mem_Icc g t z)

private theorem hasDerivWithinAt_deltaSlope_comp_invPerturb {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {t : ℝ} (ht : t ∈ invParamDomain g)
    {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivWithinAt (fun z : ℝ ↦ deltaSlope g t (extendIcc (invPerturb g t) z))
      (-(t * (iteratedDerivIcc 2 g (extendIcc (invPerturb g t) y) *
        (1 / deltaSlope g t (extendIcc (invPerturb g t) y)))))
      (Set.Icc 0 1) y := by
  have h1 := (hasDerivWithinAt_iteratedDerivIcc_comp_invPerturb hg ht hy 1).const_mul t
  have h2 := (hasDerivWithinAt_const y (Set.Icc 0 1) (1 : ℝ)).fun_sub h1
  refine (h2.congr_of_eventuallyEq ?_ (by simp [deltaSlope_def])).congr_deriv (by ring)
  filter_upwards with z; simp [deltaSlope_def]

theorem hasDerivWithinAt_invThirdParamDeriv {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    HasDerivWithinAt (fun z : ℝ ↦ invThirdParamDeriv g t z)
      (invMixedParamDeriv g t y) (Set.Icc 0 1) y := by
  have hd_ne : deltaSlope g t (extendIcc (invPerturb g t) y) ≠ 0 :=
    deltaSlope_ne_zero hg.1 ht (extendIcc_invPerturb_mem_Icc g t y)
  have h0 := hasDerivWithinAt_iteratedDerivIcc_comp_invPerturb hg ht hy 0
  have h1 := hasDerivWithinAt_iteratedDerivIcc_comp_invPerturb hg ht hy 1
  have h2 := hasDerivWithinAt_iteratedDerivIcc_comp_invPerturb hg ht hy 2
  have h3 := hasDerivWithinAt_iteratedDerivIcc_comp_invPerturb hg ht hy 3
  have hd := hasDerivWithinAt_deltaSlope_comp_invPerturb hg ht hy
  have hterm1 := ((h0.const_mul 6).mul (h1.pow 2)).mul (hd.pow 2)
  have hterm2 := (((h0.pow 2).const_mul 3).mul h2).mul (hd.pow 2)
  have hterm3 := ((((h0.pow 2).const_mul (9 * t)).mul h1).mul h2).mul hd
  have hterm4 := (((h0.pow 3).const_mul t).mul h3).mul hd
  have hterm5 := ((h0.pow 3).const_mul (3 * t ^ 2)).mul (h2.pow 2)
  have hnum := (((hterm1.add hterm2).add hterm3).add hterm4).add hterm5
  refine (hnum.div (hd.pow 5) (pow_ne_zero 5 hd_ne)).congr_deriv ?_
  dsimp [invMixedParamDeriv, invParamCoeff3Spatial]; field_simp [hd_ne]; ring

theorem continuousOn_invParamCoeff3 {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) :
    ContinuousOn (fun p : ℝ × ℝ ↦ invParamCoeff3 g p.1 p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) := by
  have hg_cont : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivIcc k g p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) :=
    fun k ↦ (continuousOn_iteratedDerivIcc k hg.1).comp continuousOn_snd fun _ hp ↦ hp.2
  have hd : ContinuousOn (fun p : ℝ × ℝ ↦ deltaSlope g p.1 p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) :=
    continuousOn_const.sub (continuousOn_fst.mul
      ((continuousOn_derivIcc hg.1).comp continuousOn_snd fun _ hp ↦ hp.2))
  have h0 := hg_cont 0; have h1 := hg_cont 1; have h2 := hg_cont 2; have h3 := hg_cont 3
  have ht : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (invParamDomain g ×ˢ Set.Icc 0 1) :=
    continuousOn_fst
  have t1 := (((continuousOn_const (c := (6 : ℝ))).mul h0).mul (h1.pow 2)).mul (hd.pow 2)
  have t2 := (((continuousOn_const (c := (3 : ℝ))).mul (h0.pow 2)).mul h2).mul (hd.pow 2)
  have t3 := (((((continuousOn_const (c := (9 : ℝ))).mul ht).mul (h0.pow 2)).mul h1).mul h2).mul hd
  have t4 := ((ht.mul (h0.pow 3)).mul h3).mul hd
  have t5 := (((continuousOn_const (c := (3 : ℝ))).mul (ht.pow 2)).mul (h0.pow 3)).mul (h2.pow 2)
  refine ((((t1.add t2).add t3).add t4).add t5).div (hd.pow 5) ?_
  rintro ⟨s, x⟩ ⟨hs, hx⟩; exact pow_ne_zero 5 (deltaSlope_ne_zero hg.1 hs hx)

theorem continuousOn_invParamCoeff3Spatial {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection) :
    ContinuousOn (fun p : ℝ × ℝ ↦ invParamCoeff3Spatial g p.1 p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) := by
  have hg_cont : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDerivIcc k g p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) :=
    fun k ↦ (continuousOn_iteratedDerivIcc k hg.1).comp continuousOn_snd fun _ hp ↦ hp.2
  have hd : ContinuousOn (fun p : ℝ × ℝ ↦ deltaSlope g p.1 p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) :=
    continuousOn_const.sub (continuousOn_fst.mul
      ((continuousOn_derivIcc hg.1).comp continuousOn_snd fun _ hp ↦ hp.2))
  have h0 := hg_cont 0; have h1 := hg_cont 1; have h2 := hg_cont 2
  have h3 := hg_cont 3; have h4 := hg_cont 4
  have ht : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (invParamDomain g ×ˢ Set.Icc 0 1) :=
    continuousOn_fst
  have t1 := ((continuousOn_const (c := (6 : ℝ))).mul (h1.pow 3)).mul (hd.pow 3)
  have t2 := ((((continuousOn_const (c := (18 : ℝ))).mul h0).mul h1).mul h2).mul (hd.pow 3)
  have t3 := (((continuousOn_const (c := (3 : ℝ))).mul (h0.pow 2)).mul h3).mul (hd.pow 3)
  have t4 :=
    (((((continuousOn_const (c := (36 : ℝ))).mul ht).mul h0).mul (h1.pow 2)).mul h2).mul (hd.pow 2)
  have t5 :=
    ((((continuousOn_const (c := (18 : ℝ))).mul ht).mul (h0.pow 2)).mul (h2.pow 2)).mul (hd.pow 2)
  have t6 :=
    (((((continuousOn_const (c := (12 : ℝ))).mul ht).mul (h0.pow 2)).mul h1).mul h3).mul (hd.pow 2)
  have t7 := ((ht.mul (h0.pow 3)).mul h4).mul (hd.pow 2)
  have t8 :=
    (((((continuousOn_const (c := (45 : ℝ))).mul (ht.pow 2)).mul (h0.pow 2)).mul h1).mul
      (h2.pow 2)).mul hd
  have t9 :=
    (((((continuousOn_const (c := (10 : ℝ))).mul (ht.pow 2)).mul (h0.pow 3)).mul h2).mul h3).mul hd
  have t10 := (((continuousOn_const (c := (15 : ℝ))).mul (ht.pow 3)).mul (h0.pow 3)).mul (h2.pow 3)
  refine (((((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).div
    (hd.pow 7) ?_
  rintro ⟨s, x⟩ ⟨hs, hx⟩; exact pow_ne_zero 7 (deltaSlope_ne_zero hg.1 hs hx)

theorem continuousOn_invThirdParamDeriv_joint {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) :
    ContinuousOn (fun p : ℝ × ℝ ↦ invThirdParamDeriv g p.1 p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) :=
  ContinuousOn.comp (g := fun p : ℝ × ℝ ↦ invParamCoeff3 g p.1 p.2)
    (f := fun p : ℝ × ℝ ↦ (p.1, extendIcc (invPerturb g p.1) p.2))
    (continuousOn_invParamCoeff3 hg)
    (continuousOn_fst.prodMk (continuousOn_invPerturb_joint hg))
    fun ⟨s, y⟩ ⟨hs, _⟩ ↦ ⟨hs, extendIcc_invPerturb_mem_Icc g s y⟩

theorem continuousOn_invMixedParamDeriv_joint {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) :
    ContinuousOn (fun p : ℝ × ℝ ↦ invMixedParamDeriv g p.1 p.2)
      (invParamDomain g ×ˢ Set.Icc 0 1) :=
  ContinuousOn.comp (g := fun p : ℝ × ℝ ↦ invParamCoeff3Spatial g p.1 p.2)
    (f := fun p : ℝ × ℝ ↦ (p.1, extendIcc (invPerturb g p.1) p.2))
    (continuousOn_invParamCoeff3Spatial hg)
    (continuousOn_fst.prodMk (continuousOn_invPerturb_joint hg))
    fun ⟨s, y⟩ ⟨hs, _⟩ ↦ ⟨hs, extendIcc_invPerturb_mem_Icc g s y⟩

/-! ### 6. Second-order Taylor expansion, integral remainder, and uniform $C^1$ bound -/

/-- The $C^1$ norm $\|f\|_{C^1} := \max\{\|f\|_\infty, \|f'\|_\infty\}$ on $C([0, 1])$. -/
noncomputable def normC1 (f : C(unitInterval, ℝ)) : ℝ :=
  max ‖f‖ ‖smoothDeriv f‖

theorem normC1_def (f : C(unitInterval, ℝ)) :
    normC1 f = max ‖f‖ ‖smoothDeriv f‖ := rfl

theorem norm_le_normC1 (f : C(unitInterval, ℝ)) : ‖f‖ ≤ normC1 f := le_max_left _ _

theorem norm_smoothDeriv_le_normC1 (f : C(unitInterval, ℝ)) :
    ‖smoothDeriv f‖ ≤ normC1 f := le_max_right _ _

theorem normC1_nonneg (f : C(unitInterval, ℝ)) : 0 ≤ normC1 f :=
  le_trans (norm_nonneg f) (norm_le_normC1 f)

/-- The second-order Taylor remainder
$R_g(t, \cdot) := F_g(t, \cdot) - (E + t g + t^2 g g')$. -/
noncomputable def invRemainder (g : C(unitInterval, ℝ)) (t : ℝ) : C(unitInterval, ℝ) :=
  invPerturb g t - (equalityCurve + t • g + t ^ 2 • (g * smoothDeriv g))

theorem invRemainder_def (g : C(unitInterval, ℝ)) (t : ℝ) :
    invRemainder g t = invPerturb g t - (equalityCurve + t • g + t ^ 2 • (g * smoothDeriv g)) :=
  rfl

/-- The second-order Taylor expansion `\eqref{eq:inverse-taylor}`:
$F_g(t, \cdot) = E + t g + t^2 g g' + R_g(t, \cdot)$. -/
theorem invPerturb_eq_taylor (g : C(unitInterval, ℝ)) (t : ℝ) :
    invPerturb g t = equalityCurve + t • g + t ^ 2 • (g * smoothDeriv g) + invRemainder g t := by
  simp [invRemainder]

@[simp]
theorem invRemainder_zero (g : C(unitInterval, ℝ)) : invRemainder g 0 = 0 := by
  ext y; simp [invRemainder]

theorem invRemainder_mem_smoothDirection {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) :
    invRemainder g t ∈ SmoothDirection := by
  have h1 := invPerturb_sub_equalityCurve_mem_smoothDirection hg ht
  have h2 := SmoothDirection.smul_mem t hg
  have h3 := SmoothDirection.smul_mem (t ^ 2)
    (mul_mem_smoothDirection hg (smoothDeriv_mem_smoothIcc g))
  have heq : invRemainder g t =
      (invPerturb g t - equalityCurve) - t • g - t ^ 2 • (g * smoothDeriv g) := by
    ext y; dsimp [invRemainder]; ring
  rw [heq]
  exact SmoothDirection.sub_mem (SmoothDirection.sub_mem h1 h2) h3

private theorem taylor_two_integral_remainder {S : Set ℝ} (hS_conv : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    {f₀ f₁ f₂ f₃ : ℝ → ℝ}
    (hf₀ : ∀ s ∈ S, HasDerivAt f₀ (f₁ s) s)
    (hf₁ : ∀ s ∈ S, HasDerivAt f₁ (f₂ s) s)
    (hf₂ : ∀ s ∈ S, HasDerivAt f₂ (f₃ s) s)
    (hf₃ : ContinuousOn f₃ S)
    {t : ℝ} (ht : t ∈ S) :
    f₀ t - (f₀ 0 + t * f₁ 0 + t ^ 2 / 2 * f₂ 0) =
      t ^ 3 / 2 * ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * f₃ (r * t) := by
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, r * t ∈ S := fun r hr ↦ by
    simpa using hS_conv h0 ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  let Φ : ℝ → ℝ := fun r ↦
    f₀ (r * t) + t * (1 - r) * f₁ (r * t) + t ^ 2 / 2 * (1 - r) ^ 2 * f₂ (r * t)
  have hderiv : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt Φ (t ^ 3 / 2 * ((1 - r) ^ 2 * f₃ (r * t))) r := by
    intro r hr
    have hrt : r * t ∈ S := hseg r hr
    have hinner : HasDerivAt (fun r : ℝ ↦ r * t) t r := by
      simpa using (hasDerivAt_id r).mul_const t
    have h1mr : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
    have hd0 := (hf₀ (r * t) hrt).comp r hinner
    have hd1 := (hf₁ (r * t) hrt).comp r hinner
    have hd2 := (hf₂ (r * t) hrt).comp r hinner
    refine ((hd0.add ((h1mr.const_mul t).mul hd1)).add
      (((h1mr.pow 2).const_mul (t ^ 2 / 2)).mul hd2)).congr_deriv (by dsimp; ring)
  have hcont_Φ : ContinuousOn Φ (Set.Icc 0 1) :=
    fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt
  have hcont_int : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ 2 * f₃ (r * t)) (Set.Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).pow 2).mul
      (ContinuousOn.comp (g := f₃) (f := fun r : ℝ ↦ r * t) hf₃ (by fun_prop) hseg)
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ t ^ 3 / 2 * ((1 - r) ^ 2 * f₃ (r * t))) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_const.mul hcont_int
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_Φ
    (fun r hr ↦ hderiv r (Set.Ioo_subset_Icc_self hr)) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]; dsimp [Φ]; simp only [one_mul, zero_mul, sub_self, sub_zero]; ring

/-- The integral remainder representation `\eqref{eq:inverse-integral-remainder}` for
$R_g(t, y)$. -/
theorem invRemainder_eq_integral {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) (y : unitInterval) :
    invRemainder g t y =
      t ^ 3 / 2 * ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * invThirdParamDeriv g (r * t) y := by
  have hy : (y : ℝ) ∈ Set.Icc 0 1 := y.2
  have hcont : ContinuousOn (fun s : ℝ ↦ invThirdParamDeriv g s y) (invParamDomain g) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ ↦ invThirdParamDeriv g p.1 p.2)
      (f := fun s : ℝ ↦ (s, (y : ℝ))) (continuousOn_invThirdParamDeriv_joint hg)
      (by fun_prop) fun s hs ↦ ⟨hs, hy⟩
  have htaylor := taylor_two_integral_remainder (convex_invParamDomain g)
    (zero_mem_invParamDomain g)
    (f₀ := fun s ↦ extendIcc (invPerturb g s) y)
    (f₁ := fun s ↦ invFirstParamDeriv g s y)
    (f₂ := fun s ↦ invSecondParamDeriv g s y)
    (f₃ := fun s ↦ invThirdParamDeriv g s y)
    (fun s hs ↦ hasDerivAt_extendIcc_invPerturb_param hg hs hy)
    (fun s hs ↦ hasDerivAt_invFirstParamDeriv hg hs hy)
    (fun s hs ↦ hasDerivAt_invSecondParamDeriv hg hs hy)
    hcont ht
  rw [← htaylor]
  simp only [invRemainder, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, equalityCurve_apply,
    smoothDeriv_apply_of_mem_smoothIcc hg.1, invPerturb_zero_left, extendIcc_coe,
    invFirstParamDeriv_zero g hy, invSecondParamDeriv_zero g hy]
  ring

private theorem derivIcc_taylorPoly {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    (t : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    derivIcc (equalityCurve + t • g + t ^ 2 • (g * smoothDeriv g)) y =
      1 + t * derivIcc g y +
        t ^ 2 * (derivIcc g y ^ 2 + extendIcc g y * iteratedDerivIcc 2 g y) := by
  have h1 : HasDerivWithinAt (extendIcc equalityCurve) 1 (Set.Icc 0 1) y :=
    (hasDerivWithinAt_id y (Set.Icc 0 1)).congr
      (fun _ hz ↦ extendIcc_equalityCurve_of_mem hz)
      (extendIcc_equalityCurve_of_mem hy)
  have h2 : HasDerivWithinAt (extendIcc g) (derivIcc g y) (Set.Icc 0 1) y :=
    hasDerivWithinAt_extendIcc hg.1 hy
  have h3 : HasDerivWithinAt (extendIcc (smoothDeriv g))
      (iteratedDerivIcc 2 g y) (Set.Icc 0 1) y :=
    (hasDerivWithinAt_iteratedDerivIcc 1 hg.1 hy).congr
      (fun _ hz ↦ by rw [iteratedDerivIcc_one, extendIcc_smoothDeriv_of_mem_smoothIcc hg.1 hz])
      (by rw [iteratedDerivIcc_one, extendIcc_smoothDeriv_of_mem_smoothIcc hg.1 hy])
  have hcomb : HasDerivWithinAt
      (fun y : ℝ ↦ extendIcc equalityCurve y + t * extendIcc g y +
        t ^ 2 * (extendIcc g y * extendIcc (smoothDeriv g) y))
      (1 + t * derivIcc g y +
        t ^ 2 * (derivIcc g y ^ 2 + extendIcc g y * iteratedDerivIcc 2 g y))
      (Set.Icc 0 1) y :=
    ((h1.fun_add (h2.const_mul t)).fun_add ((h2.mul h3).const_mul (t ^ 2))).congr_deriv (by
      rw [extendIcc_smoothDeriv_of_mem_smoothIcc hg.1 hy]; ring)
  exact hcomb.derivWithin (uniqueDiffOn_Icc_zero_one y hy)

private theorem derivIcc_invRemainder {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    derivIcc (invRemainder g t) y =
      1 / deltaSlope g t (extendIcc (invPerturb g t) y) -
        (1 + t * derivIcc g y +
          t ^ 2 * (derivIcc g y ^ 2 + extendIcc g y * iteratedDerivIcc 2 g y)) := by
  have h1 := hasDerivWithinAt_extendIcc_invPerturb hg ht hy
  have hpoly_mem : equalityCurve + t • g + t ^ 2 • (g * smoothDeriv g) ∈ SmoothIcc :=
    add_mem_smoothIcc (add_mem_smoothIcc equalityCurve_mem_smoothIcc (smul_mem_smoothIcc t hg.1))
      (smul_mem_smoothIcc (t ^ 2) (mul_mem_smoothIcc hg.1 (smoothDeriv_mem_smoothIcc g)))
  have h2 := hasDerivWithinAt_extendIcc hpoly_mem hy
  rw [derivIcc_taylorPoly hg t hy] at h2
  exact (h1.fun_sub h2).derivWithin (uniqueDiffOn_Icc_zero_one y hy)

/-- The spatial derivative integral remainder representation:
$\partial_y R_g(t, y) = \frac{t^3}{2} \int_0^1 (1 - r)^2 \partial_y \partial_t^3 F_g(r t, y)\,dr$.
-/
theorem derivIcc_invRemainder_eq_integral {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {t : ℝ} (ht : t ∈ invParamDomain g) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    derivIcc (invRemainder g t) y =
      t ^ 3 / 2 * ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * invMixedParamDeriv g (r * t) y := by
  have hcont : ContinuousOn (fun s : ℝ ↦ invMixedParamDeriv g s y) (invParamDomain g) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ ↦ invMixedParamDeriv g p.1 p.2)
      (f := fun s : ℝ ↦ (s, y)) (continuousOn_invMixedParamDeriv_joint hg)
      (by fun_prop) fun s hs ↦ ⟨hs, hy⟩
  have htaylor := taylor_two_integral_remainder (convex_invParamDomain g)
    (zero_mem_invParamDomain g)
    (f₀ := fun s ↦ 1 / deltaSlope g s (extendIcc (invPerturb g s) y))
    (f₁ := fun s ↦ invSpatialCoeff1 g s (extendIcc (invPerturb g s) y))
    (f₂ := fun s ↦ invSpatialCoeff2 g s (extendIcc (invPerturb g s) y))
    (f₃ := fun s ↦ invMixedParamDeriv g s y)
    (fun s hs ↦ hasDerivAt_invSpatialCoeff0 hg hs hy)
    (fun s hs ↦ hasDerivAt_invSpatialCoeff1 hg hs hy)
    (fun s hs ↦ hasDerivAt_invSpatialCoeff2 hg hs hy)
    hcont ht
  rw [derivIcc_invRemainder hg ht hy, ← htaylor]
  simp only [invPerturb_zero_left, extendIcc_equalityCurve_of_mem hy, deltaSlope_zero_left,
    div_one, invSpatialCoeff1, invSpatialCoeff2, iteratedDerivIcc_zero, iteratedDerivIcc_one]
  ring

/-- The uniform remainder constant
$C(g, K) := \frac{1}{6} \sup_{(s, y) \in K \times [0, 1]}
\max\{|\partial_t^3 F_g(s, y)|, |\partial_y \partial_t^3 F_g(s, y)|\}$
on a parameter set $K$. -/
noncomputable def invRemainderConst (g : C(unitInterval, ℝ)) (K : Set ℝ) : ℝ :=
  (1 / 6 : ℝ) *
    sSup ((fun p : ℝ × ℝ ↦ max |invThirdParamDeriv g p.1 p.2| |invMixedParamDeriv g p.1 p.2|) ''
      (K ×ˢ Set.Icc 0 1))

theorem invRemainderConst_def (g : C(unitInterval, ℝ)) (K : Set ℝ) :
    invRemainderConst g K =
      (1 / 6 : ℝ) *
        sSup ((fun p : ℝ × ℝ ↦ max |invThirdParamDeriv g p.1 p.2| |invMixedParamDeriv g p.1 p.2|) ''
          (K ×ˢ Set.Icc 0 1)) :=
  rfl

/-- The symmetric-interval remainder constant $C(g, \rho) := C(g, [-\rho, \rho])$. -/
noncomputable def invRemainderConstSymm (g : C(unitInterval, ℝ)) (ρ : ℝ) : ℝ :=
  invRemainderConst g (Set.Icc (-ρ) ρ)

theorem invRemainderConstSymm_def (g : C(unitInterval, ℝ)) (ρ : ℝ) :
    invRemainderConstSymm g ρ = invRemainderConst g (Set.Icc (-ρ) ρ) := rfl

private theorem isCompact_image_invRemainderIntegrand {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {K : Set ℝ} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ invParamDomain g) :
    IsCompact
      ((fun p : ℝ × ℝ ↦ max |invThirdParamDeriv g p.1 p.2| |invMixedParamDeriv g p.1 p.2|) ''
        (K ×ˢ Set.Icc 0 1)) := by
  have hsub : K ×ˢ Set.Icc (0 : ℝ) 1 ⊆ invParamDomain g ×ˢ Set.Icc 0 1 :=
    Set.prod_mono hK_sub Set.Subset.rfl
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ |invThirdParamDeriv g p.1 p.2|) (K ×ˢ Set.Icc 0 1) :=
    continuous_abs.comp_continuousOn ((continuousOn_invThirdParamDeriv_joint hg).mono hsub)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ |invMixedParamDeriv g p.1 p.2|) (K ×ˢ Set.Icc 0 1) :=
    continuous_abs.comp_continuousOn ((continuousOn_invMixedParamDeriv_joint hg).mono hsub)
  exact (hK_comp.prod isCompact_Icc).image_of_continuousOn (h1.sup h2)

theorem abs_invThirdParamDeriv_le_six_mul_invRemainderConst {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {K : Set ℝ} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ invParamDomain g) {s : ℝ} (hs : s ∈ K) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |invThirdParamDeriv g s y| ≤ 6 * invRemainderConst g K := by
  have hbdd := (isCompact_image_invRemainderIntegrand hg hK_comp hK_sub).bddAbove
  have hle : max |invThirdParamDeriv g s y| |invMixedParamDeriv g s y| ≤
      sSup ((fun p : ℝ × ℝ ↦ max |invThirdParamDeriv g p.1 p.2| |invMixedParamDeriv g p.1 p.2|) ''
        (K ×ˢ Set.Icc 0 1)) :=
    le_csSup hbdd ⟨(s, y), ⟨hs, hy⟩, rfl⟩
  dsimp [invRemainderConst]; linarith [le_max_left |invThirdParamDeriv g s y|
    |invMixedParamDeriv g s y|]

theorem abs_invMixedParamDeriv_le_six_mul_invRemainderConst {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {K : Set ℝ} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ invParamDomain g) {s : ℝ} (hs : s ∈ K) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |invMixedParamDeriv g s y| ≤ 6 * invRemainderConst g K := by
  have hbdd := (isCompact_image_invRemainderIntegrand hg hK_comp hK_sub).bddAbove
  have hle : max |invThirdParamDeriv g s y| |invMixedParamDeriv g s y| ≤
      sSup ((fun p : ℝ × ℝ ↦ max |invThirdParamDeriv g p.1 p.2| |invMixedParamDeriv g p.1 p.2|) ''
        (K ×ˢ Set.Icc 0 1)) :=
    le_csSup hbdd ⟨(s, y), ⟨hs, hy⟩, rfl⟩
  dsimp [invRemainderConst]; linarith [le_max_right |invThirdParamDeriv g s y|
    |invMixedParamDeriv g s y|]

theorem invRemainderConst_nonneg {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_sub : K ⊆ invParamDomain g) :
    0 ≤ invRemainderConst g K := by
  obtain ⟨s, hs⟩ := hK_ne
  have h := le_trans (abs_nonneg (invThirdParamDeriv g s 0))
    (abs_invThirdParamDeriv_le_six_mul_invRemainderConst hg hK_comp hK_sub hs
      ⟨le_rfl, zero_le_one⟩)
  linarith

private theorem integral_one_sub_sq : ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 = 1 / 3 := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ -(1 - r) ^ 3 / 3) ((1 - r) ^ 2) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
    exact (((h1.pow 3).neg).div_const 3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ 2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ ↦ (1 - r) ^ 2).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ ↦ -(1 - r) ^ 3 / 3) (f' := fun r : ℝ ↦ (1 - r) ^ 2)
    (fun r _ ↦ hderiv r) hint
  rw [hftc]; norm_num

private theorem abs_taylor_integral_le {h : ℝ → ℝ} {C t : ℝ}
    (hbound : ∀ r ∈ Set.Icc (0 : ℝ) 1, |h r| ≤ 6 * C) :
    |t ^ 3 / 2 * ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * h r| ≤ C * |t| ^ 3 := by
  have hint_rhs : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ 2 * (6 * C))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun r : ℝ ↦ (1 - r) ^ 2 * (6 * C)).intervalIntegrable 0 1
  have hnorm_int : ‖∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * h r‖ ≤
      ∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * (6 * C) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint_rhs
    filter_upwards with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (1 - r))]
    exact mul_le_mul_of_nonneg_left (hbound r (Set.Ioc_subset_Icc_self hr)) (sq_nonneg (1 - r))
  rw [intervalIntegral.integral_mul_const, integral_one_sub_sq, Real.norm_eq_abs] at hnorm_int
  rw [abs_mul, abs_div, abs_pow, Nat.abs_ofNat]
  have hnonneg : 0 ≤ |t| ^ 3 / 2 := by positivity
  calc |t| ^ 3 / 2 * |∫ r in (0 : ℝ)..1, (1 - r) ^ 2 * h r|
      ≤ |t| ^ 3 / 2 * (1 / 3 * (6 * C)) := mul_le_mul_of_nonneg_left hnorm_int hnonneg
    _ = C * |t| ^ 3 := by ring

theorem abs_invRemainder_apply_le {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : ℝ) ∈ K)
    (hK_sub : K ⊆ invParamDomain g) {t : ℝ} (ht : t ∈ K) (y : unitInterval) :
    |invRemainder g t y| ≤ invRemainderConst g K * |t| ^ 3 := by
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, r * t ∈ K := fun r hr ↦ by
    simpa using hK_conv h0 ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  rw [invRemainder_eq_integral hg (hK_sub ht) y]
  exact abs_taylor_integral_le fun r hr ↦
    abs_invThirdParamDeriv_le_six_mul_invRemainderConst hg hK_comp hK_sub (hseg r hr) y.2

theorem abs_derivIcc_invRemainder_le {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : ℝ) ∈ K)
    (hK_sub : K ⊆ invParamDomain g) {t : ℝ} (ht : t ∈ K) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    |derivIcc (invRemainder g t) y| ≤ invRemainderConst g K * |t| ^ 3 := by
  have hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, r * t ∈ K := fun r hr ↦ by
    simpa using hK_conv h0 ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  rw [derivIcc_invRemainder_eq_integral hg (hK_sub ht) hy]
  exact abs_taylor_integral_le fun r hr ↦
    abs_invMixedParamDeriv_le_six_mul_invRemainderConst hg hK_comp hK_sub (hseg r hr) hy

theorem norm_invRemainder_le_of_isCompact {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : ℝ) ∈ K)
    (hK_sub : K ⊆ invParamDomain g) {t : ℝ} (ht : t ∈ K) :
    ‖invRemainder g t‖ ≤ invRemainderConst g K * |t| ^ 3 := by
  have hC : 0 ≤ invRemainderConst g K * |t| ^ 3 :=
    mul_nonneg (invRemainderConst_nonneg hg hK_comp ⟨0, h0⟩ hK_sub) (by positivity)
  refine (ContinuousMap.norm_le _ hC).mpr fun y ↦ ?_
  rw [Real.norm_eq_abs]; exact abs_invRemainder_apply_le hg hK_comp hK_conv h0 hK_sub ht y

theorem norm_smoothDeriv_invRemainder_le_of_isCompact {g : C(unitInterval, ℝ)}
    (hg : g ∈ SmoothDirection) {K : Set ℝ} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0 : (0 : ℝ) ∈ K) (hK_sub : K ⊆ invParamDomain g) {t : ℝ} (ht : t ∈ K) :
    ‖smoothDeriv (invRemainder g t)‖ ≤ invRemainderConst g K * |t| ^ 3 := by
  have hC : 0 ≤ invRemainderConst g K * |t| ^ 3 :=
    mul_nonneg (invRemainderConst_nonneg hg hK_comp ⟨0, h0⟩ hK_sub) (by positivity)
  have hrem_smooth : invRemainder g t ∈ SmoothIcc :=
    (invRemainder_mem_smoothDirection hg (hK_sub ht)).1
  refine (ContinuousMap.norm_le _ hC).mpr fun y ↦ ?_
  rw [Real.norm_eq_abs, smoothDeriv_apply_of_mem_smoothIcc hrem_smooth]
  exact abs_derivIcc_invRemainder_le hg hK_comp hK_conv h0 hK_sub ht y.2

theorem normC1_invRemainder_le_of_isCompact {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {K : Set ℝ} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : ℝ) ∈ K)
    (hK_sub : K ⊆ invParamDomain g) {t : ℝ} (ht : t ∈ K) :
    normC1 (invRemainder g t) ≤ invRemainderConst g K * |t| ^ 3 :=
  max_le (norm_invRemainder_le_of_isCompact hg hK_comp hK_conv h0 hK_sub ht)
    (norm_smoothDeriv_invRemainder_le_of_isCompact hg hK_comp hK_conv h0 hK_sub ht)

/-- Nonnegativity of $C(g, [a, b])$ for a compact interval $[a, b] \subseteq I_g$ with
$a \le 0 \le b$. -/
theorem invRemainderConst_Icc_nonneg {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hsub : Set.Icc a b ⊆ invParamDomain g) :
    0 ≤ invRemainderConst g (Set.Icc a b) :=
  invRemainderConst_nonneg hg isCompact_Icc ⟨0, ha, hb⟩ hsub

/-- Uniform $C^1$ remainder bound `\eqref{eq:inverse-C1-remainder}` on a compact interval
$K = [a, b] \subseteq I_g$ with $a \le 0 \le b$:
$\|R_g(t, \cdot)\|_{C^1} \le C(g, K) |t|^3$. -/
theorem normC1_invRemainder_le {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hsub : Set.Icc a b ⊆ invParamDomain g)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    normC1 (invRemainder g t) ≤ invRemainderConst g (Set.Icc a b) * |t| ^ 3 :=
  normC1_invRemainder_le_of_isCompact hg isCompact_Icc (convex_Icc a b) ⟨ha, hb⟩ hsub ht

theorem norm_invRemainder_le {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hsub : Set.Icc a b ⊆ invParamDomain g)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖invRemainder g t‖ ≤ invRemainderConst g (Set.Icc a b) * |t| ^ 3 :=
  norm_invRemainder_le_of_isCompact hg isCompact_Icc (convex_Icc a b) ⟨ha, hb⟩ hsub ht

theorem norm_smoothDeriv_invRemainder_le {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hsub : Set.Icc a b ⊆ invParamDomain g)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖smoothDeriv (invRemainder g t)‖ ≤ invRemainderConst g (Set.Icc a b) * |t| ^ 3 :=
  norm_smoothDeriv_invRemainder_le_of_isCompact hg isCompact_Icc (convex_Icc a b) ⟨ha, hb⟩ hsub ht

/-- Symmetric-interval $C^1$ remainder bound `\eqref{eq:inverse-C1-remainder}` for $|t| \le \rho$
when $\rho > 0$ and $\rho \|g'\|_\infty < 1$:
$\|R_g(t, \cdot)\|_{C^1} \le C(g, \rho) |t|^3$. -/
theorem normC1_invRemainder_le_symm {g : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {ρ : ℝ} (hρ_pos : 0 ≤ ρ) (hρ : ρ * ‖smoothDeriv g‖ < 1)
    {t : ℝ} (ht : |t| ≤ ρ) :
    normC1 (invRemainder g t) ≤ invRemainderConstSymm g ρ * |t| ^ 3 :=
  normC1_invRemainder_le hg (neg_nonpos.mpr hρ_pos) hρ_pos
    (Icc_subset_invParamDomain_of_mul_norm_lt_one hg hρ) (abs_le.mp ht)

/-- Scalar remainder bound `\eqref{eq:inverse-scalar-remainder}` for any functional $\Lambda$
satisfying $|\Lambda(h)| \le C_q \|h'\|_\infty$ on $V$. -/
theorem abs_apply_invRemainder_le {g q : C(unitInterval, ℝ)} (hg : g ∈ SmoothDirection)
    {Λ : C(unitInterval, ℝ) → ℝ}
    (hΛ : ∀ h ∈ SmoothDirection, |Λ h| ≤ refScaleConst q * ‖smoothDeriv h‖)
    (hCq : 0 ≤ refScaleConst q)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hsub : Set.Icc a b ⊆ invParamDomain g)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |Λ (invRemainder g t)| ≤
      refScaleConst q * invRemainderConst g (Set.Icc a b) * |t| ^ 3 := by
  have hrem := invRemainder_mem_smoothDirection hg (hsub ht)
  calc |Λ (invRemainder g t)|
      ≤ refScaleConst q * ‖smoothDeriv (invRemainder g t)‖ := hΛ (invRemainder g t) hrem
    _ ≤ refScaleConst q * (invRemainderConst g (Set.Icc a b) * |t| ^ 3) :=
        mul_le_mul_of_nonneg_left (norm_smoothDeriv_invRemainder_le hg ha hb hsub ht) hCq
    _ = refScaleConst q * invRemainderConst g (Set.Icc a b) * |t| ^ 3 := by ring

end Papers.arxiv_2610_40312
