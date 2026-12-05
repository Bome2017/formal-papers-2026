module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Rusu, Gabriela Ileana Sebe, and Dan Lascu, "Limit Theorems for $\theta$-expansions and the
Failure of the Strong Law", arXiv:2601.13296 (arXiv:2601.13296v1),
https://arxiv.org/abs/2601.13296. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_13296.DigitDistribution
public import PaperLib.Probability.CentralLimitTheorem.PsiMixingLaws

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Gibbs–Markov Properties, Exponential $\psi$-Mixing, and Covariance Bound

This module establishes the Gibbs–Markov regularity properties of the generalized Gauss map
$T_\theta$ on $[0, \theta]$ (uniform expansion, Markov partition, bounded invariant density
equivalent to Lebesgue measure, and bounded distortion on $n$-cylinders), proves exponential
multiplicative $\psi$-mixing of the $\theta$-expansion digit process under $\gamma_\theta$, and
records the general $L^2$ covariance inequality for $\psi$-mixing sequences, all under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2601_13296.hasDerivAt_thetaGaussMap_of_mem_Ioo`,
  `Papers.arxiv_2601_13296.deriv_thetaGaussMap_of_mem_Ioo`,
  `Papers.arxiv_2601_13296.inv_sq_le_abs_deriv_thetaGaussMap`,
  `Papers.arxiv_2601_13296.one_lt_abs_deriv_thetaGaussMap`,
  `Papers.arxiv_2601_13296.bijOn_thetaGaussMap_thetaCylinder1`,
  `Papers.arxiv_2601_13296.bijOn_thetaGaussMap_Ioo`: uniform expansion and Markov partition
  properties on rank-1 cylinders.
- `Papers.arxiv_2601_13296.thetaGaussDensity_bounds`,
  `Papers.arxiv_2601_13296.thetaGaussMeasure_absolutelyContinuous_volume`,
  `Papers.arxiv_2601_13296.volume_restrict_Icc_absolutelyContinuous_thetaGaussMeasure`: strict
  positivity and boundedness of $h_\theta$ on $[0, \theta]$ and mutual absolute continuity with
  Lebesgue measure on $[0, \theta]$.
- `Papers.arxiv_2601_13296.thetaOpenCylinder`,
  `Papers.arxiv_2601_13296.thetaOpenCylinder_subset_digit_cylinder`,
  `Papers.arxiv_2601_13296.hasDerivAt_iterate_thetaGaussMap_on_thetaOpenCylinder`,
  `Papers.arxiv_2601_13296.deriv_iterate_thetaGaussMap_on_thetaOpenCylinder`,
  `Papers.arxiv_2601_13296.bounded_distortion_iterate_thetaGaussMap`: open $n$-cylinders,
  exact derivative of $T_\theta^n$, and uniform bounded distortion with constant $4 / \theta$.
- `Papers.arxiv_2601_13296.thetaPsiRate`,
  `Papers.arxiv_2601_13296.isPsiMixing_thetaDigit`,
  `Papers.arxiv_2601_13296.psiMixing_thetaGaussMap`: exponential $\psi$-mixing of the digit
  sequence $(\ell_n)_{n \ge 1}$ under $\gamma_\theta$ with summable geometric coefficients.
- `Papers.arxiv_2601_13296.psiMixing_covariance_bound`,
  `Papers.arxiv_2601_13296.psiMixing_covariance_bound_stationary`: general and stationary $L^2$
  covariance inequalities for $\psi$-mixing sequences.

## Source correspondence

- Source paper: `RSL-2025.tex` (`arXiv:2601.13296v1`):
  - Section 2.2, Proposition `\label{prop:mixing}` (`RSL-2025.tex:254-355`):
    - Part (a) (`RSL-2025.tex:272-275`): `hasDerivAt_thetaGaussMap_of_mem_Ioo`,
      `inv_sq_le_abs_deriv_thetaGaussMap`, `bijOn_thetaGaussMap_thetaCylinder1`,
      `bijOn_thetaGaussMap_Ioo`.
    - Part (b) (`RSL-2025.tex:277-283`): `thetaGaussDensity_bounds`,
      `thetaGaussMeasure_absolutelyContinuous_volume`,
      `volume_restrict_Icc_absolutelyContinuous_thetaGaussMeasure`.
    - Part (c) `\eqref{eq:distortion}` (`RSL-2025.tex:285-355`): `thetaOpenCylinder`,
      `hasDerivAt_iterate_thetaGaussMap_on_thetaOpenCylinder`,
      `bounded_distortion_iterate_thetaGaussMap`.
    - `\eqref{eq:psimixing}` (`RSL-2025.tex:254-261`): `thetaPsiRate`, `isPsiMixing_thetaDigit`,
      `psiMixing_thetaGaussMap`.
  - Section 3, Proposition `\label{prop:covariance-bound}` (`RSL-2025.tex:494-504`):
    `psiMixing_covariance_bound`, `psiMixing_covariance_bound_stationary`.

## Formalization Notes

- In the proof of `\label{prop:mixing}` (`RSL-2025.tex:346-352`, `arXiv:2601.13296v1`), the
  intermediate sum $\sum_{j=0}^{n-1} \theta(i_{j+1} + 1)\beta^{-(n-j)}$ is unbounded across
  admissible cylinders (`Papers.arxiv_2601_13296.erratum_distortion_sum_unbounded` in
  `Errata.lean`; Item 2 of `README.md#formalization-notes`). Both `\eqref{eq:distortion}` and
  `\eqref{eq:psimixing}`
  hold as stated and are proved directly here via `bounded_distortion_iterate_thetaGaussMap` and
  `psiMixing_thetaGaussMap`.
-/

public section

namespace Papers.arxiv_2601_13296

open GenContFract ProbabilityTheory Filter Function MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

/-! ### 1. Uniform Expansion and Markov Partition -/

section UniformExpansionAndMarkov

/-- On the open interior of the rank-1 cylinder `thetaCylinder1 θ i` (`0 < θ`, `1 ≤ i`),
`thetaGaussMap θ` has derivative `-1 / x ^ 2`. -/
theorem hasDerivAt_thetaGaussMap_of_mem_Ioo {θ : ℝ} (hθ : 0 < θ) {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / (θ * ((i : ℝ) + 1))) (1 / (θ * (i : ℝ)))) :
    HasDerivAt (thetaGaussMap θ) (-1 / x ^ 2) x := by
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hxpos : 0 < x := lt_trans (div_pos one_pos (mul_pos hθ hi1)) hx.1
  have heq : thetaGaussMap θ =ᶠ[𝓝 x] fun t : ℝ ↦ 1 / t - θ * (i : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
      thetaGaussMap_eq_sub_on_thetaCylinder1 hθ hi
        ((mem_thetaCylinder1_iff _ _ _).mpr ⟨ht.1, ht.2.le⟩)
  have hderiv : HasDerivAt (fun t : ℝ ↦ 1 / t - θ * (i : ℝ)) (-1 / x ^ 2) x := by
    have hinv := ((hasDerivAt_id x).inv hxpos.ne').sub_const (θ * (i : ℝ))
    convert hinv using 1
    · ext t; simp [one_div]
    · simp [neg_div]
  exact hderiv.congr_of_eventuallyEq heq

/-- Explicit derivative `deriv (thetaGaussMap θ) x = -1 / x ^ 2` on the open interior of
`thetaCylinder1 θ i` (`0 < θ`, `1 ≤ i`). -/
theorem deriv_thetaGaussMap_of_mem_Ioo {θ : ℝ} (hθ : 0 < θ) {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / (θ * ((i : ℝ) + 1))) (1 / (θ * (i : ℝ)))) :
    deriv (thetaGaussMap θ) x = -1 / x ^ 2 :=
  (hasDerivAt_thetaGaussMap_of_mem_Ioo hθ hi hx).deriv

/-- Uniform expansion lower bound `1 / θ ^ 2 ≤ |deriv (thetaGaussMap θ) x|` on the interior of
`thetaCylinder1 θ i` whenever `x ≤ θ`. -/
theorem inv_sq_le_abs_deriv_thetaGaussMap {θ : ℝ} (hθ : 0 < θ) {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / (θ * ((i : ℝ) + 1))) (1 / (θ * (i : ℝ)))) (hxθ : x ≤ θ) :
    1 / θ ^ 2 ≤ |deriv (thetaGaussMap θ) x| := by
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hxpos : 0 < x := lt_trans (div_pos one_pos (mul_pos hθ hi1)) hx.1
  rw [deriv_thetaGaussMap_of_mem_Ioo hθ hi hx, neg_div, abs_neg,
    abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hxpos))]
  exact one_div_le_one_div_of_le (sq_pos_of_pos hxpos) (sq_le_sq' (by linarith) hxθ)

/-- Strict uniform expansion `1 < 1 / θ ^ 2 ≤ |deriv (thetaGaussMap θ) x|` on every admissible
branch `i ≥ m` when `0 < θ < 1` and `θ ^ 2 = 1 / m`. -/
theorem one_lt_abs_deriv_thetaGaussMap {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {i : ℕ} (hi : m ≤ i) {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / (θ * ((i : ℝ) + 1))) (1 / (θ * (i : ℝ)))) :
    1 < 1 / θ ^ 2 ∧ 1 / θ ^ 2 ≤ |deriv (thetaGaussMap θ) x| := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmθ : 1 / (θ * (m : ℝ)) = θ := by
    have hmθ2 : (m : ℝ) * θ ^ 2 = 1 := by rw [hθm, mul_one_div_cancel hmpos.ne']
    field_simp [hθ.ne', hmpos.ne']; nlinarith
  have hxθ : x ≤ θ := by
    have hle : 1 / (θ * (i : ℝ)) ≤ 1 / (θ * (m : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos hθ hmpos)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hθ.le)
    exact hx.2.le.trans (hle.trans_eq hmθ)
  have h1 : 1 < 1 / θ ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hθ), one_mul]
    nlinarith
  exact ⟨h1, inv_sq_le_abs_deriv_thetaGaussMap hθ (hm.trans hi) hx hxθ⟩

/-- **Markov partition bijection on rank-1 cylinders**: for `0 < θ` and `1 ≤ i`, `thetaGaussMap θ`
maps `thetaCylinder1 θ i` bijectively onto `[0, θ)`. -/
theorem bijOn_thetaGaussMap_thetaCylinder1 {θ : ℝ} (hθ : 0 < θ) {i : ℕ} (hi : 1 ≤ i) :
    Set.BijOn (thetaGaussMap θ) (thetaCylinder1 θ i) (Set.Ico 0 θ) := by
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  refine ⟨fun x _ ↦ thetaGaussMap_mem_Ico hθ x, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [thetaGaussMap_eq_sub_on_thetaCylinder1 hθ hi hx,
      thetaGaussMap_eq_sub_on_thetaCylinder1 hθ hi hy] at hxy
    have hinv : 1 / x = 1 / y := by linarith
    simpa only [one_div, inv_inj] using hinv
  · intro y hy
    have hden_lo : θ * (i : ℝ) ≤ y + θ * (i : ℝ) := by linarith [hy.1]
    have hden_pos : 0 < y + θ * (i : ℝ) := lt_of_lt_of_le (mul_pos hθ hi0) hden_lo
    have hden_hi : y + θ * (i : ℝ) < θ * ((i : ℝ) + 1) := by linarith [hy.2]
    refine ⟨1 / (y + θ * (i : ℝ)), ?_, ?_⟩
    · rw [mem_thetaCylinder1_iff]
      exact ⟨one_div_lt_one_div_of_lt hden_pos hden_hi,
        one_div_le_one_div_of_le (mul_pos hθ hi0) hden_lo⟩
    · have hmem : 1 / (y + θ * (i : ℝ)) ∈ thetaCylinder1 θ i := by
        rw [mem_thetaCylinder1_iff]
        exact ⟨one_div_lt_one_div_of_lt hden_pos hden_hi,
          one_div_le_one_div_of_le (mul_pos hθ hi0) hden_lo⟩
      rw [thetaGaussMap_eq_sub_on_thetaCylinder1 hθ hi hmem, one_div_one_div]
      ring

/-- **Markov partition bijection on open rank-1 cylinders**: for `0 < θ` and `1 ≤ i`,
`thetaGaussMap θ` maps `(1 / (θ * (i + 1)), 1 / (θ * i))` bijectively onto `(0, θ)`. -/
theorem bijOn_thetaGaussMap_Ioo {θ : ℝ} (hθ : 0 < θ) {i : ℕ} (hi : 1 ≤ i) :
    Set.BijOn (thetaGaussMap θ)
      (Set.Ioo (1 / (θ * ((i : ℝ) + 1))) (1 / (θ * (i : ℝ)))) (Set.Ioo 0 θ) := by
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · have hmem : x ∈ thetaCylinder1 θ i := (mem_thetaCylinder1_iff _ _ _).mpr ⟨hx.1, hx.2.le⟩
    have hxpos : 0 < x := lt_trans (div_pos one_pos (mul_pos hθ (by positivity))) hx.1
    rw [Set.mem_Ioo, thetaGaussMap_eq_sub_on_thetaCylinder1 hθ hi hmem]
    have hlo : θ * (i : ℝ) < 1 / x := by
      have h := (lt_div_iff₀ (mul_pos hθ hi0)).mp hx.2
      exact (lt_div_iff₀ hxpos).mpr (by linarith)
    have hhi : 1 / x < θ * ((i : ℝ) + 1) := by
      have h := (div_lt_iff₀ (mul_pos hθ (by positivity : (0 : ℝ) < (i : ℝ) + 1))).mp hx.1
      exact (div_lt_iff₀ hxpos).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  · intro x hx y hy hxy
    exact (bijOn_thetaGaussMap_thetaCylinder1 hθ hi).injOn
      ((mem_thetaCylinder1_iff _ _ _).mpr ⟨hx.1, hx.2.le⟩)
      ((mem_thetaCylinder1_iff _ _ _).mpr ⟨hy.1, hy.2.le⟩) hxy
  · intro y hy
    have hden_lo : θ * (i : ℝ) < y + θ * (i : ℝ) := by linarith [hy.1]
    have hden_pos : 0 < y + θ * (i : ℝ) := lt_trans (mul_pos hθ hi0) hden_lo
    have hden_hi : y + θ * (i : ℝ) < θ * ((i : ℝ) + 1) := by linarith [hy.2]
    have hmem_Ioo : 1 / (y + θ * (i : ℝ)) ∈
        Set.Ioo (1 / (θ * ((i : ℝ) + 1))) (1 / (θ * (i : ℝ))) :=
      ⟨one_div_lt_one_div_of_lt hden_pos hden_hi,
        one_div_lt_one_div_of_lt (mul_pos hθ hi0) hden_lo⟩
    refine ⟨1 / (y + θ * (i : ℝ)), hmem_Ioo, ?_⟩
    rw [thetaGaussMap_eq_sub_on_thetaCylinder1 hθ hi
      ((mem_thetaCylinder1_iff _ _ _).mpr ⟨hmem_Ioo.1, hmem_Ioo.2.le⟩), one_div_one_div]
    ring

end UniformExpansionAndMarkov

/-! ### 2. Bounded Invariant Density and Equivalence to Lebesgue Measure -/

section BoundedDensityAndEquivalence

/-- Strict positivity and uniform upper and lower bounds for `thetaGaussDensity θ` on `[0, θ]`. -/
theorem thetaGaussDensity_bounds {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : x ∈ Set.Icc 0 θ) :
    0 < (1 / Real.log (1 + θ ^ 2)) * (θ / (1 + θ ^ 2)) ∧
      (1 / Real.log (1 + θ ^ 2)) * (θ / (1 + θ ^ 2)) ≤ thetaGaussDensity θ x ∧
      thetaGaussDensity θ x ≤ (1 / Real.log (1 + θ ^ 2)) * θ := by
  have hlog : 0 < Real.log (1 + θ ^ 2) := Real.log_pos (by nlinarith)
  have h1x : 0 < 1 + θ * x := by nlinarith [hx.1]
  have hrew : thetaGaussDensity θ x = (1 / Real.log (1 + θ ^ 2)) * (θ / (1 + θ * x)) := by
    rw [thetaGaussDensity_def]; field_simp [hlog.ne', h1x.ne']
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hlog.le)
    exact div_le_div_of_nonneg_left hθ.le h1x (by nlinarith [hx.2])
  · rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hlog.le)
    exact (div_le_iff₀ h1x).mpr (by nlinarith [hx.1])

/-- `thetaGaussMeasure θ` is absolutely continuous with respect to Lebesgue measure restricted to
`[0, θ]`. -/
theorem thetaGaussMeasure_absolutelyContinuous_volume (θ : ℝ) :
    thetaGaussMeasure θ ≪ volume.restrict (Set.Icc 0 θ) := by
  rw [thetaGaussMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- For `0 < θ`, Lebesgue measure restricted to `[0, θ]` is absolutely continuous with respect to
`thetaGaussMeasure θ`. -/
theorem volume_restrict_Icc_absolutelyContinuous_thetaGaussMeasure {θ : ℝ} (hθ : 0 < θ) :
    volume.restrict (Set.Icc 0 θ) ≪ thetaGaussMeasure θ := by
  rw [thetaGaussMeasure_def]
  refine withDensity_absolutelyContinuous'
    ((measurable_thetaGaussDensity θ).ennreal_ofReal.aemeasurable) ?_
  exact ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
    (ENNReal.ofReal_pos.mpr (thetaGaussDensity_pos hθ hx.1)).ne'

end BoundedDensityAndEquivalence

/-! ### 3. Open $n$-Cylinders and Bounded Distortion -/

section BoundedDistortion

/-- Open $n$-cylinder for the $\theta$-expansion system, obtained by scaling the open generalised
continued-fraction cylinder `genCylinder m a n` by `θ`. -/
noncomputable def thetaOpenCylinder (θ : ℝ) (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  (fun y ↦ θ * y) '' genCylinder m a n

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaOpenCylinder`. -/
theorem thetaOpenCylinder_def (θ : ℝ) (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaOpenCylinder θ m a n = (fun y ↦ θ * y) '' genCylinder m a n := by rfl

@[simp, grind =]
theorem mem_thetaOpenCylinder_iff {θ : ℝ} {m : ℕ} {a : ℕ → ℕ} {n : ℕ} {x : ℝ} :
    x ∈ thetaOpenCylinder θ m a n ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, θ * genCylinderMap m a n t = x := by
  rw [thetaOpenCylinder_def]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_genCylinder_iff).mp hy
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨genCylinderMap m a n t, (mem_genCylinder_iff).mpr ⟨t, ht, rfl⟩, rfl⟩

/-- Every admissible open $n$-cylinder `thetaOpenCylinder θ m a n` is an open subset of `ℝ`. -/
theorem isOpen_thetaOpenCylinder {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) : IsOpen (thetaOpenCylinder θ m a n) := by
  have hgen : IsOpen (genCylinder m a n) := by
    rw [genCylinder_eq_Ioo hm ha]; split_ifs <;> exact isOpen_Ioo
  rw [thetaOpenCylinder_def]
  exact (Homeomorph.mulLeft₀ θ hθ.ne').isOpenMap _ hgen

/-- Every point `x ∈ thetaOpenCylinder θ m a n` lies in `(0, θ)` and has prescribed first `n`
$\theta$-expansion digits `thetaDigit θ (j + 1) x = a (j + 1)` for `j < n`. -/
theorem thetaOpenCylinder_subset_digit_cylinder {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j)
    {x : ℝ} (hx : x ∈ thetaOpenCylinder θ m a n) :
    x ∈ Set.Ioo 0 θ ∧ ∀ j < n, thetaDigit θ (j + 1) x = a (j + 1) := by
  obtain ⟨t, ht, rfl⟩ := (mem_thetaOpenCylinder_iff).mp hx
  have hmem := genCylinderMap_mem_Ioo hm ha ht
  refine ⟨⟨mul_pos hθ hmem.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hmem.2 hθ⟩,
    fun j hj ↦ ?_⟩
  rw [thetaDigit_succ_mul hθ hθm]
  exact toNat_genGaussDigit_iterate_genGaussMap_genCylinderMap hm ha hj ht

/-- Exact derivative of the `n`-th iterate `(thetaGaussMap θ)^[n]` at every point
`x = θ * genCylinderMap m a n t` (`t ∈ (0, 1)`) of an admissible open $n$-cylinder. -/
theorem hasDerivAt_iterate_thetaGaussMap_on_thetaOpenCylinder {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hm : 1 ≤ m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt ((thetaGaussMap θ)^[n])
      (((-1 : ℝ) ^ n * ((genDen m a n : ℝ) + t * (genDenPrev m a n : ℝ)) ^ 2) / (m : ℝ) ^ n)
      (θ * genCylinderMap m a n t) := by
  let f : ℝ → ℝ := fun u ↦ θ * genCylinderMap m a n u
  let g : ℝ → ℝ := fun x ↦ (thetaGaussMap θ)^[n] x / θ
  let p : ℝ := genNum m a n
  let p' : ℝ := genNumPrev m a n
  let q : ℝ := genDen m a n
  let q' : ℝ := genDenPrev m a n
  let h : ℝ → ℝ := fun x ↦ (x * q - θ * p) / (θ * p' - x * q')
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcas : p' * q - p * q' = (-(m : ℝ)) ^ n := by
    have hcas_int := congrArg (Int.cast (R := ℝ)) (genNumPrev_mul_genDen_sub_int m a n)
    push_cast at hcas_int
    exact hcas_int
  have hcas_ne : (-(m : ℝ)) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hmpos.ne')
  have hgf : ∀ u ∈ Set.Ioo (0 : ℝ) 1, g (f u) = u := by
    intro u hu
    dsimp only [f, g]
    rw [iterate_thetaGaussMap_mul hθ hθm, mul_div_cancel_left₀ _ hθ.ne',
      iterate_genGaussMap_genCylinderMap hm ha hu]
  have hf_eq (u : ℝ) : f u = θ * ((p + u * p') / (q + u * q')) := by
    dsimp only [f, p, p', q, q']; rw [genCylinderMap_def]
  have hh_den : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      θ * p' - f u * q' = θ * (-(m : ℝ)) ^ n / (q + u * q') := by
    intro u hu
    have hD : q + u * q' ≠ 0 := (genCylinderMap_den_pos hm ha hu.1.le).ne'
    rw [hf_eq u]
    field_simp [hD]
    linear_combination hcas
  have hgh : ∀ x ∈ thetaOpenCylinder θ m a n, g x = h x := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (mem_thetaOpenCylinder_iff).mp hx
    have hD : q + u * q' ≠ 0 := (genCylinderMap_den_pos hm ha hu.1.le).ne'
    have hden_val : θ * p' - f u * q' = θ * (-(m : ℝ)) ^ n / (q + u * q') := hh_den u hu
    have hden_ne : θ * p' - f u * q' ≠ 0 := by
      rw [hden_val]
      exact div_ne_zero (mul_ne_zero hθ.ne' hcas_ne) hD
    have hnum_val : f u * q - θ * p = u * (θ * p' - f u * q') := by
      rw [hden_val, hf_eq u]
      field_simp [hD]
      linear_combination u * hcas
    rw [hgf u hu]
    dsimp only [h]
    rw [hnum_val, mul_div_cancel_right₀ _ hden_ne]
  have hopen : IsOpen (thetaOpenCylinder θ m a n) := isOpen_thetaOpenCylinder hθ hm ha
  have hft_mem : f t ∈ thetaOpenCylinder θ m a n := (mem_thetaOpenCylinder_iff).mpr ⟨t, ht, rfl⟩
  have hgh_ev : g =ᶠ[𝓝 (f t)] h := Filter.eventuallyEq_of_mem (hopen.mem_nhds hft_mem) hgh
  have hden_ft_ne : θ * p' - f t * q' ≠ 0 := by
    rw [hh_den t ht]
    exact div_ne_zero (mul_ne_zero hθ.ne' hcas_ne) (genCylinderMap_den_pos hm ha ht.1.le).ne'
  have hh_cont : ContinuousAt h (f t) :=
    ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hden_ft_ne
  have hg_cont : ContinuousAt g (f t) := hh_cont.congr hgh_ev.symm
  have hfg_ev : ∀ᶠ x in 𝓝 (f t), f (g x) = x :=
    Filter.eventually_of_mem (hopen.mem_nhds hft_mem) fun x hx ↦ by
      obtain ⟨u, hu, rfl⟩ := (mem_thetaOpenCylinder_iff).mp hx
      rw [hgf u hu]
  have hf_deriv : HasDerivAt f (θ * ((-(m : ℝ)) ^ n / (q + t * q') ^ 2)) (g (f t)) := by
    rw [hgf t ht]
    exact ((hasDerivWithinAt_genCylinderMap_Ioo hm ha ht).hasDerivAt
      (isOpen_Ioo.mem_nhds ht)).const_mul θ
  have hf'_ne : θ * ((-(m : ℝ)) ^ n / (q + t * q') ^ 2) ≠ 0 :=
    mul_ne_zero hθ.ne'
      (div_ne_zero hcas_ne (pow_ne_zero 2 (genCylinderMap_den_pos hm ha ht.1.le).ne'))
  have hg_deriv : HasDerivAt g (θ * ((-(m : ℝ)) ^ n / (q + t * q') ^ 2))⁻¹ (f t) :=
    hf_deriv.of_local_left_inverse hg_cont hf'_ne hfg_ev
  have hT_deriv := hg_deriv.const_mul θ
  have hT_fun : (fun x ↦ θ * g x) = (thetaGaussMap θ)^[n] := by
    ext x; dsimp only [g]; exact mul_div_cancel₀ _ hθ.ne'
  rw [hT_fun] at hT_deriv
  convert hT_deriv using 1
  have hneg : (-(m : ℝ)) ^ n = (-1 : ℝ) ^ n * (m : ℝ) ^ n := by rw [← mul_pow, neg_one_mul]
  have hsign_sq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hm_pow_ne : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hmpos.ne'
  have hD_ne : (q + t * q') ^ 2 ≠ 0 := pow_ne_zero 2 (genCylinderMap_den_pos hm ha ht.1.le).ne'
  rw [hneg]
  field_simp [hθ.ne', hsign_ne, hm_pow_ne, hD_ne]
  linear_combination ((q + t * q') ^ 2) * hsign_sq

/-- Explicit `deriv` formula for `(thetaGaussMap θ)^[n]` at `θ * genCylinderMap m a n t`
(`t ∈ (0, 1)`). -/
theorem deriv_iterate_thetaGaussMap_on_thetaOpenCylinder {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    (hm : 1 ≤ m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv ((thetaGaussMap θ)^[n]) (θ * genCylinderMap m a n t) =
      ((-1 : ℝ) ^ n * ((genDen m a n : ℝ) + t * (genDenPrev m a n : ℝ)) ^ 2) / (m : ℝ) ^ n :=
  (hasDerivAt_iterate_thetaGaussMap_on_thetaOpenCylinder hθ hm hθm ha ht).deriv

/-- **Bounded distortion property**: for every admissible open $n$-cylinder
`thetaOpenCylinder θ m a n` and any `x, y ∈ thetaOpenCylinder θ m a n`,
`|deriv ((thetaGaussMap θ)^[n]) x / deriv ((thetaGaussMap θ)^[n]) y - 1| ≤
(4 / θ) * |(thetaGaussMap θ)^[n] x - (thetaGaussMap θ)^[n] y|`. -/
theorem bounded_distortion_iterate_thetaGaussMap {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j)
    {x y : ℝ} (hx : x ∈ thetaOpenCylinder θ m a n) (hy : y ∈ thetaOpenCylinder θ m a n) :
    |deriv ((thetaGaussMap θ)^[n]) x / deriv ((thetaGaussMap θ)^[n]) y - 1| ≤
      (4 / θ) * |(thetaGaussMap θ)^[n] x - (thetaGaussMap θ)^[n] y| := by
  obtain ⟨s, hs, rfl⟩ := (mem_thetaOpenCylinder_iff).mp hx
  obtain ⟨t, ht, rfl⟩ := (mem_thetaOpenCylinder_iff).mp hy
  let q : ℝ := genDen m a n
  let q' : ℝ := genDenPrev m a n
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq_pos : 0 < q := Nat.cast_pos.mpr (genDen_pos hm ha)
  have hq'_nn : 0 ≤ q' := Nat.cast_nonneg _
  have hq'_le : q' ≤ q := Nat.cast_le.mpr (genDenPrev_le_genDen hm ha)
  have hDt_pos : 0 < q + t * q' := genCylinderMap_den_pos hm ha ht.1.le
  have hT_s : (thetaGaussMap θ)^[n] (θ * genCylinderMap m a n s) = θ * s := by
    rw [iterate_thetaGaussMap_mul hθ hθm, iterate_genGaussMap_genCylinderMap hm ha hs]
  have hT_t : (thetaGaussMap θ)^[n] (θ * genCylinderMap m a n t) = θ * t := by
    rw [iterate_thetaGaussMap_mul hθ hθm, iterate_genGaussMap_genCylinderMap hm ha ht]
  rw [deriv_iterate_thetaGaussMap_on_thetaOpenCylinder hθ hm hθm ha hs,
    deriv_iterate_thetaGaussMap_on_thetaOpenCylinder hθ hm hθm ha ht, hT_s, hT_t]
  have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hm_pow_ne : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hmpos.ne'
  have hDt2_ne : (q + t * q') ^ 2 ≠ 0 := pow_ne_zero 2 hDt_pos.ne'
  have hratio :
      ((-1 : ℝ) ^ n * (q + s * q') ^ 2 / (m : ℝ) ^ n) /
          ((-1 : ℝ) ^ n * (q + t * q') ^ 2 / (m : ℝ) ^ n) - 1 =
        (q' * (2 * q + (s + t) * q') / (q + t * q') ^ 2) * (s - t) := by
    rw [div_div_div_cancel_right₀ hm_pow_ne, mul_div_mul_left _ _ hsign_ne, div_sub_one hDt2_ne]
    ring
  have hfac_nn : 0 ≤ q' * (2 * q + (s + t) * q') / (q + t * q') ^ 2 := by
    have h2 : 0 ≤ 2 * q + (s + t) * q' := by nlinarith [hs.1, ht.1]
    positivity
  have hfac_le : q' * (2 * q + (s + t) * q') / (q + t * q') ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hDt_pos)]
    have hnum_le : q' * (2 * q + (s + t) * q') ≤ 4 * q ^ 2 := by
      have hsum : 2 * q + (s + t) * q' ≤ 4 * q := by nlinarith [hs.2, ht.2]
      nlinarith [hs.1, ht.1]
    have htq' : 0 ≤ t * q' := mul_nonneg ht.1.le hq'_nn
    have hden_ge : q ^ 2 ≤ (q + t * q') ^ 2 := by nlinarith
    nlinarith
  have hrhs : (4 / θ) * |θ * s - θ * t| = 4 * |s - t| := by
    rw [← mul_sub, abs_mul, abs_of_pos hθ]
    field_simp [hθ.ne']
  rw [hratio, hrhs, abs_mul, abs_of_nonneg hfac_nn]
  exact mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)

end BoundedDistortion

/-! ### 4. Exponential $\psi$-Mixing of $\theta$-Expansion Digits -/

section ExponentialPsiMixing

/-- Explicit geometric $\psi$-mixing rate for the $\theta$-expansion digit process at scale `m`:
`thetaPsiRate m r = (16 / genKuzminRate m) * genKuzminRate m ^ r`. -/
noncomputable def thetaPsiRate (m r : ℕ) : ℝ :=
  (16 / genKuzminRate m) * genKuzminRate m ^ r

/-- Definitional unfolding of `Papers.arxiv_2601_13296.thetaPsiRate`. -/
theorem thetaPsiRate_def (m r : ℕ) :
    thetaPsiRate m r = (16 / genKuzminRate m) * genKuzminRate m ^ r := by rfl

@[simp, grind =]
theorem thetaPsiRate_zero (m : ℕ) : thetaPsiRate m 0 = 16 / genKuzminRate m := by
  simp [thetaPsiRate_def]

/-- Positivity of `thetaPsiRate m r` for all `m, r : ℕ`. -/
theorem thetaPsiRate_pos (m r : ℕ) : 0 < thetaPsiRate m r := by
  rw [thetaPsiRate_def]
  exact mul_pos (div_pos (by norm_num) (genKuzminRate_pos m)) (pow_pos (genKuzminRate_pos m) r)

/-- Lower bound `1 ≤ thetaPsiRate m 0` for `1 ≤ m` (needed to apply `psiMixing_covariance_bound`
at zero lag). -/
theorem one_le_thetaPsiRate_zero {m : ℕ} (hm : 1 ≤ m) : 1 ≤ thetaPsiRate m 0 := by
  rw [thetaPsiRate_zero, one_le_div (genKuzminRate_pos m)]
  linarith [genKuzminRate_lt_one hm]

/-- Summability of the geometric $\psi$-mixing coefficients `thetaPsiRate m` for `1 ≤ m`. -/
theorem summable_thetaPsiRate {m : ℕ} (hm : 1 ≤ m) : Summable (thetaPsiRate m) := by
  have h : thetaPsiRate m = fun r ↦ (16 / genKuzminRate m) * genKuzminRate m ^ r :=
    funext (thetaPsiRate_def m)
  rw [h]
  exact (summable_geometric_of_lt_one (genKuzminRate_nonneg m)
    (genKuzminRate_lt_one hm)).mul_left _

/-- Exponential decay `thetaPsiRate m r → 0` as `r → ∞` for `1 ≤ m`. -/
theorem tendsto_thetaPsiRate_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (thetaPsiRate m) atTop (𝓝 0) := by
  have h : thetaPsiRate m = fun r ↦ (16 / genKuzminRate m) * genKuzminRate m ^ r :=
    funext (thetaPsiRate_def m)
  rw [h]
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (genKuzminRate_nonneg m)
      (genKuzminRate_lt_one hm)).const_mul (16 / genKuzminRate m)

/-- **Exponential $\psi$-mixing of the 0-indexed shifted digit process**: for `0 < θ`, `1 ≤ m`,
and `θ ^ 2 = 1 / m`, the process `j x ↦ thetaDigit θ (j + 1) x` is multiplicatively $\psi$-mixing
under `thetaGaussMeasure θ` with geometric rate `thetaPsiRate m`. -/
theorem isPsiMixing_thetaDigit {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    IsPsiMixing (fun j x ↦ thetaDigit θ (j + 1) x) (thetaGaussMeasure θ) (thetaPsiRate m) := by
  let f : ℝ → ℝ := fun y ↦ θ * y
  let X : ℕ → ℝ → ℕ := fun j x ↦ thetaDigit θ (j + 1) x
  let Y : ℕ → ℝ → ℕ := fun j y ↦ (genGaussDigit (m : ℝ) ((genGaussMap (m : ℝ))^[j] y)).toNat
  have hmp : MeasurePreserving f (genGaussMeasure (m : ℝ)) (thetaGaussMeasure θ) :=
    measurePreserving_mul_theta hθ hm hθm
  have hcomap : ∀ S : Set ℕ,
      (TauCeti.Probability.blockSigma X S).comap f = TauCeti.Probability.blockSigma Y S := by
    intro S
    rw [TauCeti.Probability.blockSigma_def, TauCeti.Probability.blockSigma_def,
      MeasurableSpace.comap_iSup]
    refine iSup_congr fun j ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : X j ∘ f = Y j := funext fun y ↦ thetaDigit_succ_mul hθ hθm j y
    rw [hcomp]
  rw [isPsiMixing_iff]
  intro a b c d hab hbc hcd A B hA hB
  have hA_borel : MeasurableSet A :=
    TauCeti.Probability.blockSigma_le (Set.Icc a b)
      (fun j _ ↦ measurable_thetaDigit θ (j + 1)) _ hA
  have hB_borel : MeasurableSet B :=
    TauCeti.Probability.blockSigma_le (Set.Icc c d)
      (fun j _ ↦ measurable_thetaDigit θ (j + 1)) _ hB
  have hf_meas (S : Set ℕ) :
      Measurable[TauCeti.Probability.blockSigma Y S, TauCeti.Probability.blockSigma X S] f :=
    Measurable.of_comap_le (hcomap S).le
  have hA' : MeasurableSet[TauCeti.Probability.blockSigma Y (Set.Icc a b)] (f ⁻¹' A) :=
    hA.preimage (hf_meas (Set.Icc a b))
  have hB' : MeasurableSet[TauCeti.Probability.blockSigma Y (Set.Icc c d)] (f ⁻¹' B) :=
    hB.preimage (hf_meas (Set.Icc c d))
  have h_eq_A : (thetaGaussMeasure θ).real A = (genGaussMeasure (m : ℝ)).real (f ⁻¹' A) :=
    (hmp.measureReal_preimage hA_borel.nullMeasurableSet).symm
  have h_eq_B : (thetaGaussMeasure θ).real B = (genGaussMeasure (m : ℝ)).real (f ⁻¹' B) :=
    (hmp.measureReal_preimage hB_borel.nullMeasurableSet).symm
  have h_eq_AB : (thetaGaussMeasure θ).real (A ∩ B) =
      (genGaussMeasure (m : ℝ)).real (f ⁻¹' A ∩ f ⁻¹' B) := by
    rw [← Set.preimage_inter]
    exact (hmp.measureReal_preimage (hA_borel.inter hB_borel).nullMeasurableSet).symm
  rw [h_eq_A, h_eq_B, h_eq_AB, thetaPsiRate_def]
  exact (isPsiMixing_iff.mp (isPsiMixing_genGaussDigit hm)) hab hbc hcd hA' hB'

private lemma blockSigma_thetaDigit_Icc_eq_shift (θ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.Probability.blockSigma (thetaDigit θ) (Set.Icc 1 k) =
      TauCeti.Probability.blockSigma (fun j x ↦ thetaDigit θ (j + 1) x) (Set.Icc 0 (k - 1)) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.Probability.blockSigma_le_iff]; intro j hj
    have hmem : j - 1 ∈ Set.Icc 0 (k - 1) := ⟨Nat.zero_le _, Nat.sub_le_sub_right hj.2 1⟩
    have hm := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun j x ↦ thetaDigit θ (j + 1) x) hmem
    rwa [Nat.sub_add_cancel hj.1] at hm
  · rw [TauCeti.Probability.blockSigma_le_iff]; intro j hj
    rw [Set.mem_Icc] at hj
    have hmem : j + 1 ∈ Set.Icc 1 k := ⟨Nat.succ_pos j, by omega⟩
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := thetaDigit θ) hmem

private lemma blockSigma_thetaDigit_Ici_eq_shift (θ : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    TauCeti.Probability.blockSigma (thetaDigit θ) (Set.Ici (k + n)) =
      TauCeti.Probability.blockSigma (fun j x ↦ thetaDigit θ (j + 1) x)
        (Set.Ici (k - 1 + n)) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.Probability.blockSigma_le_iff]; intro j hj
    have hj1 : 1 ≤ j := le_trans (by omega) hj
    have hmem : j - 1 ∈ Set.Ici (k - 1 + n) := by
      rw [Set.mem_Ici] at hj ⊢; omega
    have hm := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun j x ↦ thetaDigit θ (j + 1) x) hmem
    rwa [Nat.sub_add_cancel hj1] at hm
  · rw [TauCeti.Probability.blockSigma_le_iff]; intro j hj
    have hmem : j + 1 ∈ Set.Ici (k + n) := by
      rw [Set.mem_Ici] at hj ⊢; omega
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := thetaDigit θ) hmem

/-- **Exponential $\psi$-mixing of the $\theta$-expansion dynamical system**: for `0 < θ`,
`1 ≤ m`, and `θ ^ 2 = 1 / m`, there exist constants `K > 0` and `0 < ρ < 1` such that for all
`k ≥ 1`, `n ≥ 1`, `A ∈ σ(ℓ₁, …, ℓ_k)`, and `B ∈ σ(ℓ_{k+n}, ℓ_{k+n+1}, …)`,
$|\gamma_\theta(A \cap B) - \gamma_\theta(A)\gamma_\theta(B)| \le
K \rho^n \gamma_\theta(A)\gamma_\theta(B)$, and `Summable (fun n ↦ K * ρ ^ n)`. -/
theorem psiMixing_thetaGaussMap {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 1 ≤ m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ (k n : ℕ), 1 ≤ k → 1 ≤ n → ∀ {A B : Set ℝ},
        MeasurableSet[TauCeti.Probability.blockSigma (fun j x ↦ thetaDigit θ j x)
          (Set.Icc 1 k)] A →
        MeasurableSet[TauCeti.Probability.blockSigma (fun j x ↦ thetaDigit θ j x)
          (Set.Ici (k + n))] B →
        |(thetaGaussMeasure θ).real (A ∩ B) -
            (thetaGaussMeasure θ).real A * (thetaGaussMeasure θ).real B| ≤
          K * ρ ^ n * (thetaGaussMeasure θ).real A * (thetaGaussMeasure θ).real B) ∧
      Summable (fun n : ℕ ↦ K * ρ ^ n) := by
  have : IsProbabilityMeasure (thetaGaussMeasure θ) := isProbabilityMeasure_thetaGaussMeasure hθ
  refine ⟨16 / genKuzminRate m, genKuzminRate m, div_pos (by norm_num) (genKuzminRate_pos m),
    genKuzminRate_pos m, genKuzminRate_lt_one hm, ?_, ?_⟩
  · intro k n hk hn A B hA hB
    rw [blockSigma_thetaDigit_Icc_eq_shift θ hk] at hA
    rw [blockSigma_thetaDigit_Ici_eq_shift θ hk n] at hB
    have hmix := (isPsiMixing_thetaDigit hθ hm hθm).measureReal_inter_sub_le_Ici
      (fun j ↦ measurable_thetaDigit θ (j + 1)) (Nat.zero_le (k - 1))
      (show k - 1 < k - 1 + n by omega) hA hB
    rwa [Nat.add_sub_cancel_left, thetaPsiRate_def] at hmix
  · exact (summable_geometric_of_lt_one (genKuzminRate_nonneg m)
      (genKuzminRate_lt_one hm)).mul_left (16 / genKuzminRate m)

end ExponentialPsiMixing

/-! ### 5. General $\psi$-Mixing Covariance Inequality -/

section CovarianceBound

/-- **General $\psi$-mixing $L^2$ covariance inequality**: for any $\psi$-mixing process `X` under
a probability measure `P` with `1 ≤ ψ 0`, and any `blockSigma X {j}`-measurable `L²` observables
`Y p`, `Y q`,
`|cov[Y p, Y q; P]| ≤ ψ (Nat.dist p q) * √(Var[Y p; P] * Var[Y q; P])`. -/
theorem psiMixing_covariance_bound
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j)) (hψ0 : 1 ≤ ψ 0)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    {p q : ℕ} (hp : MemLp (Y p) 2 P) (hq : MemLp (Y q) 2 P) :
    |cov[Y p, Y q; P]| ≤ ψ (Nat.dist p q) * √(Var[Y p; P] * Var[Y q; P]) :=
  hmix.abs_covariance_le hX hψ0 hY_meas hp hq

/-- **Stationary $\psi$-mixing $L^2$ covariance inequality**: when `Y p` and `Y q` share the same
variance `σSq`, `|cov[Y p, Y q; P]| ≤ ψ (Nat.dist p q) * σSq`. -/
theorem psiMixing_covariance_bound_stationary
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j)) (hψ0 : 1 ≤ ψ 0)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    {p q : ℕ} {σSq : ℝ} (hp : MemLp (Y p) 2 P) (hq : MemLp (Y q) 2 P)
    (hvp : Var[Y p; P] = σSq) (hvq : Var[Y q; P] = σSq) :
    |cov[Y p, Y q; P]| ≤ ψ (Nat.dist p q) * σSq := by
  have hσSq : 0 ≤ σSq := hvp ▸ variance_nonneg (Y p) P
  have h := psiMixing_covariance_bound hmix hX hψ0 hY_meas hp hq
  rwa [hvp, hvq, Real.sqrt_mul_self hσSq] at h

end CovarianceBound

end Papers.arxiv_2601_13296
