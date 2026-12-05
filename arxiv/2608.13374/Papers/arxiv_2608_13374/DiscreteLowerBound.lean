module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13374.DiscreteLattice

import PaperLib.NumberTheory.Discrepancy.ChenTravaglini
import PaperLib.NumberTheory.Discrepancy.PlanarDiscrepancy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Planar Tightness and Higher-Dimensional Discrepancy Analysis for Section 4

This module formalizes the sliced Wasserstein analysis of Section 4 (`\label{sec:lb}`) of
Niles-Weed and Shkrob (`arXiv:2608.13374v1`) under standard Lean axioms:

1. **Strict positivity in all dimensions `1 ≤ d`**:
   Cramér–Wold separation (`MeasureTheory.sphericalSlicedWassersteinEDist_eq_zero_iff`) combined
   with the full `W_1` lower bound `h / 8` proves `0 < SW_{1, 1}(μ, ν)` for
   `(μ, ν) = (cubeUniformMeasure d, gridUniformMeasure d M)`.
2. **Planar (`d = 2`) Lemma 4.1 and Theorem 1.4 (`\label{lem:lattice_props}`,
   `\label{thm:discrete_lb}`)**:
   Applying the explicit planar half-space discrepancy bound
   `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_two_le` (`PlanarDiscrepancy.lean`)
   proves `sphericalSlicedWassersteinEDist_cube_grid_two_le`, the full four-part planar Lemma 4.1
   (`exists_cube_grid_lattice_props_two`, `exists_cube_grid_lattice_props_two_toReal`), and planar
   Theorem 1.4 (`exists_discrete_voronoi_lower_bound_two`,
   `exists_discrete_voronoi_lower_bound_two_toReal`,
   `exists_discrete_voronoi_lower_bound_two_ratio`) under standard Lean axioms.
3. **Higher-dimensional (`3 ≤ d`) quantitative lower bound and refutation of equation (4.2)
   (`\label{eq:chen_travaglini}`) and Lemma 4.1(iv) (`\label{lem:lattice_props}`)**:
   - Using the exact directional moment identity
     `∫ t in 0..√d, t * halfSpaceDiscrepancy d M θ t = (2M + 1)^(d - 2) / 12` from
     `ChenTravaglini.lean`, every dimension `2 ≤ d` and `M : ℕ` satisfies the quantitative lower
     bound `1 / (12 * √d * (2M + 1)^2) ≤ SW_{1, 1}(cubeUniformMeasure d, gridUniformMeasure d M)`
     (`ofReal_div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_cube_grid`,
     `div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_toReal_cube_grid`).
   - Whenever `3 ≤ d`, `(2M + 1)^{-2} = N^{-2/d}` dominates `(log N)^d / N` as `M → ∞`, refuting
     both equation (4.2) (`\label{eq:chen_travaglini}`) and Lemma 4.1(iv)
     (`\label{lem:lattice_props}`) under all standing Section 4 hypotheses (`d ≥ 3`, `M > 1`), as
     well as their universal `2 ≤ d` formulations, while `cube_grid_standing_hypotheses_nonvacuous`
     certifies joint inhabitation of all standing Section 4 / Lemma 4.1(i)–(iii) hypotheses.

## Main declarations

- `sphericalSlicedWassersteinEDist_pos_cube_grid`,
  `sphericalSlicedWassersteinEDist_toReal_pos_cube_grid`
- `sphericalSlicedWassersteinEDist_cube_grid_two_le`,
  `sphericalSlicedWassersteinEDist_toReal_cube_grid_two_le`,
  `exists_cube_grid_lattice_props_two`,
  `exists_cube_grid_lattice_props_two_toReal`,
  `exists_discrete_voronoi_lower_bound_two`,
  `exists_discrete_voronoi_lower_bound_two_toReal`,
  `exists_discrete_voronoi_lower_bound_two_ratio`
- `ofReal_div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_cube_grid`,
  `div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_toReal_cube_grid`,
  `cube_grid_standing_hypotheses_nonvacuous`
- `not_exists_centeredGrid_halfSpaceDiscrepancy_bound_of_three_le`,
  `not_forall_exists_centeredGrid_halfSpaceDiscrepancy_bound`,
  `not_exists_sphericalSlicedWassersteinEDist_cube_grid_le_of_three_le`,
  `not_exists_sphericalSlicedWassersteinEDist_toReal_cube_grid_le_of_three_le`,
  `not_forall_exists_sphericalSlicedWassersteinEDist_cube_grid_le`,
  `not_forall_exists_cube_grid_lattice_props`

## Source correspondence

- `main_ams.tex`:
  - Theorem 1.4 (`\label{thm:discrete_lb}`, `lines 183–188`) and proof (`lines 751–757`):
    formalized for `d = 2`; omitted for `3 ≤ d` due to dependence on Lemma 4.1(iv).
  - Equation (4.2) (`\label{eq:chen_travaglini}`, `lines 698–700`) and Lemma 4.1
    (`\label{lem:lattice_props}`, `lines 706–714`, proof of (iv) at `lines 744–749`):
    formalized positively at `d = 2` and formally refuted for `3 ≤ d`.

## Formalization notes

- In `main_ams.tex:697–702` (`\label{eq:chen_travaglini}`) and `main_ams.tex:706–714`
  (`\label{lem:lattice_props}`(iv)), Theorem 1 of Chen and Travaglini (*Acta Arithmetica* 146,
  2011, 203–214) — which establishes the existence of *some* `N`-point configuration in `[-1, 1]^d`
  with spherical `L^1(𝕊^{d-1})` half-space discrepancy `O_d((log N)^d)` via translation averaging —
  is cited as holding directly for the deterministic unshifted subcube-center grid `Λ_M`. While the
  planar case `d = 2` holds unconditionally, for every `d ≥ 3` the exact moment identity
  `∫_0^{√d} t D_{d, M}(θ, t) dt = (2M + 1)^{d - 2} / 12` forces both the spherical `L^1`
  half-space discrepancy of `Λ_M` to grow as `Ω_d(M^{d - 2})` and `SW_{1, 1}(μ, ν)` to be at least
  `1 / (12 √d (2M + 1)^2) = Ω_d(N^{-2/d})`, refuting equation (4.2) and Lemma 4.1(iv) for all
  `d ≥ 3`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set NumberTheory.Discrepancy
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2608_13374

/-! ### 1. Strict Positivity of `SW_{1, 1}` on the Hypercube and Centered Grid -/

section Positivity

/-- For `1 ≤ d` and `M : ℕ`, `cubeUniformMeasure d` and `gridUniformMeasure d M` are strictly
separated in `SW_{1, 1}`:
`0 < sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M)`. -/
theorem sphericalSlicedWassersteinEDist_pos_cube_grid {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    0 < sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) := by
  rw [pos_iff_ne_zero]
  intro hzero
  have heq : cubeUniformMeasure d = gridUniformMeasure d M :=
    (sphericalSlicedWassersteinEDist_eq_zero_iff one_ne_zero
      (cubeUniformMeasure d) (gridUniformMeasure d M)).mp hzero
  have hW_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 / (2 * (M : ℝ) + 1)) / 8) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hW_le := ofReal_div_eight_le_wassersteinEDist_cube_grid hd M
  rw [heq, TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist] at hW_le
  exact (hW_pos.trans_le hW_le).false

/-- Real-valued (`toReal`) positivity of
`sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M)` (`1 ≤ d`). -/
theorem sphericalSlicedWassersteinEDist_toReal_pos_cube_grid {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    0 < (sphericalSlicedWassersteinEDist 1
      (cubeUniformMeasure d) (gridUniformMeasure d M)).toReal :=
  ENNReal.toReal_pos (sphericalSlicedWassersteinEDist_pos_cube_grid hd M).ne'
    (sphericalSlicedWassersteinEDist_cube_grid_ne_top hd 1 M)

end Positivity

/-! ### 2. Planar (`d = 2`) Lemma 4.1 and Theorem 1.4 Under Standard Lean Axioms -/

section PlanarLowerBound

/-- Planar parameter scaling for `M := max ⌈K⌉₊ 2` when `1 ≤ K`:
`1 ≤ M`, `K ≤ M ≤ 2 * K`, and `(log ((2M + 1)^2))^2 ≤ 64 * (log (K + 1))^2`. -/
private lemma planar_grid_param_scaling {K : ℝ} (hK : 1 ≤ K) :
    let M : ℕ := max ⌈K⌉₊ 2
    1 ≤ M ∧
      K ≤ (M : ℝ) ∧
      (M : ℝ) ≤ 2 * K ∧
      (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 ≤ 64 * (Real.log (K + 1)) ^ 2 := by
  dsimp only
  set m : ℕ := ⌈K⌉₊
  set M : ℕ := max m 2
  have hM2 : 2 ≤ M := le_max_right m 2
  have hM1 : 1 ≤ M := by omega
  have hK_le_M : K ≤ (M : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast le_max_left m 2)
  have hm_lt : (m : ℝ) < K + 1 := Nat.ceil_lt_add_one (by linarith)
  have hM_le_2K : (M : ℝ) ≤ 2 * K := by
    rcases le_total m 2 with hm2 | h2m
    · have hMeq : M = 2 := max_eq_right hm2
      rw [hMeq]; push_cast; linarith
    · have hMeq : M = m := max_eq_left h2m
      rw [hMeq]; linarith
  have h2M1_le_pow4 : 2 * (M : ℝ) + 1 ≤ (K + 1) ^ 4 := by
    have hcube : (8 : ℝ) ≤ (K + 1) ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (K + 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hmul : 8 * (K + 1) ≤ (K + 1) ^ 3 * (K + 1) :=
      mul_le_mul_of_nonneg_right hcube (by linarith)
    have hpow4 : (K + 1) ^ 4 = (K + 1) ^ 3 * (K + 1) := by ring
    linarith
  have hlog_N_le :
      Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ) ≤ 8 * Real.log (K + 1) := by
    have hcast : (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ) = (2 * (M : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have hlog_step : Real.log (2 * (M : ℝ) + 1) ≤ 4 * Real.log (K + 1) := by
      calc Real.log (2 * (M : ℝ) + 1)
          ≤ Real.log ((K + 1) ^ 4) := Real.log_le_log (by positivity) h2M1_le_pow4
        _ = 4 * Real.log (K + 1) := by rw [Real.log_pow]; norm_num
    rw [hcast, Real.log_pow]
    push_cast
    linarith
  have hlog_N_nn : 0 ≤ Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow 2 (2 * M + 1) (by omega))
  have hlog_pow_le :
      (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 ≤ 64 * (Real.log (K + 1)) ^ 2 := by
    calc (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2
        ≤ (8 * Real.log (K + 1)) ^ 2 := pow_le_pow_left₀ hlog_N_nn hlog_N_le 2
      _ = 64 * (Real.log (K + 1)) ^ 2 := by ring
  exact ⟨hM1, hK_le_M, hM_le_2K, hlog_pow_le⟩

/-- **Planar sliced `1`-Wasserstein upper bound (`d = 2`, `ENNReal` form).** Under standard Lean
axioms (via `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_two_le`), for `1 ≤ M`:
`SW_{1, 1}(cubeUniformMeasure 2, gridUniformMeasure 2 M) ≤
  16 √2 (log ((2M + 1)^2))^2 / (2M + 1)^2`. -/
theorem sphericalSlicedWassersteinEDist_cube_grid_two_le {M : ℕ} (hM : 1 ≤ M) :
    sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure 2) (gridUniformMeasure 2 M) ≤
      ENNReal.ofReal (16 * Real.sqrt 2 *
        (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 /
          (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) := by
  refine (sphericalSlicedWassersteinEDist_cube_grid_le_of_discrepancy (by norm_num) M
    (integral_abs_halfSpaceDiscrepancy_two_le hM)).trans_eq ?_
  congr 1; push_cast; ring

/-- Real-valued (`toReal`) form of `sphericalSlicedWassersteinEDist_cube_grid_two_le`. -/
theorem sphericalSlicedWassersteinEDist_toReal_cube_grid_two_le {M : ℕ} (hM : 1 ≤ M) :
    (sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure 2) (gridUniformMeasure 2 M)).toReal ≤
      16 * Real.sqrt 2 * (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 /
        (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ) := by
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (sphericalSlicedWassersteinEDist_cube_grid_two_le hM)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- **Planar Lemma 4.1 (`d = 2`, `ENNReal` form).** Packages the Voronoi condition, `W_1` lower
bound, two-sided Voronoi complexity bounds, and polylogarithmic `SW_{1, 1}` upper bound for
`(cubeUniformMeasure 2, gridUniformMeasure 2 M)` uniformly across `1 ≤ M` under standard Lean
axioms. -/
theorem exists_cube_grid_lattice_props_two :
    ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 ≤ M →
      VoronoiCondition (cubeUniformMeasure 2) (gridUniformMeasure 2 M) ∧
      ENNReal.ofReal ((2 / (2 * (M : ℝ) + 1)) / 8) ≤
        TauCeti.wassersteinEDist 1 (cubeUniformMeasure 2) (gridUniformMeasure 2 M) ∧
      ENNReal.ofReal (c₁ * (M : ℝ)) ≤
        voronoiComplexity (cubeUniformMeasure 2) (gridUniformMeasure 2 M) ∧
      voronoiComplexity (cubeUniformMeasure 2) (gridUniformMeasure 2 M) ≤
        ENNReal.ofReal (C₁ * (M : ℝ)) ∧
      sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure 2) (gridUniformMeasure 2 M) ≤
        ENNReal.ofReal (C₂ * (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 /
          (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hK⟩ :=
    exists_voronoiComplexity_cube_grid_bounds (d := 2) (by norm_num)
  refine ⟨c₁, hc₁, C₁, hC₁, 16 * Real.sqrt 2, by positivity, fun {M} hM ↦ ?_⟩
  obtain ⟨hK_lo, hK_hi⟩ := hK hM
  exact ⟨voronoiCondition_cubeUniformMeasure_gridUniformMeasure 2 M,
    ofReal_div_eight_le_wassersteinEDist_cube_grid (by norm_num) M,
    by simpa using hK_lo, by simpa using hK_hi,
    sphericalSlicedWassersteinEDist_cube_grid_two_le hM⟩

/-- Real-valued (`toReal`) counterpart of `exists_cube_grid_lattice_props_two`. -/
theorem exists_cube_grid_lattice_props_two_toReal :
    ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 ≤ M →
      VoronoiCondition (cubeUniformMeasure 2) (gridUniformMeasure 2 M) ∧
      (2 / (2 * (M : ℝ) + 1)) / 8 ≤
        (TauCeti.wassersteinEDist 1 (cubeUniformMeasure 2) (gridUniformMeasure 2 M)).toReal ∧
      c₁ * (M : ℝ) ≤
        (voronoiComplexity (cubeUniformMeasure 2) (gridUniformMeasure 2 M)).toReal ∧
      (voronoiComplexity (cubeUniformMeasure 2) (gridUniformMeasure 2 M)).toReal ≤
        C₁ * (M : ℝ) ∧
      (sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure 2) (gridUniformMeasure 2 M)).toReal ≤
        C₂ * (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 /
          (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hK⟩ :=
    exists_voronoiComplexity_toReal_cube_grid_bounds (d := 2) (by norm_num)
  refine ⟨c₁, hc₁, C₁, hC₁, 16 * Real.sqrt 2, by positivity, fun {M} hM ↦ ?_⟩
  obtain ⟨hK_lo, hK_hi⟩ := hK hM
  exact ⟨voronoiCondition_cubeUniformMeasure_gridUniformMeasure 2 M,
    div_eight_le_wassersteinEDist_toReal_cube_grid (by norm_num) M,
    by simpa using hK_lo, by simpa using hK_hi,
    sphericalSlicedWassersteinEDist_toReal_cube_grid_two_le hM⟩

private theorem discrete_voronoi_lower_bound_two_core :
    ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ), ∃ c_2 > (0 : ℝ),
      ∀ ⦃K : ℝ⦄, 1 ≤ K →
        ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
          IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          ν.support.Finite ∧
          VoronoiCondition μ ν ∧
          voronoiComplexity μ ν ≠ ∞ ∧
          sphericalSlicedWassersteinEDist 1 μ ν ≠ ∞ ∧
          TauCeti.wassersteinEDist 1 μ ν ≠ ∞ ∧
          ENNReal.ofReal (c_lo * K) ≤ voronoiComplexity μ ν ∧
          voronoiComplexity μ ν ≤ ENNReal.ofReal (c_hi * K) ∧
          0 < sphericalSlicedWassersteinEDist 1 μ ν ∧
          ENNReal.ofReal (c_2 * (K / (Real.log (K + 1)) ^ 2)) *
            sphericalSlicedWassersteinEDist 1 μ ν ≤
              TauCeti.wassersteinEDist 1 μ ν := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hK_bounds⟩ :=
    exists_voronoiComplexity_cube_grid_bounds (d := 2) (by norm_num)
  set C_sw : ℝ := 16 * Real.sqrt 2
  have hC_sw : 0 < C_sw := by positivity
  set c_lo : ℝ := c₁
  set c_hi : ℝ := 2 * C₁
  set c_2 : ℝ := 1 / (256 * C_sw)
  refine ⟨c_lo, hc₁, c_hi, by positivity, c_2, by positivity, fun {K} hK ↦ ?_⟩
  set M : ℕ := max ⌈K⌉₊ 2
  obtain ⟨hM1, hK_le_M, hM_le_2K, hlog_pow_le⟩ := planar_grid_param_scaling hK
  change 1 ≤ M at hM1
  change K ≤ (M : ℝ) at hK_le_M
  change (M : ℝ) ≤ 2 * K at hM_le_2K
  change (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 ≤
    64 * (Real.log (K + 1)) ^ 2 at hlog_pow_le
  let μ := cubeUniformMeasure 2
  let ν := gridUniformMeasure 2 M
  obtain ⟨hK_lo_M, hK_hi_M⟩ := hK_bounds hM1
  have hK_lo : ENNReal.ofReal (c_lo * K) ≤ voronoiComplexity μ ν :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK_le_M hc₁.le)).trans
      (by simpa using hK_lo_M)
  have hK_hi : voronoiComplexity μ ν ≤ ENNReal.ofReal (c_hi * K) := by
    have hK_hi_M' : voronoiComplexity μ ν ≤ ENNReal.ofReal (C₁ * (M : ℝ)) := by
      simpa using hK_hi_M
    refine hK_hi_M'.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₁ * (M : ℝ)
        ≤ C₁ * (2 * K) := mul_le_mul_of_nonneg_left hM_le_2K hC₁.le
      _ = c_hi * K := by dsimp [c_hi]; ring
  set N : ℝ := (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  set h : ℝ := 2 / (2 * (M : ℝ) + 1)
  have hlogK_pos : 0 < Real.log (K + 1) := Real.log_pos (by linarith)
  have hSW_K : sphericalSlicedWassersteinEDist 1 μ ν ≤
      ENNReal.ofReal (C_sw * (64 * (Real.log (K + 1)) ^ 2) / N) := by
    refine (sphericalSlicedWassersteinEDist_cube_grid_two_le hM1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_pow_le hC_sw.le) hN_pos.le
  have hKN_le_h8 : K / (4 * N) ≤ h / 8 := by
    rw [div_le_iff₀ (by positivity : 0 < 4 * N)]
    have hNh : 2 * (M : ℝ) + 1 = 4 * N * (h / 8) := by
      have hN_split : N = (2 * (M : ℝ) + 1) * (2 * (M : ℝ) + 1) := by
        dsimp [N]; push_cast; ring
      rw [hN_split]; dsimp [h]
      have hden : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hmain : ENNReal.ofReal (c_2 * (K / (Real.log (K + 1)) ^ 2)) *
      sphericalSlicedWassersteinEDist 1 μ ν ≤ TauCeti.wassersteinEDist 1 μ ν := by
    calc ENNReal.ofReal (c_2 * (K / (Real.log (K + 1)) ^ 2)) *
          sphericalSlicedWassersteinEDist 1 μ ν
        ≤ ENNReal.ofReal (c_2 * (K / (Real.log (K + 1)) ^ 2)) *
            ENNReal.ofReal (C_sw * (64 * (Real.log (K + 1)) ^ 2) / N) := by
          gcongr
      _ = ENNReal.ofReal (K / (4 * N)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [c_2]
          have hC_ne : C_sw ≠ 0 := hC_sw.ne'
          have hlog_ne : (Real.log (K + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hlogK_pos.ne'
          have hN_ne : N ≠ 0 := hN_pos.ne'
          field_simp
          ring
      _ ≤ ENNReal.ofReal (h / 8) := ENNReal.ofReal_le_ofReal hKN_le_h8
      _ ≤ TauCeti.wassersteinEDist 1 μ ν :=
          ofReal_div_eight_le_wassersteinEDist_cube_grid (by norm_num) M
  exact ⟨μ, ν, inferInstance, inferInstance, finite_support_gridUniformMeasure 2 M,
    voronoiCondition_cubeUniformMeasure_gridUniformMeasure 2 M,
    voronoiComplexity_cube_grid_ne_top 2 M,
    sphericalSlicedWassersteinEDist_cube_grid_ne_top (by norm_num) 1 M,
    wassersteinEDist_cube_grid_ne_top 1 2 M,
    hK_lo, hK_hi, sphericalSlicedWassersteinEDist_pos_cube_grid (by norm_num) M, hmain⟩

/-- **Planar discrete Voronoi lower bound (Theorem 1.4 at `d = 2`, `ENNReal` form).** Proved under
standard Lean axioms with constants `c_lo, c_hi, c_2 > 0` uniform over all `1 ≤ K`. -/
theorem exists_discrete_voronoi_lower_bound_two :
    ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ), ∃ c_2 > (0 : ℝ),
      ∀ ⦃K : ℝ⦄, 1 ≤ K →
        ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
          IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          ν.support.Finite ∧
          VoronoiCondition μ ν ∧
          ENNReal.ofReal (c_lo * K) ≤ voronoiComplexity μ ν ∧
          voronoiComplexity μ ν ≤ ENNReal.ofReal (c_hi * K) ∧
          0 < sphericalSlicedWassersteinEDist 1 μ ν ∧
          sphericalSlicedWassersteinEDist 1 μ ν ≠ ∞ ∧
          ENNReal.ofReal (c_2 * (K / (Real.log (K + 1)) ^ 2)) *
            sphericalSlicedWassersteinEDist 1 μ ν ≤
              TauCeti.wassersteinEDist 1 μ ν := by
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, c_2, hc_2, hcore⟩ := discrete_voronoi_lower_bound_two_core
  refine ⟨c_lo, hc_lo, c_hi, hc_hi, c_2, hc_2, fun {K} hK ↦ ?_⟩
  obtain ⟨μ, ν, hμ, hν, hfin, hvor, _, hSW_top, _, hK_lo, hK_hi, hSW_pos, hmain⟩ := hcore hK
  exact ⟨μ, ν, hμ, hν, hfin, hvor, hK_lo, hK_hi, hSW_pos, hSW_top, hmain⟩

/-- Real-valued (`toReal`) counterpart of `exists_discrete_voronoi_lower_bound_two`, proved under
standard Lean axioms with constants `c_lo, c_hi, c_2 > 0` uniform over all `1 ≤ K`. -/
theorem exists_discrete_voronoi_lower_bound_two_toReal :
    ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ), ∃ c_2 > (0 : ℝ),
      ∀ ⦃K : ℝ⦄, 1 ≤ K →
        ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
          IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          ν.support.Finite ∧
          VoronoiCondition μ ν ∧
          voronoiComplexity μ ν ≠ ∞ ∧
          sphericalSlicedWassersteinEDist 1 μ ν ≠ ∞ ∧
          TauCeti.wassersteinEDist 1 μ ν ≠ ∞ ∧
          c_lo * K ≤ (voronoiComplexity μ ν).toReal ∧
          (voronoiComplexity μ ν).toReal ≤ c_hi * K ∧
          0 < (sphericalSlicedWassersteinEDist 1 μ ν).toReal ∧
          c_2 * (K / (Real.log (K + 1)) ^ 2) *
            (sphericalSlicedWassersteinEDist 1 μ ν).toReal ≤
              (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, c_2, hc_2, hcore⟩ := discrete_voronoi_lower_bound_two_core
  refine ⟨c_lo, hc_lo, c_hi, hc_hi, c_2, hc_2, fun {K} hK ↦ ?_⟩
  obtain ⟨μ, ν, hμ, hν, hfin, hvor, hK_top, hSW_top, hW_top, hK_lo, hK_hi, hSW_pos, hmain⟩ :=
    hcore hK
  have hlog_pos : 0 < Real.log (K + 1) := Real.log_pos (by linarith)
  have hlo_tr := ENNReal.toReal_mono hK_top hK_lo
  rw [ENNReal.toReal_ofReal (by positivity)] at hlo_tr
  have hhi_tr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_hi
  rw [ENNReal.toReal_ofReal (by positivity)] at hhi_tr
  have hmain_tr := ENNReal.toReal_mono hW_top hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hmain_tr
  exact ⟨μ, ν, hμ, hν, hfin, hvor, hK_top, hSW_top, hW_top, hlo_tr, hhi_tr,
    ENNReal.toReal_pos hSW_pos.ne' hSW_top, hmain_tr⟩

/-- Real-valued ratio counterpart of `exists_discrete_voronoi_lower_bound_two_toReal`, proving
`c_2 * (K / (log (K + 1))^2) ≤ W_1(μ, ν) / SW_{1, 1}(μ, ν)` at `d = 2`. -/
theorem exists_discrete_voronoi_lower_bound_two_ratio :
    ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ), ∃ c_2 > (0 : ℝ),
      ∀ ⦃K : ℝ⦄, 1 ≤ K →
        ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
          IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          ν.support.Finite ∧
          VoronoiCondition μ ν ∧
          voronoiComplexity μ ν ≠ ∞ ∧
          sphericalSlicedWassersteinEDist 1 μ ν ≠ ∞ ∧
          TauCeti.wassersteinEDist 1 μ ν ≠ ∞ ∧
          c_lo * K ≤ (voronoiComplexity μ ν).toReal ∧
          (voronoiComplexity μ ν).toReal ≤ c_hi * K ∧
          0 < (sphericalSlicedWassersteinEDist 1 μ ν).toReal ∧
          c_2 * (K / (Real.log (K + 1)) ^ 2) ≤
            (TauCeti.wassersteinEDist 1 μ ν).toReal /
              (sphericalSlicedWassersteinEDist 1 μ ν).toReal := by
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, c_2, hc_2, htr⟩ :=
    exists_discrete_voronoi_lower_bound_two_toReal
  refine ⟨c_lo, hc_lo, c_hi, hc_hi, c_2, hc_2, fun {K} hK ↦ ?_⟩
  obtain ⟨μ, ν, hμ, hν, hfin, hvor, hK_top, hSW_top, hW_top, hlo, hhi, hSW_pos, hmain⟩ := htr hK
  exact ⟨μ, ν, hμ, hν, hfin, hvor, hK_top, hSW_top, hW_top, hlo, hhi, hSW_pos,
    (le_div_iff₀ hSW_pos).mpr hmain⟩

end PlanarLowerBound

/-! ### 3. Higher-Dimensional (`3 ≤ d`) Lower Bound and Formal Refutation of Equation (4.2) and
Lemma 4.1(iv) -/

section HigherDimensionalRefutation

/-- **Quantitative `SW_{1, 1}` lower bound on `(cubeUniformMeasure d, gridUniformMeasure d M)`
(`2 ≤ d`, `ENNReal` form).** Derived from the exact moment identity
`∫_0^{√d} t D_{d, M}(θ, t) dt = (2M + 1)^{d - 2} / 12`, every `2 ≤ d` and `M : ℕ` satisfies
`1 / (12 * √d * (2M + 1)^2) ≤ SW_{1, 1}(cubeUniformMeasure d, gridUniformMeasure d M)`. -/
theorem ofReal_div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_cube_grid
    {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ENNReal.ofReal (1 / (12 * Real.sqrt d * (2 * (M : ℝ) + 1) ^ 2)) ≤
      sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set R : ℝ := Real.sqrt d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hd_pos
  set L : ℝ := 2 * (M : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  set N : ℝ := (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)
  have hN_eq : N = L ^ d := by dsimp [N, L]; push_cast; ring
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  rw [sphericalSlicedWassersteinEDist_one_eq_lintegral_cdf]
  have hθ_ge (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ENNReal.ofReal (1 / (12 * R * L ^ 2)) ≤
        ∫⁻ t, ‖cdf ((cubeUniformMeasure d).map (euclideanSliceMap d θ)) t -
          cdf ((gridUniformMeasure d M).map (euclideanSliceMap d θ)) t‖ₑ := by
    have hint_θ : IntegrableOn (fun t : ℝ ↦ |halfSpaceDiscrepancy d M θ t| / N)
        (Set.Ioc 0 R) volume := by
      refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (((continuous_abs.measurable.comp
          (measurable_halfSpaceDiscrepancy_right d M θ)).div_const N).aestronglyMeasurable)
        1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hN_pos.le),
        div_le_one hN_pos]
      exact (abs_halfSpaceDiscrepancy_le d M θ t).trans_eq (by dsimp [N]; push_cast; rfl)
    have hLd : L ^ d = L ^ (d - 2) * L ^ 2 := by
      rw [← pow_add, show d - 2 + 2 = d by omega]
    calc ENNReal.ofReal (1 / (12 * R * L ^ 2))
        = ENNReal.ofReal (N⁻¹ * (L ^ (d - 2) / (12 * R))) := by
            congr 1
            rw [hN_eq, hLd]
            field_simp [hR_pos.ne', hL_pos.ne']
      _ ≤ ENNReal.ofReal (N⁻¹ * ∫ t in (0 : ℝ)..R, |halfSpaceDiscrepancy d M θ t|) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (le_intervalIntegral_abs_halfSpaceDiscrepancy hd M θ) (by positivity))
      _ = ENNReal.ofReal (∫ t in Set.Ioc 0 R, |halfSpaceDiscrepancy d M θ t| / N) := by
            congr 1
            rw [intervalIntegral.integral_of_le hR_pos.le, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
            rw [div_eq_inv_mul]
      _ = ∫⁻ t in Set.Ioc 0 R, ENNReal.ofReal (|halfSpaceDiscrepancy d M θ t| / N) :=
            ofReal_integral_eq_lintegral_ofReal hint_θ
              (.of_forall fun _ ↦ div_nonneg (abs_nonneg _) hN_pos.le)
      _ ≤ ∫⁻ t, ENNReal.ofReal (|halfSpaceDiscrepancy d M θ t| / N) :=
            setLIntegral_le_lintegral (Set.Ioc 0 R) _
      _ = ∫⁻ t, ‖cdf ((cubeUniformMeasure d).map (euclideanSliceMap d θ)) t -
            cdf ((gridUniformMeasure d M).map (euclideanSliceMap d θ)) t‖ₑ := by
            refine lintegral_congr fun t ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_cdf_cubeUniformMeasure_sub_gridUniformMeasure]
  calc ENNReal.ofReal (1 / (12 * R * L ^ 2))
      = ∫⁻ _θ, ENNReal.ofReal (1 / (12 * R * L ^ 2)) ∂σ := by
          rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ θ, (∫⁻ t, ‖cdf ((cubeUniformMeasure d).map (euclideanSliceMap d θ)) t -
          cdf ((gridUniformMeasure d M).map (euclideanSliceMap d θ)) t‖ₑ) ∂σ :=
          lintegral_mono hθ_ge

/-- Real-valued (`toReal`) form of
`ofReal_div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_cube_grid`. -/
theorem div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_toReal_cube_grid
    {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    1 / (12 * Real.sqrt d * (2 * (M : ℝ) + 1) ^ 2) ≤
      (sphericalSlicedWassersteinEDist 1
        (cubeUniformMeasure d) (gridUniformMeasure d M)).toReal := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have htr := ENNReal.toReal_mono
    (sphericalSlicedWassersteinEDist_cube_grid_ne_top (by omega) 1 M)
    (ofReal_div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_cube_grid hd M)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- **Standing-hypothesis non-vacuity witness for the Section 4 lattice construction.**
In every dimension `d ≥ 3` (concretely witnessed at `d = 3`, `M = 2`) and for every integer `M > 1`,
the pair `(cubeUniformMeasure d, gridUniformMeasure d M)` jointly satisfies all standing Section 4
hypotheses and Lemma 4.1(i)–(iii) properties: probability measures, finite support,
`VoronoiCondition`, finite `voronoiComplexity` of order `M ^ (d - 1)`, `W_1 ≥ h / 8`, and
`0 < SW_{1, 1} < ∞`. -/
theorem cube_grid_standing_hypotheses_nonvacuous :
    ∃ d M : ℕ, 3 ≤ d ∧ 1 < M ∧
      IsProbabilityMeasure (cubeUniformMeasure d) ∧
      IsProbabilityMeasure (gridUniformMeasure d M) ∧
      (gridUniformMeasure d M).support.Finite ∧
      VoronoiCondition (cubeUniformMeasure d) (gridUniformMeasure d M) ∧
      ENNReal.ofReal ((2 / (2 * (M : ℝ) + 1)) / 8) ≤
        TauCeti.wassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) ∧
      voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) ≠ ∞ ∧
      0 < sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) ∧
      sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) ≠ ∞ :=
  ⟨3, 2, by norm_num, by norm_num, inferInstance, inferInstance,
    finite_support_gridUniformMeasure 3 2,
    voronoiCondition_cubeUniformMeasure_gridUniformMeasure 3 2,
    ofReal_div_eight_le_wassersteinEDist_cube_grid (by norm_num) 2,
    voronoiComplexity_cube_grid_ne_top 3 2,
    sphericalSlicedWassersteinEDist_pos_cube_grid (by norm_num) 2,
    sphericalSlicedWassersteinEDist_cube_grid_ne_top (by norm_num) 1 2⟩

/-- **Formal refutation of equation (4.2) (`\label{eq:chen_travaglini}`) in every dimension
`3 ≤ d` (`M > 1`).** For every `3 ≤ d`, no constant `c_d > 0` satisfies
`∫_{𝕊^{d-1}} |D_{d, M}(θ, t)| dσ_d(θ) ≤ c_d (log N)^d` across all integers `M > 1` and all
nonnegative thresholds `t ≥ 0`. -/
theorem not_exists_centeredGrid_halfSpaceDiscrepancy_bound_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ c_d > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 < M → ∀ ⦃t : ℝ⦄, 0 ≤ t →
      ∫ θ, |halfSpaceDiscrepancy d M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
        c_d * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d := by
  rintro ⟨c_d, hc_d, hbound⟩
  exact not_exists_halfSpaceDiscrepancy_bound_of_three_le hd 2
    ⟨c_d, hc_d, fun {M} hM t ht ↦ hbound (by omega) ht⟩

/-- **Exact negation of the universal `2 ≤ d` statement of equation (4.2)
(`\label{eq:chen_travaglini}`) under `M > 1`.** -/
theorem not_forall_exists_centeredGrid_halfSpaceDiscrepancy_bound :
    ¬ ∀ ⦃d : ℕ⦄, 2 ≤ d →
      ∃ c_d > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 < M → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        ∫ θ, |halfSpaceDiscrepancy d M θ t|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) ≤
          c_d * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d :=
  fun h ↦ not_exists_centeredGrid_halfSpaceDiscrepancy_bound_of_three_le (d := 3) (by norm_num)
    (h (by norm_num))

/-- **Formal refutation of Lemma 4.1(iv) (`\label{lem:lattice_props}`) in every dimension `3 ≤ d`
(`ENNReal` form, `M > 1`).** For every `3 ≤ d`, no constant `C_d > 0` satisfies
`SW_{1, 1}(cubeUniformMeasure d, gridUniformMeasure d M) ≤ C_d (log N)^d / N` across all integers
`M > 1`, where `N = (2M + 1)^d`. -/
theorem not_exists_sphericalSlicedWassersteinEDist_cube_grid_le_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ C_d > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 < M →
      sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) ≤
        ENNReal.ofReal (C_d * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d /
          (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) := by
  rintro ⟨C_d, hC_d, hSW⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  refine not_exists_mul_pow_sub_two_le_log_pow hd 2
    (α := 1 / (12 * Real.sqrt d)) (by positivity) ⟨C_d, hC_d, fun {M} hM ↦ ?_⟩
  have hle_enn := (ofReal_div_twelve_sqrt_mul_sq_le_sphericalSlicedWassersteinEDist_cube_grid
    (by omega) M).trans (hSW (by omega))
  set L : ℝ := 2 * (M : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  set N : ℝ := (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)
  have hN_eq : N = L ^ d := by dsimp [N, L]; push_cast; ring
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  have hlog_nn : 0 ≤ Real.log N :=
    Real.log_nonneg (by dsimp [N]; exact_mod_cast Nat.one_le_pow d (2 * M + 1) (by omega))
  have hle_real : 1 / (12 * Real.sqrt d * L ^ 2) ≤ C_d * (Real.log N) ^ d / N :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hmul := mul_le_mul_of_nonneg_right hle_real hN_pos.le
  have hLd : L ^ d = L ^ (d - 2) * L ^ 2 := by
    rw [← pow_add, show d - 2 + 2 = d by omega]
  have hlhs_eq : (1 / (12 * Real.sqrt d * L ^ 2)) * N =
      (1 / (12 * Real.sqrt d)) * L ^ (d - 2) := by
    rw [hN_eq, hLd]
    field_simp [hsqrt_pos.ne', hL_pos.ne']
  have hrhs_eq : (C_d * (Real.log N) ^ d / N) * N = C_d * (Real.log N) ^ d :=
    div_mul_cancel₀ _ hN_pos.ne'
  rwa [hlhs_eq, hrhs_eq] at hmul

/-- Real-valued (`toReal`) refutation of Lemma 4.1(iv) (`\label{lem:lattice_props}`) in every
dimension `3 ≤ d` (`M > 1`). -/
theorem not_exists_sphericalSlicedWassersteinEDist_toReal_cube_grid_le_of_three_le
    {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ C_d > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 < M →
      (sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M)).toReal ≤
        C_d * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d /
          (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ) := by
  rintro ⟨C_d, hC_d, hSW⟩
  refine not_exists_sphericalSlicedWassersteinEDist_cube_grid_le_of_three_le hd
    ⟨C_d, hC_d, fun {M} hM ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal
    (sphericalSlicedWassersteinEDist_cube_grid_ne_top (by omega) 1 M)]
  exact ENNReal.ofReal_le_ofReal (hSW hM)

/-- **Exact negation of the universal `2 ≤ d` statement of Lemma 4.1(iv)
(`\label{lem:lattice_props}`) under `M > 1`.** -/
theorem not_forall_exists_sphericalSlicedWassersteinEDist_cube_grid_le :
    ¬ ∀ ⦃d : ℕ⦄, 2 ≤ d →
      ∃ C_d > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 < M →
        sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) ≤
          ENNReal.ofReal (C_d * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d /
            (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) :=
  fun h ↦ not_exists_sphericalSlicedWassersteinEDist_cube_grid_le_of_three_le (d := 3)
    (by norm_num) (h (by norm_num))

/-- **Exact negation of the universal `2 ≤ d` four-part statement of Lemma 4.1
(`\label{lem:lattice_props}`) under `M > 1`.** Parts (i)–(iii) hold in all dimensions `2 ≤ d`
(`DiscreteLattice.lean`), and all four parts hold at `d = 2` (`exists_cube_grid_lattice_props_two`),
whereas part (iv) fails for every `3 ≤ d`. -/
theorem not_forall_exists_cube_grid_lattice_props :
    ¬ ∀ ⦃d : ℕ⦄, 2 ≤ d →
      ∃ c₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C_d > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 < M →
        VoronoiCondition (cubeUniformMeasure d) (gridUniformMeasure d M) ∧
        ENNReal.ofReal ((2 / (2 * (M : ℝ) + 1)) / 8) ≤
          TauCeti.wassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) ∧
        ENNReal.ofReal (c₁ * (M : ℝ) ^ (d - 1)) ≤
          voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) ∧
        voronoiComplexity (cubeUniformMeasure d) (gridUniformMeasure d M) ≤
          ENNReal.ofReal (C₁ * (M : ℝ) ^ (d - 1)) ∧
        sphericalSlicedWassersteinEDist 1 (cubeUniformMeasure d) (gridUniformMeasure d M) ≤
          ENNReal.ofReal (C_d * (Real.log (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) ^ d /
            (((2 * M + 1 : ℕ) ^ d : ℕ) : ℝ)) := by
  intro hall
  obtain ⟨_, _, _, _, C₃, hC₃, hprops⟩ := hall (d := 3) (by norm_num)
  exact not_exists_sphericalSlicedWassersteinEDist_cube_grid_le_of_three_le (d := 3) (by norm_num)
    ⟨C₃, hC₃, fun {_} hM ↦ (hprops hM).2.2.2.2⟩

end HigherDimensionalRefutation

end Papers.arxiv_2608_13374
