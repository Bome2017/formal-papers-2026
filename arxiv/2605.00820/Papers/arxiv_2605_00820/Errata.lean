module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinpai Zhao, Nishant Panda, Yen Ting Lin,
   Eirik Valseth, Diane Oyen, Clint Dawson, "HyCOP: Hybrid Composition Operators for
   Interpretable Learning of PDEs", arXiv:2605.00820 (v1), https://arxiv.org/abs/2605.00820.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2605_00820.Defs
public import Papers.arxiv_2605_00820.ErrorDecomp
public import Papers.arxiv_2605_00820.Policy
public import Papers.arxiv_2605_00820.Splitting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples and Repaired Theorems (`arXiv:2605.00820v1`)

Constructs compiling counterexamples on canonical periodic Sobolev spaces `TorusSobolev 1 1`
(satisfying every standing assumption of `def:stable_split`, `ass:regularity`, and `ass:approx`)
for three statement discrepancies in `main.tex`
(`arXiv:2605.00820v1`), alongside the corresponding repaired theorems:

1. `thm:error_decomp_appendix` / `ass:regularity` `(R2)` (`main.tex:1824–1828`, `2035–2116`):
   `HasExactGrowth` in `H^s` alone does not control `L²` differences of composed flows;
   repaired by requiring `HasL2LipschitzStability` (`thm_error_decomp_appendix`).
2. `prop:lie` (`main.tex:1943–1967`): `ContDiff ℝ ∞` (`C^∞`) smoothness is insufficient for
   convergence of the Lie Taylor series `∑ (t^k / k!) L_F^k g(u)` to `g(Φ_t(u))`; repaired under
   Cauchy–analytic derivative bounds (`prop_lie_transform_of_analytic_bound`).
3. `thm:optimal_policy` Part 2 → Part 3 (`main.tex:2154–2157`): Berge sublevel upper
   hemicontinuity does not guarantee existence of a continuous `ε`-optimal selection; repaired by
   assuming an explicit continuous `ε`-optimal selector (`thm_optimal_policy_neural_of_continuous`).

## Source correspondence

- `main.tex`: `ass:regularity` `(R2)` (`1824–1828`),
  `thm:error_decomp_appendix` (`2035–2116`), `prop:lie` (`1943–1967`),
  `thm:optimal_policy` (`2154–2157`).

## Formalization notes

See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00820

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators

private lemma normWeight_unitLengths_zero' (k : Fin 1 → ℤ) :
    PeriodicBox.normWeight (unitLengths 1) 0 k = 1 := by
  have hvol : PeriodicBox.boxVol (unitLengths 1) = 1 := by
    rw [PeriodicBox.boxVol_eq_prod (L := unitLengths 1) (fun _ ↦ zero_lt_one)]
    simp
  rw [PeriodicBox.normWeight_def, PeriodicBox.sobolevWeight_zero_left, mul_one, hvol, Real.sqrt_one]

private lemma normWeight_unitLengths_one' (k : Fin 1 → ℤ) :
    PeriodicBox.normWeight (unitLengths 1) 1 k =
      Real.sqrt (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) := by
  have hpos0 : 0 < unitLengths 1 0 := zero_lt_one
  have hvol : PeriodicBox.boxVol (unitLengths 1) = 1 := by
    rw [PeriodicBox.boxVol_eq_prod (L := unitLengths 1) (fun _ ↦ zero_lt_one)]
    simp
  rw [PeriodicBox.normWeight_def, hvol, Real.sqrt_one, one_mul,
    PeriodicBox.sobolevWeight_def, PeriodicBox.freqSq_def, Fin.sum_univ_one, PeriodicBox.freq_def,
    PeriodicBox.safeLen_of_pos hpos0, unitLengths_apply, div_one, ← Real.sqrt_eq_rpow]

/-! ### 1. Counterexample to `thm:error_decomp_appendix` Without `L²`-Lipschitz Stability -/

section ErratumErrorDecomp

/-- High-frequency mode `k = (100)` on the 1D periodic torus. -/
def erratumHighMode : Fin 1 → ℤ := fun _ ↦ 100

/-- Constant unit Fourier mode `e₀` in `TorusSobolev 1 1`. -/
def erratumE0 : TorusSobolev 1 1 := PeriodicBox.single (unitLengths 1) 1 0 1

/-- High-frequency unit-coefficient mode `e_{100}` in `TorusSobolev 1 1`. -/
def erratumEm : TorusSobolev 1 1 := PeriodicBox.single (unitLengths 1) 1 erratumHighMode 1

private lemma erratumHighMode_ne_zero : erratumHighMode ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [erratumHighMode] at this

private lemma erratumE0_coeff_zero : erratumE0.coeff 0 = 1 := by
  simp [erratumE0]

private lemma erratumE0_coeff_high : erratumE0.coeff erratumHighMode = 0 := by
  simp [erratumE0, erratumHighMode_ne_zero]

private lemma erratumEm_coeff_zero : erratumEm.coeff 0 = 0 := by
  simp [erratumEm, erratumHighMode_ne_zero.symm]

private lemma erratumEm_coeff_high : erratumEm.coeff erratumHighMode = 1 := by
  simp [erratumEm]

private lemma norm_erratumE0 : ‖erratumE0‖ = 1 := by
  rw [erratumE0, PeriodicBox.norm_single, normWeight_unitLengths_one']
  simp

private lemma norm_erratumEm :
    ‖erratumEm‖ = PeriodicBox.normWeight (unitLengths 1) 1 erratumHighMode := by
  rw [erratumEm, PeriodicBox.norm_single, norm_one, mul_one]

private lemma norm_toL2Embed_erratumEm :
    ‖toL2Embed zero_le_one erratumEm‖ = 1 := by
  rw [norm_toL2Embed_eq,
    show sobolevEmbed 1 zero_le_one erratumEm =
      PeriodicBox.single (unitLengths 1) 0 erratumHighMode 1 by ext k; simp [erratumEm],
    PeriodicBox.norm_single, normWeight_unitLengths_zero', norm_one, mul_one]

private lemma gt_600_normWeight_erratumHighMode :
    600 < PeriodicBox.normWeight (unitLengths 1) 1 erratumHighMode := by
  rw [normWeight_unitLengths_one']
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hmode : (erratumHighMode 0 : ℝ) = 100 := by simp [erratumHighMode]
  rw [hmode]
  have hsq : (600 : ℝ) ^ 2 < 1 + (2 * Real.pi * 100) ^ 2 := by nlinarith
  exact Real.lt_sqrt_of_sq_lt hsq

/-- Pair of exact linear subflows on `TorusSobolev 1 1`: identity (`i = 0`) and high-to-low shear
along `e_{100} ↦ e₀` (`i = 1`). -/
def erratumPhi (i : Fin 2) (_ : Unit) (t : ℝ) (v : TorusSobolev 1 1) :
    TorusSobolev 1 1 :=
  if i = 0 then v
  else
    let wm := PeriodicBox.normWeight (unitLengths 1) 1 erratumHighMode
    v + (((t * wm : ℝ) : ℂ) * v.coeff erratumHighMode) • erratumE0

/-- Implemented subflow primitives perturbing `erratumPhi 0` along `e_{100}` at order
`min (t^2 / 100) (|t| / (2 w_{100}))`. -/
def erratumPhiHat (i : Fin 2) (_ : Unit) (t : ℝ) (v : TorusSobolev 1 1) :
    TorusSobolev 1 1 :=
  if i = 0 then
    let wm := PeriodicBox.normWeight (unitLengths 1) 1 erratumHighMode
    v + (((min (t ^ 2 / 100) (|t| / (2 * wm)) : ℝ) : ℂ) * v.coeff 0) • erratumEm
  else
    erratumPhi 1 () t v

/-- `L²` vector field generators of `erratumPhi` (`0` and `w_{100} v_{100} e₀`). -/
def erratumGen (i : Fin 2) (v : TorusSobolev 1 1) : TorusL2 1 :=
  if i = 0 then 0
  else
    let wm := PeriodicBox.normWeight (unitLengths 1) 1 erratumHighMode
    (((wm : ℝ) : ℂ) * v.coeff erratumHighMode) • toL2Embed zero_le_one erratumE0

/-- Two-step splitting strategy `(0, 1 / 10)` followed by `(1, 9 / 10)` of total time `1`. -/
def erratumStrategy : SplitStrategy 2 2 where
  len := 2
  len_le := le_rfl
  opSeq := ![0, 1]
  taus := ![1 / 10, 9 / 10]
  taus_pos r := by fin_cases r <;> norm_num

/-- **Counterexample (`thm:error_decomp_appendix` / `ass:regularity` `(R2)`)**: on
`TorusSobolev 1 1`, there exist linear subflows `erratumPhi`, implemented primitives
`erratumPhiHat`, initial state `erratumE0`, and splitting strategy `erratumStrategy` of total time
`1` satisfying `IsSubflowOf`, `(R2)` (`HasExactGrowth` with `ω = 1`), `(S1)` (`δ = ![1/100, 0]`,
`q = 1`, `C_sol = 1/100`), and `(S2)` (`ωtilde = 1`), for which the sub-solver error exceeds the
upper bound stated in `thm:error_decomp_appendix`. -/
theorem erratum_error_decomp_appendix_counterexample :
    let δ : Fin 2 → ℝ := ![1 / 100, 0]
    (∀ i : Fin 2, IsSubflowOf zero_le_one (erratumGen i) (erratumPhi i ()) 1) ∧
    (∀ i : Fin 2, HasExactGrowth 1 (erratumPhi i ()) 1 1) ∧
    (∀ i : Fin 2, HasPrimitiveAccuracy zero_le_one (erratumPhi i ()) (erratumPhiHat i ())
      (δ i) 1 1) ∧
    (∀ i : Fin 2, HasSobolevLipschitzStability 1 (erratumPhiHat i ()) 1 1) ∧
    erratumStrategy.totalTime ≤ 1 ∧
    (1 / 100 : ℝ) * Real.exp (max (1 : ℝ) 1 * 1) *
        (∑ r : Fin erratumStrategy.len, (erratumStrategy.taus r) ^ ((1 : ℝ) + 1)) *
        ‖erratumE0‖ <
      ‖toL2Embed zero_le_one (evalHycop erratumPhi () erratumStrategy erratumE0) -
        toL2Embed zero_le_one (evalHycop erratumPhiHat () erratumStrategy erratumE0)‖ := by
  dsimp only
  let wm := PeriodicBox.normWeight (unitLengths 1) 1 erratumHighMode
  have hwm_nn : 0 ≤ wm := PeriodicBox.normWeight_nonneg _ _ _
  have hwm_gt : 600 < wm := gt_600_normWeight_erratumHighMode
  have hsubflow : ∀ i : Fin 2, IsSubflowOf zero_le_one (erratumGen i) (erratumPhi i ()) 1 := by
    intro i v
    by_cases hi : i = 0
    · subst hi
      refine ⟨rfl, continuousOn_const, fun t _ ↦ ?_⟩
      simpa [erratumPhi, erratumGen] using
        hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (toL2Embed zero_le_one v)
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      refine ⟨by simp [erratumPhi], ?_, ?_⟩
      · have hcont : Continuous (fun t : ℝ ↦ erratumPhi 1 () t v) := by
          simp only [erratumPhi, one_ne_zero, ↓reduceIte]
          exact continuous_const.add
            (((Complex.continuous_ofReal.comp
              (continuous_id.mul continuous_const)).mul continuous_const).smul continuous_const)
        exact hcont.continuousOn
      · intro t _
        have hconst_coeff : ∀ τ : ℝ,
            (erratumPhi 1 () τ v).coeff erratumHighMode = v.coeff erratumHighMode := by
          intro τ
          simp only [erratumPhi, one_ne_zero, ↓reduceIte, PeriodicBox.add_coeff,
            PeriodicBox.smul_coeff, erratumE0_coeff_high, mul_zero, add_zero]
        have hfun : (fun τ : ℝ ↦ toL2Embed zero_le_one (erratumPhi 1 () τ v)) =
            fun τ : ℝ ↦ toL2Embed zero_le_one v + τ • erratumGen 1 v := by
          ext1 τ
          simp only [erratumPhi, erratumGen, one_ne_zero, ↓reduceIte, map_add, map_smul]
          congr 1
          rw [Complex.ofReal_mul, mul_assoc, mul_smul]
          let w : TorusL2 1 :=
            (((wm : ℝ) : ℂ) * v.coeff erratumHighMode) • toL2Embed zero_le_one erratumE0
          change (τ : ℂ) • w = τ • w
          apply MeasureTheory.Lp.ext
          filter_upwards [MeasureTheory.Lp.coeFn_smul (τ : ℂ) w,
            MeasureTheory.Lp.coeFn_smul τ w] with y h1 h2
          rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
        have hgen_eq : erratumGen 1 (erratumPhi 1 () t v) = erratumGen 1 v := by
          simp [erratumGen, hconst_coeff t]
        rw [hfun, hgen_eq]
        have hd := (hasDerivAt_id t).smul_const (erratumGen 1 v)
        simpa using (hd.const_add (toL2Embed zero_le_one v)).hasDerivWithinAt (s := Set.Icc 0 1)
  have hR2 : ∀ i : Fin 2, HasExactGrowth 1 (erratumPhi i ()) 1 1 := by
    intro i t _ u
    by_cases hi : i = 0
    · subst hi
      simp only [erratumPhi, ↓reduceIte, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg u) (Real.one_le_exp_iff.2 (abs_nonneg t))
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      simp only [erratumPhi, one_ne_zero, ↓reduceIte, one_mul]
      have hcoeff : wm * ‖u.coeff erratumHighMode‖ ≤ ‖u‖ :=
        PeriodicBox.norm_coeff_le u erratumHighMode
      have hterm : ‖(((t * wm : ℝ) : ℂ) * u.coeff erratumHighMode) • erratumE0‖ ≤
          |t| * ‖u‖ := by
        rw [norm_smul, norm_erratumE0, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg hwm_nn]
        calc
          |t| * wm * ‖u.coeff erratumHighMode‖ = |t| * (wm * ‖u.coeff erratumHighMode‖) := by ring
          _ ≤ |t| * ‖u‖ := by gcongr
      calc
        ‖u + (((t * wm : ℝ) : ℂ) * u.coeff erratumHighMode) • erratumE0‖
            ≤ ‖u‖ + ‖(((t * wm : ℝ) : ℂ) * u.coeff erratumHighMode) • erratumE0‖ :=
              norm_add_le _ _
        _ ≤ ‖u‖ + |t| * ‖u‖ := add_le_add le_rfl hterm
        _ = (|t| + 1) * ‖u‖ := by ring
        _ ≤ Real.exp |t| * ‖u‖ := by gcongr; exact Real.add_one_le_exp |t|
  have hS1 : ∀ i : Fin 2,
      HasPrimitiveAccuracy zero_le_one (erratumPhi i ()) (erratumPhiHat i ())
        ((![(1 / 100 : ℝ), 0] : Fin 2 → ℝ) i) 1 1 := by
    intro i h _ v
    by_cases hi : i = 0
    · subst hi
      change ‖toL2Embed zero_le_one (erratumPhiHat 0 () h v) -
          toL2Embed zero_le_one (erratumPhi 0 () h v)‖ ≤ (1 / 100 : ℝ) * h ^ ((1 : ℝ) + 1) * ‖v‖
      simp only [erratumPhi, erratumPhiHat, ↓reduceIte, map_add, add_sub_cancel_left, map_smul]
      rw [norm_smul, norm_mul, Complex.norm_real, norm_toL2Embed_erratumEm, mul_one,
        Real.norm_eq_abs]
      have hmin_nn : 0 ≤ min (h ^ 2 / 100) (|h| / (2 * wm)) :=
        le_min (by positivity) (by positivity)
      have hcoeff0 : ‖v.coeff 0‖ ≤ ‖v‖ := by
        have h1 := PeriodicBox.norm_coeff_le v 0
        have hw0 : PeriodicBox.normWeight (unitLengths 1) 1 0 = 1 := by
          rw [normWeight_unitLengths_one']
          simp
        rwa [hw0, one_mul] at h1
      rw [abs_of_nonneg hmin_nn]
      calc
        min (h ^ 2 / 100) (|h| / (2 * wm)) * ‖v.coeff 0‖
            ≤ (h ^ 2 / 100) * ‖v‖ := mul_le_mul (min_le_left _ _) hcoeff0 (norm_nonneg _)
              (by positivity)
        _ = (1 / 100 : ℝ) * h ^ ((1 : ℝ) + 1) * ‖v‖ := by
              rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]; ring
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      simp [erratumPhi, erratumPhiHat]
  have hS2 : ∀ i : Fin 2, HasSobolevLipschitzStability 1 (erratumPhiHat i ()) 1 1 := by
    intro i t _ u v
    by_cases hi : i = 0
    · subst hi
      simp only [erratumPhiHat, ↓reduceIte, one_mul]
      have hsub :
          (u + (((min (t ^ 2 / 100) (|t| / (2 * wm)) : ℝ) : ℂ) * u.coeff 0) • erratumEm) -
            (v + (((min (t ^ 2 / 100) (|t| / (2 * wm)) : ℝ) : ℂ) * v.coeff 0) • erratumEm) =
          (u - v) + (((min (t ^ 2 / 100) (|t| / (2 * wm)) : ℝ) : ℂ) * (u - v).coeff 0) •
            erratumEm := by
        ext k
        simp only [PeriodicBox.sub_coeff, PeriodicBox.add_coeff, PeriodicBox.smul_coeff]
        ring
      rw [hsub]
      have hcoeff0 : ‖(u - v).coeff 0‖ ≤ ‖u - v‖ := by
        have h1 := PeriodicBox.norm_coeff_le (u - v) 0
        have hw0 : PeriodicBox.normWeight (unitLengths 1) 1 0 = 1 := by
          rw [normWeight_unitLengths_one']
          simp
        rwa [hw0, one_mul] at h1
      have hmin_nn : 0 ≤ min (t ^ 2 / 100) (|t| / (2 * wm)) :=
        le_min (by positivity) (by positivity)
      have hterm :
          ‖(((min (t ^ 2 / 100) (|t| / (2 * wm)) : ℝ) : ℂ) * (u - v).coeff 0) • erratumEm‖ ≤
            |t| * ‖u - v‖ := by
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmin_nn,
          norm_erratumEm]
        calc
          min (t ^ 2 / 100) (|t| / (2 * wm)) * ‖(u - v).coeff 0‖ * wm
              ≤ (|t| / (2 * wm)) * ‖u - v‖ * wm := by
                gcongr
                exact min_le_right _ _
          _ = (|t| / 2) * ‖u - v‖ := by
                have hwm_ne : wm ≠ 0 := by linarith
                field_simp [hwm_ne]
          _ ≤ |t| * ‖u - v‖ := by
                gcongr; linarith [abs_nonneg t]
      calc
        ‖(u - v) +
              (((min (t ^ 2 / 100) (|t| / (2 * wm)) : ℝ) : ℂ) * (u - v).coeff 0) • erratumEm‖
            ≤ ‖u - v‖ +
              ‖(((min (t ^ 2 / 100) (|t| / (2 * wm)) : ℝ) : ℂ) * (u - v).coeff 0) • erratumEm‖ :=
              norm_add_le _ _
        _ ≤ ‖u - v‖ + |t| * ‖u - v‖ := add_le_add le_rfl hterm
        _ = (|t| + 1) * ‖u - v‖ := by ring
        _ ≤ Real.exp |t| * ‖u - v‖ := by gcongr; exact Real.add_one_le_exp |t|
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      simp only [erratumPhiHat, erratumPhi, one_ne_zero, ↓reduceIte, one_mul]
      have hsub :
          (u + (((t * wm : ℝ) : ℂ) * u.coeff erratumHighMode) • erratumE0) -
            (v + (((t * wm : ℝ) : ℂ) * v.coeff erratumHighMode) • erratumE0) =
          (u - v) + (((t * wm : ℝ) : ℂ) * (u - v).coeff erratumHighMode) • erratumE0 := by
        ext k
        simp only [PeriodicBox.sub_coeff, PeriodicBox.add_coeff, PeriodicBox.smul_coeff]
        ring
      rw [hsub]
      have hcoeff : wm * ‖(u - v).coeff erratumHighMode‖ ≤ ‖u - v‖ :=
        PeriodicBox.norm_coeff_le (u - v) erratumHighMode
      have hterm :
          ‖(((t * wm : ℝ) : ℂ) * (u - v).coeff erratumHighMode) • erratumE0‖ ≤
            |t| * ‖u - v‖ := by
        rw [norm_smul, norm_erratumE0, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg hwm_nn]
        calc
          |t| * wm * ‖(u - v).coeff erratumHighMode‖ =
              |t| * (wm * ‖(u - v).coeff erratumHighMode‖) := by ring
          _ ≤ |t| * ‖u - v‖ := by gcongr
      calc
        ‖(u - v) + (((t * wm : ℝ) : ℂ) * (u - v).coeff erratumHighMode) • erratumE0‖
            ≤ ‖u - v‖ + ‖(((t * wm : ℝ) : ℂ) * (u - v).coeff erratumHighMode) • erratumE0‖ :=
              norm_add_le _ _
        _ ≤ ‖u - v‖ + |t| * ‖u - v‖ := add_le_add le_rfl hterm
        _ = (|t| + 1) * ‖u - v‖ := by ring
        _ ≤ Real.exp |t| * ‖u - v‖ := by gcongr; exact Real.add_one_le_exp |t|
  have htot : erratumStrategy.totalTime ≤ 1 := by
    change (∑ r : Fin 2, (![1 / 10, 9 / 10] : Fin 2 → ℝ) r) ≤ 1
    rw [Fin.sum_univ_two]
    norm_num
  have hrhs_lt :
      (1 / 100 : ℝ) * Real.exp (max (1 : ℝ) 1 * 1) *
          (∑ r : Fin erratumStrategy.len, (erratumStrategy.taus r) ^ ((1 : ℝ) + 1)) *
          ‖erratumE0‖ <
        (9 / 200 : ℝ) := by
    have hsum : ∑ r : Fin erratumStrategy.len, (erratumStrategy.taus r) ^ ((1 : ℝ) + 1) =
        82 / 100 := by
      change ∑ r : Fin 2, (![1 / 10, 9 / 10] : Fin 2 → ℝ) r ^ ((1 : ℝ) + 1) = 82 / 100
      rw [Fin.sum_univ_two, show (1 : ℝ) + 1 = 2 by norm_num]
      norm_num
    have hexp : Real.exp (max (1 : ℝ) 1 * 1) < 3 := by
      rw [max_self, mul_one]
      linarith [Real.exp_one_lt_d9]
    rw [hsum, norm_erratumE0, mul_one]
    nlinarith
  have hlhs_ge :
      (9 / 200 : ℝ) ≤
        ‖toL2Embed zero_le_one (evalHycop erratumPhi () erratumStrategy erratumE0) -
          toL2Embed zero_le_one (evalHycop erratumPhiHat () erratumStrategy erratumE0)‖ := by
    have hcoeff0 :
        ‖(sobolevEmbed 1 zero_le_one
            (evalHycop erratumPhi () erratumStrategy erratumE0 -
              evalHycop erratumPhiHat () erratumStrategy erratumE0)).coeff 0‖ ≤
          ‖toL2Embed zero_le_one (evalHycop erratumPhi () erratumStrategy erratumE0) -
            toL2Embed zero_le_one (evalHycop erratumPhiHat () erratumStrategy erratumE0)‖ := by
      rw [← (toL2Embed zero_le_one).map_sub, norm_toL2Embed_eq]
      have h1 := PeriodicBox.norm_coeff_le
        (sobolevEmbed 1 zero_le_one
          (evalHycop erratumPhi () erratumStrategy erratumE0 -
            evalHycop erratumPhiHat () erratumStrategy erratumE0)) 0
      rwa [normWeight_unitLengths_zero', one_mul] at h1
    have hmin_val : min ((1 / 10 : ℝ) ^ 2 / 100) (|(1 / 10 : ℝ)| / (2 * wm)) =
        (1 / 20 : ℝ) / wm := by
      have hleft : (1 / 10 : ℝ) / (2 * wm) < (1 / 10 : ℝ) ^ 2 / 100 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), min_eq_right hleft.le]
      ring
    have heval_exact : evalHycop erratumPhi () erratumStrategy erratumE0 = erratumE0 := by
      rw [evalHycop_def, SplitStrategy.toFlowSteps_def]
      change erratumPhi 1 () (9 / 10) (erratumPhi 0 () (1 / 10) erratumE0) = erratumE0
      ext k
      simp only [erratumPhi, ↓reduceIte, one_ne_zero, PeriodicBox.add_coeff,
        PeriodicBox.smul_coeff, erratumE0_coeff_high, mul_zero, zero_mul, add_zero]
    have heval_hat :
        (evalHycop erratumPhiHat () erratumStrategy erratumE0).coeff 0 =
          ((1 + 9 / 200 : ℝ) : ℂ) := by
      rw [evalHycop_def, SplitStrategy.toFlowSteps_def]
      change (erratumPhiHat 1 () (9 / 10) (erratumPhiHat 0 () (1 / 10) erratumE0)).coeff 0 = _
      simp only [erratumPhiHat, erratumPhi, one_ne_zero, ↓reduceIte, PeriodicBox.add_coeff,
        PeriodicBox.smul_coeff, erratumE0_coeff_zero, erratumE0_coeff_high, erratumEm_coeff_zero,
        erratumEm_coeff_high, mul_one, mul_zero, add_zero, zero_add]
      rw [show PeriodicBox.normWeight (unitLengths 1) 1 erratumHighMode = wm from rfl, hmin_val]
      have hwm_ne : (wm : ℂ) ≠ 0 := by exact_mod_cast (by linarith : wm ≠ 0)
      push_cast
      field_simp [hwm_ne]
      norm_num
    have hcoeff_eq :
        ‖(sobolevEmbed 1 zero_le_one
            (evalHycop erratumPhi () erratumStrategy erratumE0 -
              evalHycop erratumPhiHat () erratumStrategy erratumE0)).coeff 0‖ =
          (9 / 200 : ℝ) := by
      rw [sobolevEmbed_coeff, PeriodicBox.sub_coeff, heval_exact, heval_hat, erratumE0_coeff_zero]
      rw [show (1 : ℂ) - ((1 + 9 / 200 : ℝ) : ℂ) = ((-9 / 200 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rwa [hcoeff_eq] at hcoeff0
  exact ⟨hsubflow, hR2, hS1, hS2, htot, hrhs_lt.trans_le hlhs_ge⟩

/-- **Repaired Theorem (`thm:error_decomp_appendix`)**: replacing `(R2)` alone with
`HasL2LipschitzStability` yields the exact sub-solver error bound (`ErrorDecomp.lean`). -/
theorem erratum_error_decomp_repaired {d n Kmax : ℕ} {P : Type*} {s : ℝ} (hs : 0 ≤ s)
    (Φ Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s) (μ : P)
    (θ : SplitStrategy n Kmax) (u_ref : TorusL2 d) (u₀ : TorusSobolev d s)
    {T ω ωtilde q C_sol : ℝ} (δ : Fin n → ℝ)
    (hω : 0 ≤ ω) (hC_sol : ∀ i : Fin n, δ i ≤ C_sol) (hC_nn : 0 ≤ C_sol)
    (hS1 : ∀ i : Fin n, HasPrimitiveAccuracy hs (Φ i μ) (Φhat i μ) (δ i) q T)
    (hS2 : ∀ i : Fin n, HasSobolevLipschitzStability s (Φhat i μ) T ωtilde)
    (hR2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i μ) T ω)
    (hR2_lip : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i μ) T ω)
    (htot : θ.totalTime ≤ T) :
    surrogateLoss u_ref (toL2Embed hs (evalHycop Φhat μ θ u₀)) ≤
      surrogateLoss u_ref (toL2Embed hs (evalHycop Φ μ θ u₀)) +
        ‖toL2Embed hs (evalHycop Φ μ θ u₀) - toL2Embed hs (evalHycop Φhat μ θ u₀)‖ ∧
    ‖toL2Embed hs (evalHycop Φ μ θ u₀) - toL2Embed hs (evalHycop Φhat μ θ u₀)‖ ≤
      C_sol * Real.exp (max ω ωtilde * T) *
        (∑ r : Fin θ.len, (θ.taus r) ^ (q + 1)) * ‖u₀‖ :=
  thm_error_decomp_appendix hs Φ Φhat μ θ u_ref u₀ δ hω hC_sol hC_nn hS1 hS2 hR2_exact
    hR2_lip htot

end ErratumErrorDecomp

/-! ### 2. Counterexample to `prop:lie` for Non-Analytic `C^∞` Observables -/

section ErratumPropLie

private def coeff0ReCLM : TorusSobolev 1 1 →L[ℝ] ℝ :=
  { toFun := fun u ↦ (u.coeff 0).re
    map_add' := fun u v ↦ by simp
    map_smul' := fun c u ↦ by simp
    cont := by
      have hfun : (fun u : TorusSobolev 1 1 ↦ (u.coeff 0).re) =
          Complex.re ∘ ⇑(PeriodicBox.coeffCLM (unitLengths 1) 1 0) :=
        funext fun u ↦ congrArg Complex.re (PeriodicBox.coeffCLM_apply _ _ _ u).symm
      rw [hfun]
      exact Complex.continuous_re.comp (PeriodicBox.coeffCLM (unitLengths 1) 1 0).continuous }

private lemma iteratedDeriv_expNegInvGlue_zero (k : ℕ) :
    iteratedDeriv k expNegInvGlue 0 = 0 := by
  have heq : Set.EqOn expNegInvGlue (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iic 0) :=
    fun x hx ↦ expNegInvGlue.zero_of_nonpos hx
  have h1 : iteratedDeriv k expNegInvGlue 0 =
      iteratedDerivWithin k expNegInvGlue (Set.Iic 0) 0 :=
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
      (expNegInvGlue.contDiff.contDiffAt (n := k)) (Set.mem_Iic.2 le_rfl)).symm
  have h2 : iteratedDerivWithin k expNegInvGlue (Set.Iic 0) 0 =
      iteratedDerivWithin k (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iic 0) 0 :=
    iteratedDerivWithin_congr heq (Set.mem_Iic.2 le_rfl)
  rw [h1, h2, iteratedDerivWithin_const]
  simp

/-- **Counterexample (`prop:lie`)**: on `TorusSobolev 1 1`, the constant vector field `F = e₀`
with flow `γ(t) = t • e₀` and `C^∞` observable `g(u) = expNegInvGlue (Re u_0)` satisfies
`Dynamics.iteratedLieDeriv F k g (γ 0) = 0` for all `k : ℕ`, so the Lie series at `t = 1` sums
to `0` whereas `g (γ 1) = exp (-1) > 0` (`main.tex:1943–1967`). -/
theorem erratum_prop_lie_counterexample :
    ∃ (F : TorusSobolev 1 1 → TorusSobolev 1 1) (g : TorusSobolev 1 1 → ℝ)
      (γ : ℝ → TorusSobolev 1 1),
      ContDiff ℝ (⊤ : ℕ∞) F ∧
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      γ 0 = 0 ∧
      (∀ τ : ℝ, HasDerivAt γ (F (γ τ)) τ) ∧
      (∀ k : ℕ, Dynamics.iteratedLieDeriv F k g (γ 0) = 0) ∧
      g (γ 1) ≠ ∑' k : ℕ,
        ((1 : ℝ) ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0) := by
  let F : TorusSobolev 1 1 → TorusSobolev 1 1 := fun _ ↦ erratumE0
  let g : TorusSobolev 1 1 → ℝ := fun u ↦ expNegInvGlue (coeff0ReCLM u)
  let γ : ℝ → TorusSobolev 1 1 := fun t ↦ t • erratumE0
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_const
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    expNegInvGlue.contDiff.comp (coeff0ReCLM.contDiff (n := (⊤ : ℕ∞)))
  have hγ0 : γ 0 = 0 := zero_smul ℝ erratumE0
  have hγ : ∀ τ : ℝ, HasDerivAt γ (F (γ τ)) τ := fun τ ↦ by
    simpa [F, γ] using (hasDerivAt_id τ).smul_const erratumE0
  have hcomp_eq : (fun s : ℝ ↦ g (γ s)) = expNegInvGlue := by
    ext1 s
    have hcoeff : ((s • erratumE0 : TorusSobolev 1 1).coeff 0).re = s := by
      rw [PeriodicBox.real_smul_coeff, erratumE0_coeff_zero, mul_one, Complex.ofReal_re]
    exact congrArg expNegInvGlue hcoeff
  have hiter : ∀ k : ℕ, Dynamics.iteratedLieDeriv F k g (γ 0) = 0 := by
    intro k
    rw [← iteratedDeriv_comp_flow_eq hF hg hγ k 0, hcomp_eq]
    exact iteratedDeriv_expNegInvGlue_zero k
  have hne : g (γ 1) ≠
      ∑' k : ℕ, ((1 : ℝ) ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0) := by
    simp only [hiter, mul_zero, tsum_zero]
    rw [congrFun hcomp_eq 1]
    exact (expNegInvGlue.pos_of_pos zero_lt_one).ne'
  exact ⟨F, g, γ, hF, hg, hγ0, hγ, hiter, hne⟩

/-- **Repaired Proposition (`prop:lie`)**: under Cauchy–analytic growth bounds along the flow,
the exponential Lie series converges strongly to `g (γ t)` (`Splitting.lean`). -/
theorem erratum_prop_lie_repaired {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {g : X → ℝ} {γ : ℝ → X}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hγ : ∀ τ : ℝ, HasDerivAt γ (F (γ τ)) τ) {t M R : ℝ}
    (hbd : ∀ k : ℕ, ∀ τ ∈ Set.uIcc 0 t, |Dynamics.iteratedLieDeriv F k g (γ τ)| ≤ M * R ^ k) :
    HasSum (fun k : ℕ ↦
        (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0)) (g (γ t)) ∧
      g (γ t) = ∑' k : ℕ,
        (t ^ k / (k.factorial : ℝ)) * Dynamics.iteratedLieDeriv F k g (γ 0) :=
  prop_lie_transform_of_analytic_bound hF hg hγ hbd

end ErratumPropLie

/-! ### 3. Counterexample to Continuous `ε`-Optimal Selection (`thm:optimal_policy`) -/

section ErratumOptimalPolicy

private lemma continuousOn_prod_right' {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : α × β → γ} {s : Set α} {t : Set β}
    (hf : ContinuousOn f (s ×ˢ t)) {x : α} (hx : x ∈ s) :
    ContinuousOn (fun y ↦ f (x, y)) t :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩

/-- Generator `u ↦ (i π) • u` of `rotPhaseFlow` on `TorusSobolev 1 1`. -/
def rotPhaseGen (u : TorusSobolev 1 1) : TorusL2 1 :=
  ((Real.pi : ℂ) * Complex.I) • toL2Embed zero_le_one u

/-- Smooth unitary phase-rotation semigroup primitive `u ↦ exp(i π τ) • u` on
`TorusSobolev 1 1` solving `∂_τ v = i π v` with `rotPhaseFlow _ _ 0 u = u`. -/
def rotPhaseFlow (_ : Fin 1) (_ : ℝ) (τ : ℝ) (u : TorusSobolev 1 1) :
    TorusSobolev 1 1 :=
  Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I) • u

/-- Constant initial condition `u₀(x) = e₀` in `TorusSobolev 1 1` for the selector
counterexample. -/
def erratumU0 (_ : ℝ) : TorusSobolev 1 1 := erratumE0

/-- Parameter-dependent `L²` reference target `((2 x - 1) + i) e₀` inducing a non-convex
optimal-duration bifurcation on `[0, 1]` (`τ = 1` near `x = 0`, `τ = 2` near `x = 1`). -/
def erratumUref (x : ℝ) : TorusL2 1 :=
  (((2 * x - 1 : ℝ) : ℂ) + Complex.I) • toL2Embed zero_le_one erratumE0

private def erratumZeroStrategy : SplitStrategy 1 1 where
  len := 0
  len_le := Nat.zero_le 1
  opSeq := Fin.elim0
  taus := Fin.elim0
  taus_pos r := r.elim0

private lemma norm_smul_toL2Embed_erratumE0 (z : ℂ) :
    ‖z • toL2Embed zero_le_one erratumE0‖ = ‖z‖ := by
  rw [norm_smul, norm_toL2Embed_eq,
    show sobolevEmbed 1 zero_le_one erratumE0 = PeriodicBox.single (unitLengths 1) 0 0 1 by
      ext k; simp [erratumE0],
    PeriodicBox.norm_single, normWeight_unitLengths_zero', norm_one, mul_one, mul_one]

private lemma loss_rotPhaseFlow_zero (x : ℝ) :
    surrogateLoss (erratumUref x)
        (toL2Embed zero_le_one (evalHycop rotPhaseFlow x erratumZeroStrategy (erratumU0 x))) =
      Real.sqrt ((2 * x - 2) ^ 2 + 1) := by
  have hev : evalHycop rotPhaseFlow x erratumZeroStrategy (erratumU0 x) = erratumE0 := rfl
  rw [surrogateLoss_def, hev, erratumUref,
    show ((((2 * x - 1 : ℝ) : ℂ) + Complex.I) • toL2Embed zero_le_one erratumE0) -
        toL2Embed zero_le_one erratumE0 =
      ((((2 * x - 1 : ℝ) : ℂ) + Complex.I - 1) • toL2Embed zero_le_one erratumE0) by
      simp only [sub_smul, one_smul],
    norm_smul_toL2Embed_erratumE0, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
    Complex.one_re, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add,
    Complex.one_im, sub_zero]
  congr 1
  ring

private lemma loss_rotPhaseFlow_len1 (x τ : ℝ) (hτ_pos : 0 < τ) :
    let θ : SplitStrategy 1 1 := ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ τ, fun _ ↦ hτ_pos⟩
    surrogateLoss (erratumUref x)
        (toL2Embed zero_le_one (evalHycop rotPhaseFlow x θ (erratumU0 x))) =
      Real.sqrt
        ((2 * x - 1 - Real.cos (Real.pi * τ)) ^ 2 + (1 - Real.sin (Real.pi * τ)) ^ 2) := by
  intro θ
  have hev : evalHycop rotPhaseFlow x θ (erratumU0 x) =
      Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I) • erratumE0 := by
    rw [evalHycop_def, SplitStrategy.toFlowSteps_def]
    simp [θ, erratumU0, rotPhaseFlow]
  rw [surrogateLoss_def, hev, map_smul, erratumUref, ← sub_smul, norm_smul_toL2Embed_erratumE0,
    Complex.norm_def, Complex.exp_mul_I, ← Complex.ofReal_cos (Real.pi * τ),
    ← Complex.ofReal_sin (Real.pi * τ), Complex.normSq_apply]
  have hre :
      ((((2 * x - 1 : ℝ) : ℂ) + Complex.I) -
          (↑(Real.cos (Real.pi * τ)) + ↑(Real.sin (Real.pi * τ)) * Complex.I)).re =
        2 * x - 1 - Real.cos (Real.pi * τ) := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him :
      ((((2 * x - 1 : ℝ) : ℂ) + Complex.I) -
          (↑(Real.cos (Real.pi * τ)) + ↑(Real.sin (Real.pi * τ)) * Complex.I)).im =
        1 - Real.sin (Real.pi * τ) := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.I_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, mul_one, zero_mul, zero_add, add_zero]
  rw [hre, him]
  congr 1
  ring

/-- **Counterexample (`thm:optimal_policy` Part 2 → Part 3)**: for compact `Λ = [0, 1] ⊆ ℝ`
and unitary semigroup subflow `rotPhaseFlow` (`n = 1, Kmax = 1, τ_min = 1 < τ_max = 2`,
explicitly satisfying `IsSubflowOf`, `HasExactGrowth`, `HasL2LipschitzStability`,
`HasSobolevLipschitzStability`, and `HasPrimitiveAccuracy`), the `ε`-optimal correspondence
`epsOptimalSet` at `ε = 1 / 4` is nonempty and upper hemicontinuous on `[0, 1]` by Berge's
theorem, yet admits no continuous selection `Λ → strategyRelaxSet` (`main.tex:2154–2157`). -/
theorem erratum_optimal_policy_no_continuous_selector :
    let Λ : Set ℝ := Set.Icc 0 1
    (∀ x : ℝ, IsSubflowOf zero_le_one rotPhaseGen (rotPhaseFlow 0 x) 2) ∧
    (∀ x : ℝ, HasExactGrowth 1 (rotPhaseFlow 0 x) 2 0) ∧
    (∀ x : ℝ, HasL2LipschitzStability zero_le_one (rotPhaseFlow 0 x) 2 0) ∧
    (∀ x : ℝ, HasSobolevLipschitzStability 1 (rotPhaseFlow 0 x) 2 0) ∧
    (∀ x : ℝ, HasPrimitiveAccuracy zero_le_one (rotPhaseFlow 0 x) (rotPhaseFlow 0 x) 0 1 2) ∧
    UpperHemicontinuousOn
      (epsOptimalSet 1 1 zero_le_one 1 2 Nat.one_pos zero_lt_one rotPhaseFlow erratumU0
        erratumUref (1 / 4)) Λ ∧
    (∀ x ∈ Λ,
      (epsOptimalSet 1 1 zero_le_one 1 2 Nat.one_pos zero_lt_one rotPhaseFlow erratumU0
        erratumUref (1 / 4) x).Nonempty) ∧
    ¬ ∃ z_sel : ℝ → EuclideanSpace ℝ (Fin 3),
        ContinuousOn z_sel Λ ∧
        ∀ x ∈ Λ, z_sel x ∈
          epsOptimalSet 1 1 zero_le_one 1 2 Nat.one_pos zero_lt_one rotPhaseFlow erratumU0
            erratumUref (1 / 4) x := by
  dsimp only
  have hsub : ∀ x : ℝ, IsSubflowOf zero_le_one rotPhaseGen (rotPhaseFlow 0 x) 2 := by
    intro x v
    refine ⟨by simp [rotPhaseFlow], ?_, ?_⟩
    · have hcont : Continuous fun τ : ℝ ↦ rotPhaseFlow 0 x τ v := by
        have hc1 : Continuous fun τ : ℝ ↦ Real.pi * τ := continuous_const.mul continuous_id
        exact ((Complex.continuous_ofReal.comp hc1).mul continuous_const).cexp.smul
          continuous_const
      exact hcont.continuousOn
    · intro t _
      have hlin : HasDerivAt (fun τ : ℝ ↦ Real.pi * τ) Real.pi t := by
        simpa using (hasDerivAt_id t).const_mul Real.pi
      have hcexp :
          HasDerivAt (fun τ : ℝ ↦ Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I))
            (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) *
              ((Real.pi : ℂ) * Complex.I)) t :=
        ((hlin.ofReal_comp.mul_const Complex.I).cexp)
      let smulCLM : ℂ →L[ℝ] TorusL2 1 :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (toL2Embed zero_le_one v)).restrictScalars ℝ
      have hcurve :
          HasDerivAt (fun τ : ℝ ↦ toL2Embed zero_le_one (rotPhaseFlow 0 x τ v))
            (rotPhaseGen (rotPhaseFlow 0 x t v)) t := by
        have hcomp := smulCLM.hasFDerivAt.comp_hasDerivAt t hcexp
        have hfun : (fun τ : ℝ ↦ toL2Embed zero_le_one (rotPhaseFlow 0 x τ v)) =
            fun τ ↦ smulCLM (Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I)) := by
          ext1 τ
          change toL2Embed zero_le_one
              (Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I) • v) =
            Complex.exp (((Real.pi * τ : ℝ) : ℂ) * Complex.I) • toL2Embed zero_le_one v
          rw [map_smul]
        rw [hfun]
        refine hcomp.congr_deriv ?_
        change (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) *
            ((Real.pi : ℂ) * Complex.I)) • toL2Embed zero_le_one v =
          ((Real.pi : ℂ) * Complex.I) •
            toL2Embed zero_le_one (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) • v)
        rw [map_smul, smul_smul, mul_comm]
      exact hcurve.hasDerivWithinAt
  have hR2_exact : ∀ x : ℝ, HasExactGrowth 1 (rotPhaseFlow 0 x) 2 0 := by
    intro x τ _ u
    simp only [rotPhaseFlow, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, zero_mul,
      Real.exp_zero]
    exact le_rfl
  have hR2_lip : ∀ x : ℝ, HasL2LipschitzStability zero_le_one (rotPhaseFlow 0 x) 2 0 := by
    intro x τ _ u v
    dsimp only [rotPhaseFlow]
    rw [map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
      zero_mul, Real.exp_zero, one_mul]
  have hS2 : ∀ x : ℝ, HasSobolevLipschitzStability 1 (rotPhaseFlow 0 x) 2 0 := by
    intro x τ _ u v
    simp only [rotPhaseFlow, ← smul_sub, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul,
      zero_mul, Real.exp_zero]
    exact le_rfl
  have hS1 : ∀ x : ℝ,
      HasPrimitiveAccuracy zero_le_one (rotPhaseFlow 0 x) (rotPhaseFlow 0 x) 0 1 2 :=
    fun x h _ v ↦ by simp
  have hΦ_cont : ∀ i : Fin 1,
      ContinuousOn (fun q : ℝ × ℝ × TorusSobolev 1 1 ↦ rotPhaseFlow i q.1 q.2.1 q.2.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) := by
    intro _
    have hcont : Continuous fun q : ℝ × ℝ × TorusSobolev 1 1 ↦
        Complex.exp (((Real.pi * q.2.1 : ℝ) : ℂ) * Complex.I) • q.2.2 := by
      have hc1 : Continuous fun q : ℝ × ℝ × TorusSobolev 1 1 ↦ Real.pi * q.2.1 :=
        continuous_const.mul (continuous_fst.comp continuous_snd)
      exact ((Complex.continuous_ofReal.comp hc1).mul continuous_const).cexp.smul
        (continuous_snd.comp continuous_snd)
    exact hcont.continuousOn
  have hu₀_cont : ContinuousOn erratumU0 (Set.Icc 0 1) := continuousOn_const
  have huref_cont : ContinuousOn erratumUref (Set.Icc 0 1) := by
    have hcont : Continuous erratumUref := by
      have hc : Continuous fun x : ℝ ↦ ((2 * x - 1 : ℝ) : ℂ) + Complex.I :=
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const
      exact hc.smul continuous_const
    exact hcont.continuousOn
  refine ⟨hsub, hR2_exact, hR2_lip, hS2, hS1,
    upperHemicontinuousOn_epsOptimalSet (Kmax := 1) (τ_max := 2) zero_le_one Nat.one_pos
      zero_lt_one (by norm_num) (Set.Icc 0 1) rotPhaseFlow erratumU0 erratumUref hΦ_cont hu₀_cont
      huref_cont (1 / 4),
    fun x hx ↦ nonempty_epsOptimalSet (Kmax := 1) (τ_max := 2) zero_le_one Nat.one_pos zero_lt_one
      (by norm_num) (Set.Icc 0 1) rotPhaseFlow erratumU0 erratumUref hΦ_cont hu₀_cont huref_cont
      (by norm_num) hx, ?_⟩
  rintro ⟨z_sel, hz_cont, hz_mem⟩
  have hz_rel : ∀ x ∈ Set.Icc (0 : ℝ) 1, z_sel x ∈ strategyRelaxSet 1 1 1 2 :=
    fun x hx ↦ (hz_mem x hx).1
  let θ_1 : SplitStrategy 1 1 := ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  let θ_2 : SplitStrategy 1 1 := ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ zero_lt_two⟩
  have hθ1_mem : θ_1 ∈ BoundedSplitStrategySet 1 1 1 2 := fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hθ2_mem : θ_2 ∈ BoundedSplitStrategySet 1 1 1 2 := fun _ ↦ ⟨by norm_num, le_rfl⟩
  have hmin_le : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∀ θ ∈ BoundedSplitStrategySet 1 1 1 2,
        surrogateLoss (erratumUref x)
            (toL2Embed zero_le_one
              (evalHycop rotPhaseFlow x (decodeStrategy 1 1 1 2 Nat.one_pos zero_lt_one (z_sel x))
                (erratumU0 x))) ≤
          surrogateLoss (erratumUref x)
            (toL2Embed zero_le_one (evalHycop rotPhaseFlow x θ (erratumU0 x))) + 1 / 4 := by
    intro x hx θ hθ
    have hinf_le :
        marginalOptimalLoss 1 1 zero_le_one 1 2 Nat.one_pos zero_lt_one rotPhaseFlow erratumU0
            erratumUref x ≤
          surrogateLoss (erratumUref x)
            (toL2Embed zero_le_one (evalHycop rotPhaseFlow x θ (erratumU0 x))) := by
      have hLx := continuousOn_prod_right'
        (continuousOn_relaxLoss 1 1 zero_le_one Nat.one_pos zero_lt_one (by norm_num)
          (Set.Icc 0 1) rotPhaseFlow erratumU0 erratumUref hΦ_cont hu₀_cont huref_cont) hx
      have hmem_relax : strategyRelaxEmbed 1 1 θ ∈ strategyRelaxSet 1 1 1 2 := ⟨θ, hθ, rfl⟩
      have hle := correspondenceInf_le_of_continuousOn
        (T := fun _ ↦ strategyRelaxSet 1 1 1 2)
        (f := fun x' z' ↦ surrogateLoss (erratumUref x')
          (toL2Embed zero_le_one
            (evalHycop rotPhaseFlow x' (decodeStrategy 1 1 1 2 Nat.one_pos zero_lt_one z')
              (erratumU0 x'))))
        (x := x) (isCompact_strategyRelaxSet 1 1 zero_lt_one) hLx hmem_relax
      rwa [decodeStrategy_strategyRelaxEmbed Nat.one_pos zero_lt_one hθ] at hle
    exact (hz_mem x hx).2.trans (add_le_add hinf_le le_rfl)
  have hf0_cont : ContinuousOn (fun x ↦ z_sel x ⟨0, by omega⟩) (Set.Icc (0 : ℝ) 1) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) ⟨0, by omega⟩).continuousOn).comp hz_cont
      (fun _ _ ↦ Set.mem_univ _)
  have hf0_val : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      z_sel x ⟨0, by omega⟩ = 0 ∨ z_sel x ⟨0, by omega⟩ = 1 := by
    intro x hx
    obtain ⟨θ, _, hθeq⟩ := hz_rel x hx
    have hz0 : z_sel x ⟨0, by omega⟩ = (θ.len : ℝ) := by
      rw [← hθeq, strategyRelaxEmbed_zero]
    rw [hz0]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 θ.len_le with h | h <;> simp [h]
  have hconst_01 : (∀ x ∈ Set.Icc (0 : ℝ) 1, z_sel x ⟨0, by omega⟩ = 0) ∨
      (∀ x ∈ Set.Icc (0 : ℝ) 1, z_sel x ⟨0, by omega⟩ = 1) := by
    rcases hf0_val 0 ⟨le_rfl, zero_le_one⟩ with h0 | h0
    · left
      intro x hx
      rcases hf0_val x hx with hx0 | hx1
      · exact hx0
      · exfalso
        have hiv_x := intermediate_value_Icc hx.1 (hf0_cont.mono (Set.Icc_subset_Icc_right hx.2))
        have hmem : (1 / 2 : ℝ) ∈ Set.Icc (z_sel 0 ⟨0, by omega⟩) (z_sel x ⟨0, by omega⟩) := by
          rw [h0, hx1]; exact ⟨by norm_num, by norm_num⟩
        obtain ⟨c, hc, hfc⟩ := hiv_x hmem
        rcases hf0_val c ⟨hc.1, hc.2.trans hx.2⟩ with hc0 | hc1 <;> linarith
    · right
      intro x hx
      rcases hf0_val x hx with hx0 | hx1
      · exfalso
        have hiv_x := intermediate_value_Icc' hx.1 (hf0_cont.mono (Set.Icc_subset_Icc_right hx.2))
        have hmem : (1 / 2 : ℝ) ∈ Set.Icc (z_sel x ⟨0, by omega⟩) (z_sel 0 ⟨0, by omega⟩) := by
          rw [h0, hx0]; exact ⟨by norm_num, by norm_num⟩
        obtain ⟨c, hc, hfc⟩ := hiv_x hmem
        rcases hf0_val c ⟨hc.1, hc.2.trans hx.2⟩ with hc0 | hc1 <;> linarith
      · exact hx1
  rcases hconst_01 with hlen0 | hlen1
  · obtain ⟨θ, hθ_mem, hθ_eq⟩ := hz_rel 0 ⟨le_rfl, zero_le_one⟩
    have hθ_len : θ.len = 0 := by
      have h0 : (θ.len : ℝ) = 0 := by
        have := hlen0 0 ⟨le_rfl, zero_le_one⟩
        rwa [← hθ_eq, strategyRelaxEmbed_zero] at this
      exact_mod_cast h0
    have hdec_eq : decodeStrategy 1 1 1 2 Nat.one_pos zero_lt_one (z_sel 0) =
        erratumZeroStrategy := by
      rw [← hθ_eq, decodeStrategy_strategyRelaxEmbed Nat.one_pos zero_lt_one hθ_mem]
      rcases θ with ⟨len, len_le, opSeq, taus, taus_pos⟩
      dsimp only at hθ_len
      subst hθ_len
      congr 1 <;> funext r <;> exact r.elim0
    have hbound := hmin_le 0 ⟨le_rfl, zero_le_one⟩ θ_1 hθ1_mem
    rw [hdec_eq, loss_rotPhaseFlow_zero, loss_rotPhaseFlow_len1 0 1 zero_lt_one] at hbound
    have hR : Real.sqrt ((2 * (0 : ℝ) - 1 - Real.cos (Real.pi * 1)) ^ 2 +
        (1 - Real.sin (Real.pi * 1)) ^ 2) = 1 := by
      rw [mul_one, Real.cos_pi, Real.sin_pi]
      norm_num
    have hL : Real.sqrt ((2 * (0 : ℝ) - 2) ^ 2 + 1) = Real.sqrt 5 := by
      congr 1; norm_num
    rw [hL, hR] at hbound
    have h5 : Real.sqrt 5 ^ 2 ≤ (1 + 1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hbound 2
    rw [Real.sq_sqrt (by norm_num)] at h5
    norm_num at h5
  · have hlen_tau : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∃ τ ∈ Set.Icc (1 : ℝ) 2,
          z_sel x ⟨2, by omega⟩ = τ ∧
          ∀ (hτ : 0 < τ),
            decodeStrategy 1 1 1 2 Nat.one_pos zero_lt_one (z_sel x) =
              ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ τ, fun _ ↦ hτ⟩ := by
      intro x hx
      obtain ⟨θ, hθ_mem, hθ_eq⟩ := hz_rel x hx
      have hθ_len : θ.len = 1 := by
        have h1 : (θ.len : ℝ) = 1 := by
          have := hlen1 x hx
          rwa [← hθ_eq, strategyRelaxEmbed_zero] at this
        exact_mod_cast h1
      have htau_eq : z_sel x ⟨2, by omega⟩ = θ.taus ⟨0, by omega⟩ := by
        rw [← hθ_eq]
        exact strategyRelaxEmbed_tau θ (r := 0) (by omega)
      refine ⟨θ.taus ⟨0, by omega⟩, hθ_mem ⟨0, by omega⟩, htau_eq, fun hτ ↦ ?_⟩
      rw [← hθ_eq, decodeStrategy_strategyRelaxEmbed Nat.one_pos zero_lt_one hθ_mem]
      rcases θ with ⟨len, len_le, opSeq, taus, taus_pos⟩
      dsimp only at hθ_len
      subst hθ_len
      congr 1
      · funext r
        exact Subsingleton.elim _ _
      · funext r
        congr 1
        exact Subsingleton.elim r _
    let f₂ : ℝ → ℝ := fun x ↦ z_sel x ⟨2, by omega⟩
    have hf₂_cont : ContinuousOn f₂ (Set.Icc (0 : ℝ) 1) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) ⟨2, by omega⟩).continuousOn).comp hz_cont
        (fun _ _ ↦ Set.mem_univ _)
    have hf2_0 : f₂ 0 < 3 / 2 := by
      by_contra hge
      have hge' : 3 / 2 ≤ f₂ 0 := not_lt.1 hge
      obtain ⟨τ₀, hτ₀_mem, hτ₀_eq, hdec0⟩ := hlen_tau 0 ⟨le_rfl, zero_le_one⟩
      have hτ₀_ge : 3 / 2 ≤ τ₀ := by dsimp [f₂] at hge'; linarith
      have hτ₀_pos : 0 < τ₀ := by linarith [hτ₀_mem.1]
      have hbound := hmin_le 0 ⟨le_rfl, zero_le_one⟩ θ_1 hθ1_mem
      rw [hdec0 hτ₀_pos, loss_rotPhaseFlow_len1 0 τ₀ hτ₀_pos,
        loss_rotPhaseFlow_len1 0 1 zero_lt_one] at hbound
      have hR : Real.sqrt ((2 * (0 : ℝ) - 1 - Real.cos (Real.pi * 1)) ^ 2 +
          (1 - Real.sin (Real.pi * 1)) ^ 2) = 1 := by
        rw [mul_one, Real.cos_pi, Real.sin_pi]
        norm_num
      have hcos : 0 ≤ Real.cos (Real.pi * τ₀) := by
        have hc : Real.cos (Real.pi * τ₀ - 2 * Real.pi) = Real.cos (Real.pi * τ₀) := by
          simp
        rw [← hc]
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · nlinarith [Real.pi_pos]
        · nlinarith [Real.pi_pos, hτ₀_mem.2]
      have hsin : Real.sin (Real.pi * τ₀) ≤ 0 := by
        have hsin_shift : Real.sin (Real.pi * τ₀ - Real.pi) = -Real.sin (Real.pi * τ₀) := by
          rw [Real.sin_sub_pi]
        have hnonneg : 0 ≤ Real.sin (Real.pi * τ₀ - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hτ₀_mem.1])
            (by nlinarith [Real.pi_pos, hτ₀_mem.2])
        linarith
      have hL : Real.sqrt 2 ≤ Real.sqrt
          ((2 * (0 : ℝ) - 1 - Real.cos (Real.pi * τ₀)) ^ 2 +
            (1 - Real.sin (Real.pi * τ₀)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      rw [hR] at hbound
      have hsq : Real.sqrt 2 ^ 2 ≤ (1 + 1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hL.trans hbound) 2
      rw [Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    have hf2_1 : 3 / 2 < f₂ 1 := by
      by_contra hle
      have hle' : f₂ 1 ≤ 3 / 2 := not_lt.1 hle
      obtain ⟨τ₁, hτ₁_mem, hτ₁_eq, hdec1⟩ := hlen_tau 1 ⟨zero_le_one, le_rfl⟩
      have hτ₁_le : τ₁ ≤ 3 / 2 := by dsimp [f₂] at hle'; linarith
      have hτ₁_pos : 0 < τ₁ := by linarith [hτ₁_mem.1]
      have hbound := hmin_le 1 ⟨zero_le_one, le_rfl⟩ θ_2 hθ2_mem
      rw [hdec1 hτ₁_pos, loss_rotPhaseFlow_len1 1 τ₁ hτ₁_pos,
        loss_rotPhaseFlow_len1 1 2 zero_lt_two] at hbound
      have hR : Real.sqrt ((2 * (1 : ℝ) - 1 - Real.cos (Real.pi * 2)) ^ 2 +
          (1 - Real.sin (Real.pi * 2)) ^ 2) = 1 := by
        rw [show Real.pi * (2 : ℝ) = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi]
        norm_num
      have hcos : Real.cos (Real.pi * τ₁) ≤ 0 := by
        have hc : Real.cos (Real.pi * τ₁ - Real.pi) = -Real.cos (Real.pi * τ₁) :=
          Real.cos_sub_pi (Real.pi * τ₁)
        have hnonneg : 0 ≤ Real.cos (Real.pi * τ₁ - Real.pi) := by
          refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
          · nlinarith [Real.pi_pos, hτ₁_mem.1]
          · nlinarith [Real.pi_pos]
        linarith
      have hsin : Real.sin (Real.pi * τ₁) ≤ 0 := by
        have hsin_shift : Real.sin (Real.pi * τ₁ - Real.pi) = -Real.sin (Real.pi * τ₁) :=
          Real.sin_sub_pi (Real.pi * τ₁)
        have hnonneg : 0 ≤ Real.sin (Real.pi * τ₁ - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hτ₁_mem.1])
            (by nlinarith [Real.pi_pos, hτ₁_mem.2])
        linarith
      have hL : Real.sqrt 2 ≤ Real.sqrt
          ((2 * (1 : ℝ) - 1 - Real.cos (Real.pi * τ₁)) ^ 2 +
            (1 - Real.sin (Real.pi * τ₁)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      rw [hR] at hbound
      have hsq : Real.sqrt 2 ^ 2 ≤ (1 + 1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hL.trans hbound) 2
      rw [Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    obtain ⟨x_star, hx_star_mem, hx_star_eq⟩ :=
      intermediate_value_Icc zero_le_one hf₂_cont ⟨hf2_0.le, hf2_1.le⟩
    obtain ⟨τ_star, hτ_star_mem, hτ_star_eq, hdec_star⟩ := hlen_tau x_star hx_star_mem
    have hτ_val : τ_star = 3 / 2 := by
      dsimp [f₂] at hx_star_eq
      change z_sel x_star ⟨2, by omega⟩ = 3 / 2 at hx_star_eq
      exact hτ_star_eq.symm.trans hx_star_eq
    have hτ_pos : 0 < τ_star := by linarith [hτ_star_mem.1]
    have hL_star :
        (2 : ℝ) ≤
          surrogateLoss (erratumUref x_star)
            (toL2Embed zero_le_one
              (evalHycop rotPhaseFlow x_star
                (decodeStrategy 1 1 1 2 Nat.one_pos zero_lt_one (z_sel x_star))
                (erratumU0 x_star))) := by
      rw [hdec_star hτ_pos, loss_rotPhaseFlow_len1 x_star τ_star hτ_pos, hτ_val,
        show Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by simp [Real.sqrt_sq zero_le_two]]
      apply Real.sqrt_le_sqrt
      nlinarith
    have hmin_star :
        ∃ θ_ref ∈ BoundedSplitStrategySet 1 1 1 2,
          surrogateLoss (erratumUref x_star)
              (toL2Embed zero_le_one (evalHycop rotPhaseFlow x_star θ_ref (erratumU0 x_star))) ≤
            Real.sqrt 2 := by
      rcases le_total x_star (1 / 2) with hx_half | hx_half
      · refine ⟨θ_1, hθ1_mem, ?_⟩
        rw [loss_rotPhaseFlow_len1 x_star 1 zero_lt_one, mul_one, Real.cos_pi, Real.sin_pi]
        apply Real.sqrt_le_sqrt
        nlinarith [hx_star_mem.1]
      · refine ⟨θ_2, hθ2_mem, ?_⟩
        rw [loss_rotPhaseFlow_len1 x_star 2 zero_lt_two,
          show Real.pi * (2 : ℝ) = 2 * Real.pi by ring, Real.cos_two_pi, Real.sin_two_pi]
        apply Real.sqrt_le_sqrt
        nlinarith [hx_star_mem.2]
    obtain ⟨θ_ref, hθ_ref_mem, hθ_ref_le⟩ := hmin_star
    have hbound := hmin_le x_star hx_star_mem θ_ref hθ_ref_mem
    have h2 : (7 / 4 : ℝ) ≤ Real.sqrt 2 := by linarith
    have hsq : (7 / 4 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- **Repaired Theorem (`thm:optimal_policy`, Part 3)**: assuming an explicit continuous
`ε`-optimal policy `θ_star` on compact `Λ`, a depth-2 sigmoid `NeuralNetwork.ANN` uniformly
approximates `θ_star` and yields `(ε + η)`-optimal decoded strategies (`Policy.lean`). -/
theorem erratum_optimal_policy_repaired {d d_pde n Kmax : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hΛ : IsCompact Λ)
    (Φhat : Fin n → EuclideanSpace ℝ (Fin d) → ℝ → TorusSobolev d_pde s → TorusSobolev d_pde s)
    (u₀ : EuclideanSpace ℝ (Fin d) → TorusSobolev d_pde s)
    (u_ref : EuclideanSpace ℝ (Fin d) → TorusL2 d_pde)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ × TorusSobolev d_pde s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ)
    (θ_star : EuclideanSpace ℝ (Fin d) → SplitStrategy n Kmax)
    (hθ_mem : ∀ x ∈ Λ, θ_star x ∈ BoundedSplitStrategySet n Kmax τ_min τ_max)
    (hθ_cont : ContinuousOn (strategyRelaxEmbed n Kmax ∘ θ_star) Λ)
    {ε δ η : ℝ}
    (hθ_eps : ∀ x ∈ Λ, ∀ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max,
      surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x (θ_star x) (u₀ x))) ≤
        surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))) + ε)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (π : NeuralNetwork.ANN) (hin : π.inDim = d) (hout : π.outDim = 1 + Kmax * n + Kmax),
      π.length = 2 ∧
      ∀ x ∈ Λ,
        let z_pi := WithLp.toLp 2 (π.realizeAt Real.sigmoid hin hout x.ofLp)
        let θ_pi := decodeStrategy n Kmax τ_min τ_max hn hτ_min z_pi
        ‖z_pi - strategyRelaxEmbed n Kmax (θ_star x)‖ < δ ∧
        θ_pi ∈ BoundedSplitStrategySet n Kmax τ_min τ_max ∧
        ∀ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max,
          surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ_pi (u₀ x))) <
            surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))) + ε + η :=
  thm_optimal_policy_neural_of_continuous hs hn hτ_min hτ_le Λ hΛ Φhat u₀ u_ref hΦ_cont hu₀_cont
    huref_cont θ_star hθ_mem hθ_cont hθ_eps hδ hη

end ErratumOptimalPolicy

end Papers.arxiv_2605_00820
end
