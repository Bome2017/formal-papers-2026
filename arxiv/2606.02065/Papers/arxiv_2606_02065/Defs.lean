module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.SupportMeasurability
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Euclidean.PowerDiagram
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-! # Core Definitions and Functionals for Poisson–Laguerre Inversion

Shared geometric and statistical definitions for `arXiv:2606.02065v1`, including the Poisson
point process characterization (`IsPoissonProcess`), `d`-dimensional unit-ball volume `unitBallVol`,
weight cumulative measure function `cdfOfMeasure`, cell-inclusion density `pF`, repaired
affine-power map `f0`, criterion function `critFun`, WLS objective `wlsObj`, and summary functionals
`Dn`, `Bn`, `Mn`, `An`, and `lambdaOfC`.

## Main declarations
- `IsPoissonProcess`, `isPoissonProcess_iff`
- `unitBallVol`, `unitBallVol_eq_volumeReal_closedBall`, `unitBallVol_two`
- `cdfOfMeasure`, `exists_cdfOfMeasure_pos`, `ennreal_ofReal_cdfOfMeasure`
- `pFENN`, `pF`, `measurable_pF`, `f0`, `fInv`, `f0Homeomorph`, `transformedWindow`
- `cellVol`, `measurable_cellVol`, `cellCentroid`, `measurable_cellCentroid`
- `critFun`, `critFun_eq`, `critLimit`, `wlsObj`, `Dn`, `Bn`, `Mn`, `An`, `lambdaOfC`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`): Sections 2 and 4–5
(`Definition 1` at `main.tex:144–150`, `\label{reconstruction_preliminaries}`,
`\label{section_wls_reconstruction}`, `\label{def_criterion_function}`,
`\label{def_dn_mean_volume}`, `\label{def_bn_centered_centroids}`, `\label{lambda_c_def}`,
`\label{Mn0_def}`, `\label{def_an_mean_generator}`). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_02065

section PointProcessDef

/-- **Definition 1** (`main.tex:144–150`): a Poisson point process with `σ`-finite intensity
measure `Λ` on `X`, realized via `TauCeti.Probability.IsPoissonRandomMeasure`. -/
abbrev IsPoissonProcess {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X) : Prop :=
  TauCeti.Probability.IsPoissonRandomMeasure P N Λ

/-- **Definition 1** (`main.tex:144–150`): characterization of `IsPoissonProcess P N Λ` via
Poisson-distributed counts on measurable sets of finite `Λ`-measure and mutual independence across
pairwise disjoint measurable sets. -/
theorem isPoissonProcess_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} :
    IsPoissonProcess P N Λ ↔
      Measurable N ∧
      (∀ (n : ℕ) (A : Fin n → Set X),
        (∀ i : Fin n, MeasurableSet (A i) ∧ Λ (A i) < ⊤) →
        Pairwise (Function.onFun Disjoint A) →
        ProbabilityTheory.iIndepFun (fun i ω ↦ N ω (A i)) P ∧
          ∀ i : Fin n,
            ProbabilityTheory.HasLaw (fun ω ↦ N ω (A i))
              (Measure.map Nat.cast
                (ProbabilityTheory.poissonMeasure (Λ (A i)).toNNReal)) P) ∧
      (∀ A : Set X, MeasurableSet A → Λ A = ⊤ → ∀ᵐ ω ∂P, N ω A = ⊤) :=
  TauCeti.Probability.isPoissonRandomMeasure_iff

end PointProcessDef

section UnitBall

/-- Volume of the closed unit Euclidean ball in `ℝ^d`: `π ^ (d / 2) / Γ (d / 2 + 1)`. -/
def unitBallVol (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Definitional equality for `unitBallVol`. -/
lemma unitBallVol_def (d : ℕ) :
    unitBallVol d = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by rfl

/-- Positivity of `unitBallVol d` for every `d : ℕ`. -/
lemma unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  rw [unitBallVol_def]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by positivity))

private lemma sqrt_pi_pow_eq_rpow (d : ℕ) :
    Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; ring_nf

/-- Volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
lemma volume_closedBall_eq_unitBallVol {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) =
      ENNReal.ofReal (unitBallVol d * r ^ d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, sqrt_pi_pow_eq_rpow,
    ← unitBallVol_def, mul_comm, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (unitBallVol_pos d).le]

/-- Volume of an open ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
lemma volume_ball_eq_unitBallVol {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (unitBallVol d * r ^ d) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, sqrt_pi_pow_eq_rpow,
    ← unitBallVol_def, mul_comm, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (unitBallVol_pos d).le]

/-- Real volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`). -/
lemma volumeReal_closedBall_eq_unitBallVol {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = unitBallVol d * r ^ d := by
  rw [Measure.real, volume_closedBall_eq_unitBallVol x hr,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVol_pos d).le (pow_nonneg hr d))]

/-- `unitBallVol d` equals the Lebesgue volume of the closed unit ball in `ℝ^d` (`1 ≤ d`). -/
lemma unitBallVol_eq_volumeReal_closedBall (d : ℕ) [NeZero d] :
    unitBallVol d = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [volumeReal_closedBall_eq_unitBallVol _ zero_le_one, one_pow, mul_one]

/-- Exact unit-disk area `unitBallVol 2 = π`. -/
lemma unitBallVol_two : unitBallVol 2 = Real.pi := by
  rw [unitBallVol_def]
  norm_num [Real.Gamma_add_one, Real.Gamma_one]

end UnitBall

section WeightCdf

/-- Cumulative weight function `F(z) = Fmeas((0, z])` associated with a measure `Fmeas` on `ℝ`. -/
def cdfOfMeasure (Fmeas : Measure ℝ) (z : ℝ) : ℝ := Fmeas.real (Set.Ioc 0 z)

/-- Definitional equality for `cdfOfMeasure`. -/
lemma cdfOfMeasure_def (Fmeas : Measure ℝ) (z : ℝ) :
    cdfOfMeasure Fmeas z = Fmeas.real (Set.Ioc 0 z) := by rfl

/-- Nonnegativity of `cdfOfMeasure`. -/
lemma cdfOfMeasure_nonneg (Fmeas : Measure ℝ) (z : ℝ) : 0 ≤ cdfOfMeasure Fmeas z := by
  rw [cdfOfMeasure_def]
  exact measureReal_nonneg

/-- `cdfOfMeasure` vanishes on `(-∞, 0]`. -/
lemma cdfOfMeasure_of_nonpos (Fmeas : Measure ℝ) {z : ℝ} (hz : z ≤ 0) :
    cdfOfMeasure Fmeas z = 0 := by
  simp [cdfOfMeasure_def, Set.Ioc_eq_empty_of_le hz]

/-- Monotonicity of `cdfOfMeasure`. -/
lemma cdfOfMeasure_mono {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas] :
    Monotone (cdfOfMeasure Fmeas) := by
  intro a b hab
  rw [cdfOfMeasure_def, cdfOfMeasure_def]
  exact measureReal_mono (Set.Ioc_subset_Ioc_right hab)
    (isCompact_Icc.measure_lt_top.trans_le' (Fmeas.mono Set.Ioc_subset_Icc_self)).ne

/-- `ENNReal.ofReal (cdfOfMeasure Fmeas z)` recovers `Fmeas (Ioc 0 z)` when `Fmeas` is locally
finite. -/
lemma ennreal_ofReal_cdfOfMeasure (Fmeas : Measure ℝ) [IsFiniteMeasureOnCompacts Fmeas]
    (z : ℝ) : ENNReal.ofReal (cdfOfMeasure Fmeas z) = Fmeas (Set.Ioc 0 z) := by
  have hlt : Fmeas (Set.Ioc 0 z) ≠ ∞ := by
    by_cases hz : 0 ≤ z
    · exact ((Fmeas.mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hz)]; simp
  rw [cdfOfMeasure_def, Measure.real, ENNReal.ofReal_toReal hlt]

/-- If `Fmeas (Ioi 0) ≠ 0`, then `cdfOfMeasure Fmeas z > 0` for some `z > 0`. -/
lemma exists_cdfOfMeasure_pos {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF : Fmeas (Set.Ioi 0) ≠ 0) :
    ∃ z > 0, 0 < cdfOfMeasure Fmeas z := by
  have hcov : (⋃ n : ℕ, Set.Ioc (0 : ℝ) (n + 1)) = Set.Ioi 0 := by
    ext x; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hx ↦ ⟨⌈x⌉₊, hx,
      (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_succ _)⟩⟩
  have hex : ∃ n : ℕ, Fmeas (Set.Ioc (0 : ℝ) (n + 1)) ≠ 0 := by
    by_contra! h0
    apply hF
    rw [← hcov, measure_iUnion_null h0]
  obtain ⟨n, hn⟩ := hex
  have hlt : Fmeas (Set.Ioc (0 : ℝ) (n + 1)) ≠ ∞ :=
    ((Fmeas.mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  rw [cdfOfMeasure_def, Measure.real]
  exact ENNReal.toReal_pos hn hlt

end WeightCdf

section InversionDefs

/-- Extended-nonnegative cell-inclusion density `p_F(y) ∈ [0, ∞]`. -/
def pFENN (d : ℕ) (Fmeas : Measure ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ h in Set.Ioi (0 : ℝ),
    (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) *
      ∫⁻ t in Set.Ioc 0 (‖y‖ ^ 2 + h),
        ENNReal.ofReal ((‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas) : ℝ≥0∞) ∂Fmeas

/-- Definitional equality for `pFENN`. -/
lemma pFENN_def (d : ℕ) (Fmeas : Measure ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    pFENN d Fmeas y = ∫⁻ h in Set.Ioi (0 : ℝ),
      (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) *
        ∫⁻ t in Set.Ioc 0 (‖y‖ ^ 2 + h),
          ENNReal.ofReal ((‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas) : ℝ≥0∞) ∂Fmeas := by rfl

/-- Real-valued cell-inclusion probability density `p_F(y) = (pFENN d Fmeas y).toReal`. -/
def pF (d : ℕ) (Fmeas : Measure ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (pFENN d Fmeas y).toReal

/-- Definitional equality for `pF`. -/
lemma pF_def (d : ℕ) (Fmeas : Measure ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    pF d Fmeas y = (pFENN d Fmeas y).toReal := by rfl

/-- Nonnegativity of `pF`. -/
lemma pF_nonneg (d : ℕ) (Fmeas : Measure ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pF d Fmeas y := ENNReal.toReal_nonneg

/-- Radial symmetry of `pFENN`: `pFENN d Fmeas (-y) = pFENN d Fmeas y`. -/
lemma pFENN_neg (d : ℕ) (Fmeas : Measure ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    pFENN d Fmeas (-y) = pFENN d Fmeas y := by
  simp [pFENN_def, norm_neg]

/-- Radial symmetry of `pF`: `pF d Fmeas (-y) = pF d Fmeas y`. -/
lemma pF_neg (d : ℕ) (Fmeas : Measure ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    pF d Fmeas (-y) = pF d Fmeas y := by
  simp [pF_def, pFENN_neg]

/-- Borel measurability of `pFENN d Fmeas`. -/
lemma measurable_pFENN (d : ℕ) (Fmeas : Measure ℝ) [IsFiniteMeasureOnCompacts Fmeas] :
    Measurable (pFENN d Fmeas) := by
  have hg : Measurable fun a : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
      if a.2 ∈ Set.Ioc 0 (‖a.1.1‖ ^ 2 + a.1.2)
      then ENNReal.ofReal ((‖a.1.1‖ ^ 2 + a.1.2 - a.2) ^ ((d : ℝ) / 2)) else 0 := by
    refine Measurable.ite ?_ ?_ measurable_const
    · have h1 : Measurable fun a : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦ a.2 := measurable_snd
      have h2 : Measurable fun a : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
          ‖a.1.1‖ ^ 2 + a.1.2 := by fun_prop
      exact (measurableSet_lt measurable_const h1).inter (measurableSet_le h1 h2)
    · fun_prop
  have hinner : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫⁻ t in Set.Ioc 0 (‖p.1‖ ^ 2 + p.2),
        ENNReal.ofReal ((‖p.1‖ ^ 2 + p.2 - t) ^ ((d : ℝ) / 2)) ∂Fmeas := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∫⁻ t in Set.Ioc 0 (‖p.1‖ ^ 2 + p.2),
          ENNReal.ofReal ((‖p.1‖ ^ 2 + p.2 - t) ^ ((d : ℝ) / 2)) ∂Fmeas) =
        fun p ↦ ∫⁻ t, (if t ∈ Set.Ioc 0 (‖p.1‖ ^ 2 + p.2)
          then ENNReal.ofReal ((‖p.1‖ ^ 2 + p.2 - t) ^ ((d : ℝ) / 2)) else 0) ∂Fmeas := by
      ext1 p; rw [← lintegral_indicator measurableSet_Ioc]
      congr 1; ext1 t; split_ifs with h <;> simp [h]
    rw [heq]
    exact hg.lintegral_prod_right'
  have houter : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) *
        ∫⁻ t in Set.Ioc 0 (‖p.1‖ ^ 2 + p.2),
          ENNReal.ofReal ((‖p.1‖ ^ 2 + p.2 - t) ^ ((d : ℝ) / 2)) ∂Fmeas) : ℝ≥0∞) :=
    (ENNReal.continuous_coe.measurable.comp ENNReal.measurable_expNeg).comp
      (measurable_const.mul hinner)
  rw [show pFENN d Fmeas = fun y ↦ ∫⁻ h in Set.Ioi (0 : ℝ),
      (ENNReal.expNeg (ENNReal.ofReal (unitBallVol d) *
        ∫⁻ t in Set.Ioc 0 (‖y‖ ^ 2 + h),
          ENNReal.ofReal ((‖y‖ ^ 2 + h - t) ^ ((d : ℝ) / 2)) ∂Fmeas) : ℝ≥0∞) ∂Fmeas from
    funext fun y ↦ pFENN_def d Fmeas y]
  exact houter.lintegral_prod_right'

/-- Borel measurability of `pF d Fmeas`. -/
lemma measurable_pF (d : ℕ) (Fmeas : Measure ℝ) [IsFiniteMeasureOnCompacts Fmeas] :
    Measurable (pF d Fmeas) :=
  (measurable_pFENN d Fmeas).ennreal_toReal

/-- Repaired affine-power transformation `f_0` (`main.tex` Section 4, fixed signs from
Section 3 Lemma 1): maps `(x, h)` via `Metric.laguerreTransform lam0⁻¹ (-(lam0⁻¹ • c0)) 0`. -/
def f0 {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ :=
  Metric.laguerreTransform lam0⁻¹ (-(lam0⁻¹ • c0)) 0 p

/-- Definitional equality for `f0`. -/
lemma f0_def {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d)) :
    f0 lam0 c0 = Metric.laguerreTransform lam0⁻¹ (-(lam0⁻¹ • c0)) 0 := by rfl

/-- Pointwise evaluation of `f0`. -/
@[simp] lemma f0_apply {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    f0 lam0 c0 p = (lam0⁻¹ • p.1 - lam0⁻¹ • c0,
      lam0⁻¹ * p.2 - lam0⁻¹ * (lam0⁻¹ - 1) * ‖p.1‖ ^ 2 +
        2 * lam0⁻¹ * ⟪p.1, lam0⁻¹ • c0⟫) := by
  rw [f0_def, Metric.laguerreTransform_apply]
  ext <;> simp [sub_eq_add_neg, add_zero, inner_neg_right, mul_neg]

/-- Forward inversion map `f((x, h); λ, c)` (`main.tex:393`). -/
def fInv {d : ℕ} (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ :=
  Metric.laguerreTransform lam c 0 p

/-- Definitional equality for `fInv`. -/
lemma fInv_def {d : ℕ} (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    fInv lam c = Metric.laguerreTransform lam c 0 := by rfl

/-- Pointwise evaluation of `fInv`. -/
@[simp] lemma fInv_apply {d : ℕ} (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    fInv lam c p = (lam • p.1 + c,
      lam * p.2 - lam * (lam - 1) * ‖p.1‖ ^ 2 - 2 * lam * ⟪p.1, c⟫) := by
  rw [fInv_def, Metric.laguerreTransform_apply, add_zero]

/-- Applying `fInv lam0 c0` to `f0 lam0 c0 p` recovers `p.1` and shifts `p.2` by a constant
depending only on `(lam0, c0)` (`lam0 ≠ 0`). -/
lemma fInv_f0_eq {d : ℕ} {lam0 : ℝ} (hlam0 : lam0 ≠ 0) (c0 : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    fInv lam0 c0 (f0 lam0 c0 p) = (p.1, p.2 + (1 + lam0⁻¹) * ‖c0‖ ^ 2) := by
  rw [fInv_def, f0_def]
  have hcomp := Metric.laguerreTransform_comp lam0 lam0⁻¹ c0 (-(lam0⁻¹ • c0)) 0 0 p
  rw [mul_inv_cancel₀ hlam0] at hcomp
  rw [hcomp, Metric.laguerreTransform_apply]
  have hvec : lam0 • -(lam0⁻¹ • c0) + c0 = 0 := by
    simp [smul_neg, smul_smul, hlam0]
  rw [hvec]
  ext
  · simp
  · simp only [one_mul, sub_self, zero_mul, sub_zero, mul_zero, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, inner_zero_right, add_zero]
    field_simp [hlam0]; ring

/-- Continuity of `f0 lam0 c0`. -/
lemma continuous_f0 {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d)) :
    Continuous (f0 lam0 c0) := by
  have heq : f0 lam0 c0 = fun p ↦ (lam0⁻¹ • p.1 - lam0⁻¹ • c0,
      lam0⁻¹ * p.2 - lam0⁻¹ * (lam0⁻¹ - 1) * ‖p.1‖ ^ 2 +
        2 * lam0⁻¹ * ⟪p.1, lam0⁻¹ • c0⟫) := by
    ext1 p; exact f0_apply lam0 c0 p
  rw [heq]; fun_prop

/-- Continuity of `fInv lam c`. -/
lemma continuous_fInv {d : ℕ} (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Continuous (fInv lam c) := by
  have heq : fInv lam c = fun p ↦ (lam • p.1 + c,
      lam * p.2 - lam * (lam - 1) * ‖p.1‖ ^ 2 - 2 * lam * ⟪p.1, c⟫) := by
    ext1 p; exact fInv_apply lam c p
  rw [heq]; fun_prop

/-- Homeomorphism witnessing `f0 lam0 c0` and `fInv lam0 c0` up to constant weight shift. -/
def f0Homeomorph {d : ℕ} {lam0 : ℝ} (hlam0 : lam0 ≠ 0)
    (c0 : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun := f0 lam0 c0
  invFun := fun q ↦ ((fInv lam0 c0 q).1, (fInv lam0 c0 q).2 - (1 + lam0⁻¹) * ‖c0‖ ^ 2)
  left_inv p := by
    dsimp only
    rw [fInv_f0_eq hlam0]; ext <;> simp
  right_inv q := by
    dsimp only
    have hinv : ((fInv lam0 c0 q).1, (fInv lam0 c0 q).2 - (1 + lam0⁻¹) * ‖c0‖ ^ 2) =
        Metric.laguerreTransform lam0 c0 (-((1 + lam0⁻¹) * ‖c0‖ ^ 2)) q := by
      simp [fInv_apply, Metric.laguerreTransform_apply, sub_eq_add_neg]
    rw [hinv, f0_def]
    have hcomp := Metric.laguerreTransform_comp lam0⁻¹ lam0 (-(lam0⁻¹ • c0)) c0 0
      (-((1 + lam0⁻¹) * ‖c0‖ ^ 2)) q
    rw [inv_mul_cancel₀ hlam0] at hcomp
    rw [hcomp, Metric.laguerreTransform_apply]
    have hvec : lam0⁻¹ • c0 + -(lam0⁻¹ • c0) = 0 := add_neg_cancel _
    rw [hvec]
    ext
    · simp
    · simp only [one_mul, sub_self, zero_mul, sub_zero, mul_neg, mul_zero,
        inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        inner_zero_right, add_zero]
      field_simp [hlam0]; ring
  continuous_toFun := continuous_f0 lam0 c0
  continuous_invFun :=
    ((continuous_fst.comp (continuous_fInv lam0 c0)).prodMk
      ((continuous_snd.comp (continuous_fInv lam0 c0)).sub continuous_const))

/-- `f0 lam0 c0` preserves all Laguerre cells (`0 < lam0`). -/
lemma laguerreCell_support_map_f0 {d : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    Metric.laguerreCell (μ.map (f0 lam0 c0)).support (f0 lam0 c0 p) =
      Metric.laguerreCell μ.support p := by
  have he : (μ.map (f0 lam0 c0)).support = f0 lam0 c0 '' μ.support :=
    support_map_homeomorph (f0Homeomorph hlam0.ne' c0) μ
  rw [he, f0_def, Metric.laguerreCell_image_laguerreTransform (inv_pos.mpr hlam0)]

/-- Transformed observation window `W_n^0 = (1/λ₀) W_n - (1/λ₀) c₀`. -/
def transformedWindow {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x ↦ lam0⁻¹ • x - lam0⁻¹ • c0) '' W

/-- Definitional equality for `transformedWindow`. -/
lemma transformedWindow_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) :
    transformedWindow W lam0 c0 = (fun x ↦ lam0⁻¹ • x - lam0⁻¹ • c0) '' W := by rfl

/-- Membership characterization for `transformedWindow`. -/
@[simp] lemma mem_transformedWindow_iff {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {lam0 : ℝ} (hlam0 : lam0 ≠ 0) {c0 y : EuclideanSpace ℝ (Fin d)} :
    y ∈ transformedWindow W lam0 c0 ↔ lam0 • y + c0 ∈ W := by
  rw [transformedWindow_def, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [smul_sub, smul_smul, hlam0] using hx
  · intro hy
    refine ⟨lam0 • y + c0, hy, ?_⟩
    simp [smul_add, smul_smul, hlam0]

/-- Cell volume `v_{x, h} = ν_d(C((x, h), μ.support))`. -/
def cellVol {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  volume.real (Metric.laguerreCell μ.support p)

/-- Definitional equality for `cellVol`. -/
lemma cellVol_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    cellVol μ p = volume.real (Metric.laguerreCell μ.support p) := by rfl

/-- Nonnegativity of `cellVol`. -/
lemma cellVol_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : 0 ≤ cellVol μ p := by
  rw [cellVol_def]; exact measureReal_nonneg

/-- `cellVol` is invariant under `f0` when `0 < lam0`. -/
lemma cellVol_map_f0 {d : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    cellVol (μ.map (f0 lam0 c0)) (f0 lam0 c0 p) = cellVol μ p := by
  rw [cellVol_def, cellVol_def, laguerreCell_support_map_f0 hlam0]

/-- `cellVol` is invariant under `markedShift`. -/
lemma cellVol_markedShift {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    cellVol (μ.markedShift x) (p.1 - x, p.2) = cellVol μ p := by
  rw [cellVol_def, cellVol_def, laguerreCell_support_markedShift, Measure.real,
    measure_vadd, ← Measure.real]

/-- Joint Borel measurability of `(μ, p) ↦ volume (Metric.laguerreCell μ.support p)`. -/
lemma measurable_volume_laguerreCell_support (d : ℕ) :
    Measurable fun q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      volume (Metric.laguerreCell q.1.support q.2) := by
  have heq : (fun q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      volume (Metric.laguerreCell q.1.support q.2)) =
      fun q ↦ ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ({t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
          t.2.2 ∈ Metric.laguerreCell t.1.support t.2.1}).indicator (fun _ ↦ 1) (q.1, q.2, y) := by
    ext1 q
    rw [← lintegral_indicator_one (Metric.measurableSet_laguerreCell q.1.support q.2)]
    congr 1 with y
  rw [heq]
  have hind : Measurable fun a : (Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) ↦
      ({t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
        t.2.2 ∈ Metric.laguerreCell t.1.support t.2.1}).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (a.1.1, a.1.2, a.2) := by
    have hm : MeasurableSet {a : (Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
          (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) |
        (a.1.1, a.1.2, a.2) ∈ {t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
          t.2.2 ∈ Metric.laguerreCell t.1.support t.2.1}} :=
      (measurableSet_mem_laguerreCell_support d).preimage
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact measurable_one.indicator hm
  exact hind.lintegral_prod_right'

/-- Joint Borel measurability of `cellVol`. -/
lemma measurable_cellVol (d : ℕ) :
    Measurable fun q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellVol q.1 q.2 := by
  rw [show (fun q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
      (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellVol q.1 q.2) =
      fun q ↦ (volume (Metric.laguerreCell q.1.support q.2)).toReal from
    funext fun q ↦ by rw [cellVol_def, Measure.real]]
  exact (measurable_volume_laguerreCell_support d).ennreal_toReal

/-- Cell centroid `c_{x, h} = c(C((x, h), μ.support))` (equals `0` when `v_{x, h} = 0`). -/
def cellCentroid {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  Convex.centroid (Metric.laguerreCell μ.support p)

/-- Definitional equality for `cellCentroid`. -/
lemma cellCentroid_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    cellCentroid μ p = Convex.centroid (Metric.laguerreCell μ.support p) := by rfl

/-- `cellCentroid` defaults to `0` when `cellVol μ p = 0`. -/
lemma cellCentroid_of_cellVol_eq_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (p : EuclideanSpace ℝ (Fin d) × ℝ)
    (h0 : cellVol μ p = 0) : cellCentroid μ p = 0 := by
  rw [cellCentroid_def, Convex.centroid_def, ← cellVol_def, h0, inv_zero, zero_smul]

/-- `cellCentroid` is invariant under `f0` when `0 < lam0`. -/
lemma cellCentroid_map_f0 {d : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    cellCentroid (μ.map (f0 lam0 c0)) (f0 lam0 c0 p) = cellCentroid μ p := by
  rw [cellCentroid_def, cellCentroid_def, laguerreCell_support_map_f0 hlam0]

/-- Translation equivariance of `cellCentroid` under `markedShift` for positive-volume
integrable cells. -/
lemma cellCentroid_markedShift {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (p : EuclideanSpace ℝ (Fin d) × ℝ)
    (hpos : 0 < cellVol μ p)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
      (volume.restrict (Metric.laguerreCell μ.support p))) :
    cellCentroid (μ.markedShift x) (p.1 - x, p.2) = cellCentroid μ p - x := by
  rw [cellCentroid_def, cellCentroid_def, laguerreCell_support_markedShift,
    Convex.centroid_def, Convex.centroid_def, Measure.real, measure_vadd, ← Measure.real]
  have hfin : volume (Metric.laguerreCell μ.support p) ≠ ∞ := by
    intro htop; rw [cellVol_def, Measure.real, htop] at hpos; simp at hpos
  have hfm : IsFiniteMeasure (volume.restrict (Metric.laguerreCell μ.support p)) :=
    ⟨by simpa using hfin.lt_top⟩
  let C := Metric.laguerreCell μ.support p
  have hC : MeasurableSet C := Metric.measurableSet_laguerreCell μ.support p
  have hmap : ∫ y in (-x) +ᵥ C, y = ∫ y in C, (y - x) := by
    rw [← integral_indicator (hC.const_vadd (-x)), ← integral_sub_right_eq_self _ x,
      ← integral_indicator hC]
    congr 1; ext1 y
    by_cases hy : y ∈ C
    · have hmem : y - x ∈ (-x) +ᵥ C := by
        rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
        simpa [sub_eq_add_neg, add_assoc] using hy
      simp [hy, hmem]
    · have hmem : y - x ∉ (-x) +ᵥ C := by
        rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
        simpa [sub_eq_add_neg, add_assoc] using hy
      simp [hy, hmem]
  have huniv : (volume.restrict (Metric.laguerreCell μ.support p)).real univ = cellVol μ p := by
    simp [Measure.real, cellVol_def]
  rw [hmap, integral_sub hint (integrable_const x), integral_const, huniv,
    smul_sub, smul_smul, ← cellVol_def, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Joint Borel measurability of `cellCentroid`. -/
lemma measurable_cellCentroid (d : ℕ) :
    Measurable fun q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellCentroid q.1 q.2 := by
  let S : Set ((Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d)) :=
    {a | (a.1.1, a.1.2, a.2) ∈ {t : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) |
        t.2.2 ∈ Metric.laguerreCell t.1.support t.2.1}}
  have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hf_m : Measurable fun a : (Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) ↦
      S.indicator (fun p ↦ p.2) a :=
    measurable_snd.indicator hS
  have heq : (fun q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ y in Metric.laguerreCell q.1.support q.2, y) =
      fun q ↦ ∫ y, S.indicator (fun p ↦ p.2) (q, y) := by
    ext1 q
    rw [← integral_indicator (Metric.measurableSet_laguerreCell q.1.support q.2)]
    congr 1 with y
  have hint_m : Measurable fun q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
        (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      ∫ y in Metric.laguerreCell q.1.support q.2, y := by
    rw [heq]
    exact hf_m.stronglyMeasurable.integral_prod_right'.measurable
  rw [show (fun q : Measure (EuclideanSpace ℝ (Fin d) × ℝ) ×
      (EuclideanSpace ℝ (Fin d) × ℝ) ↦ cellCentroid q.1 q.2) =
      fun q ↦ (cellVol q.1 q.2)⁻¹ • ∫ y in Metric.laguerreCell q.1.support q.2, y from
    funext fun q ↦ by rw [cellCentroid_def, Convex.centroid_def, cellVol_def]]
  exact (measurable_cellVol d).inv.smul hint_m

/-- Weighted least-squares criterion function `T_n(λ, c)` (`main.tex` `(7)`). -/
def critFun {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real W)⁻¹ *
    ∫ p in (transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ),
      (∫ y in Metric.laguerreCell (μ.map (f0 lam0 c0)).support p,
        ‖lam • p.1 + c - y‖ ^ 2) ∂(μ.map (f0 lam0 c0))

/-- Definitional equality for `critFun`. -/
lemma critFun_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    critFun W lam0 c0 μ lam c = (volume.real W)⁻¹ *
      ∫ p in (transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ),
        (∫ y in Metric.laguerreCell (μ.map (f0 lam0 c0)).support p,
          ‖lam • p.1 + c - y‖ ^ 2) ∂(μ.map (f0 lam0 c0)) := by rfl

/-- Nonnegativity of `critFun`. -/
lemma critFun_nonneg {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    0 ≤ critFun W lam0 c0 μ lam c := by
  rw [critFun_def]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Change-of-variables identity `(7)` expressing `T_n(λ, c)` directly as an integral over `μ`. -/
theorem critFun_eq {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (lam : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) :
    critFun W lam0 c0 μ lam c = (volume.real W)⁻¹ *
      ∫ p in W ×ˢ (Set.univ : Set ℝ),
        (∫ y in Metric.laguerreCell μ.support p,
          ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) ∂μ := by
  rw [critFun_def]
  let e := f0Homeomorph hlam0.ne' c0
  have he_m : MeasurableEmbedding e := e.measurableEmbedding
  have he' : (e : EuclideanSpace ℝ (Fin d) × ℝ → _) = f0 lam0 c0 := rfl
  have hpre : e ⁻¹' ((transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ)) =
      W ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_univ, and_true, he',
      mem_transformedWindow_iff hlam0.ne', f0_apply]
    have hvec : lam0 • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c0 = p.1 := by
      simp [smul_sub, smul_smul, hlam0.ne']
    rw [hvec]
  have hf_eq : (fun p ↦ ∫ y in Metric.laguerreCell (μ.map e).support (e p),
        ‖lam • (e p).1 + c - y‖ ^ 2) =
      fun p ↦ ∫ y in Metric.laguerreCell μ.support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2 := by
    ext1 p
    rw [he', laguerreCell_support_map_f0 hlam0, f0_apply]
  rw [show (μ.map (f0 lam0 c0)) = μ.map e from rfl,
    he_m.setIntegral_map
      (fun p ↦ ∫ y in Metric.laguerreCell (μ.map e).support p, ‖lam • p.1 + c - y‖ ^ 2)
      ((transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ)), hpre, hf_eq]

/-- Limiting criterion value `T(λ, c) ∈ [0, ∞]` (`main.tex` Theorem 3). -/
def critLimit {d : ℕ} (Fmeas : Measure ℝ) (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  if lam = lam0 then
    ENNReal.ofReal (‖c - c0‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y)
  else ∞

/-- Definitional equality for `critLimit`. -/
lemma critLimit_def {d : ℕ} (Fmeas : Measure ℝ) (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    critLimit Fmeas lam0 c0 lam c = if lam = lam0 then
      ENNReal.ofReal (‖c - c0‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y)
      else ∞ := by rfl

/-- Volume-weighted centroid least-squares objective (`main.tex` `(9)`). -/
def wlsObj {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (lam : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real W)⁻¹ *
    ∫ p in W ×ˢ (Set.univ : Set ℝ),
      cellVol μ p * ‖lam • p.1 + c - cellCentroid μ p‖ ^ 2 ∂μ

/-- Definitional equality for `wlsObj`. -/
lemma wlsObj_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (lam : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) :
    wlsObj W μ lam c = (volume.real W)⁻¹ *
      ∫ p in W ×ˢ (Set.univ : Set ℝ),
        cellVol μ p * ‖lam • p.1 + c - cellCentroid μ p‖ ^ 2 ∂μ := by rfl

/-- Mean observed cell volume `D_n` (`main.tex` `(12)`). -/
def Dn {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  (volume.real W)⁻¹ * ∫ p in W ×ˢ (Set.univ : Set ℝ), cellVol μ p ∂μ

/-- Definitional equality for `Dn`. -/
lemma Dn_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Dn W μ = (volume.real W)⁻¹ * ∫ p in W ×ˢ (Set.univ : Set ℝ), cellVol μ p ∂μ := by rfl

/-- Volume-weighted centered cell centroids `B_n` (`main.tex` `(13)`). -/
def Bn {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : EuclideanSpace ℝ (Fin d) :=
  (volume.real W)⁻¹ •
    ∫ p in W ×ˢ (Set.univ : Set ℝ), cellVol μ p • (cellCentroid μ p - p.1) ∂μ

/-- Definitional equality for `Bn`. -/
lemma Bn_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Bn W μ = (volume.real W)⁻¹ •
      ∫ p in W ×ˢ (Set.univ : Set ℝ), cellVol μ p • (cellCentroid μ p - p.1) ∂μ := by rfl

/-- Strong convexity half-parameter `M_n` (`main.tex` `(15)`). -/
def Mn {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  (volume.real W)⁻¹ *
    ∫ p in (transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ),
      cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2 ∂(μ.map (f0 lam0 c0))

/-- Definitional equality for `Mn`. -/
lemma Mn_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Mn W lam0 c0 μ = (volume.real W)⁻¹ *
      ∫ p in (transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ),
        cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2 ∂(μ.map (f0 lam0 c0)) := by rfl

/-- Volume-weighted average generator vector `A_n` (`main.tex` `(17)`). -/
def An {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : EuclideanSpace ℝ (Fin d) :=
  (volume.real W)⁻¹ • ∫ p in W ×ˢ (Set.univ : Set ℝ), cellVol μ p • p.1 ∂μ

/-- Definitional equality for `An`. -/
lemma An_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    An W μ = (volume.real W)⁻¹ •
      ∫ p in W ×ˢ (Set.univ : Set ℝ), cellVol μ p • p.1 ∂μ := by rfl

/-- Profile minimizer `\bar{λ}_n(c)` (`main.tex` `(14)`). -/
def lambdaOfC {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ p in (transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ),
      cellVol (μ.map (f0 lam0 c0)) p * ⟪cellCentroid (μ.map (f0 lam0 c0)) p - c, p.1⟫
      ∂(μ.map (f0 lam0 c0))) /
    (∫ p in (transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ),
      cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2 ∂(μ.map (f0 lam0 c0)))

/-- Definitional equality for `lambdaOfC`. -/
lemma lambdaOfC_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d))) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (c : EuclideanSpace ℝ (Fin d)) :
    lambdaOfC W lam0 c0 μ c =
      (∫ p in (transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ),
          cellVol (μ.map (f0 lam0 c0)) p * ⟪cellCentroid (μ.map (f0 lam0 c0)) p - c, p.1⟫
          ∂(μ.map (f0 lam0 c0))) /
        (∫ p in (transformedWindow W lam0 c0) ×ˢ (Set.univ : Set ℝ),
          cellVol (μ.map (f0 lam0 c0)) p * ‖p.1‖ ^ 2 ∂(μ.map (f0 lam0 c0))) := by rfl

end InversionDefs

end Papers.arxiv_2606_02065
end
