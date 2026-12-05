module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Papers.arxiv_2608_11813.AuxFunction
public import Papers.arxiv_2608_11813.Unconstrained

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Wall Potential, Euler--Lagrange Equivalence, and Lemma 4.1 (`lem:F(0,t)`)

Formalizes the foundational confined-measure properties and Section 4 explicit potential formulas
for *Confinement transitions in half-space constrained Riesz gases* (`arXiv:2608.11813v1`) under
standard Lean axioms:

1. Probability mass, finite energy, wall mass `1`, equivalence between `wallPotentialF` and
   `2 U_s^{\widehat\mu_a} + V_a`, and equilibrium uniqueness for fully confined measures.
2. Lemma 4.1 (`lem:F(0,t)`, Eqs. `eq:F(0,t)` and `eq:F(0,0)`) expressing `wallPotentialF m s a 0`
   via `Real.ordinaryHypergeometricPfaff` for nonzero `s ∈ (d - 3, d - 1)`, the auxiliary-function
   identity `wallPotentialF_zero_sub_zero_eq_auxFunc`, right-continuity
   `continuousWithinAt_wallPotentialF_zero` at `t = 0+`, and the explicit logarithmic Coulomb
   identity `wallPotentialF_dim_two_log_sub` for `(d, s) = (2, 0)`.

## Main declarations

- `Papers.«arxiv-2608.11813».isProbabilityMeasure_confinedMeasure`,
  `Papers.«arxiv-2608.11813».rieszEnergy_confinedMeasure_ne_top`,
  `Papers.«arxiv-2608.11813».wallMass_confinedMeasure_eq_one`,
  `Papers.«arxiv-2608.11813».rieszPotential_confinedMeasure_appendCoord`,
  `Papers.«arxiv-2608.11813».eq_confinedMeasure_of_isRieszEquilibriumMeasure_wallMass_eq_one`
- `Papers.«arxiv-2608.11813».wallPotentialF_zero_eq`,
  `Papers.«arxiv-2608.11813».wallPotentialF_zero_sub_zero_eq_auxFunc`,
  `Papers.«arxiv-2608.11813».continuousWithinAt_wallPotentialF_zero`,
  `Papers.«arxiv-2608.11813».wallPotentialF_dim_two_log_sub`

## Source correspondence

- `main.tex` (`arXiv:2608.11813v1`): Section 4
  (`lem:F(0,t)`, `eq:F(0,t)`, `eq:F(0,0)`, `eq: EL via F(x,t)`, lines 1434--1560).
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: `wallPotentialF` and Euler--Lagrange Equivalence for `confinedMeasure` -/

private lemma wall_quadConst_pos' {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    0 < quadConst (m + 1) s :=
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  quadConst_pos (by linarith) (by push_cast; linarith)

private lemma wallRadius_pos' {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    0 < wallRadius (m + 1) s :=
  wallRadius_pos (Nat.succ_pos m) (by push_cast; linarith) (by push_cast; linarith)

private lemma measurable_appendCoord_val (m : ℕ) (a : ℝ) :
    Measurable (fun y : Euc m ↦ appendCoord m y a) :=
  (measurable_appendCoord m).comp measurable_prodMk_right

private lemma confinedMeasure_eq_map_appendCoord {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ) :
    confinedMeasure m s a = (wallMeasure m s).map (fun y ↦ appendCoord m y a) := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  rw [confinedMeasure_def, Measure.prod_dirac,
    Measure.map_map (measurable_appendCoord m) measurable_prodMk_right]
  rfl

/-- `confinedMeasure m s a` is a probability measure on `ℝ^{m+1}` for
`s ∈ ((m + 1) - 3, (m + 1) - 1)`. -/
theorem isProbabilityMeasure_confinedMeasure {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ) :
    IsProbabilityMeasure (confinedMeasure m s a) := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  rw [confinedMeasure_eq_map_appendCoord hs_low hs_high a]
  exact ⟨by rw [Measure.map_apply (measurable_appendCoord_val m a) MeasurableSet.univ]; simp⟩

/-- `confinedMeasure m s a` has finite half-space Riesz energy for
`s ∈ ((m + 1) - 3, (m + 1) - 1)`. -/
theorem rieszEnergy_confinedMeasure_ne_top {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ) :
    rieszEnergy s (halfSpacePotential m s a) (confinedMeasure m s a) ≠ ⊤ := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [confinedMeasure_def, rieszEnergy_map_appendCoord_eq m (by linarith) (by linarith)
    (wallMeasure m s)]
  refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
  rcases eq_or_ne m 0 with rfl | hm
  · have hs0 : s < 0 := by simpa using hs_high
    have hK0 : ∀ p : Euc 0 × Euc 0, rieszKernel s (p.1 - p.2) +
        ((1 / 2 : ℝ) : EReal) * (quadPotential (quadConst 1 s) p.1 +
          quadPotential (quadConst 1 s) p.2) = 0 := fun p ↦ by
      have hp1 : p.1 = 0 := Subsingleton.elim p.1 0
      have hp2 : p.2 = 0 := Subsingleton.elim p.2 0
      rw [hp1, hp2, sub_self, rieszKernel_of_neg hs0, rieszKernelReal_of_ne_zero hs0.ne,
        norm_zero, Real.zero_rpow (neg_ne_zero.mpr hs0.ne), mul_zero,
        quadPotential_def, norm_zero]
      simp
    rw [rieszEnergy_def, erealIntegral_def]
    simp_rw [hK0]
    simp
  · exact rieszEnergy_wallMeasure_ne_top (Nat.pos_of_ne_zero hm) hs_low hs_high

/-- `confinedMeasure m s a` has full mass `1` on the hard wall `{x_{m+1} = a}`. -/
theorem wallMass_confinedMeasure_eq_one {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ) :
    wallMass m a (confinedMeasure m s a) = 1 := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  rw [wallMass_def, Measure.real_def, confinedMeasure_eq_map_appendCoord hs_low hs_high a,
    Measure.map_apply (measurable_appendCoord_val m a) (measurableSet_wallHyperplane m a)]
  have hpre : (fun y : Euc m ↦ appendCoord m y a) ⁻¹' wallHyperplane m a = Set.univ := by
    ext y; simp
  rw [hpre, measure_univ]; simp

private lemma erealIntegral_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {φ : α → β} (hφ : Measurable φ) {f : β → EReal} (hf : Measurable f) :
    erealIntegral (ν.map φ) f = erealIntegral ν (fun x ↦ f (φ x)) := by
  rw [erealIntegral_def, erealIntegral_def,
    lintegral_map (f := fun y ↦ (f y).toENNReal) hf.ereal_toENNReal hφ,
    lintegral_map (f := fun y ↦ (-f y).toENNReal) hf.neg.ereal_toENNReal hφ]

private lemma rieszKernelReal_abs_le_of_bounds {s r_lo r_hi r : ℝ} (hlo : 0 < r_lo)
    (h1 : r_lo ≤ r) (h2 : r ≤ r_hi) :
    (if s = 0 then |-Real.log r| else |(1 / s) * r ^ (-s)|) ≤
      if s = 0 then max |-Real.log r_lo| |-Real.log r_hi|
      else (1 / |s|) * max (r_lo ^ (-s)) (r_hi ^ (-s)) := by
  have hr : 0 < r := hlo.trans_le h1
  split_ifs with hs
  · have hlog1 : Real.log r_lo ≤ Real.log r := Real.log_le_log hlo h1
    have hlog2 : Real.log r ≤ Real.log r_hi := Real.log_le_log hr h2
    rw [abs_neg, abs_neg, abs_neg]
    rcases le_total 0 (Real.log r) with h | h
    · rw [abs_of_nonneg h]
      exact hlog2.trans ((le_abs_self _).trans (le_max_right _ _))
    · rw [abs_of_nonpos h]
      exact (neg_le_neg hlog1).trans ((neg_le_abs _).trans (le_max_left _ _))
  · rw [abs_mul, abs_div, abs_one, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total 0 s with hs0 | hs0
    · exact (Real.rpow_le_rpow_of_nonpos hlo h1 (by linarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hr.le h2 (by linarith)).trans (le_max_right _ _)

private lemma rieszKernelReal_appendCoord_abs_le {m : ℕ} {s r_lo r_hi : ℝ} (hlo : 0 < r_lo)
    {z : Euc m} {t : ℝ} (h1 : r_lo ≤ ‖appendCoord m z t‖) (h2 : ‖appendCoord m z t‖ ≤ r_hi) :
    |rieszKernelReal s (appendCoord m z t)| ≤
      if s = 0 then max |-Real.log r_lo| |-Real.log r_hi|
      else (1 / |s|) * max (r_lo ^ (-s)) (r_hi ^ (-s)) := by
  have h := rieszKernelReal_abs_le_of_bounds (s := s) hlo h1 h2
  by_cases hs : s = 0
  · subst hs; simpa [rieszKernelReal_zero] using h
  · simpa [rieszKernelReal_of_ne_zero hs, hs] using h

private lemma norm_appendCoord_ge_abs {m : ℕ} (z : Euc m) (t : ℝ) :
    |t| ≤ ‖appendCoord m z t‖ := by
  have hsq : |t| ^ 2 ≤ ‖appendCoord m z t‖ ^ 2 := by
    rw [sq_abs, norm_sq_appendCoord]; linarith [sq_nonneg ‖z‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_appendCoord_le_add {m : ℕ} (z : Euc m) (t : ℝ) :
    ‖appendCoord m z t‖ ≤ ‖z‖ + |t| := by
  have hsq : ‖appendCoord m z t‖ ^ 2 ≤ (‖z‖ + |t|) ^ 2 := by
    rw [norm_sq_appendCoord, add_pow_two, sq_abs]
    nlinarith [norm_nonneg z, abs_nonneg t]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma integrable_rieszKernelReal_appendCoord_pos {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1)
    (xhat : Euc m) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : Euc m ↦ rieszKernelReal s (appendCoord m (xhat - y) t))
      (wallMeasure m s) := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  set R := wallRadius (m + 1) s
  let M : ℝ := if s = 0 then max |-Real.log t| |-Real.log (‖xhat‖ + R + t)|
    else (1 / |s|) * max (t ^ (-s)) ((‖xhat‖ + R + t) ^ (-s))
  have hmeas : Measurable (fun y : Euc m ↦ rieszKernelReal s (appendCoord m (xhat - y) t)) :=
    (measurable_rieszKernelReal s).comp ((measurable_appendCoord m).comp
      ((measurable_const.sub measurable_id).prodMk measurable_const))
  refine (integrable_const M).mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ y ∂(wallMeasure m s), y ∈ Metric.closedBall (0 : Euc m) R := by
    rw [ae_iff]; exact wallMeasure_support_subset m s
  filter_upwards [hae] with y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hlo : t ≤ ‖appendCoord m (xhat - y) t‖ := by
    simpa [abs_of_pos ht] using norm_appendCoord_ge_abs (xhat - y) t
  have hhi : ‖appendCoord m (xhat - y) t‖ ≤ ‖xhat‖ + R + t := by
    calc ‖appendCoord m (xhat - y) t‖ ≤ ‖xhat - y‖ + |t| := norm_appendCoord_le_add _ _
      _ ≤ (‖xhat‖ + ‖y‖) + t := by rw [abs_of_pos ht]; exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖xhat‖ + R + t := by linarith
  rw [Real.norm_eq_abs]
  exact rieszKernelReal_appendCoord_abs_le ht hlo hhi

/-- Equivalence between `wallPotentialF m s a xhat t` and the Euler--Lagrange function
`2 U_s^{\widehat\mu_a} + V_a` evaluated at `appendCoord m xhat (a + t)` for `t ≥ 0`. -/
theorem rieszPotential_confinedMeasure_appendCoord {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ)
    (xhat : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    rieszPotential s (confinedMeasure m s a) (appendCoord m xhat (a + t)) ≠ ⊤ ∧
      2 * (rieszPotential s (confinedMeasure m s a) (appendCoord m xhat (a + t))).toReal +
          quadConst (m + 1) s * ‖appendCoord m xhat (a + t)‖ ^ 2 =
        wallPotentialF m s a xhat t := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hC := wall_quadConst_pos' hs_low hs_high
  set z₀ := appendCoord m xhat (a + t)
  have hker_eq : ∀ y : Euc m,
      rieszKernel s (appendCoord m y a - z₀) = rieszKernel s (appendCoord m (xhat - y) t) := by
    intro y
    rw [appendCoord_sub, show a - (a + t) = -t by ring,
      show appendCoord m (y - xhat) (-t) = -(appendCoord m (xhat - y) t) by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [neg_sub]) i,
      rieszKernel_neg]
  have hpot_map : rieszPotential s (confinedMeasure m s a) z₀ =
      erealIntegral (wallMeasure m s) (fun y ↦ rieszKernel s (appendCoord m (xhat - y) t)) := by
    rw [rieszPotential_def, confinedMeasure_eq_map_appendCoord hs_low hs_high a,
      erealIntegral_map_eq (wallMeasure m s) (measurable_appendCoord_val m a)
        (f := fun x ↦ rieszKernel s (x - z₀))
        ((measurable_rieszKernel s).comp (Measurable.sub measurable_id measurable_const))]
    simp_rw [hker_eq]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hker0 : ∀ y : Euc m,
        rieszKernel s (appendCoord m (xhat - y) 0) = rieszKernel s (y - xhat) := fun y ↦ by
      have hn : ‖appendCoord m (xhat - y) 0‖ = ‖y - xhat‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          (by rw [norm_sq_appendCoord, norm_sub_rev]; ring)
      rcases lt_or_ge s 0 with hs | hs
      · simp [rieszKernel_of_neg hs, rieszKernelReal_def, hn]
      · by_cases hyx : y - xhat = 0
        · have h0 : appendCoord m (xhat - y) 0 = 0 :=
            norm_eq_zero.mp (by simpa [hyx] using hn)
          rw [hyx, h0, rieszKernel_zero_of_nonneg hs, rieszKernel_zero_of_nonneg hs]
        · have hne : appendCoord m (xhat - y) 0 ≠ 0 := fun h ↦
            hyx (norm_eq_zero.mp (hn.symm.trans (by simp [h])))
          rw [rieszKernel_of_ne_zero s hne, rieszKernel_of_ne_zero s hyx,
            rieszKernelReal_def, rieszKernelReal_def, hn]
    have hpot_wall : rieszPotential s (confinedMeasure m s a) z₀ =
        rieszPotential s (wallMeasure m s) xhat := by
      rw [hpot_map, rieszPotential_def]; simp_rw [hker0]
    have hkerR0 : ∀ y : Euc m,
        rieszKernelReal s (appendCoord m (xhat - y) 0) = rieszKernelReal s (y - xhat) :=
      fun y ↦ by
        have hn : ‖appendCoord m (xhat - y) 0‖ = ‖y - xhat‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
            (by rw [norm_sq_appendCoord, norm_sub_rev]; ring)
        simp [rieszKernelReal_def, hn]
    rw [hpot_wall]
    rcases eq_or_ne m 0 with rfl | hm
    · have hs0 : s < 0 := by simpa using hs_high
      have hconst0 : ∀ y : Euc 0, rieszKernel s (y - xhat) = 0 := fun y ↦ by
        rw [Subsingleton.elim (y - xhat) 0, rieszKernel_of_neg hs0,
          rieszKernelReal_of_ne_zero hs0.ne, norm_zero,
          Real.zero_rpow (neg_ne_zero.mpr hs0.ne), mul_zero, EReal.coe_zero]
      have hconstR0 : ∀ y : Euc 0,
          rieszKernelReal s (appendCoord 0 (xhat - y) 0) = 0 := fun y ↦ by
        rw [hkerR0, Subsingleton.elim (y - xhat) 0, rieszKernelReal_of_ne_zero hs0.ne, norm_zero,
          Real.zero_rpow (neg_ne_zero.mpr hs0.ne), mul_zero]
      have hpot0 : rieszPotential s (wallMeasure 0 s) xhat = 0 := by
        rw [rieszPotential_def, erealIntegral_def]; simp_rw [hconst0]; simp
      rw [hpot0, wallPotentialF_def]
      simp_rw [hconstR0]
      simp only [ne_eq, EReal.zero_ne_top, not_false_eq_true, EReal.toReal_zero, mul_zero,
        zero_add, integral_zero, true_and]
      dsimp only [z₀]
      rw [norm_sq_appendCoord, Subsingleton.elim xhat 0, norm_zero]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hnt := rieszPotential_wallMeasure_ne_top hm1 hs_low hs_high xhat
      have hsq : Integrable (fun x : Euc m ↦ ‖x‖ ^ 2) (wallMeasure m s) := by
        rw [wallMeasure_eq_unconstrainedMeasure]
        exact integrable_norm_sq_unconstrainedMeasure hm1 (by linarith) (by linarith) hC
      obtain ⟨_, _, hcoe⟩ := rieszPotential_eq_coe_integral_of_ne_top (by linarith) hsq hnt
      refine ⟨hnt, ?_⟩
      rw [hcoe, EReal.toReal_coe, wallPotentialF_def]
      dsimp only [z₀]
      rw [norm_sq_appendCoord]
      simp_rw [hkerR0]
  · have hne0 : ∀ y : Euc m, appendCoord m (xhat - y) t ≠ 0 := fun y h ↦
      ht_pos.ne' (by simpa using congrArg (fun v : Euc (m + 1) ↦ v (Fin.last m)) h)
    have hint := integrable_rieszKernelReal_appendCoord_pos hs_low hs_high xhat ht_pos
    have hpot_coe : rieszPotential s (confinedMeasure m s a) z₀ =
        ((∫ y, rieszKernelReal s (appendCoord m (xhat - y) t) ∂wallMeasure m s : ℝ) : EReal) := by
      rw [hpot_map]
      have hae : ∀ y : Euc m,
          rieszKernel s (appendCoord m (xhat - y) t) =
            ((rieszKernelReal s (appendCoord m (xhat - y) t) : ℝ) : EReal) := fun y ↦
        rieszKernel_of_ne_zero s (hne0 y)
      simp_rw [hae]
      rw [erealIntegral_of_integrable (wallMeasure m s)
        (ae_of_all _ fun _ ↦ EReal.coe_ne_bot _) (ae_of_all _ fun _ ↦ EReal.coe_ne_top _)]
      · simp
      · simpa using hint
    refine ⟨hpot_coe ▸ EReal.coe_ne_top _, ?_⟩
    rw [hpot_coe, EReal.toReal_coe, wallPotentialF_def]
    dsimp only [z₀]
    rw [norm_sq_appendCoord]

/-- Any half-space equilibrium measure with `wallMass m a μ = 1` equals
`confinedMeasure m s a`. -/
theorem eq_confinedMeasure_of_isRieszEquilibriumMeasure_wallMass_eq_one {m : ℕ} {s a : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    (hμ : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) μ)
    (hwall : wallMass m a μ = 1) : μ = confinedMeasure m s a := by
  have : IsProbabilityMeasure μ := ((isRieszEquilibriumMeasure_iff _ _ _).mp hμ).1
  have hs_hi' : s < (m : ℝ) := by linarith
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.cast_zero] at hs_low hs_high
    exact eq_confinedMeasure_of_wallMass_eq_one (by linarith) (by linarith) hwall
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hC := wall_quadConst_pos' hs_low hs_high
    have hwall_eq := isRieszEquilibriumMeasure_wall_of_wallMass_eq_one m
      (by linarith) (by linarith) hμ hwall
    have hmap := eq_unconstrainedMeasure_of_isRieszEquilibriumMeasure hm
      (by linarith) hs_hi' hC hwall_eq
    rw [← wallMeasure_eq_unconstrainedMeasure] at hmap
    exact eq_confinedMeasure_of_map_eq_wallMeasure m hwall hmap

/-! ### Section 2: Lemma 4.1 (`lem:F(0,t)`) and `(d, s) = (2, 0)` Logarithmic Identity -/

private lemma ordinaryHypergeometric_zero_left' (b c x : ℝ) :
    ordinaryHypergeometric 0 b c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine (tsum_eq_single 0 fun n hn ↦ ?_).trans (by simp)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp [ascPochhammer_succ_left]

private lemma ordinaryHypergeometricPfaff_zero_left (b c x : ℝ) :
    Real.ordinaryHypergeometricPfaff 0 b c x = 1 := by
  rw [Real.ordinaryHypergeometricPfaff_def, neg_zero, Real.rpow_zero, one_mul,
    ordinaryHypergeometric_zero_left']

private lemma ascPochhammer_eval_neg_one (n : ℕ) (hn : 2 ≤ n) :
    (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp [ascPochhammer_succ_left]
  | succ k ih => rw [ascPochhammer_succ_eval, ih (by omega), zero_mul]

private lemma ordinaryHypergeometricPfaff_neg_one (b : ℝ) {c : ℝ} (hc : 0 < c)
    {y : ℝ} (hy : y < 0) :
    Real.ordinaryHypergeometricPfaff b (-1) c y = 1 - (b / c) * y := by
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  rw [Real.ordinaryHypergeometricPfaff_symm b (-1) hc_ne (hy.trans (by norm_num)),
    Real.ordinaryHypergeometricPfaff_def]
  have hy1 : 0 < 1 - y := by linarith
  have hw_norm : ‖y / (y - 1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_neg hy, abs_of_neg (by linarith : y - 1 < 0),
      div_lt_one (by linarith)]
    linarith
  have hsum := hasSum_ordinaryHypergeometric (-1 : ℝ) (c - b) c hw_norm
  have hval : ordinaryHypergeometric (-1 : ℝ) (c - b) c (y / (y - 1)) =
      1 - ((c - b) / c) * (y / (y - 1)) := by
    rw [← hsum.tsum_eq, tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
        mul_one, pow_one, ordinaryHypergeometricCoefficient, ascPochhammer_zero,
        Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, ascPochhammer_one,
        Polynomial.eval_X, Nat.factorial_one]
      ring
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_one n hn]
  rw [hval, neg_neg, Real.rpow_one]
  field_simp [hc.ne', (by linarith : y - 1 ≠ 0)]
  ring

private lemma wallRadius_rpow_add_two' {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) :
    wallRadius (m + 1) s ^ (s + 2) = quadConst m s / quadConst (m + 1) s := by
  have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  simpa using wallRadius_rpow_add_two (Nat.succ_pos m) (by rw [hm_cast]; exact hs_low)
    (by rw [hm_cast]; exact hs_high)

private lemma wallPotentialF_zero_integral_eq {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (hs0 : s ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ∫ y : Euc m, rieszKernelReal s (appendCoord m (0 - y) t) ∂(wallMeasure m s) =
      (1 / s) * t ^ (-s) *
        Real.ordinaryHypergeometricPfaff ((m : ℝ) / 2) (s / 2) (s / 2 + 2)
          (-(wallRadius (m + 1) s / t) ^ 2) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hR := wallRadius_pos' hs_low hs_high
  set R := wallRadius (m + 1) s
  set α := rieszAlpha (m + 1) s
  have hα_def : α = (s - (m : ℝ) + 2) / 2 := by dsimp [α]; rw [rieszAlpha_def]; push_cast; ring
  have hα_pos : 0 < α := by linarith
  have hα_lt : α < 1 := by linarith
  have hα_eq : (5 + s - ((m + 1 : ℕ) : ℝ)) / 2 = α + 1 := by push_cast; linarith
  set c_wall : ℝ :=
    Real.Gamma (2 + s / 2) / (Real.Gamma (α + 1) * (Real.sqrt Real.pi * R) ^ m)
  have hc_pos : 0 < c_wall := by
    have hg1 : 0 < Real.Gamma (2 + s / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hg2 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hwall_nn : ∀ y : Euc m, 0 ≤ wallDensity m s y := fun y ↦ by
    rw [wallDensity_eq_unconstrainedDensity]
    exact unconstrainedDensity_nonneg hm (by linarith) (by linarith)
      (wall_quadConst_pos' hs_low hs_high) y
  have hm_wall : Measurable (wallDensity m s) := by
    have heq : wallDensity m s = unconstrainedDensity m s (quadConst (m + 1) s) :=
      funext wallDensity_eq_unconstrainedDensity
    rw [heq]; exact measurable_unconstrainedDensity m s (quadConst (m + 1) s)
  have hint_pos := integrable_rieszKernelReal_appendCoord_pos hs_low hs_high 0 ht
  rw [wallMeasure_def] at hint_pos ⊢
  have hint_vol : Integrable (fun y : Euc m ↦
      wallDensity m s y * rieszKernelReal s (appendCoord m (0 - y) t)) volume := by
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hwall_nn _)] using
      (integrable_withDensity_iff_integrable_smul' hm_wall.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hint_pos
  have hint_g : Integrable (fun y : Euc m ↦
      wallDensity m s y * (‖y‖ ^ 2 + t ^ 2) ^ (-s / 2)) volume := by
    have heq : (fun y : Euc m ↦ wallDensity m s y * (‖y‖ ^ 2 + t ^ 2) ^ (-s / 2)) =
        fun y ↦ s * (wallDensity m s y * rieszKernelReal s (appendCoord m (0 - y) t)) := by
      funext y
      rw [rieszKernelReal_of_ne_zero hs0]
      have hnorm_sq : ‖appendCoord m (0 - y) t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
        rw [norm_sq_appendCoord, zero_sub, norm_neg]
      have hpow : ‖appendCoord m (0 - y) t‖ ^ (-s) = (‖y‖ ^ 2 + t ^ 2) ^ (-s / 2) := by
        rw [← hnorm_sq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [hpow]
      field_simp [hs0]
    rw [heq]; exact hint_vol.const_mul s
  have hsplit : ∫ y : Euc m, rieszKernelReal s (appendCoord m (0 - y) t)
        ∂volume.withDensity (fun x ↦ ENNReal.ofReal (wallDensity m s x)) =
      (1 / s) * ∫ y : Euc m, wallDensity m s y * (‖y‖ ^ 2 + t ^ 2) ^ (-s / 2) ∂volume := by
    rw [integral_withDensity_eq_integral_toReal_smul hm_wall.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hwall_nn y), rieszKernelReal_of_ne_zero hs0]
    have hnorm_sq : ‖appendCoord m (0 - y) t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
      rw [norm_sq_appendCoord, zero_sub, norm_neg]
    have hpow : ‖appendCoord m (0 - y) t‖ ^ (-s) = (‖y‖ ^ 2 + t ^ 2) ^ (-s / 2) := by
      rw [← hnorm_sq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [hpow]; ring
  let rad : ℝ → ℝ := fun r ↦ r ^ (m - 1) * (1 - r ^ 2 / R ^ 2) ^ α * (r ^ 2 + t ^ 2) ^ (-s / 2)
  have : Nontrivial (Euc m) :=
    Module.nontrivial_of_finrank_pos (by rwa [finrank_euclideanSpace_fin])
  have hpolar : ∫ y : Euc m, wallDensity m s y * (‖y‖ ^ 2 + t ^ 2) ^ (-s / 2) ∂volume =
      (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) *
        (c_wall * ∫ r in Ioo (0 : ℝ) R, rad r) := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_g, finrank_euclideanSpace_fin]
    have hray : ∀ u : Metric.sphere (0 : Euc m) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (m - 1) • (wallDensity m s (r • (u : Euc m)) *
          (‖r • (u : Euc m)‖ ^ 2 + t ^ 2) ^ (-s / 2))) =
          c_wall * ∫ r in Ioo (0 : ℝ) R, rad r := fun u ↦ by
      have hcongr : EqOn (fun r : ℝ ↦ r ^ (m - 1) • (wallDensity m s (r • (u : Euc m)) *
            (‖r • (u : Euc m)‖ ^ 2 + t ^ 2) ^ (-s / 2)))
          ((Iic R).indicator (fun r ↦ c_wall * rad r)) (Ioi 0) := fun r (hr0 : 0 < r) ↦ by
        have hnorm : ‖r • (u : Euc m)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
        dsimp only; rw [smul_eq_mul, wallDensity_def, hnorm]
        by_cases hrR : r ≤ wallRadius (m + 1) s
        · have hrR' : r ≤ R := hrR
          simp only [hrR, ↓reduceIte, indicator_of_mem (show r ∈ Iic R from hrR'), hα_eq]
          dsimp only [c_wall, rad]; ring
        · have hrR' : ¬ r ≤ R := hrR
          simp only [hrR, ↓reduceIte, indicator_of_notMem (show r ∉ Iic R from hrR')]
          ring
      have hrad_int : IntegrableOn rad (Icc 0 R) := by
        refine ContinuousOn.integrableOn_Icc ?_
        have h1 : ContinuousOn (fun r : ℝ ↦ r ^ (m - 1)) (Icc 0 R) := by fun_prop
        have h2 : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2 / R ^ 2) ^ α) (Icc 0 R) :=
          (by fun_prop : ContinuousOn (fun r : ℝ ↦ 1 - r ^ 2 / R ^ 2) (Icc 0 R)).rpow_const
            fun _ _ ↦ Or.inr hα_pos.le
        have h3 : ContinuousOn (fun r : ℝ ↦ (r ^ 2 + t ^ 2) ^ (-s / 2)) (Icc 0 R) :=
          (by fun_prop : ContinuousOn (fun r : ℝ ↦ r ^ 2 + t ^ 2) (Icc 0 R)).rpow_const
            fun _ _ ↦ Or.inl (by positivity)
        exact (h1.mul h2).mul h3
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        setIntegral_congr_set Ioo_ae_eq_Ioc.symm, integral_const_mul]
    simp_rw [hray, integral_const, smul_eq_mul, Measure.real_def,
      TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    rw [ENNReal.toReal_ofReal
      (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)]
  let ψ : ℝ → ℝ := fun r ↦ (r / R) ^ 2
  have hψ_deriv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivWithinAt ψ (2 * r / R ^ 2) (Ioo 0 R) r :=
    fun r _ ↦ (((hasDerivAt_id' r).div_const R).pow 2).congr_deriv (by ring) |>.hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioo 0 R) := fun r₁ hr₁ r₂ hr₂ h ↦ mul_right_cancel₀ (inv_ne_zero hR.ne')
    ((sq_eq_sq₀ (div_nonneg hr₁.1.le hR.le) (div_nonneg hr₂.1.le hR.le)).mp h)
  have hψ_img : ψ '' Ioo (0 : ℝ) R = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo, ψ]; constructor
    · rintro ⟨r, ⟨hr0, hrR⟩, rfl⟩
      exact ⟨sq_pos_of_pos (div_pos hr0 hR),
        (sq_lt_one_iff₀ (div_nonneg hr0.le hR.le)).mpr ((div_lt_one hR).mpr hrR)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨R * Real.sqrt u, ⟨mul_pos hR (Real.sqrt_pos.mpr hu0), ?_⟩, ?_⟩
      · nlinarith [show Real.sqrt u < 1 by simpa using Real.sqrt_lt_sqrt hu0.le hu1]
      · rw [mul_div_cancel_left₀ _ hR.ne', Real.sq_sqrt hu0.le]
  let g_u : ℝ → ℝ := fun u ↦
    u ^ ((m : ℝ) / 2 - 1) * (1 - u) ^ α * (1 + (R / t) ^ 2 * u) ^ (-s / 2)
  have hjac : ∀ r ∈ Ioo (0 : ℝ) R, |2 * r / R ^ 2| • g_u (ψ r) =
      (2 / R ^ m) * t ^ s * rad r := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * r / R ^ 2)]
    dsimp only [g_u, ψ, rad]
    have hpow : ((r / R) ^ 2) ^ ((m : ℝ) / 2 - 1) = r ^ ((m : ℝ) - 2) / R ^ ((m : ℝ) - 2) := by
      rw [← Real.rpow_natCast (r / R) 2, ← Real.rpow_mul (div_nonneg hr0.le hR.le),
        show (2 : ℕ) * ((m : ℝ) / 2 - 1) = (m : ℝ) - 2 by push_cast; ring,
        Real.div_rpow hr0.le hR.le]
    have hr_pow : r * r ^ ((m : ℝ) - 2) = r ^ (m - 1) := by
      rw [← Real.rpow_natCast r (m - 1), Nat.cast_sub hm, Nat.cast_one]
      nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add hr0]; congr 1; ring
    have hR_pow : R ^ 2 * R ^ ((m : ℝ) - 2) = R ^ m := by
      rw [← Real.rpow_natCast R m, ← Real.rpow_natCast R 2, ← Real.rpow_add hR]
      congr 1; push_cast; ring
    have hbase : 1 + (R / t) ^ 2 * (r / R) ^ 2 = (r ^ 2 + t ^ 2) / t ^ 2 := by
      field_simp [hR.ne', ht.ne']; ring
    have ht_pow : (1 + (R / t) ^ 2 * (r / R) ^ 2) ^ (-s / 2) =
        t ^ s * (r ^ 2 + t ^ 2) ^ (-s / 2) := by
      rw [hbase, Real.div_rpow (by positivity) (sq_nonneg t),
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
        show (2 : ℕ) * (-s / 2) = -s by push_cast; ring,
        Real.rpow_neg ht.le, div_eq_mul_inv, inv_inv, mul_comm]
    have h1u : 1 - (r / R) ^ 2 = 1 - r ^ 2 / R ^ 2 := by ring
    rw [hpow, h1u, ht_pow, show (2 * r / R ^ 2) * ((r ^ ((m : ℝ) - 2) / R ^ ((m : ℝ) - 2)) *
        (1 - r ^ 2 / R ^ 2) ^ α * (t ^ s * (r ^ 2 + t ^ 2) ^ (-s / 2))) =
        (2 / (R ^ 2 * R ^ ((m : ℝ) - 2))) * t ^ s *
          ((r * r ^ ((m : ℝ) - 2)) * (1 - r ^ 2 / R ^ 2) ^ α *
            (r ^ 2 + t ^ 2) ^ (-s / 2)) by ring, hR_pow, hr_pow]
  have hrad_sub : ∫ r in Ioo (0 : ℝ) R, rad r =
      (R ^ m / 2) * t ^ (-s) * ∫ u in (0 : ℝ)..1, g_u u := by
    have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hψ_deriv hψ_inj g_u
    rw [hψ_img, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioo hjac, integral_const_mul] at himg
    have hts : t ^ (-s) * t ^ s = 1 := by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    have hRm : (R ^ m / 2) * (2 / R ^ m) = 1 := by field_simp [pow_ne_zero m hR.ne']
    set I := ∫ r in Ioo (0 : ℝ) R, rad r
    calc I = (R ^ m / 2) * t ^ (-s) * ((2 / R ^ m) * t ^ s * I) := by
          rw [show (R ^ m / 2) * t ^ (-s) * ((2 / R ^ m) * t ^ s * I) =
              ((R ^ m / 2) * (2 / R ^ m)) * (t ^ (-s) * t ^ s) * I by ring,
            hRm, hts, one_mul, one_mul]
      _ = (R ^ m / 2) * t ^ (-s) * ∫ u in (0 : ℝ)..1, g_u u := by rw [← himg]
  set x := -(R / t) ^ 2
  set w := x / (x - 1)
  have hx_neg : x < 0 := neg_lt_zero.mpr (sq_pos_of_pos (div_pos hR ht))
  have hx1_ne : x - 1 ≠ 0 := ne_of_lt (by linarith)
  have hw_eq : w = (R / t) ^ 2 / (1 + (R / t) ^ 2) := by
    dsimp only [w, x]
    have hden1 : -R ^ 2 - t ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos ht, sq_pos_of_pos hR]
    field_simp [(by positivity : 0 < 1 + (R / t) ^ 2).ne', (by linarith : -(R / t) ^ 2 - 1 ≠ 0),
      hden1]
    ring
  have hw_abs : |w| < 1 := by
    rw [hw_eq, abs_of_nonneg (by positivity), div_lt_one (by positivity)]; linarith
  have hs2_pos : 0 < s / 2 + 2 := by linarith
  have hc_ne : ∀ n : ℕ, (s / 2 + 2) + n ≠ 0 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpfaff : Real.ordinaryHypergeometricPfaff ((m : ℝ) / 2) (s / 2) (s / 2 + 2) x =
      (Real.Gamma (s / 2 + 2) / (Real.Gamma (α + 1) * Real.Gamma ((m : ℝ) / 2))) *
        ∫ u in (0 : ℝ)..1, g_u u := by
    have hsub : ∫ v in (0 : ℝ)..1, v ^ ((α + 1) - 1) * (1 - v) ^ ((s / 2 + 2) - (α + 1) - 1) *
          (1 - w * v) ^ (-(s / 2)) =
        ∫ u in (0 : ℝ)..1, u ^ ((m : ℝ) / 2 - 1) * (1 - u) ^ α *
          (1 - w * (1 - u)) ^ (-(s / 2)) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦
        u ^ ((m : ℝ) / 2 - 1) * (1 - u) ^ α * (1 - w * (1 - u)) ^ (-(s / 2))) 1
        (a := 0) (b := 1)
      rw [sub_self, sub_zero] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have hexp : (s / 2 + 2) - (α + 1) - 1 = (m : ℝ) / 2 - 1 := by linarith
      rw [add_sub_cancel_right, hexp, sub_sub_cancel]; ring
    have h1x_pos : 0 < 1 - x := by linarith
    have h1x_eq : 1 - x = 1 + (R / t) ^ 2 := by dsimp only [x]; ring
    have hm2_pos : 0 < (m : ℝ) / 2 := by positivity
    have hα1_lt : α + 1 < s / 2 + 2 := by linarith
    have hdiff_s : (s / 2 + 2) - (m : ℝ) / 2 = α + 1 := by linarith
    have hdiff_α : (s / 2 + 2) - (α + 1) = (m : ℝ) / 2 := by linarith
    rw [Real.ordinaryHypergeometricPfaff_symm _ _ hc_ne (hx_neg.trans (by norm_num)),
      Real.ordinaryHypergeometricPfaff_def, hdiff_s, ordinaryHypergeometric_symm,
      Real.ordinaryHypergeometric_eq_euler_integral (b := s / 2) (by linarith) hα1_lt hw_abs,
      hsub, hdiff_α, mul_left_comm ((1 - x) ^ (-(s / 2))),
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have h1w : 1 - w * (1 - u) = (1 + (R / t) ^ 2 * u) / (1 - x) := by
      rw [hw_eq, h1x_eq]; field_simp [(by positivity : 0 < 1 + (R / t) ^ 2).ne']; ring
    have h1u_pos : 0 < 1 + (R / t) ^ 2 * u := by nlinarith [hu.1, sq_nonneg (R / t)]
    rw [h1w, Real.div_rpow h1u_pos.le h1x_pos.le, show -(s / 2) = -s / 2 by ring]
    dsimp only [g_u]
    field_simp [(Real.rpow_pos_of_pos h1x_pos (-s / 2)).ne']
  have hsqrt_pow : (Real.sqrt Real.pi * R) ^ m = Real.pi ^ ((m : ℝ) / 2) * R ^ m := by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 2; ring
  have hg2 : Real.Gamma (2 + s / 2) = Real.Gamma (s / 2 + 2) := by ring_nf
  have hpi_ne : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hRm_ne : R ^ m ≠ 0 := pow_ne_zero m hR.ne'
  have hGm_ne : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGα_ne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hsplit, hpolar, hrad_sub, hpfaff]
  dsimp only [c_wall]
  rw [hsqrt_pow, hg2]
  field_simp [hpi_ne, hRm_ne, hGm_ne, hGα_ne]

/-- **Lemma 4.1 (`lem:F(0,t)`, Eq. `eq:F(0,t)`)**: explicit hypergeometric Pfaff formula for
`wallPotentialF m s a 0 t` for all `m : ℕ`, nonzero `s ∈ ((m + 1) - 3, (m + 1) - 1)`, `a : ℝ`,
and `t ≥ 0`. -/
theorem wallPotentialF_zero_eq {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (hs0 : s ≠ 0)
    (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    wallPotentialF m s a 0 t =
      ((s / 2 + 1) / (rieszAlpha (m + 1) s * (rieszAlpha (m + 1) s - 1))) *
        (t ^ ((m + 1 : ℝ) - s - 1) / wallRadius (m + 1) s ^ m) *
        Real.ordinaryHypergeometricPfaff (((m + 1 : ℝ) - 1) / 2) (-rieszAlpha (m + 1) s)
          (2 - rieszAlpha (m + 1) s) (-(t / wallRadius (m + 1) s) ^ 2) +
        quadConst (m + 1) s *
          (a ^ 2 + (m : ℝ) / s * wallRadius (m + 1) s ^ 2 + 2 * a * t +
            (s + 2) / (2 * rieszAlpha (m + 1) s) * t ^ 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hpos_exp : (m + 1 : ℝ) - s - 1 ≠ 0 := by linarith
    rw [wallPotentialF_zero_at_zero hs_low hs_high hs0 a, Real.zero_rpow hpos_exp]
    simp
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.cast_zero] at hs_low hs_high
      have hs_lo : -2 < s := by linarith
      have hs_hi : s < 0 := by linarith
      have hα : rieszAlpha (0 + 1) s = (s + 2) / 2 := by
        rw [rieszAlpha_def]; push_cast; ring
      rw [wallPotentialF_zero_dim hs_lo hs_hi 0 ht, Nat.cast_zero,
        show ((0 : ℝ) + 1 - 1) / 2 = 0 by norm_num,
        ordinaryHypergeometricPfaff_zero_left, hα, pow_zero, div_one, zero_div,
        zero_mul, add_zero, show (0 : ℝ) + 1 - s - 1 = -s by norm_num,
        show (0 + 1 : ℕ) = 1 from rfl, mul_one]
      have hs2 : s + 2 ≠ 0 := by linarith
      field_simp [hs0, hs2]; ring
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      set R := wallRadius (m + 1) s
      set α := rieszAlpha (m + 1) s
      have hα_def : α = (s - (m : ℝ) + 2) / 2 := by
        dsimp [α]; rw [rieszAlpha_def]; push_cast; ring
      have hR := wallRadius_pos' hs_low hs_high
      have hα_pos : 0 < α := by linarith
      have hα_lt : α < 1 := by linarith
      have hα_sub1_ne : α - 1 ≠ 0 := by linarith
      have hC := wall_quadConst_pos' hs_low hs_high
      have hCm : 0 < quadConst m s := quadConst_pos (by linarith) (by linarith)
      have hs2_pos : 0 < s / 2 + 2 := by linarith
      have hc_ne : ∀ n : ℕ, (s / 2 + 2) + n ≠ 0 := fun n ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hba : ∀ k : ℤ, s / 2 - (m : ℝ) / 2 ≠ k := fun k hk ↦ by
        have hk' : (k : ℝ) = (s - (m : ℝ)) / 2 := by linarith
        have hlo : (-1 : ℝ) < (k : ℝ) := by rw [hk']; linarith
        have hhi : (k : ℝ) < 0 := by rw [hk']; linarith
        have : -1 < k := by exact_mod_cast hlo
        have : k < 0 := by exact_mod_cast hhi
        omega
      have hx_neg : -(R / t) ^ 2 < 0 := neg_lt_zero.mpr (sq_pos_of_pos (div_pos hR ht_pos))
      have hconn := Real.ordinaryHypergeometricPfaff_connection_inv hc_ne hba hx_neg
      have hpar1 : s / 2 - (m : ℝ) / 2 = α - 1 := by linarith
      have hpar2 : s / 2 + 2 - (m : ℝ) / 2 = α + 1 := by linarith
      have hpar3 : (m : ℝ) / 2 - (s / 2 + 2) + 1 = -α := by linarith
      have hpar4 : (m : ℝ) / 2 - s / 2 + 1 = 2 - α := by linarith
      have hpar5 : (m : ℝ) / 2 - s / 2 = 1 - α := by linarith
      have hpar6 : s / 2 + 2 - s / 2 = 2 := by ring
      have hpar7 : s / 2 - (s / 2 + 2) + 1 = -1 := by ring
      have hpar8 : s / 2 - (m : ℝ) / 2 + 1 = α := by linarith
      have hinvx : 1 / -(R / t) ^ 2 = -(t / R) ^ 2 := by field_simp [hR.ne', ht_pos.ne']
      have hnegx : -(-(R / t) ^ 2) = (R / t) ^ 2 := by ring
      rw [hpar8, hpar1, hpar2, hpar3, hpar4, hpar5, hpar6, hpar7, hinvx, hnegx] at hconn
      rw [ordinaryHypergeometricPfaff_neg_one (s / 2) hα_pos
        (neg_lt_zero.mpr (sq_pos_of_pos (div_pos ht_pos hR)))] at hconn
      have hs2_ne : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
      have hs1_ne : s / 2 + 1 ≠ 0 := by linarith
      have hGs : Real.Gamma (s / 2 + 2) = (s / 2 + 1) * (s / 2) * Real.Gamma (s / 2) := by
        rw [show s / 2 + 2 = (s / 2 + 1) + 1 by ring, Real.Gamma_add_one hs1_ne,
          Real.Gamma_add_one hs2_ne]
        ring
      have hGα : Real.Gamma (α + 1) = α * (α - 1) * Real.Gamma (α - 1) := by
        rw [Real.Gamma_add_one hα_pos.ne',
          show Real.Gamma α = (α - 1) * Real.Gamma (α - 1) from by
            conv_lhs => rw [show α = (α - 1) + 1 by ring]
            exact Real.Gamma_add_one hα_sub1_ne]
        ring
      have hGs_ne : Real.Gamma (s / 2) ≠ 0 := Real.Gamma_ne_zero fun n ↦ by
        rcases n with _ | n
        · simpa using hs2_ne
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hGα_sub_ne : Real.Gamma (α - 1) ≠ 0 := Real.Gamma_ne_zero fun n ↦ by
        rcases n with _ | n
        · simp only [Nat.cast_zero, neg_zero]; exact hα_sub1_ne
        · push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hc1_eq : Real.Gamma (s / 2 + 2) * Real.Gamma (α - 1) /
            (Real.Gamma (α + 1) * Real.Gamma (s / 2)) =
          (s / 2 + 1) * (s / 2) / (α * (α - 1)) := by
        rw [hGs, hGα]
        field_simp [hα_pos.ne', hα_sub1_ne, hGα_sub_ne, hs2_ne, hGs_ne]
      have hGm_pos : 0 < (m : ℝ) / 2 := by positivity
      have hc2_eq : Real.Gamma (s / 2 + 2) * Real.Gamma (1 - α) /
            (Real.Gamma ((m : ℝ) / 2) * Real.Gamma 2) =
          (m : ℝ) / 2 * quadConst m s := by
        rw [Real.Gamma_two, mul_one, quadConst_def,
          show ((m : ℝ) - s) / 2 = 1 - α by linarith,
          Real.Gamma_add_one hGm_pos.ne']
        field_simp [(Real.Gamma_pos_of_pos hGm_pos).ne']
      have hp1 : ((R / t) ^ 2) ^ (-((m : ℝ) / 2)) = t ^ m / R ^ m := by
        rw [← Real.rpow_natCast (R / t) 2, ← Real.rpow_mul (div_pos hR ht_pos).le,
          show (2 : ℕ) * -((m : ℝ) / 2) = -(m : ℝ) by push_cast; ring,
          Real.div_rpow hR.le ht_pos.le, Real.rpow_neg hR.le, Real.rpow_neg ht_pos.le,
          Real.rpow_natCast, Real.rpow_natCast]
        dsimp only [R]
        field_simp [pow_ne_zero m hR.ne', pow_ne_zero m ht_pos.ne']
      have hp2 : ((R / t) ^ 2) ^ (-(s / 2)) = t ^ s / R ^ s := by
        rw [← Real.rpow_natCast (R / t) 2, ← Real.rpow_mul (div_pos hR ht_pos).le,
          show (2 : ℕ) * -(s / 2) = -s by push_cast; ring,
          Real.div_rpow hR.le ht_pos.le, Real.rpow_neg hR.le, Real.rpow_neg ht_pos.le]
        dsimp only [R]
        field_simp [(Real.rpow_pos_of_pos hR s).ne', (Real.rpow_pos_of_pos ht_pos s).ne']
      have hts : t ^ (-s) * t ^ s = 1 := by
        rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
      have htm : t ^ (-s) * t ^ m = t ^ ((m + 1 : ℝ) - s - 1) := by
        rw [← Real.rpow_natCast t m, ← Real.rpow_add ht_pos]
        congr 1; ring
      have hR_rel : R ^ (-s) * quadConst m s = quadConst (m + 1) s * R ^ 2 := by
        have hR2 := wallRadius_rpow_add_two' hs_low hs_high
        have hquad : quadConst m s = quadConst (m + 1) s * R ^ (s + 2) := by
          rw [hR2]; field_simp [hC.ne']
        rw [hquad, mul_left_comm, ← Real.rpow_add hR,
          show -s + (s + 2) = ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      have hRs : R ^ (-s) = (R ^ s)⁻¹ := Real.rpow_neg hR.le s
      have hm2α : (m : ℝ) + 2 * α = s + 2 := by linarith
      rw [wallPotentialF_def, wallPotentialF_zero_integral_eq hm hs_low hs_high hs0 ht_pos,
        norm_zero, zero_pow two_ne_zero, zero_add, hconn, hc1_eq, hc2_eq, hp1, hp2]
      have hmul1 : 2 * ((1 / s) * t ^ (-s) *
          ((s / 2 + 1) * (s / 2) / (α * (α - 1)) * (t ^ m / R ^ m) *
            Real.ordinaryHypergeometricPfaff ((m : ℝ) / 2) (-α) (2 - α) (-(t / R) ^ 2))) =
          ((s / 2 + 1) / (α * (α - 1))) * (t ^ ((m + 1 : ℝ) - s - 1) / R ^ m) *
            Real.ordinaryHypergeometricPfaff (((m + 1 : ℝ) - 1) / 2) (-α) (2 - α)
              (-(t / R) ^ 2) := by
        rw [show ((m + 1 : ℝ) - 1) / 2 = (m : ℝ) / 2 by ring, ← htm]
        field_simp [hs0, hα_pos.ne', hα_sub1_ne, pow_ne_zero m hR.ne']
      have hmul2 : 2 * ((1 / s) * t ^ (-s) *
          ((m : ℝ) / 2 * quadConst m s * (t ^ s / R ^ s) *
            (1 - (s / 2) / α * -(t / R) ^ 2))) + quadConst (m + 1) s * (a + t) ^ 2 =
          quadConst (m + 1) s *
            (a ^ 2 + (m : ℝ) / s * R ^ 2 + 2 * a * t + (s + 2) / (2 * α) * t ^ 2) := by
        have hstep1 : 2 * ((1 / s) * t ^ (-s) * ((m : ℝ) / 2 * quadConst m s * (t ^ s / R ^ s) *
            (1 - (s / 2) / α * -(t / R) ^ 2))) =
            ((m : ℝ) / s) * (R ^ (-s) * quadConst m s) *
              (1 + (s / (2 * α)) * (t ^ 2 / R ^ 2)) := by
          rw [hRs]
          have : 2 * ((1 / s) * t ^ (-s) * ((m : ℝ) / 2 * quadConst m s * (t ^ s / R ^ s) *
              (1 - (s / 2) / α * -(t / R) ^ 2))) =
              (t ^ (-s) * t ^ s) * ((m : ℝ) / s) * ((R ^ s)⁻¹ * quadConst m s) *
                (1 + (s / (2 * α)) * (t ^ 2 / R ^ 2)) := by
            field_simp [hs0, hα_pos.ne', hR.ne', (Real.rpow_pos_of_pos hR s).ne']
            ring
          rw [this, hts, one_mul]
        rw [hstep1, hR_rel]
        have hterm : ((m : ℝ) / s) * (quadConst (m + 1) s * R ^ 2) *
            (1 + (s / (2 * α)) * (t ^ 2 / R ^ 2)) =
            quadConst (m + 1) s * ((m : ℝ) / s * R ^ 2 + (m : ℝ) / (2 * α) * t ^ 2) := by
          field_simp [hs0, hα_pos.ne', hR.ne']
          rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne'), mul_assoc]
        rw [hterm, ← hm2α]
        field_simp [hα_pos.ne']
        ring
      rw [mul_add, mul_add, hmul1, add_assoc, hmul2]

/-- Auxiliary-function representation of `F(0, t) - F(0, 0)` for `s ∈ ((m + 1) - 3, (m + 1) - 1)`
and `s ≠ 0`. -/
theorem wallPotentialF_zero_sub_zero_eq_auxFunc {m : ℕ} {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (hs0 : s ≠ 0)
    (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    wallPotentialF m s a 0 t - wallPotentialF m s a 0 0 =
      (s / 2 + 1) * t *
        (quadConst (m + 1) s * (4 * a / (s + 2)) -
          (1 / (rieszAlpha (m + 1) s * wallRadius (m + 1) s ^ (s + 1))) *
            auxFunc (m + 1) s (t / wallRadius (m + 1) s)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    have hR := wallRadius_pos' hs_low hs_high
    set R := wallRadius (m + 1) s
    set α := rieszAlpha (m + 1) s
    have hα_def : α = (s - (m : ℝ) + 2) / 2 := by
      dsimp [α]; rw [rieszAlpha_def]; push_cast; ring
    have hα_pos : 0 < α := by linarith
    have hα_lt : α < 1 := by linarith
    have hα_sub1 : 1 - α ≠ 0 := by linarith
    have hα_sub1' : α - 1 ≠ 0 := by linarith
    have hs2 : s + 2 ≠ 0 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have hx : 0 < t / R := div_pos ht_pos hR
    have haux := auxFunc_eq_ordinaryHypergeometricPfaff (d := m + 1) (Nat.succ_pos m)
      (by rw [hm_cast]; exact hs_low) (by rw [hm_cast]; exact hs_high) hx
    rw [Nat.add_sub_cancel, hm_cast] at haux
    change auxFunc (m + 1) s (t / R) =
      ((t / R) ^ (1 - 2 * α) / (1 - α)) *
        Real.ordinaryHypergeometricPfaff (((m : ℝ) + 1 - 1) / 2) (-α) (2 - α) (-(t / R) ^ 2) -
      quadConst m s * (t / R) at haux
    rw [wallPotentialF_zero_eq hs_low hs_high hs0 a ht,
      wallPotentialF_zero_at_zero hs_low hs_high hs0 a, haux]
    have hCm : 0 < quadConst m s := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact quadConst_pos (by linarith) (by linarith)
    have hR_rel : quadConst m s / R ^ (s + 2) = quadConst (m + 1) s := by
      rw [wallRadius_rpow_add_two' hs_low hs_high]
      field_simp [(wall_quadConst_pos' hs_low hs_high).ne', hCm.ne']
    have hpow_t : t * (t / R) ^ (1 - 2 * α) / R ^ (s + 1) =
        t ^ ((m + 1 : ℝ) - s - 1) / R ^ m := by
      have hexp1 : 1 + (1 - 2 * α) = (m + 1 : ℝ) - s - 1 := by linarith
      have hexp2 : (1 - 2 * α) + (s + 1) = (m : ℝ) := by linarith
      have ht_pow : t * t ^ (1 - 2 * α) = t ^ (1 + (1 - 2 * α)) := by
        nth_rw 1 [← Real.rpow_one t]
        exact (Real.rpow_add ht_pos 1 (1 - 2 * α)).symm
      rw [Real.div_rpow ht_pos.le hR.le, mul_div_assoc', ht_pow,
        hexp1, div_div, ← Real.rpow_add hR, hexp2, Real.rpow_natCast]
    have hR_pow_split : R ^ (s + 2) = R ^ (s + 1) * R := by
      rw [← Real.rpow_add_one hR.ne']; ring_nf
    set P := Real.ordinaryHypergeometricPfaff (((m + 1 : ℝ) - 1) / 2) (-α) (2 - α) (-(t / R) ^ 2)
    have hC := wall_quadConst_pos' hs_low hs_high
    have hRs1_ne : R ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have hRs2_ne : R ^ (s + 2) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have hRm_ne : R ^ m ≠ 0 := pow_ne_zero m hR.ne'
    calc ((s / 2 + 1) / (α * (α - 1))) * (t ^ ((m + 1 : ℝ) - s - 1) / R ^ m) * P +
          quadConst (m + 1) s *
            (a ^ 2 + (m : ℝ) / s * R ^ 2 + 2 * a * t + (s + 2) / (2 * α) * t ^ 2) -
          quadConst (m + 1) s * (a ^ 2 + (m : ℝ) / s * R ^ 2)
        = (s / 2 + 1) / (α * (α - 1)) * (t ^ ((m + 1 : ℝ) - s - 1) / R ^ m) * P +
            quadConst (m + 1) s * (2 * a * t + (s + 2) / (2 * α) * t ^ 2) := by ring
      _ = (s / 2 + 1) * t * (quadConst (m + 1) s * (4 * a / (s + 2))) -
            (s / 2 + 1) / (α * R ^ (s + 1)) *
              ((t * (t / R) ^ (1 - 2 * α) / (1 - α)) * P) +
            (s / 2 + 1) / (α * R ^ (s + 1)) * (quadConst m s * (t ^ 2 / R)) := by
          rw [← hpow_t,
            show quadConst (m + 1) s = quadConst m s / R ^ (s + 2) from hR_rel.symm,
            hR_pow_split]
          have h1 : (s / 2 + 1) * t * ((quadConst m s / (R ^ (s + 1) * R)) * (4 * a / (s + 2))) =
              (quadConst m s / (R ^ (s + 1) * R)) * (2 * a * t) := by
            field_simp [hs2, hRs1_ne, hR.ne']; ring
          have h2 : (s / 2 + 1) / (α * (α - 1)) * (t * (t / R) ^ (1 - 2 * α) / R ^ (s + 1)) * P =
              -((s / 2 + 1) / (α * R ^ (s + 1)) * (t * (t / R) ^ (1 - 2 * α) / (1 - α) * P)) := by
            field_simp [hα_pos.ne', hα_sub1, hα_sub1', hRs1_ne]; ring
          have h3 : (quadConst m s / (R ^ (s + 1) * R)) * ((s + 2) / (2 * α) * t ^ 2) =
              (s / 2 + 1) / (α * R ^ (s + 1)) * (quadConst m s * (t ^ 2 / R)) := by
            field_simp [hα_pos.ne', hRs1_ne, hR.ne']
          linarith
      _ = (s / 2 + 1) * t * (quadConst (m + 1) s * (4 * a / (s + 2)) -
            (1 / (α * R ^ (s + 1))) *
              ((t / R) ^ (1 - 2 * α) / (1 - α) * P - quadConst m s * (t / R))) := by
          ring

/-- Right-continuity of `t ↦ wallPotentialF m s a xhat t` at `t = 0+` on `[0, ∞)` for
`1 ≤ m` and `s ∈ ((m + 1) - 3, (m + 1) - 1)`. -/
theorem continuousWithinAt_wallPotentialF_zero {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_low : (m + 1 : ℝ) - 3 < s) (hs_high : s < (m + 1 : ℝ) - 1) (a : ℝ)
    (xhat : EuclideanSpace ℝ (Fin m)) :
    ContinuousWithinAt (wallPotentialF m s a xhat) (Ici 0) 0 := by
  have := isProbabilityMeasure_wallMeasure hs_low hs_high
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hC := wall_quadConst_pos' hs_low hs_high
  have hnt := rieszPotential_wallMeasure_ne_top hm hs_low hs_high xhat
  have hsq : Integrable (fun y : Euc m ↦ ‖y‖ ^ 2) (wallMeasure m s) := by
    rw [wallMeasure_eq_unconstrainedMeasure]
    exact integrable_norm_sq_unconstrainedMeasure hm (by linarith) (by linarith) hC
  obtain ⟨_, hint0, _⟩ := rieszPotential_eq_coe_integral_of_ne_top (by linarith) hsq hnt
  have hint0' : Integrable (fun y : Euc m ↦ rieszKernelReal s (xhat - y)) (wallMeasure m s) := by
    refine hint0.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← rieszKernelReal_neg, neg_sub]
  set R := wallRadius (m + 1) s
  let bound : Euc m → ℝ :=
    if s = 0 then fun y ↦ |rieszKernelReal 0 (xhat - y)| + Real.log (‖xhat‖ + R + 1)
    else if s < 0 then fun _ ↦ (1 / |s|) * (‖xhat‖ + R + 1) ^ (-s)
    else fun y ↦ |rieszKernelReal s (xhat - y)|
  have hbound_int : Integrable bound (wallMeasure m s) := by
    dsimp only [bound]
    split_ifs with hs0
    · subst hs0; exact hint0'.abs.add (integrable_const _)
    · exact integrable_const _
    · exact hint0'.abs
  have : Nontrivial (Euc m) :=
    Module.nontrivial_of_finrank_pos (by rwa [finrank_euclideanSpace_fin])
  have hwall_ne : ∀ᵐ y ∂(wallMeasure m s), y ≠ xhat := by
    have h0 : wallMeasure m s {xhat} = 0 := by
      rw [wallMeasure_def, withDensity_apply _ (measurableSet_singleton xhat)]
      exact setLIntegral_measure_zero _ _ (measure_singleton xhat)
    rw [ae_iff]
    convert h0 using 2
    ext y; simp
  have hwall_ball : ∀ᵐ y ∂(wallMeasure m s), y ∈ Metric.closedBall (0 : Euc m) R := by
    rw [ae_iff]; exact wallMeasure_support_subset m s
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ y : Euc m,
      rieszKernelReal s (appendCoord m (xhat - y) t) ∂wallMeasure m s) (𝓝[Ici (0 : ℝ)] 0)
      (𝓝 (∫ y : Euc m, rieszKernelReal s (appendCoord m (xhat - y) 0) ∂wallMeasure m s)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun t ↦ ?_
      exact ((measurable_rieszKernelReal s).comp ((measurable_appendCoord m).comp
        ((measurable_const.sub measurable_id).prodMk measurable_const))).aestronglyMeasurable
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ)),
        self_mem_nhdsWithin] with t (ht1 : t < 1) (ht0 : 0 ≤ t)
      filter_upwards [hwall_ne, hwall_ball] with y hyx hyb
      rw [Metric.mem_closedBall, dist_zero_right] at hyb
      have hyx_pos : 0 < ‖xhat - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
      have hlo : ‖xhat - y‖ ≤ ‖appendCoord m (xhat - y) t‖ := by
        have hsq : ‖xhat - y‖ ^ 2 ≤ ‖appendCoord m (xhat - y) t‖ ^ 2 := by
          rw [norm_sq_appendCoord]; linarith [sq_nonneg t]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have hhi : ‖appendCoord m (xhat - y) t‖ ≤ ‖xhat‖ + R + 1 := by
        calc ‖appendCoord m (xhat - y) t‖ ≤ ‖xhat - y‖ + |t| := norm_appendCoord_le_add _ _
          _ ≤ (‖xhat‖ + ‖y‖) + 1 := by
            rw [abs_of_nonneg ht0]; exact add_le_add (norm_sub_le _ _) ht1.le
          _ ≤ ‖xhat‖ + R + 1 := by linarith
      have hhi_pos : 1 ≤ ‖xhat‖ + R + 1 := by
        linarith [norm_nonneg xhat, (wallRadius_pos' hs_low hs_high).le]
      rw [Real.norm_eq_abs]
      dsimp only [bound]
      split_ifs with hs0 hs_neg
      · subst hs0
        dsimp only
        rw [rieszKernelReal_zero, rieszKernelReal_zero]
        have hlog1 : Real.log ‖xhat - y‖ ≤ Real.log ‖appendCoord m (xhat - y) t‖ :=
          Real.log_le_log hyx_pos hlo
        have hlog2 : Real.log ‖appendCoord m (xhat - y) t‖ ≤ Real.log (‖xhat‖ + R + 1) :=
          Real.log_le_log (hyx_pos.trans_le hlo) hhi
        have hlog_nn : 0 ≤ Real.log (‖xhat‖ + R + 1) := Real.log_nonneg hhi_pos
        rw [abs_neg, abs_neg]
        rcases le_total 0 (Real.log ‖appendCoord m (xhat - y) t‖) with h | h
        · rw [abs_of_nonneg h]; linarith [abs_nonneg (Real.log ‖xhat - y‖)]
        · rw [abs_of_nonpos h]; linarith [neg_le_abs (Real.log ‖xhat - y‖)]
      · dsimp only
        rw [rieszKernelReal_of_ne_zero hs0, abs_mul, abs_div, abs_one,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hhi (by linarith)) (by positivity)
      · have hs_pos : 0 < s := lt_of_le_of_ne (not_lt.mp hs_neg) (Ne.symm hs0)
        dsimp only
        simp_rw [rieszKernelReal_of_ne_zero hs0]
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hyx_pos hlo (by linarith)) (abs_nonneg _)
    · filter_upwards [hwall_ne] with y hyx
      have hne0 : appendCoord m (xhat - y) 0 ≠ 0 := fun h ↦ by
        have hnorm : ‖appendCoord m (xhat - y) 0‖ = 0 := by rw [h, norm_zero]
        have hn_sq : ‖xhat - y‖ ^ 2 = 0 := by
          simpa [hnorm] using (norm_sq_appendCoord m (xhat - y) 0).symm
        exact hyx (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn_sq))).symm
      have hcont_pt : ContinuousAt (fun t : ℝ ↦ appendCoord m (xhat - y) t) 0 :=
        (continuous_appendCoord m).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)
      have hcont_ker : ContinuousAt (rieszKernelReal s) (appendCoord m (xhat - y) 0) := by
        have hnorm_ne : ‖appendCoord m (xhat - y) 0‖ ≠ 0 := norm_ne_zero_iff.mpr hne0
        by_cases hs0 : s = 0
        · subst hs0
          have heq : rieszKernelReal (d := m + 1) 0 = fun z ↦ -Real.log ‖z‖ :=
            funext rieszKernelReal_zero
          rw [heq]
          exact ((Real.continuousAt_log hnorm_ne).comp continuous_norm.continuousAt).neg
        · have heq : rieszKernelReal (d := m + 1) s = fun z ↦ (1 / s) * ‖z‖ ^ (-s) :=
            funext (rieszKernelReal_of_ne_zero hs0)
          rw [heq]
          exact continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (Or.inl hnorm_ne))
      exact (hcont_ker.comp hcont_pt).tendsto.mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt]
  have heq : wallPotentialF m s a xhat = fun t ↦ 2 * ∫ y : Euc m,
      rieszKernelReal s (appendCoord m (xhat - y) t) ∂wallMeasure m s +
      quadConst (m + 1) s * (‖xhat‖ ^ 2 + (a + t) ^ 2) := funext (wallPotentialF_def m s a xhat)
  rw [heq]
  have hcont_q : Continuous fun t : ℝ ↦ quadConst (m + 1) s * (‖xhat‖ ^ 2 + (a + t) ^ 2) := by
    fun_prop
  exact (hlim_int.const_mul 2).add ((hcont_q.tendsto 0).mono_left nhdsWithin_le_nhds)

private lemma wallPotentialF_dim_two_log_eq_interval (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    wallPotentialF 1 0 a 0 τ =
      -(2 / Real.pi) *
          (∫ u in Ioc (-1 : ℝ) 1, Real.sqrt (1 - u ^ 2) * Real.log (2 * u ^ 2 + τ ^ 2)) +
        (a + τ) ^ 2 := by
  let e1 : Euc 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1_mp : MeasurePreserving e1.symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he1_norm : ∀ v : ℝ, ‖e1.symm v‖ = |v| := fun v ↦ by
    have hsq : ‖e1.symm v‖ ^ 2 = |v| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hC2 : quadConst 2 0 = 1 := by simpa using quadConst_coulomb 2
  have hC1 : quadConst 1 0 = 2 := by
    rw [quadConst_def, Nat.cast_one]
    have h1 : ((1 : ℝ) - 0) / 2 = 1 / 2 := by ring
    have h2 : (0 : ℝ) / 2 + 2 = 2 := by ring
    have h3 : (1 : ℝ) / 2 + 1 = 1 / 2 + 1 := rfl
    rw [h1, h2, h3, Real.Gamma_two, mul_one, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hR2 : wallRadius 2 0 = Real.sqrt 2 := by
    rw [wallRadius_def, show (2 - 1 : ℕ) = 1 from rfl, hC1, hC2, div_one, zero_add,
      Real.sqrt_eq_rpow]
  have hα2 : rieszAlpha 2 0 = 1 / 2 := by simpa using rieszAlpha_coulomb 2
  have hdens_val : ∀ v : ℝ, wallDensity 1 0 (e1.symm v) =
      if |v| ≤ Real.sqrt 2 then
        (2 / (Real.pi * Real.sqrt 2)) * Real.sqrt (1 - v ^ 2 / 2)
      else 0 := fun v ↦ by
    rw [wallDensity_def, show (1 + 1 : ℕ) = 2 from rfl, hR2, he1_norm]
    split_ifs with hv
    · have harg : (5 + 0 - ((2 : ℕ) : ℝ)) / 2 = 1 / 2 + 1 := by norm_num
      have hγ : Real.Gamma (2 + 0 / 2) = 1 := by norm_num
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      rw [harg, hγ, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, pow_one, hα2,
        ← Real.sqrt_eq_rpow, sq_abs, hsq]
      calc 1 / ((1 / 2 * Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.sqrt 2)) *
              Real.sqrt (1 - v ^ 2 / 2)
          = 2 / ((Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt 2) *
              Real.sqrt (1 - v ^ 2 / 2) := by ring
        _ = 2 / (Real.pi * Real.sqrt 2) * Real.sqrt (1 - v ^ 2 / 2) := by rw [hpi]
    · rfl
  have hwall_nn : ∀ y : Euc 1, 0 ≤ wallDensity 1 0 y := fun y ↦ by
    rw [wallDensity_eq_unconstrainedDensity]
    exact unconstrainedDensity_nonneg le_rfl (by norm_num) (by norm_num)
      (wall_quadConst_pos' (m := 1) (s := 0) (by norm_num) (by norm_num)) y
  have hm_wall : Measurable (wallDensity 1 0) := by
    have heq : wallDensity 1 0 = unconstrainedDensity 1 0 (quadConst 2 0) :=
      funext wallDensity_eq_unconstrainedDensity
    rw [heq]; exact measurable_unconstrainedDensity 1 0 (quadConst 2 0)
  have hlog_eq : ∀ v : ℝ, rieszKernelReal 0 (appendCoord 1 (0 - e1.symm v) τ) =
      -(1 / 2 : ℝ) * Real.log (v ^ 2 + τ ^ 2) := fun v ↦ by
    rw [rieszKernelReal_zero]
    have hnorm : ‖appendCoord 1 (0 - e1.symm v) τ‖ = Real.sqrt (v ^ 2 + τ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_appendCoord, zero_sub, norm_neg, he1_norm,
        sq_abs]
    rw [hnorm, Real.log_sqrt (by positivity)]; ring
  have hint_u : IntegrableOn (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2) * Real.log (2 * u ^ 2 + τ ^ 2))
      (Ioc (-1) 1) := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    have h1 : ContinuousOn (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) (Icc (-1) 1) := by fun_prop
    have h2 : ContinuousOn (fun u : ℝ ↦ Real.log (2 * u ^ 2 + τ ^ 2)) (Icc (-1) 1) :=
      (by fun_prop : ContinuousOn (fun u : ℝ ↦ 2 * u ^ 2 + τ ^ 2) (Icc (-1) 1)).log
        fun u _ ↦ by positivity
    exact h1.mul h2
  have hsub_int : ∫ v : ℝ, wallDensity 1 0 (e1.symm v) * Real.log (v ^ 2 + τ ^ 2) =
      (2 / Real.pi) *
        ∫ u in Ioc (-1 : ℝ) 1, Real.sqrt (1 - u ^ 2) * Real.log (2 * u ^ 2 + τ ^ 2) := by
    have hind : (fun v : ℝ ↦ wallDensity 1 0 (e1.symm v) * Real.log (v ^ 2 + τ ^ 2)) =
        (Icc (-Real.sqrt 2) (Real.sqrt 2)).indicator (fun v : ℝ ↦
          (2 / (Real.pi * Real.sqrt 2)) * Real.sqrt (1 - v ^ 2 / 2) *
            Real.log (v ^ 2 + τ ^ 2)) := by
      funext v
      rw [hdens_val]
      by_cases hv : |v| ≤ Real.sqrt 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hv),
          indicator_of_mem (mem_Icc.mpr (abs_le.mp hv))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hv), zero_mul,
          indicator_of_notMem (fun h ↦ hv (abs_le.mpr (mem_Icc.mp h)))]
    have hscale := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
      (c := Real.sqrt 2)
      (fun v : ℝ ↦ Real.sqrt (1 - v ^ 2 / 2) * Real.log (v ^ 2 + τ ^ 2))
      (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [mul_neg_one, mul_one, smul_eq_mul] at hscale
    have hscale' : ∫ v in (-Real.sqrt 2)..(Real.sqrt 2),
        Real.sqrt (1 - v ^ 2 / 2) * Real.log (v ^ 2 + τ ^ 2) =
        Real.sqrt 2 * ∫ u in (-1 : ℝ)..1,
          Real.sqrt (1 - (Real.sqrt 2 * u) ^ 2 / 2) *
            Real.log ((Real.sqrt 2 * u) ^ 2 + τ ^ 2) := by
      rw [hscale, ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', one_mul]
    have hsub_eq : ∫ u in (-1 : ℝ)..1,
        Real.sqrt (1 - (Real.sqrt 2 * u) ^ 2 / 2) * Real.log ((Real.sqrt 2 * u) ^ 2 + τ ^ 2) =
        ∫ u in Ioc (-1 : ℝ) 1, Real.sqrt (1 - u ^ 2) * Real.log (2 * u ^ 2 + τ ^ 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      congr 2; ring
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg 2] :
        -Real.sqrt 2 ≤ Real.sqrt 2)]
    simp_rw [mul_assoc (2 / (Real.pi * Real.sqrt 2))]
    rw [intervalIntegral.integral_const_mul, hscale', hsub_eq]
    have hpi2 : (2 / (Real.pi * Real.sqrt 2)) * Real.sqrt 2 = 2 / Real.pi := by
      field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [← mul_assoc, hpi2]
  rw [wallPotentialF_def, wallMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hm_wall.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hC2, norm_zero,
    zero_pow two_ne_zero, zero_add, one_mul]
  rw [← he1_mp.integral_comp' (fun y : Euc 1 ↦
    (ENNReal.ofReal (wallDensity 1 0 y)).toReal • rieszKernelReal 0 (appendCoord 1 (0 - y) τ))]
  have heq_fn : (fun v : ℝ ↦ (ENNReal.ofReal (wallDensity 1 0 (e1.symm v))).toReal •
      rieszKernelReal 0 (appendCoord 1 (0 - e1.symm v) τ)) =
      fun v ↦ -(1 / 2 : ℝ) * (wallDensity 1 0 (e1.symm v) * Real.log (v ^ 2 + τ ^ 2)) := by
    funext v
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hwall_nn _), hlog_eq]; ring
  rw [heq_fn, integral_const_mul, hsub_int]
  ring

private lemma integral_Ioc_sqrt_one_sub_sq_div_sq_add_sq {b : ℝ} (hb : 0 < b) :
    ∫ u in Ioc (-1 : ℝ) 1, Real.sqrt (1 - u ^ 2) / (u ^ 2 + b ^ 2) =
      Real.pi * (Real.sqrt (1 + b ^ 2) / b - 1) := by
  let φ : ℝ → ℝ := fun v ↦ v / Real.sqrt (1 + v ^ 2)
  have h1v_pos : ∀ v : ℝ, 0 < 1 + v ^ 2 := fun v ↦ by positivity
  have hφ_deriv : ∀ v ∈ (univ : Set ℝ),
      HasDerivWithinAt φ ((1 + v ^ 2) ^ (-3 / 2 : ℝ)) univ v := fun v _ ↦ by
    have hv := (h1v_pos v).ne'
    have hd_sqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
        (v / Real.sqrt (1 + v ^ 2)) v := by
      refine (((hasDerivAt_pow 2 v).const_add 1).sqrt hv).congr_deriv ?_
      push_cast; field_simp [(Real.sqrt_pos.mpr (h1v_pos v)).ne']
    have hd_div : HasDerivAt φ
        ((1 * Real.sqrt (1 + v ^ 2) - v * (v / Real.sqrt (1 + v ^ 2))) /
          (Real.sqrt (1 + v ^ 2)) ^ 2) v :=
      (hasDerivAt_id' v).div hd_sqrt (Real.sqrt_pos.mpr (h1v_pos v)).ne'
    refine hd_div.hasDerivWithinAt.congr_deriv ?_
    have hsq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (h1v_pos v).le
    have hrpow : (1 + v ^ 2) ^ (-3 / 2 : ℝ) = ((1 + v ^ 2) * Real.sqrt (1 + v ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (h1v_pos v).le (by norm_num),
        ← Real.rpow_neg (h1v_pos v).le]
      congr 1; norm_num
    rw [hrpow, hsq]
    field_simp [(Real.sqrt_pos.mpr (h1v_pos v)).ne', hv]
    linarith [hsq]
  have hφ_inj : InjOn φ univ := fun v₁ _ v₂ _ h ↦ by
    dsimp only [φ] at h
    have hsq : v₁ ^ 2 / (1 + v₁ ^ 2) = v₂ ^ 2 / (1 + v₂ ^ 2) := by
      have h2 := congrArg (· ^ 2) h
      rwa [div_pow, div_pow, Real.sq_sqrt (h1v_pos v₁).le, Real.sq_sqrt (h1v_pos v₂).le] at h2
    have hv_sq : v₁ ^ 2 = v₂ ^ 2 := by
      have h1 := (div_eq_div_iff (h1v_pos v₁).ne' (h1v_pos v₂).ne').mp hsq
      linarith
    have hden : Real.sqrt (1 + v₁ ^ 2) = Real.sqrt (1 + v₂ ^ 2) := by rw [hv_sq]
    rw [hden] at h
    exact mul_right_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (h1v_pos v₂)).ne')
      (by simpa [div_eq_mul_inv] using h)
  have hφ_img : φ '' (univ : Set ℝ) = Ioo (-1) 1 := by
    ext u; simp only [mem_image, mem_univ, true_and, mem_Ioo, φ]; constructor
    · rintro ⟨v, rfl⟩
      have hlt : |v| < Real.sqrt (1 + v ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith)
      rw [abs_lt] at hlt
      exact ⟨(lt_div_iff₀ (Real.sqrt_pos.mpr (h1v_pos v))).mpr (by linarith),
        (div_lt_iff₀ (Real.sqrt_pos.mpr (h1v_pos v))).mpr (by linarith)⟩
    · rintro ⟨hu1, hu2⟩
      have h1u : 0 < 1 - u ^ 2 := by nlinarith
      refine ⟨u / Real.sqrt (1 - u ^ 2), ?_⟩
      have hsq : 1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2 = (1 - u ^ 2)⁻¹ := by
        rw [div_pow, Real.sq_sqrt h1u.le]; field_simp [h1u.ne']; ring
      rw [hsq, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1u).ne']
  have hjac : ∀ v : ℝ, |(1 + v ^ 2) ^ (-3 / 2 : ℝ)| •
      (Real.sqrt (1 - (φ v) ^ 2) / ((φ v) ^ 2 + b ^ 2)) =
      (1 + b ^ 2) / ((1 + b ^ 2) * v ^ 2 + b ^ 2) - 1 / (1 + v ^ 2) := fun v ↦ by
    have hv := h1v_pos v
    have h1φ : 1 - (φ v) ^ 2 = (1 + v ^ 2)⁻¹ := by
      dsimp only [φ]; rw [div_pow, Real.sq_sqrt hv.le]; field_simp [hv.ne']; ring
    have hden_b : (φ v) ^ 2 + b ^ 2 = ((1 + b ^ 2) * v ^ 2 + b ^ 2) / (1 + v ^ 2) := by
      dsimp only [φ]; rw [div_pow, Real.sq_sqrt hv.le]; field_simp [hv.ne']; ring
    have hrpow : (1 + v ^ 2) ^ (-3 / 2 : ℝ) * Real.sqrt ((1 + v ^ 2)⁻¹) =
        (1 + v ^ 2) ^ (-2 : ℝ) := by
      rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hv.le, ← Real.rpow_add hv]
      congr 1; norm_num
    have hpos_b : 0 < (1 + b ^ 2) * v ^ 2 + b ^ 2 := by positivity
    have h_rearr : (1 + v ^ 2) ^ (-3 / 2 : ℝ) *
          (Real.sqrt ((1 + v ^ 2)⁻¹) / (((1 + b ^ 2) * v ^ 2 + b ^ 2) / (1 + v ^ 2))) =
        ((1 + v ^ 2) ^ (-3 / 2 : ℝ) * Real.sqrt ((1 + v ^ 2)⁻¹)) *
          (1 + v ^ 2) / ((1 + b ^ 2) * v ^ 2 + b ^ 2) := by
      field_simp [hv.ne', hpos_b.ne']
    rw [smul_eq_mul, abs_of_pos (Real.rpow_pos_of_pos hv _), h1φ, hden_b, h_rearr, hrpow,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_natCast]
    field_simp [hv.ne', hpos_b.ne']; ring
  have h1b_pos : 0 < 1 + b ^ 2 := by positivity
  let c : ℝ := Real.sqrt (1 + b ^ 2) / b
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr h1b_pos) hb
  have hscale_eq : ∀ v : ℝ, (1 + b ^ 2) / ((1 + b ^ 2) * v ^ 2 + b ^ 2) =
      ((1 + b ^ 2) / b ^ 2) * (1 + (c * v) ^ 2)⁻¹ := fun v ↦ by
    dsimp only [c]
    rw [mul_pow, div_pow, Real.sq_sqrt h1b_pos.le]
    field_simp [hb.ne']
    ring
  have hint_c : Integrable (fun v : ℝ ↦ ((1 + b ^ 2) / b ^ 2) * (1 + (c * v) ^ 2)⁻¹) := by
    have h1 : Integrable (fun v : ℝ ↦ (1 + v ^ 2)⁻¹) :=
      (TauCeti.integrable_one_add_sq_rpow (by norm_num : (1 / 2 : ℝ) < 1)).congr
        (ae_of_all _ fun v ↦ by simp [Real.rpow_neg_one])
    exact (h1.comp_mul_left' hc_pos.ne').const_mul ((1 + b ^ 2) / b ^ 2)
  have hint_2 : Integrable (fun v : ℝ ↦ 1 / (1 + v ^ 2)) := by
    simpa only [one_div] using
      (TauCeti.integrable_one_add_sq_rpow (by norm_num : (1 / 2 : ℝ) < 1)).congr
        (ae_of_all _ fun v ↦ by simp [Real.rpow_neg_one])
  have hval_c : ∫ v : ℝ, (1 + (c * v) ^ 2)⁻¹ = c⁻¹ * Real.pi := by
    rw [Measure.integral_comp_mul_left (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) c,
      integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr hc_pos)]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← hφ_img,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hφ_deriv hφ_inj,
    setIntegral_univ, integral_congr_ae (ae_of_all _ hjac)]
  simp_rw [hscale_eq]
  rw [integral_sub hint_c hint_2, integral_const_mul, hval_c,
    show ∫ v : ℝ, 1 / (1 + v ^ 2) = Real.pi by simp [one_div]]
  have hsimp : ((1 + b ^ 2) / b ^ 2) * (c⁻¹ * Real.pi) =
      Real.pi * (Real.sqrt (1 + b ^ 2) / b) := by
    dsimp only [c]
    rw [inv_div]
    nth_rw 1 [← Real.sq_sqrt h1b_pos.le]
    field_simp [hb.ne', (Real.sqrt_pos.mpr h1b_pos).ne']
  rw [hsimp]; ring

private lemma hasDerivAt_wallPotentialF_dim_two_log (a : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun τ ↦ wallPotentialF 1 0 a 0 τ)
      (2 * a + 4 * t₀ - 2 * Real.sqrt (t₀ ^ 2 + 2)) t₀ := by
  let F : ℝ → ℝ → ℝ := fun τ u ↦ Real.sqrt (1 - u ^ 2) * Real.log (2 * u ^ 2 + τ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun τ u ↦ Real.sqrt (1 - u ^ 2) * (2 * τ / (2 * u ^ 2 + τ ^ 2))
  let μI : Measure ℝ := volume.restrict (Ioc (-1) 1)
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  let r : ℝ := t₀ / 2
  have hr : 0 < r := by positivity
  let M : ℝ := 2 * (t₀ + r) / (t₀ - r) ^ 2
  have hF_meas : ∀ᶠ τ in 𝓝 t₀, AEStronglyMeasurable (F τ) μI := by
    filter_upwards [ball_mem_nhds t₀ hr] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτ
    dsimp only [r] at hτ
    have hτ_pos : 0 < τ := by linarith
    refine Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
      ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u ^ 2 + τ ^ 2).log fun u ↦
        (by positivity : 0 < 2 * u ^ 2 + τ ^ 2).ne')
  have hF_int : Integrable (F t₀) μI := by
    refine Continuous.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
      ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u ^ 2 + t₀ ^ 2).log fun u ↦
        (by positivity : 0 < 2 * u ^ 2 + t₀ ^ 2).ne')
  have hF'_meas : AEStronglyMeasurable (F' t₀) μI := by
    refine Continuous.aestronglyMeasurable ?_
    exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul
      (continuous_const.div (by fun_prop : Continuous fun u : ℝ ↦ 2 * u ^ 2 + t₀ ^ 2)
        fun u ↦ (by positivity : 0 < 2 * u ^ 2 + t₀ ^ 2).ne')
  have h_bound : ∀ᵐ u ∂μI, ∀ τ ∈ ball t₀ r, ‖F' τ u‖ ≤ M := by
    refine ae_of_all _ fun u τ hτ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτ
    dsimp only [r] at hτ
    have hτ_lo : t₀ - r ≤ τ := by dsimp only [r]; linarith
    have hτ_hi : τ ≤ t₀ + r := by dsimp only [r]; linarith
    have hτ_pos : 0 < τ := by linarith
    have htr_pos : 0 < t₀ - r := by dsimp only [r]; linarith
    have hden_lo : (t₀ - r) ^ 2 ≤ 2 * u ^ 2 + τ ^ 2 := by
      nlinarith [sq_nonneg u, show (t₀ - r) ^ 2 ≤ τ ^ 2 from sq_le_sq' (by linarith) hτ_lo]
    have hsqrt_le : Real.sqrt (1 - u ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [sq_nonneg u]
    have hfrac_le : 2 * τ / (2 * u ^ 2 + τ ^ 2) ≤ M :=
      div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos htr_pos) hden_lo
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))]
    exact (mul_le_of_le_one_left (by positivity) hsqrt_le).trans hfrac_le
  have h_diff : ∀ᵐ u ∂μI, ∀ τ ∈ ball t₀ r, HasDerivAt (fun τ' ↦ F τ' u) (F' τ u) τ := by
    refine ae_of_all _ fun u τ hτ ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτ
    dsimp only [r] at hτ
    have hτ_pos : 0 < τ := by linarith
    have hpos : 2 * u ^ 2 + τ ^ 2 ≠ 0 := by positivity
    have h1 := ((hasDerivAt_pow 2 τ).const_add (2 * u ^ 2)).log hpos
    refine (h1.const_mul (Real.sqrt (1 - u ^ 2))).congr_deriv ?_
    dsimp only [F']; push_cast; ring
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hr)
    hF_meas hF_int hF'_meas h_bound (integrable_const M) h_diff
  have hd_quad : HasDerivAt (fun τ : ℝ ↦ (a + τ) ^ 2) (2 * (a + t₀)) t₀ := by
    simpa using ((hasDerivAt_id' t₀).const_add a).fun_pow 2
  have hd_comb : HasDerivAt (fun τ ↦ -(2 / Real.pi) * (∫ u in Ioc (-1) 1, F τ u) + (a + τ) ^ 2)
      (-(2 / Real.pi) * (∫ u in Ioc (-1) 1, F' t₀ u) + 2 * (a + t₀)) t₀ :=
    (hd_int.2.const_mul (-(2 / Real.pi))).fun_add hd_quad
  have hev : (fun τ ↦ -(2 / Real.pi) * (∫ u in Ioc (-1) 1, F τ u) + (a + τ) ^ 2) =ᶠ[𝓝 t₀]
      fun τ ↦ wallPotentialF 1 0 a 0 τ := by
    filter_upwards [ball_mem_nhds t₀ hr] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hτ
    dsimp only [r] at hτ
    dsimp only [F]
    exact (wallPotentialF_dim_two_log_eq_interval a (by linarith)).symm
  have hd_val := hd_comb.congr_of_eventuallyEq hev.symm
  have hF'_val : ∫ u in Ioc (-1 : ℝ) 1, F' t₀ u =
      t₀ * (Real.pi * (Real.sqrt (1 + (t₀ / Real.sqrt 2) ^ 2) / (t₀ / Real.sqrt 2) - 1)) := by
    have heq : (fun u : ℝ ↦ F' t₀ u) =
        fun u ↦ t₀ * (Real.sqrt (1 - u ^ 2) / (u ^ 2 + (t₀ / Real.sqrt 2) ^ 2)) :=
      funext fun u ↦ by
        dsimp only [F']
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [div_pow, hsq2]
        field_simp [(by positivity : 0 < 2 * u ^ 2 + t₀ ^ 2).ne']
    rw [heq, integral_const_mul,
      integral_Ioc_sqrt_one_sub_sq_div_sq_add_sq (div_pos ht₀ (Real.sqrt_pos.mpr (by norm_num)))]
  refine hd_val.congr_deriv ?_
  rw [hF'_val]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_id : Real.sqrt 2 * Real.sqrt (1 + (t₀ / Real.sqrt 2) ^ 2) =
      Real.sqrt (t₀ ^ 2 + 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, hsq2]
    congr 1; ring
  have hterm : -(2 / Real.pi) *
      (t₀ * (Real.pi * (Real.sqrt (1 + (t₀ / Real.sqrt 2) ^ 2) / (t₀ / Real.sqrt 2) - 1))) =
      2 * t₀ - 2 * Real.sqrt (t₀ ^ 2 + 2) := by
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    set S := Real.sqrt (1 + (t₀ / Real.sqrt 2) ^ 2)
    calc -(2 / Real.pi) * (t₀ * (Real.pi * (S / (t₀ / Real.sqrt 2) - 1)))
        = 2 * t₀ - 2 * (Real.sqrt 2 * S) := by
          field_simp [Real.pi_pos.ne', ht₀.ne', hs2_ne]
          ring
      _ = 2 * t₀ - 2 * Real.sqrt (t₀ ^ 2 + 2) := by dsimp only [S]; rw [hsqrt_id]
  linarith

private lemma hasDerivAt_dim_two_log_rhs (a : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun τ ↦ τ * (2 * a - Real.sqrt 2 * auxFunc 2 0 (τ / Real.sqrt 2)))
      (2 * a + 4 * t₀ - 2 * Real.sqrt (t₀ ^ 2 + 2)) t₀ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set x := t₀ / Real.sqrt 2
  have hx : 0 < x := div_pos ht₀ hs2
  have hd_aux : HasDerivAt (fun τ ↦ auxFunc 2 0 (τ / Real.sqrt 2))
      (auxFuncDeriv 2 0 x * (1 / Real.sqrt 2)) t₀ := by
    have h1 := hasDerivAt_auxFunc (d := 2) (by omega) (s := 0) (by norm_num) hx
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ / Real.sqrt 2) (1 / Real.sqrt 2) t₀ := by
      simpa using (hasDerivAt_id' t₀).div_const (Real.sqrt 2)
    exact h1.comp t₀ h2
  have hd_prod : HasDerivAt (fun τ ↦ τ * (2 * a - Real.sqrt 2 * auxFunc 2 0 (τ / Real.sqrt 2)))
      (1 * (2 * a - Real.sqrt 2 * auxFunc 2 0 x) +
        t₀ * (0 - Real.sqrt 2 * (auxFuncDeriv 2 0 x * (1 / Real.sqrt 2)))) t₀ :=
    (hasDerivAt_id' t₀).mul ((hasDerivAt_const t₀ (2 * a)).sub (hd_aux.const_mul (Real.sqrt 2)))
  have hcancel : auxFunc 2 0 x + x * auxFuncDeriv 2 0 x =
      2 * Real.sqrt (1 + x ^ 2) - 4 * x := by
    have hC1 : quadConst 1 0 = 2 := by
      rw [quadConst_def, Nat.cast_one, show ((1 : ℝ) - 0) / 2 = 1 / 2 by ring,
        show (0 : ℝ) / 2 + 2 = 2 by ring, show (1 : ℝ) / 2 + 1 = 1 / 2 + 1 by ring,
        Real.Gamma_two, mul_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    have hα : rieszAlpha 2 0 = 1 / 2 := by simpa using rieszAlpha_coulomb 2
    rw [auxFunc_of_ne_zero 2 0 hx.ne', auxFuncDeriv_def, show (2 - 1 : ℕ) = 1 from rfl, hC1, hα]
    rw [Nat.cast_ofNat]
    set B := incompleteBeta (((2 : ℝ) - 0 - 1) / 2) (0 / 2) (x ^ 2 / (1 + x ^ 2))
    rw [show 1 - 2 * (1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul,
      show -2 * (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      show -(((2 : ℝ) - 3) / 2) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    field_simp [hx.ne']
    ring
  have hsqrt_id : Real.sqrt 2 * Real.sqrt (1 + x ^ 2) = Real.sqrt (t₀ ^ 2 + 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; dsimp only [x]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  refine hd_prod.congr_deriv ?_
  have hder : 1 * (2 * a - Real.sqrt 2 * auxFunc 2 0 x) +
      t₀ * (0 - Real.sqrt 2 * (auxFuncDeriv 2 0 x * (1 / Real.sqrt 2))) =
      2 * a - Real.sqrt 2 * (auxFunc 2 0 x + x * auxFuncDeriv 2 0 x) := by
    dsimp only [x]; field_simp [hs2.ne']; ring
  rw [hder, hcancel, show 2 * a - Real.sqrt 2 * (2 * Real.sqrt (1 + x ^ 2) - 4 * x) =
      2 * a + 4 * (Real.sqrt 2 * x) - 2 * (Real.sqrt 2 * Real.sqrt (1 + x ^ 2)) by ring,
    show Real.sqrt 2 * x = t₀ by dsimp only [x]; field_simp [hs2.ne'], hsqrt_id]

/-- Special `(d, s) = (2, 0)` (`m = 1, s = 0`) logarithmic Coulomb identity for
`wallPotentialF 1 0 a 0 t - wallPotentialF 1 0 a 0 0`. -/
theorem wallPotentialF_dim_two_log_sub (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    wallPotentialF 1 0 a 0 t - wallPotentialF 1 0 a 0 0 =
      t * (2 * a - Real.sqrt 2 * auxFunc 2 0 (t / Real.sqrt 2)) := by
  let g : ℝ → ℝ := fun τ ↦ (wallPotentialF 1 0 a 0 τ - wallPotentialF 1 0 a 0 0) -
    τ * (2 * a - Real.sqrt 2 * auxFunc 2 0 (τ / Real.sqrt 2))
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hL_cont : ContinuousOn (wallPotentialF 1 0 a 0) (Ici 0) := by
      intro τ hτ
      rcases eq_or_lt_of_le (mem_Ici.mp hτ) with rfl | hτ_pos
      · exact continuousWithinAt_wallPotentialF_zero le_rfl (by norm_num) (by norm_num) a 0
      · exact (hasDerivAt_wallPotentialF_dim_two_log a hτ_pos).continuousAt.continuousWithinAt
    have hR_cont : ContinuousOn
        (fun τ : ℝ ↦ τ * (2 * a - Real.sqrt 2 * auxFunc 2 0 (τ / Real.sqrt 2))) (Ici 0) := by
      refine continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul ?_))
      have haux : ContinuousOn (auxFunc 2 (0 : ℝ)) (Ici 0) :=
        continuousOn_auxFunc_Ici (d := 2) (by omega) (by norm_num) (by norm_num)
      exact haux.comp (continuousOn_id.div_const _) fun τ hτ ↦
        div_nonneg (mem_Ici.mp hτ) (Real.sqrt_nonneg 2)
    exact (hL_cont.sub continuousOn_const).sub hR_cont
  have hg_deriv : ∀ τ ∈ interior (Ici (0 : ℝ)), HasDerivAt g 0 τ := fun τ hτ ↦ by
    have hτ0 : 0 < τ := by simpa [interior_Ici] using hτ
    have h1 := (hasDerivAt_wallPotentialF_dim_two_log a hτ0).sub_const (wallPotentialF 1 0 a 0 0)
    have h2 := hasDerivAt_dim_two_log_rhs a hτ0
    exact (h1.sub h2).congr_deriv (by ring)
  have hg_diff : DifferentiableOn ℝ g (interior (Ici 0)) := fun τ hτ ↦
    (hg_deriv τ hτ).differentiableAt.differentiableWithinAt
  have hmono1 : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont hg_diff fun τ hτ ↦ by
      rw [(hg_deriv τ hτ).deriv]
  have hmono2 : MonotoneOn (fun τ ↦ -g τ) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont.neg hg_diff.neg fun τ hτ ↦
      ((hg_deriv τ hτ).neg.congr_deriv neg_zero).deriv.ge
  have hg0 : g 0 = 0 := by simp [g]
  have hle : g 0 ≤ g t := hmono1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hge : -g 0 ≤ -g t := hmono2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hgt : g t = 0 := by linarith
  dsimp only [g] at hgt
  linarith

end Papers.arxiv_2608_11813
