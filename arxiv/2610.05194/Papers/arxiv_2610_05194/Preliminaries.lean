module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, Kawsar Ali, Sujoy Majumder,
   Dilip Chandra Pramanik, "Bohr-type inequalities for certain integral transforms of
   operator-valued analytic functions on shifted disc", arXiv:2610.05194,
   https://arxiv.org/abs/2610.05194. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Preliminaries on Shifted Disks, Integral Transforms, and Critical Bohr Radii

This module formalizes the foundational objects and analytic identities from Sections 1--3 of
Goutam Haldar, Kawsar Ali, Sujoy Majumder, and Dilip Chandra Pramanik,
*Bohr-type inequalities for certain integral transforms of operator-valued analytic functions on
shifted disc* (`arXiv:2610.05194`):

1. **Shifted disk $\Omega_\gamma$ and affine biholomorphism**:
   - `shiftedDisk γ`, openness, ball representation `shiftedDisk_eq_ball`,
     `zero_mem_shiftedDisk`, and the inclusion $\mathbb{D} \subseteq \Omega_\gamma$
     (`ball_subset_shiftedDisk`) for $0 \le \gamma < 1$.
   - Affine biholomorphism `shiftedDiskToBall γ` ($z \mapsto (1-\gamma)z + \gamma$) and its
     inverse `ballToShiftedDisk γ` ($w \mapsto (w - \gamma)/(1-\gamma)$) between $\Omega_\gamma$
     and $\mathbb{D} = \mathrm{ball}(0, 1)$.

2. **Holomorphic functions on $\Omega_\gamma$ and Taylor coefficients on $\mathbb{D}$**:
   - `taylorCoeff f n` ($a_n = f^{(n)}(0) / n!$) for Banach-space-valued functions, scaling and
     shift identities (`taylorCoeff_zero`, `norm_taylorCoeff_eq`, `taylorCoeff_const_smul`,
     `taylorCoeff_smul_id`), and Taylor expansion on $\mathbb{D}$ for functions holomorphic on
     $\Omega_\gamma$ (`hasSum_taylorCoeff_of_differentiableOn_shiftedDisk`).

3. **$\beta$-Cesàro, classical Cesàro, and Volterra operators, majorants, and closed forms**:
   - `betaWeight β m` ($\Gamma(m+\beta)/(\Gamma(m+1)\Gamma(\beta))$), binomial equivalence
     `betaWeight_eq_choose`, positivity `betaWeight_pos`, specialization `betaWeight_one`, and
     continuity at $\beta = 1$ (`tendsto_betaWeight_nhds_one`).
   - Integral transforms `betaCesaroTransform`, `cesaroTransform`, `volterraTransform` and their
     power series representations on $\mathbb{D}$, together with majorant series
     `betaCesaroMajorant`, `cesaroMajorant`, `volterraMajorant`.
   - Closed-form real power series identities `hasSum_betaWeight_div_succ_mul_pow`,
     `hasSum_sum_betaWeight_div_succ_mul_pow`, `hasSum_pow_div_succ`, and
     `hasSum_pow_div_succ_tail`.

4. **Critical Bohr radii and numerical enclosure**:
   - Existence, uniqueness, and sign characterizations of `betaCesaroRadius γ β`,
     `cesaroRadius γ`, and `volterraRadius γ` in $(0, 1)$, limit
     `tendsto_betaCesaroRadius_nhdsWithin_one` as $\beta \to 1$, and numerical enclosure
     `0.5828 < volterraRadius 0 < 0.5829`.
-/

public section
namespace Papers.arxiv_2610_05194
noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators Interval Topology

/-! ### Part 1: Shifted Disk $\Omega_\gamma$ and Affine Biholomorphism -/

/-- The shifted disk
$\Omega_\gamma = \{z \in \mathbb{C} : |z + \gamma/(1-\gamma)| < 1/(1-\gamma)\}$
for $\gamma \in \mathbb{R}$. -/
@[expose] def shiftedDisk (γ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z + ((γ / (1 - γ) : ℝ) : ℂ)‖ < 1 / (1 - γ)}

/-- Definitional characterization of `shiftedDisk`. -/
theorem shiftedDisk_def (γ : ℝ) :
    shiftedDisk γ = {z : ℂ | ‖z + ((γ / (1 - γ) : ℝ) : ℂ)‖ < 1 / (1 - γ)} := rfl

/-- Membership characterization for `shiftedDisk`. -/
@[simp, grind =]
theorem mem_shiftedDisk_iff (γ : ℝ) (z : ℂ) :
    z ∈ shiftedDisk γ ↔ ‖z + ((γ / (1 - γ) : ℝ) : ℂ)‖ < 1 / (1 - γ) := Iff.rfl

/-- Representation of `shiftedDisk γ` as an open Euclidean ball in `ℂ`. -/
theorem shiftedDisk_eq_ball (γ : ℝ) :
    shiftedDisk γ = Metric.ball (-((γ / (1 - γ) : ℝ) : ℂ)) (1 / (1 - γ)) := by
  ext z; simp [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]

/-- The shifted disk `shiftedDisk γ` is open in `ℂ`. -/
theorem isOpen_shiftedDisk (γ : ℝ) : IsOpen (shiftedDisk γ) := by
  rw [shiftedDisk_eq_ball]; exact Metric.isOpen_ball

/-- The origin `0` belongs to `shiftedDisk γ` whenever `0 ≤ γ < 1`. -/
theorem zero_mem_shiftedDisk {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (0 : ℂ) ∈ shiftedDisk γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [mem_shiftedDisk_iff, zero_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hγ0 h1γ.le)]
  exact div_lt_div_of_pos_right hγ1 h1γ

/-- The open unit disk is contained in `shiftedDisk γ` whenever `0 ≤ γ < 1`. -/
theorem ball_subset_shiftedDisk {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Metric.ball (0 : ℂ) 1 ⊆ shiftedDisk γ := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz; rw [mem_shiftedDisk_iff]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  calc
    ‖z + ((γ / (1 - γ) : ℝ) : ℂ)‖
      ≤ ‖z‖ + ‖((γ / (1 - γ) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ < 1 + γ / (1 - γ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hγ0 h1γ.le)]; linarith
    _ = 1 / (1 - γ) := by field_simp [h1γ.ne']; ring

/-- Affine map $L_\gamma(z) = (1 - \gamma) z + \gamma$ sending $\Omega_\gamma$ onto
$\mathbb{D}$. -/
@[expose] def shiftedDiskToBall (γ : ℝ) (z : ℂ) : ℂ := ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ)

/-- Definitional formula for `shiftedDiskToBall`. -/
@[grind =]
theorem shiftedDiskToBall_def (γ : ℝ) (z : ℂ) :
    shiftedDiskToBall γ z = ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ) := rfl

/-- Inverse affine map $L_\gamma^{-1}(w) = (w - \gamma) / (1 - \gamma)$ sending $\mathbb{D}$
onto $\Omega_\gamma$. -/
@[expose] def ballToShiftedDisk (γ : ℝ) (w : ℂ) : ℂ := (w - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ)

/-- Definitional formula for `ballToShiftedDisk`. -/
@[grind =]
theorem ballToShiftedDisk_def (γ : ℝ) (w : ℂ) :
    ballToShiftedDisk γ w = (w - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ) := rfl

/-- For `γ < 1`, `shiftedDiskToBall γ` maps `shiftedDisk γ` into `Metric.ball 0 1`. -/
theorem mapsTo_shiftedDiskToBall {γ : ℝ} (hγ1 : γ < 1) :
    Set.MapsTo (shiftedDiskToBall γ) (shiftedDisk γ) (Metric.ball 0 1) := by
  intro z hz
  rw [mem_shiftedDisk_iff] at hz; rw [Metric.mem_ball, dist_zero_right, shiftedDiskToBall]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γc : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ.ne'
  have hid : ((1 - γ : ℝ) : ℂ) * z + (γ : ℂ) =
      ((1 - γ : ℝ) : ℂ) * (z + ((γ / (1 - γ) : ℝ) : ℂ)) := by
    push_cast at h1γc ⊢; field_simp [h1γc]
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1γ]
  simpa [one_div, mul_inv_cancel₀ h1γ.ne'] using mul_lt_mul_of_pos_left hz h1γ

/-- For `γ < 1`, `ballToShiftedDisk γ` maps `Metric.ball 0 1` into `shiftedDisk γ`. -/
theorem mapsTo_ballToShiftedDisk {γ : ℝ} (hγ1 : γ < 1) :
    Set.MapsTo (ballToShiftedDisk γ) (Metric.ball 0 1) (shiftedDisk γ) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw; rw [mem_shiftedDisk_iff, ballToShiftedDisk]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γc : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ.ne'
  have hid : (w - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ) + ((γ / (1 - γ) : ℝ) : ℂ) =
      w / ((1 - γ : ℝ) : ℂ) := by
    push_cast at h1γc ⊢; field_simp [h1γc]; ring
  rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1γ, one_div, div_eq_mul_inv]
  simpa using mul_lt_mul_of_pos_right hw (inv_pos.mpr h1γ)

/-- Left inverse identity `ballToShiftedDisk γ (shiftedDiskToBall γ z) = z` for `γ < 1`. -/
theorem ballToShiftedDisk_shiftedDiskToBall {γ : ℝ} (hγ1 : γ < 1) (z : ℂ) :
    ballToShiftedDisk γ (shiftedDiskToBall γ z) = z := by
  have h1γc : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hγ1).ne'
  simp only [shiftedDiskToBall, ballToShiftedDisk]; push_cast at h1γc ⊢; field_simp [h1γc]; ring

/-- Right inverse identity `shiftedDiskToBall γ (ballToShiftedDisk γ w) = w` for `γ < 1`. -/
theorem shiftedDiskToBall_ballToShiftedDisk {γ : ℝ} (hγ1 : γ < 1) (w : ℂ) :
    shiftedDiskToBall γ (ballToShiftedDisk γ w) = w := by
  have h1γc : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hγ1).ne'
  simp only [shiftedDiskToBall, ballToShiftedDisk]; push_cast at h1γc ⊢; field_simp [h1γc]; ring

/-- `shiftedDiskToBall γ` is entire on `ℂ`. -/
theorem differentiable_shiftedDiskToBall (γ : ℝ) : Differentiable ℂ (shiftedDiskToBall γ) :=
  ((differentiable_const (((1 - γ : ℝ) : ℂ))).mul differentiable_id).add
    (differentiable_const (γ : ℂ))

/-- `ballToShiftedDisk γ` is entire on `ℂ`. -/
theorem differentiable_ballToShiftedDisk (γ : ℝ) : Differentiable ℂ (ballToShiftedDisk γ) :=
  (differentiable_id.sub (differentiable_const (γ : ℂ))).div_const (((1 - γ : ℝ) : ℂ))

/-! ### Part 2: Holomorphic Functions on $\Omega_\gamma$ and Taylor Coefficients -/

/-- The `n`-th Taylor coefficient $a_n = f^{(n)}(0) / n!$ of $f : \mathbb{C} \to E$ at $0$. -/
@[expose] def taylorCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (n : ℕ) : E :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0

/-- Definitional formula for `taylorCoeff`. -/
theorem taylorCoeff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (n : ℕ) : taylorCoeff f n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0 := rfl

/-- The `0`-th Taylor coefficient of `f` is `f 0`. -/
@[simp]
theorem taylorCoeff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) :
    taylorCoeff f 0 = f 0 := by simp [taylorCoeff]

/-- Norm formula for `taylorCoeff f n`. -/
theorem norm_taylorCoeff_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (n : ℕ) : ‖taylorCoeff f n‖ = (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖ := by
  rw [taylorCoeff, norm_smul, norm_inv, Complex.norm_natCast]

/-- Scalar multiplication commutes with `taylorCoeff`. -/
theorem taylorCoeff_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (f : ℂ → E) (n : ℕ) : taylorCoeff (fun z ↦ c • f z) n = c • taylorCoeff f n := by
  rw [taylorCoeff, taylorCoeff, iteratedDeriv_fun_const_smul_field c f, smul_comm]

/-- The `0`-th Taylor coefficient of `z ↦ z • f z` vanishes. -/
theorem taylorCoeff_smul_id_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) : taylorCoeff (fun z : ℂ ↦ z • f z) 0 = 0 := by simp [taylorCoeff]

/-- Shift identity for Taylor coefficients under multiplication by `z` for `C^{n+1}`
functions. -/
theorem taylorCoeff_smul_id_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {n : ℕ} (hf : ContDiffAt ℂ (n + 1 : ℕ) f 0) :
    taylorCoeff (fun z : ℂ ↦ z • f z) (n + 1) = taylorCoeff f n := by
  have hid : ContDiffAt ℂ (n + 1 : ℕ) (id : ℂ → ℂ) 0 := contDiffAt_id
  have hsmul := iteratedDerivWithin_smul (Set.mem_univ (0 : ℂ)) uniqueDiffOn_univ
    hid.contDiffWithinAt hf.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hsmul
  have hfun : ((id : ℂ → ℂ) • f) = fun z : ℂ ↦ z • f z := rfl
  rw [taylorCoeff, ← hfun, hsmul]
  have hsum : (∑ i ∈ Finset.range (n + 2),
      (n + 1).choose i • iteratedDeriv i (id : ℂ → ℂ) 0 • iteratedDeriv (n + 1 - i) f 0) =
      (n + 1 : ℂ) • iteratedDeriv n f 0 := by
    rw [Finset.sum_eq_single 1]
    · simp [iteratedDeriv_id, ← Nat.cast_smul_eq_nsmul ℂ]
    · intro i _ hi1
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [iteratedDeriv_id]
      · simp [iteratedDeriv_id, hi0, hi1]
    · simp
  rw [hsum, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, Nat.cast_add_one, mul_smul,
    inv_smul_smul₀ (Nat.cast_add_one_ne_zero n), taylorCoeff]

/-- Shift identity for Taylor coefficients under multiplication by `z` for functions analytic
at `0`. -/
theorem taylorCoeff_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorCoeff (fun z : ℂ ↦ z • f z) (n + 1) = taylorCoeff f n :=
  taylorCoeff_smul_id_of_contDiffAt (hf.contDiffAt.of_le le_top)

/-- Taylor expansion on `Metric.ball 0 1` for functions complex differentiable on
`shiftedDisk γ` ($0 \le \gamma < 1$). -/
theorem hasSum_taylorCoeff_of_differentiableOn_shiftedDisk {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • taylorCoeff f n) (f z) := by
  have hf_ball : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    hf.mono (ball_subset_shiftedDisk hγ0 hγ1)
  have hsum := Complex.hasSum_taylorSeries_on_ball hf_ball hz
  refine hsum.congr_fun fun n ↦ ?_
  rw [sub_zero, smul_comm, taylorCoeff]

/-- Norm summability of the Taylor series on `Metric.ball 0 1` for functions holomorphic on
`shiftedDisk γ` ($0 \le \gamma < 1$). -/
theorem summable_norm_pow_smul_taylorCoeff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖z ^ n • taylorCoeff f n‖) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨R, hzR, hR1⟩ := exists_between hz
  have hR_pos : 0 < R := (norm_nonneg z).trans_lt hzR
  have hR_ball : (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    exact hR1
  have hsumR := (hasSum_taylorCoeff_of_differentiableOn_shiftedDisk hγ0 hγ1 hf hR_ball).summable
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsumR.tendsto_atTop_zero 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖(R : ℂ) ^ k • taylorCoeff f k‖
  have hM : ∀ n : ℕ, ‖(R : ℂ) ^ n • taylorCoeff f n‖ ≤ M := by
    intro n
    rcases lt_or_ge n N with hnN | hNn
    · exact (Finset.single_le_sum (f := fun k ↦ ‖(R : ℂ) ^ k • taylorCoeff f k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hnN)).trans
        (le_add_of_nonneg_left zero_le_one)
    · have hlt : ‖(R : ℂ) ^ n • taylorCoeff f n‖ < 1 := by
        simpa [dist_zero_right] using hN n hNn
      exact hlt.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hq0 : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg z) hR_pos.le
  have hq1 : ‖z‖ / R < 1 := (div_lt_one hR_pos).mpr hzR
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
  have hnormR : ‖(R : ℂ) ^ n • taylorCoeff f n‖ = R ^ n * ‖taylorCoeff f n‖ := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  calc
    ‖z ^ n • taylorCoeff f n‖ = ‖z‖ ^ n * ‖taylorCoeff f n‖ := by rw [norm_smul, norm_pow]
    _ = (‖z‖ / R) ^ n * (R ^ n * ‖taylorCoeff f n‖) := by
      rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero n hR_pos.ne')]
    _ ≤ (‖z‖ / R) ^ n * M := by
      rw [← hnormR]; exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg hq0 n)
    _ = M * (‖z‖ / R) ^ n := mul_comm _ _

/-! ### Part 3: $\beta$-Cesàro, Classical Cesàro, and Volterra Operators -/

/-- The $\beta$-Cesàro binomial weight
$\frac{\Gamma(m + \beta)}{\Gamma(m + 1)\Gamma(\beta)}$. -/
@[expose] def betaWeight (β : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (m + β) / (Real.Gamma (m + 1) * Real.Gamma β)

/-- Definitional formula for `betaWeight`. -/
theorem betaWeight_def (β : ℝ) (m : ℕ) :
    betaWeight β m = Real.Gamma (m + β) / (Real.Gamma (m + 1) * Real.Gamma β) := rfl

/-- Equivalence between `betaWeight β m` and `Ring.choose (β + m - 1) m` for `0 < β`. -/
theorem betaWeight_eq_choose (β : ℝ) (hβ : 0 < β) (m : ℕ) :
    betaWeight β m = Ring.choose (β + m - 1) m := by
  rw [Ring.choose_eq_smul, smul_eq_mul]
  induction m with
  | zero =>
    have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    simp [betaWeight, hG]
  | succ m ih =>
    have hmβ : (m : ℝ) + β ≠ 0 := by positivity
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hG1 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGb : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hstep : betaWeight β (m + 1) = ((m + β) / (m + 1 : ℝ)) * betaWeight β m := by
      rw [betaWeight, betaWeight]
      have h1 : ((m + 1 : ℕ) : ℝ) + β = (m + β) + 1 := by push_cast; ring
      have h2 : ((m + 1 : ℕ) : ℝ) + 1 = (m + 1 : ℝ) + 1 := by push_cast; ring
      rw [h1, h2, Real.Gamma_add_one hmβ, Real.Gamma_add_one hm1]
      field_simp [hmβ, hm1, hG1, hGb]
    have hpoch : (descPochhammer ℤ (m + 1)).smeval (β + ((m + 1 : ℕ) : ℝ) - 1) =
        (β + m) * (descPochhammer ℤ m).smeval (β + (m : ℝ) - 1) := by
      rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
        Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one,
        npow_one, npow_zero, one_smul]
      have ha : β + ((m + 1 : ℕ) : ℝ) - 1 = β + m := by push_cast; ring
      rw [ha]
    rw [hstep, ih, hpoch, Nat.factorial_succ, Nat.cast_mul]
    push_cast; field_simp [hm1, hmf]; ring

/-- Positivity of `betaWeight β m` for `0 < β`. -/
theorem betaWeight_pos (β : ℝ) (hβ : 0 < β) (m : ℕ) : 0 < betaWeight β m := by
  rw [betaWeight]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hβ))

/-- At `β = 1`, `betaWeight 1 m = 1` for all `m : ℕ`. -/
@[simp]
theorem betaWeight_one (m : ℕ) : betaWeight 1 m = 1 := by
  have hG : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp [betaWeight, hG]

/-- Continuity of `β ↦ betaWeight β m` at `β = 1`. -/
theorem tendsto_betaWeight_nhds_one (m : ℕ) :
    Filter.Tendsto (fun β : ℝ ↦ betaWeight β m) (nhds 1) (nhds 1) := by
  have hre_eq : ∀ x : ℝ, Real.Gamma x = (Complex.Gamma (x : ℂ)).re := fun x ↦ by
    rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  have hnum : ContinuousAt (fun β : ℝ ↦ Real.Gamma ((m : ℝ) + β)) 1 := by
    simp_rw [hre_eq]
    have hc : ContinuousAt (fun β : ℝ ↦ Complex.Gamma (((m : ℝ) + β : ℝ) : ℂ)) 1 := by
      refine (Complex.continuousAt_Gamma _ fun k hk ↦ ?_).comp
        (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id))
      have hre := congrArg Complex.re hk
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
    exact Complex.continuous_re.continuousAt.comp
      (f := fun β : ℝ ↦ Complex.Gamma (((m : ℝ) + β : ℝ) : ℂ)) hc
  have hden : ContinuousAt (fun β : ℝ ↦ Real.Gamma ((m : ℝ) + 1) * Real.Gamma β) 1 := by
    simp_rw [hre_eq]
    have hc : ContinuousAt (fun β : ℝ ↦ Complex.Gamma (β : ℂ)) 1 :=
      (Complex.continuousAt_Gamma _ fun k hk ↦ by
        have hre := congrArg Complex.re hk
        simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]).comp Complex.continuous_ofReal.continuousAt
    exact continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp (f := fun β : ℝ ↦ Complex.Gamma (β : ℂ)) hc)
  have hG : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hden0 : Real.Gamma ((m : ℝ) + 1) * Real.Gamma 1 ≠ 0 :=
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (by simp)).ne'
  have ht : Filter.Tendsto (fun β : ℝ ↦ Real.Gamma ((m : ℝ) + β) /
      (Real.Gamma ((m : ℝ) + 1) * Real.Gamma β)) (nhds 1) (nhds 1) := by
    simpa [Pi.div_def, Real.Gamma_one, mul_one, div_self hG] using (hnum.div hden hden0).tendsto
  exact ht

/-- Majorant series associated with the $\beta$-Cesàro operator. -/
@[expose] def betaCesaroMajorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : ℝ) (f : ℂ → E) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
    betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n

/-- Definitional formula for `betaCesaroMajorant`. -/
theorem betaCesaroMajorant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : ℝ) (f : ℂ → E) (r : ℝ) : betaCesaroMajorant β f r =
      ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n := rfl

/-- Majorant series associated with the classical Cesàro operator. -/
@[expose] def cesaroMajorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖) * r ^ n

/-- Definitional formula for `cesaroMajorant`. -/
theorem cesaroMajorant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) : cesaroMajorant f r =
      ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖) * r ^ n := rfl

/-- At `β = 1`, `betaCesaroMajorant 1 f r` equals `cesaroMajorant f r`. -/
@[simp]
theorem betaCesaroMajorant_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) : betaCesaroMajorant 1 f r = cesaroMajorant f r := by
  simp [betaCesaroMajorant, cesaroMajorant]

/-- Majorant series associated with the classical Volterra operator. -/
@[expose] def volterraMajorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) : ℝ :=
  ∑' n : ℕ, (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1)

/-- Definitional formula for `volterraMajorant`. -/
theorem volterraMajorant_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (r : ℝ) : volterraMajorant f r =
      ∑' n : ℕ, (‖taylorCoeff f n‖ / (n + 1 : ℝ)) * r ^ (n + 1) := rfl

/-- The $\beta$-Cesàro integral operator
$\mathcal{T}_\beta f(z) = \int_0^1 \frac{f(tz)}{(1 - tz)^\beta}\,dt$. -/
@[expose] def betaCesaroTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : ℝ) (f : ℂ → E) (z : ℂ) : E :=
  ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ) * z) ^ (-(β : ℂ))) • f ((t : ℂ) * z)

/-- Definitional formula for `betaCesaroTransform`. -/
theorem betaCesaroTransform_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : ℝ) (f : ℂ → E) (z : ℂ) : betaCesaroTransform β f z =
      ∫ t in (0 : ℝ)..1, ((1 - (t : ℂ) * z) ^ (-(β : ℂ))) • f ((t : ℂ) * z) := rfl

/-- The classical Cesàro integral operator
$\mathcal{C} f(z) = \int_0^1 \frac{f(tz)}{1 - tz}\,dt$. -/
@[expose] def cesaroTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) : E :=
  ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ • f ((t : ℂ) * z)

/-- Definitional formula for `cesaroTransform`. -/
theorem cesaroTransform_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) : cesaroTransform f z =
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ • f ((t : ℂ) * z) := rfl

/-- At `β = 1`, `betaCesaroTransform 1 f z` equals `cesaroTransform f z`. -/
@[simp]
theorem betaCesaroTransform_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) : betaCesaroTransform 1 f z = cesaroTransform f z := by
  simp [betaCesaroTransform, cesaroTransform, Complex.cpow_neg]

/-- The classical Volterra integral operator
$(Vf)(z) = \int_0^z f(\zeta)\,d\zeta = \int_0^1 z f(tz)\,dt$. -/
@[expose] def volterraTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) : E :=
  ∫ t in (0 : ℝ)..1, z • f ((t : ℂ) * z)

/-- Definitional formula for `volterraTransform`. -/
theorem volterraTransform_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z : ℂ) : volterraTransform f z = ∫ t in (0 : ℝ)..1, z • f ((t : ℂ) * z) := rfl

private lemma hasSum_sum_range_smul_of_summable_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a : ℕ → ℂ} {b : ℕ → E}
    (ha : Summable fun n ↦ ‖a n‖) (hb : Summable fun n ↦ ‖b n‖) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), a (n - k) • b k)
      ((∑' n : ℕ, a n) • (∑' n : ℕ, b n)) := by
  have hab : Summable fun p : ℕ × ℕ ↦ a p.1 • b p.2 :=
    Summable.of_norm_bounded
      (ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      fun p ↦ norm_smul_le (a p.1) (b p.2)
  let e : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : HasSum (fun s : Σ n : ℕ, Finset.antidiagonal n ↦ a s.2.1.1 • b s.2.1.2)
      (∑' p : ℕ × ℕ, a p.1 • b p.2) :=
    e.hasSum_iff.mpr hab.hasSum
  have hanti : HasSum (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 • b kl.2)
      (∑' p : ℕ × ℕ, a p.1 • b p.2) :=
    hsigma.sigma fun n ↦ by
      have hfin := hasSum_fintype fun kl : Finset.antidiagonal n ↦ a kl.1.1 • b kl.1.2
      rwa [Finset.sum_coe_sort (Finset.antidiagonal n) (fun kl ↦ a kl.1 • b kl.2)] at hfin
  rw [← tsum_smul_tsum ha.of_norm hb.of_norm hab] at hanti
  refine hanti.congr_fun fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ a x • b y) n,
    ← Finset.sum_range_reflect (fun k ↦ a (n - k) • b k) (n + 1)]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma intervalIntegral_ofReal_pow (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) ^ n) = ((n + 1 : ℂ)⁻¹) := by
  have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
    ((continuous_pow n).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow] at hcomm
  rw [hcomm, integral_pow]
  simp

private lemma intervalIntegral_hasSum_complex_pow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ℕ → E} {b : ℕ → ℝ} (hb_sum : Summable b) (hc_bound : ∀ n : ℕ, ‖c n‖ ≤ b n)
    {f : ℝ → E} (hf : ∀ t ∈ Set.Ioc (0 : ℝ) 1, HasSum (fun n : ℕ ↦ (t : ℂ) ^ n • c n) (f t)) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℂ)⁻¹ • c n) (∫ t in (0 : ℝ)..1, f t) := by
  have hint : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n • c n)
      (∫ t in (0 : ℝ)..1, f t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := (1 : ℝ)) (fun n _ ↦ b n)
      ?_ ?_ ?_ ?_ ?_
    · exact fun n ↦ Continuous.aestronglyMeasurable (by fun_prop)
    · refine fun n ↦ MeasureTheory.ae_of_all _ fun t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htn : ‖(t : ℂ) ^ n‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
        exact pow_le_one₀ ht.1.le ht.2
      calc
        ‖(t : ℂ) ^ n • c n‖ = ‖(t : ℂ) ^ n‖ * ‖c n‖ := norm_smul _ _
        _ ≤ 1 * b n := mul_le_mul htn (hc_bound n) (norm_nonneg _) zero_le_one
        _ = b n := one_mul _
    · exact MeasureTheory.ae_of_all _ fun _ _ ↦ hb_sum
    · exact intervalIntegrable_const
    · refine MeasureTheory.ae_of_all _ fun t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hf t ht
  refine hint.congr_fun fun n ↦ ?_
  rw [intervalIntegral.integral_smul_const (fun t : ℝ ↦ (t : ℂ) ^ n) (c n),
    intervalIntegral_ofReal_pow]

private lemma intervalIntegral_hasSum_real_pow {r : ℝ} (hr0 : 0 < r)
    {c : ℕ → ℝ} (hc_nn : ∀ n : ℕ, 0 ≤ c n) (hc_sum : Summable (fun n : ℕ ↦ c n * r ^ n))
    {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Ioc (0 : ℝ) r, HasSum (fun n : ℕ ↦ c n * t ^ n) (f t)) :
    HasSum (fun n : ℕ ↦ (c n / (n + 1 : ℝ)) * r ^ n) ((∫ t in (0 : ℝ)..r, f t) / r) := by
  have hint : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..r, c n * t ^ n) (∫ t in (0 : ℝ)..r, f t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := r) (fun n _ ↦ c n * r ^ n)
      ?_ ?_ ?_ ?_ ?_
    · exact fun n ↦ Continuous.aestronglyMeasurable (by fun_prop)
    · refine fun n ↦ MeasureTheory.ae_of_all _ fun t ht ↦ ?_
      rw [Set.uIoc_of_le hr0.le] at ht
      rw [Real.norm_of_nonneg (mul_nonneg (hc_nn n) (pow_nonneg ht.1.le n))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 n) (hc_nn n)
    · exact MeasureTheory.ae_of_all _ fun _ _ ↦ hc_sum
    · exact intervalIntegrable_const
    · refine MeasureTheory.ae_of_all _ fun t ht ↦ ?_
      rw [Set.uIoc_of_le hr0.le] at ht
      exact hf t ht
  refine (hint.div_const r).congr_fun fun n ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.add_one_ne_zero n), sub_zero]
  field_simp [hr0.ne']
  ring

/-- Power series expansion of `betaCesaroTransform β f` on `Metric.ball 0 1` for functions
holomorphic on `shiftedDisk γ` ($0 \le \gamma < 1$) and $\beta > 0$. -/
theorem hasSum_betaCesaroTransform {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {β : ℝ} (hβ : 0 < β) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • ((n + 1 : ℂ)⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ((betaWeight β (n - k) : ℝ) : ℂ) • taylorCoeff f k))
      (betaCesaroTransform β f z) := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let c : ℕ → E := fun n ↦
    z ^ n • ∑ k ∈ Finset.range (n + 1), ((betaWeight β (n - k) : ℝ) : ℂ) • taylorCoeff f k
  have hsum_a : Summable (fun n : ℕ ↦ ‖taylorCoeff f n‖ * ‖z‖ ^ n) := by
    refine (summable_norm_pow_smul_taylorCoeff hγ0 hγ1 hf hz).congr fun n ↦ ?_
    rw [norm_smul, norm_pow, mul_comm]
  have hsum_b : Summable (fun m : ℕ ↦ betaWeight β m * ‖z‖ ^ m) := by
    have hz_eb : ‖z‖ ∈ Metric.eball (0 : ℝ) 1 := by
      rw [mem_eball_zero_iff, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg z),
        ENNReal.ofReal_lt_one]
      exact hz_norm
    have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero β).hasSum hz_eb
    refine hps.summable.congr fun m ↦ ?_
    simp [betaWeight_eq_choose β hβ m, mul_comm]
  have hbound_sum : Summable (fun n : ℕ ↦
      ∑ k ∈ Finset.range (n + 1), (‖taylorCoeff f k‖ * ‖z‖ ^ k) *
        (betaWeight β (n - k) * ‖z‖ ^ (n - k))) :=
    (hasSum_sum_range_mul_of_summable_norm
      (hsum_a.congr fun k ↦ (Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) k))).symm)
      (hsum_b.congr fun m ↦ (Real.norm_of_nonneg
        (mul_nonneg (betaWeight_pos β hβ m).le (pow_nonneg (norm_nonneg z) m))).symm)).summable
  have hc_bound : ∀ n : ℕ, ‖c n‖ ≤ ∑ k ∈ Finset.range (n + 1),
      (‖taylorCoeff f k‖ * ‖z‖ ^ k) * (betaWeight β (n - k) * ‖z‖ ^ (n - k)) := by
    intro n
    calc
      ‖c n‖ = ‖z‖ ^ n * ‖∑ k ∈ Finset.range (n + 1),
          ((betaWeight β (n - k) : ℝ) : ℂ) • taylorCoeff f k‖ := by rw [norm_smul, norm_pow]
      _ ≤ ‖z‖ ^ n * ∑ k ∈ Finset.range (n + 1),
          ‖((betaWeight β (n - k) : ℝ) : ℂ) • taylorCoeff f k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg z) n)
      _ = ∑ k ∈ Finset.range (n + 1), (‖taylorCoeff f k‖ * ‖z‖ ^ k) *
          (betaWeight β (n - k) * ‖z‖ ^ (n - k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hzp : ‖z‖ ^ n = ‖z‖ ^ k * ‖z‖ ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (betaWeight_pos β hβ (n - k)), hzp]
        ring
  have hlim : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (t : ℂ) ^ n • c n)
        (((1 - (t : ℂ) * z) ^ (-(β : ℂ))) • f ((t : ℂ) * z)) := by
    intro t ht
    let w : ℂ := (t : ℂ) * z
    have hw_le_z : ‖w‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg z) ht.2
    have hw_norm : ‖w‖ < 1 := hw_le_z.trans_lt hz_norm
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw_norm
    have hw_eball : w ∈ Metric.eball (0 : ℂ) 1 := by
      rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one]
      exact hw_norm
    have h1 : HasSum (fun m : ℕ ↦ ((betaWeight β m : ℝ) : ℂ) * w ^ m)
        ((1 - w) ^ (-(β : ℂ))) := by
      have hps := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (β : ℂ)).hasSum hw_eball
      rw [zero_add, one_div, ← Complex.cpow_neg] at hps
      refine hps.congr_fun fun m ↦ ?_
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
      congr 1; rw [betaWeight_eq_choose β hβ m, Complex.ofReal_choose]; push_cast; rfl
    have h2 : HasSum (fun k : ℕ ↦ w ^ k • taylorCoeff f k) (f w) :=
      hasSum_taylorCoeff_of_differentiableOn_shiftedDisk hγ0 hγ1 hf hw_ball
    have h1_norm : Summable (fun m : ℕ ↦ ‖((betaWeight β m : ℝ) : ℂ) * w ^ m‖) := by
      refine hsum_b.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (betaWeight_pos β hβ m),
        norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le_z m)
        (betaWeight_pos β hβ m).le
    have h2_norm : Summable (fun k : ℕ ↦ ‖w ^ k • taylorCoeff f k‖) :=
      summable_norm_pow_smul_taylorCoeff hγ0 hγ1 hf hw_ball
    have hprod := hasSum_sum_range_smul_of_summable_norm h1_norm h2_norm
    rw [h1.tsum_eq, h2.tsum_eq] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    simp only [c, w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have htp : (t : ℂ) ^ n = (t : ℂ) ^ (n - k) * (t : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hzp : z ^ n = z ^ (n - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    rw [htp, hzp, mul_pow]; ring
  rw [betaCesaroTransform_def]
  exact (intervalIntegral_hasSum_complex_pow hbound_sum hc_bound hlim).congr_fun fun n ↦
    smul_comm _ _ _

/-- Power series expansion of `cesaroTransform f` on `Metric.ball 0 1` for functions holomorphic
on `shiftedDisk γ` ($0 \le \gamma < 1$). -/
theorem hasSum_cesaroTransform {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • ((n + 1 : ℂ)⁻¹ •
      ∑ k ∈ Finset.range (n + 1), taylorCoeff f k))
      (cesaroTransform f z) := by
  simpa [← betaCesaroTransform_one] using hasSum_betaCesaroTransform hγ0 hγ1 zero_lt_one hf hz

/-- Power series expansion of `volterraTransform f` on `Metric.ball 0 1` for functions holomorphic
on `shiftedDisk γ` ($0 \le \gamma < 1$). -/
theorem hasSum_volterraTransform {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ (n + 1) • ((n + 1 : ℂ)⁻¹ • taylorCoeff f n))
      (volterraTransform f z) := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hbound_sum : Summable (fun n : ℕ ↦ ‖z‖ * ‖z ^ n • taylorCoeff f n‖) :=
    (summable_norm_pow_smul_taylorCoeff hγ0 hγ1 hf hz).mul_left ‖z‖
  have hc_bound : ∀ n : ℕ,
      ‖z ^ (n + 1) • taylorCoeff f n‖ ≤ ‖z‖ * ‖z ^ n • taylorCoeff f n‖ := fun n ↦ by
    rw [pow_succ', mul_smul, norm_smul]
  have hlim : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (t : ℂ) ^ n • (z ^ (n + 1) • taylorCoeff f n))
        (z • f ((t : ℂ) * z)) := by
    intro t ht
    have hw_ball : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz_norm
    have hsum :=
      (hasSum_taylorCoeff_of_differentiableOn_shiftedDisk hγ0 hγ1 hf hw_ball).const_smul z
    refine hsum.congr_fun fun n ↦ ?_
    simp only [mul_pow, pow_succ', smul_smul]; ring_nf
  rw [volterraTransform_def]
  exact (intervalIntegral_hasSum_complex_pow hbound_sum hc_bound hlim).congr_fun fun n ↦
    smul_comm _ _ _

/-- Binomial power series identity
$\sum_{n=0}^\infty \mathrm{betaWeight}(\beta, n) r^n = (1 - r)^{-\beta}$
for $|r| < 1$ and $\beta > 0$. -/
theorem hasSum_betaWeight_mul_pow {r : ℝ} (hr : |r| < 1) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n : ℕ ↦ betaWeight β n * r ^ n) ((1 - r) ^ (-β)) := by
  have h1r : 0 ≤ 1 - r := by linarith [(abs_lt.mp hr).2]
  have hr_eb : r ∈ Metric.eball (0 : ℝ) 1 := by
    rw [mem_eball_zero_iff, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_lt_one]
    exact hr
  have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero β).hasSum hr_eb
  rw [zero_add, one_div, ← Real.rpow_neg h1r] at hps
  refine hps.congr_fun fun n ↦ ?_
  simp [betaWeight_eq_choose β hβ n, mul_comm]

/-- Closed-form sum for `betaWeight β n / (n + 1)`:
$$\sum_{n=0}^\infty \frac{\mathrm{betaWeight}(\beta, n)}{n+1} r^n
  = \frac{1 - (1 - r)^{1-\beta}}{r(1 - \beta)}$$
for $0 < r < 1$, $\beta > 0$, $\beta \neq 1$. -/
theorem hasSum_betaWeight_div_succ_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    HasSum (fun n : ℕ ↦ (betaWeight β n / (n + 1 : ℝ)) * r ^ n)
      ((1 - (1 - r) ^ (1 - β)) / (r * (1 - β))) := by
  have hsum_r : Summable (fun n : ℕ ↦ betaWeight β n * r ^ n) :=
    (hasSum_betaWeight_mul_pow (by rw [abs_of_pos hr0]; exact hr1) hβ0).summable
  have hint := intervalIntegral_hasSum_real_pow hr0 (fun n ↦ (betaWeight_pos β hβ0 n).le) hsum_r
    (fun t ht ↦ hasSum_betaWeight_mul_pow (by rw [abs_of_pos ht.1]; exact ht.2.trans_lt hr1) hβ0)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  let G : ℝ → ℝ := fun t ↦ -((1 - t) ^ (1 - β)) / (1 - β)
  have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt G ((1 - t) ^ (-β)) t := by
    intro t ht
    rw [Set.uIcc_of_le hr0.le] at ht
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hr1)).ne'
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (1 - β))
        ((1 - β) * (1 - t) ^ ((1 - β) - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl h1t)).comp t hd1
    refine (hd2.neg.div_const (1 - β)).congr_deriv ?_
    rw [show (1 - β) - 1 = -β by ring]; field_simp [h1β]
  have hG_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-β)) MeasureTheory.volume 0 r :=
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn.rpow_const (s := Set.Icc (0 : ℝ) r)
      fun t ht ↦ Or.inl (sub_pos.mpr (ht.2.trans_lt hr1)).ne').intervalIntegrable_of_Icc hr0.le
  have hrhs : (∫ t in (0 : ℝ)..r, (1 - t) ^ (-β)) / r =
      (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_int]
    simp only [G, sub_zero, Real.one_rpow]
    field_simp [hr0.ne', h1β]; ring
  rwa [hrhs] at hint

/-- Closed-form sum for the cumulative $\beta$-Cesàro weights:
$$\sum_{n=0}^\infty \left(\frac{1}{n+1} \sum_{k=1}^n \mathrm{betaWeight}(\beta, n - k)\right) r^n
  = \frac{1}{r}\left(\frac{(1-r)^{-\beta} - 1}{\beta} - \frac{1 - (1-r)^{1-\beta}}{1-\beta}\right)$$
for $0 < r < 1$, $\beta > 0$, $\beta \neq 1$. -/
theorem hasSum_sum_betaWeight_div_succ_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k)) * r ^ n)
      ((((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β)) / r) := by
  have hIcc_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k)) = ∑ j ∈ Finset.range n, betaWeight β j := by
    intro n
    rcases n with _ | m
    · simp
    · change (∑ k ∈ Finset.Ico 1 (m + 2), betaWeight β (m + 1 - k)) =
        ∑ j ∈ Finset.range (m + 1), betaWeight β j
      rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [show ∀ i : ℕ, m + 1 - (1 + i) = m - i from fun i ↦ by omega]
      exact Finset.sum_range_reflect (betaWeight β) (m + 1)
  have hinner : ∀ t : ℝ, |t| < 1 →
      HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k)) * t ^ n)
        ((1 - t) ^ (-β - 1) - (1 - t) ^ (-β)) := by
    intro t ht
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (abs_lt.mp ht).2
    have hA : HasSum (fun j : ℕ ↦ betaWeight β j * t ^ j) ((1 - t) ^ (-β)) :=
      hasSum_betaWeight_mul_pow ht hβ0
    have hB : HasSum (fun m : ℕ ↦ (1 : ℝ) * t ^ m) ((1 - t)⁻¹) := by
      simpa using hasSum_geometric_of_norm_lt_one (by simpa using ht)
    have hA_norm : Summable (fun j : ℕ ↦ ‖betaWeight β j * t ^ j‖) := by
      have hA_abs : HasSum (fun j : ℕ ↦ betaWeight β j * |t| ^ j) ((1 - |t|) ^ (-β)) :=
        hasSum_betaWeight_mul_pow (by simpa [abs_abs] using ht) hβ0
      refine hA_abs.summable.congr fun j ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (betaWeight_pos β hβ0 j).le, norm_pow, Real.norm_eq_abs]
    have hB_norm : Summable (fun m : ℕ ↦ ‖(1 : ℝ) * t ^ m‖) :=
      (summable_geometric_of_lt_one (abs_nonneg t) ht).congr fun m ↦ by
        rw [one_mul, Real.norm_eq_abs, abs_pow]
    have hprod := hasSum_sum_range_mul_of_summable_norm hA_norm hB_norm
    rw [hA.tsum_eq, hB.tsum_eq] at hprod
    have hprod' : HasSum (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), betaWeight β j) * t ^ n)
        ((1 - t) ^ (-β - 1)) := by
      have hrhs : (1 - t) ^ (-β) * (1 - t)⁻¹ = (1 - t) ^ (-β - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add h1t_pos]; ring_nf
      rw [hrhs] at hprod
      refine hprod.congr_fun fun n ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have htp : t ^ n = t ^ j * t ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hjn]
      rw [htp]; ring
    refine (hprod'.sub hA).congr_fun fun n ↦ ?_
    rw [hIcc_eq n, Finset.sum_range_succ, add_mul, add_sub_cancel_right]
  have hint := intervalIntegral_hasSum_real_pow hr0
    (fun n ↦ Finset.sum_nonneg fun k _ ↦ (betaWeight_pos β hβ0 (n - k)).le)
    (hinner r (by rw [abs_of_pos hr0]; exact hr1)).summable
    (fun t ht ↦ hinner t (by rw [abs_of_pos ht.1]; exact ht.2.trans_lt hr1))
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  let H : ℝ → ℝ := fun t ↦ ((1 - t) ^ (-β)) / β + ((1 - t) ^ (1 - β)) / (1 - β)
  have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt H ((1 - t) ^ (-β - 1) - (1 - t) ^ (-β)) t := by
    intro t ht
    rw [Set.uIcc_of_le hr0.le] at ht
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hr1)).ne'
    have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (-β))
        ((-β) * (1 - t) ^ (-β - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := -β) (Or.inl h1t)).comp t hd_sub
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (1 - β))
        ((1 - β) * (1 - t) ^ ((1 - β) - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl h1t)).comp t hd_sub
    refine ((hd1.div_const β).add (hd2.div_const (1 - β))).congr_deriv ?_
    rw [show (1 - β) - 1 = -β by ring]; field_simp [hβ0.ne', h1β]; ring
  have hH_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-β - 1) - (1 - t) ^ (-β))
      MeasureTheory.volume 0 r := by
    refine ContinuousOn.intervalIntegrable_of_Icc hr0.le (ContinuousOn.sub ?_ ?_)
    · exact (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn.rpow_const
        (s := Set.Icc (0 : ℝ) r) fun t ht ↦ Or.inl (sub_pos.mpr (ht.2.trans_lt hr1)).ne'
    · exact (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn.rpow_const
        (s := Set.Icc (0 : ℝ) r) fun t ht ↦ Or.inl (sub_pos.mpr (ht.2.trans_lt hr1)).ne'
  have hrhs : (∫ t in (0 : ℝ)..r, ((1 - t) ^ (-β - 1) - (1 - t) ^ (-β))) / r =
      (((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β)) / r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH_int]
    simp only [H, sub_zero, Real.one_rpow]
    field_simp [hr0.ne', hβ0.ne', h1β]; ring
  rw [hrhs] at hint
  refine hint.congr_fun fun n ↦ ?_
  ring

/-- Logarithmic power series $\sum_{n=0}^\infty \frac{r^{n+1}}{n+1} = -\ln(1 - r)$ for
$|r| < 1$. -/
theorem hasSum_pow_div_succ {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (r ^ (n + 1)) / (n + 1 : ℝ)) (-Real.log (1 - r)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one hr

/-- Tail logarithmic power series $\sum_{n=0}^\infty \frac{r^{n+2}}{n+2} = -\ln(1 - r) - r$ for
$|r| < 1$. -/
theorem hasSum_pow_div_succ_tail {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (r ^ (n + 2)) / (n + 2 : ℝ)) (-Real.log (1 - r) - r) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (r ^ (n + 1)) / (n + 1 : ℝ)) 1).mpr
    (hasSum_pow_div_succ hr)
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  refine h.congr_fun fun n ↦ ?_
  push_cast; ring_nf

/-- Classical Cesàro weight sum $\sum_{n=0}^\infty \frac{r^n}{n+1} = \frac{-\ln(1-r)}{r}$ for
$0 < r < 1$. -/
theorem hasSum_inv_succ_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * r ^ n) (-Real.log (1 - r) / r) := by
  have h := (hasSum_pow_div_succ (by rw [abs_of_pos hr0]; exact hr1)).div_const r
  refine h.congr_fun fun n ↦ ?_
  rw [pow_succ']; field_simp [hr0.ne']

/-- Classical Cesàro off-diagonal sum:
$$\sum_{n=0}^\infty \left(\frac{1}{n+1} \sum_{k=1}^n 1\right) r^n
  = \frac{1}{1-r} - \frac{-\ln(1-r)}{r}$$
for $0 < r < 1$. -/
theorem hasSum_nat_div_succ_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) * r ^ n)
      (1 / (1 - r) - (-Real.log (1 - r) / r)) := by
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 / (1 - r)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hr0.le hr1
  refine (hgeom.sub (hasSum_inv_succ_mul_pow hr0 hr1)).congr_fun fun n ↦ ?_
  simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]; ring

/-! ### Part 4: Critical Radii and Numerical Enclosure -/

private lemma root_analysis_of_linear {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {g g' denom : ℝ → ℝ} (hg0 : g 0 = 0)
    (hg' : ∀ x < 1, HasDerivAt g (g' x) x)
    (hdenom : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < denom x)
    (hg'_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g' x = denom x * ((1 + γ) - (3 + γ) * x))
    (hbot : Filter.Tendsto g (nhdsWithin 1 (Set.Iio 1)) Filter.atBot) :
    (∃! R ∈ Set.Ioo (0 : ℝ) 1, g R = 0) ∧
      (∀ R ∈ Set.Ioo (0 : ℝ) 1, g R = 0 →
        (∀ x ∈ Set.Ioo 0 R, 0 < g x) ∧
        (∀ x ∈ Set.Icc 0 R, 0 ≤ g x) ∧
        (∀ x ∈ Set.Ioo R 1, g x < 0)) := by
  let x₀ : ℝ := (1 + γ) / (3 + γ)
  have hγ3 : 0 < 3 + γ := by linarith [hγ0]
  have hx₀0 : 0 < x₀ := div_pos (by linarith [hγ0]) hγ3
  have hx₀1 : x₀ < 1 := by
    have h2 : (1 + 1 : ℝ) = 2 := by norm_num
    calc
      (1 + γ) / (3 + γ) < (1 + 1) / (3 + γ) :=
        div_lt_div_of_pos_right (by linarith [hγ1]) hγ3
      _ = 2 / (3 + γ) := by rw [h2]
      _ ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [hγ0])
      _ < 1 := by norm_num
  have hcont_left : ContinuousOn g (Set.Icc 0 x₀) := fun x hx ↦
    (hg' x (hx.2.trans_lt hx₀1)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Icc 0 x₀) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 x₀) hcont_left
      (fun x hx ↦ by
        rw [interior_Icc] at hx; rcases hx with ⟨_, hxx₀⟩
        exact (hg' x (by linarith)).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; rcases hx with ⟨hx0, hxx₀⟩
        have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, by linarith⟩
        rw [hg'_eq x hx1]
        have hlin : 0 < (1 + γ) - (3 + γ) * x := by
          have : x < (1 + γ) / (3 + γ) := hxx₀
          rw [lt_div_iff₀ hγ3] at this; linarith
        exact mul_pos (hdenom x hx1) hlin)
  have hcont_right : ContinuousOn g (Set.Ico x₀ 1) := fun x hx ↦
    (hg' x hx.2).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn g (Set.Ico x₀ 1) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico x₀ 1) hcont_right
      (fun x hx ↦ by
        rw [interior_Ico] at hx; rcases hx with ⟨_, hx1⟩; exact (hg' x hx1).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Ico] at hx; rcases hx with ⟨hx₀x, hx1⟩
        have hx1' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀0.trans hx₀x, hx1⟩
        rw [hg'_eq x hx1']
        have hlin : (1 + γ) - (3 + γ) * x < 0 := by
          have : (1 + γ) / (3 + γ) < x := hx₀x
          rw [div_lt_iff₀ hγ3] at this; linarith
        exact mul_neg_of_pos_of_neg (hdenom x hx1') hlin)
  have hpos_left : ∀ x ∈ Set.Ioc 0 x₀, 0 < g x := fun x hx ↦ by
    rw [← hg0]; exact hmono (Set.left_mem_Icc.mpr hx₀0.le) ⟨hx.1.le, hx.2⟩ hx.1
  have hsign : ∀ R ∈ Set.Ioo (0 : ℝ) 1, g R = 0 →
      (∀ x ∈ Set.Ioo 0 R, 0 < g x) ∧ (∀ x ∈ Set.Icc 0 R, 0 ≤ g x) ∧
      (∀ x ∈ Set.Ioo R 1, g x < 0) := by
    intro R hR hRg
    have hx₀R : x₀ < R := by
      by_contra hle; push Not at hle; exact (hpos_left R ⟨hR.1, hle⟩).ne' hRg
    have hlt : ∀ x ∈ Set.Ioo 0 R, 0 < g x := fun x hx ↦ by
      rcases le_or_gt x x₀ with hxx₀ | hx₀x
      · exact hpos_left x ⟨hx.1, hxx₀⟩
      · rw [← hRg]; exact hanti ⟨hx₀x.le, hx.2.trans hR.2⟩ ⟨hx₀R.le, hR.2⟩ hx.2
    refine ⟨hlt, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases eq_or_lt_of_le hx.1 with rfl | hx0
      · exact hg0.symm.le
      · rcases eq_or_lt_of_le hx.2 with rfl | hxR
        · exact hRg.symm.le
        · exact (hlt x ⟨hx0, hxR⟩).le
    · rw [← hRg]; exact hanti ⟨hx₀R.le, hR.2⟩ ⟨(hx₀R.trans hx.1).le, hx.2⟩ hx.1
  refine ⟨?_, hsign⟩
  obtain ⟨x₁, hx₁_neg, hx₁_mem⟩ :=
    ((hbot.eventually (Filter.eventually_lt_atBot 0)).and (Ioo_mem_nhdsLT hx₀1)).exists
  obtain ⟨R, hR_mem, hRg⟩ := intermediate_value_Icc' hx₁_mem.1.le
    (hcont_right.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hx₁_mem.2⟩)
    ⟨hx₁_neg.le, (hpos_left x₀ ⟨hx₀0, le_rfl⟩).le⟩
  have hR_Ioo : R ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀0.trans_le hR_mem.1, hR_mem.2.trans_lt hx₁_mem.2⟩
  refine ⟨R, ⟨hR_Ioo, hRg⟩, fun y ⟨hy_Ioo, hyg⟩ ↦ ?_⟩
  rcases lt_trichotomy y R with hyR | rfl | hRy
  · exact absurd hyg ((hsign R hR_Ioo hRg).1 y ⟨hy_Ioo.1, hyR⟩).ne'
  · rfl
  · exact absurd hyg ((hsign R hR_Ioo hRg).2.2 y ⟨hRy, hy_Ioo.2⟩).ne

/-- Characteristic equation `betaCesaroEq γ β x = 0` defining the $\beta$-Cesàro Bohr radius on
$\Omega_\gamma$. -/
@[expose] def betaCesaroEq (γ β x : ℝ) : ℝ :=
  (3 + γ) * ((1 - (1 - x) ^ (1 - β)) / (1 - β)) - 2 * (((1 - x) ^ (-β) - 1) / β)

/-- Definitional formula for `betaCesaroEq`. -/
theorem betaCesaroEq_def (γ β x : ℝ) : betaCesaroEq γ β x =
    (3 + γ) * ((1 - (1 - x) ^ (1 - β)) / (1 - β)) - 2 * (((1 - x) ^ (-β) - 1) / β) := rfl

private lemma hasDerivAt_betaCesaroEq (γ β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    {x : ℝ} (hx : x < 1) :
    HasDerivAt (betaCesaroEq γ β) ((1 - x) ^ (-β - 1) * ((1 + γ) - (3 + γ) * x)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (1 - β))
      ((1 - β) * (1 - x) ^ ((1 - β) - 1) * (-1)) x :=
    (Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl h1x.ne')).comp x hd_sub
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-β))
      ((-β) * (1 - x) ^ (-β - 1) * (-1)) x :=
    (Real.hasDerivAt_rpow_const (p := -β) (Or.inl h1x.ne')).comp x hd_sub
  have hterm1 : HasDerivAt (fun t : ℝ ↦ (3 + γ) * ((1 - (1 - t) ^ (1 - β)) / (1 - β)))
      ((3 + γ) * (1 - x) ^ (-β)) x := by
    refine (((hd1.const_sub 1).div_const (1 - β)).const_mul (3 + γ)).congr_deriv ?_
    rw [show (1 - β) - 1 = -β by ring]; field_simp [h1β]
  have hterm2 : HasDerivAt (fun t : ℝ ↦ 2 * (((1 - t) ^ (-β) - 1) / β))
      (2 * (1 - x) ^ (-β - 1)) x := by
    refine (((hd2.sub_const 1).div_const β).const_mul 2).congr_deriv ?_; field_simp [hβ0.ne']
  refine (hterm1.sub hterm2).congr_deriv ?_
  have hpow : (1 - x) ^ (-β) = (1 - x) ^ (-β - 1) * (1 - x) := by
    rw [← Real.rpow_add_one h1x.ne']; congr 1; ring
  rw [hpow]; ring

private lemma tendsto_betaCesaroEq_atBot (γ β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    Filter.Tendsto (betaCesaroEq γ β) (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
  have hu_tend : Filter.Tendsto (fun x : ℝ ↦ 1 - x) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr hx
  have hrpow_top : Filter.Tendsto (fun u : ℝ ↦ u ^ (-β)) (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop := by
    refine ((tendsto_rpow_atTop hβ0).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Function.comp_apply, Real.inv_rpow (le_of_lt hu), Real.rpow_neg (le_of_lt hu)]
  rcases lt_or_gt_of_ne hβ1 with hβ_lt | hβ_gt
  · have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ_lt
    have hu_zero : Filter.Tendsto (fun u : ℝ ↦ u ^ (1 - β)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      have hcont : ContinuousWithinAt (fun u : ℝ ↦ u ^ (1 - β)) (Set.Ioi 0) 0 :=
        (Real.continuousAt_rpow_const (0 : ℝ) (1 - β) (Or.inr h1β_pos.le)).continuousWithinAt
      simpa [Real.zero_rpow h1β_pos.ne'] using hcont.tendsto
    have hpart1 : Filter.Tendsto (fun u : ℝ ↦ (3 + γ) * ((1 - u ^ (1 - β)) / (1 - β)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 + γ) * ((1 - 0) / (1 - β)))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub hu_zero).div_const _)
    have hpart2 : Filter.Tendsto (fun u : ℝ ↦ -(2 * ((u ^ (-β) - 1) / β)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
      tendsto_neg_atTop_atBot.comp
        (((hrpow_top.atTop_add tendsto_const_nhds).atTop_div_const hβ0).const_mul_atTop
          (by norm_num))
    exact (by simpa [sub_eq_add_neg] using hpart1.add_atBot hpart2 :
      Filter.Tendsto (fun u : ℝ ↦
        (3 + γ) * ((1 - u ^ (1 - β)) / (1 - β)) - 2 * ((u ^ (-β) - 1) / β))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot).comp hu_tend
  · have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ_gt
    have hg_eq : ∀ u : ℝ, 0 < u →
        (3 + γ) * ((1 - u ^ (1 - β)) / (1 - β)) - 2 * ((u ^ (-β) - 1) / β) =
        u ^ (-β) * (((3 + γ) / (β - 1)) * u - 2 / β) + (2 / β - (3 + γ) / (β - 1)) := by
      intro u hu
      rw [show u ^ (1 - β) = u ^ (-β) * u by rw [← Real.rpow_add_one hu.ne']; congr 1; ring]
      field_simp [hβ0.ne', hβ1_pos.ne']; ring
    have hcoeff : Filter.Tendsto (fun u : ℝ ↦ ((3 + γ) / (β - 1)) * u - 2 / β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 / β)) := by
      have hval : ((3 + γ) / (β - 1)) * (0 : ℝ) - 2 / β = -2 / β := by ring
      have hneg : -(2 / β) = -2 / β := by ring
      simpa [hval, hneg] using ((by fun_prop :
        Continuous fun u : ℝ ↦ ((3 + γ) / (β - 1)) * u - 2 / β).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hmul_bot := hrpow_top.atTop_mul_neg (div_neg_of_neg_of_pos (by norm_num) hβ0) hcoeff
    have hg_bot : Filter.Tendsto (fun u : ℝ ↦
        (3 + γ) * ((1 - u ^ (1 - β)) / (1 - β)) - 2 * ((u ^ (-β) - 1) / β))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
      refine (hmul_bot.atBot_add
        (tendsto_const_nhds (x := 2 / β - (3 + γ) / (β - 1)))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu; exact (hg_eq u hu).symm
    exact hg_bot.comp hu_tend

private lemma betaCesaroEq_root_props {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    (∃! R ∈ Set.Ioo (0 : ℝ) 1, betaCesaroEq γ β R = 0) ∧
      (∀ R ∈ Set.Ioo (0 : ℝ) 1, betaCesaroEq γ β R = 0 →
        (∀ x ∈ Set.Ioo 0 R, 0 < betaCesaroEq γ β x) ∧
        (∀ x ∈ Set.Icc 0 R, 0 ≤ betaCesaroEq γ β x) ∧
        (∀ x ∈ Set.Ioo R 1, betaCesaroEq γ β x < 0)) :=
  root_analysis_of_linear hγ0 hγ1 (by simp [betaCesaroEq])
    (fun x hx ↦ hasDerivAt_betaCesaroEq γ β hβ0 hβ1 hx)
    (fun x hx ↦ Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
    (fun _ _ ↦ rfl) (tendsto_betaCesaroEq_atBot γ β hβ0 hβ1)

/-- Existence and uniqueness of the $\beta$-Cesàro Bohr radius in `(0, 1)` for `0 ≤ γ < 1`,
`0 < β`, `β ≠ 1`. -/
theorem existsUnique_betaCesaroRadius {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≠ 1) : ∃! x ∈ Set.Ioo (0 : ℝ) 1, betaCesaroEq γ β x = 0 :=
  (betaCesaroEq_root_props hγ0 hγ1 hβ0 hβ1).1

/-- The critical Bohr radius `betaCesaroRadius γ β ∈ (0, 1)` for the $\beta$-Cesàro operator on
$\Omega_\gamma$ ($0 \le \gamma < 1$, $0 < \beta \neq 1$), defaulted to `0` outside its domain. -/
def betaCesaroRadius (γ β : ℝ) : ℝ :=
  if h : 0 ≤ γ ∧ γ < 1 ∧ 0 < β ∧ β ≠ 1 then
    (existsUnique_betaCesaroRadius h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

/-- `betaCesaroRadius γ β` lies in `Set.Ioo 0 1` for `0 ≤ γ < 1`, `0 < β`, `β ≠ 1`. -/
theorem betaCesaroRadius_mem_Ioo {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≠ 1) : betaCesaroRadius γ β ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaCesaroRadius, dite_eq_left (⟨hγ0, hγ1, hβ0, hβ1⟩ : 0 ≤ γ ∧ γ < 1 ∧ 0 < β ∧ β ≠ 1)]
  exact (existsUnique_betaCesaroRadius hγ0 hγ1 hβ0 hβ1).exists.choose_spec.1

/-- `betaCesaroRadius γ β` solves `betaCesaroEq γ β x = 0`. -/
theorem betaCesaroEq_betaCesaroRadius {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≠ 1) : betaCesaroEq γ β (betaCesaroRadius γ β) = 0 := by
  rw [betaCesaroRadius, dite_eq_left (⟨hγ0, hγ1, hβ0, hβ1⟩ : 0 ≤ γ ∧ γ < 1 ∧ 0 < β ∧ β ≠ 1)]
  exact (existsUnique_betaCesaroRadius hγ0 hγ1 hβ0 hβ1).exists.choose_spec.2

/-- Strict positivity `0 < betaCesaroEq γ β x` for `0 < x < betaCesaroRadius γ β`. -/
theorem betaCesaroEq_pos_of_lt {γ β x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≠ 1) (hx0 : 0 < x) (hxR : x < betaCesaroRadius γ β) :
    0 < betaCesaroEq γ β x :=
  ((betaCesaroEq_root_props hγ0 hγ1 hβ0 hβ1).2 _ (betaCesaroRadius_mem_Ioo hγ0 hγ1 hβ0 hβ1)
    (betaCesaroEq_betaCesaroRadius hγ0 hγ1 hβ0 hβ1)).1 x ⟨hx0, hxR⟩

/-- Nonnegativity `0 ≤ betaCesaroEq γ β x` for `0 ≤ x ≤ betaCesaroRadius γ β`. -/
theorem betaCesaroEq_nonneg_of_le {γ β x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≠ 1) (hx0 : 0 ≤ x) (hxR : x ≤ betaCesaroRadius γ β) :
    0 ≤ betaCesaroEq γ β x :=
  ((betaCesaroEq_root_props hγ0 hγ1 hβ0 hβ1).2 _ (betaCesaroRadius_mem_Ioo hγ0 hγ1 hβ0 hβ1)
    (betaCesaroEq_betaCesaroRadius hγ0 hγ1 hβ0 hβ1)).2.1 x ⟨hx0, hxR⟩

/-- Strict negativity `betaCesaroEq γ β x < 0` for `betaCesaroRadius γ β < x < 1`. -/
theorem betaCesaroEq_neg_of_gt {γ β x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≠ 1) (hxR : betaCesaroRadius γ β < x) (hx1 : x < 1) :
    betaCesaroEq γ β x < 0 :=
  ((betaCesaroEq_root_props hγ0 hγ1 hβ0 hβ1).2 _ (betaCesaroRadius_mem_Ioo hγ0 hγ1 hβ0 hβ1)
    (betaCesaroEq_betaCesaroRadius hγ0 hγ1 hβ0 hβ1)).2.2 x ⟨hxR, hx1⟩

/-- Characteristic equation `cesaroEq γ x = 0` defining the classical Cesàro Bohr radius on
$\Omega_\gamma$. -/
@[expose] def cesaroEq (γ x : ℝ) : ℝ :=
  (3 + γ) * (-Real.log (1 - x)) - 2 * x / (1 - x)

/-- Definitional formula for `cesaroEq`. -/
theorem cesaroEq_def (γ x : ℝ) :
    cesaroEq γ x = (3 + γ) * (-Real.log (1 - x)) - 2 * x / (1 - x) := rfl

private lemma hasDerivAt_cesaroEq (γ : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (cesaroEq γ) (((1 + γ) - (3 + γ) * x) / (1 - x) ^ 2) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 / (1 - x)) x := by
    refine (hd_sub.log h1x).neg.congr_deriv ?_; ring
  have hd_rat : HasDerivAt (fun t : ℝ ↦ 2 * t / (1 - t))
      ((2 * (1 - x) - 2 * x * (-1)) / (1 - x) ^ 2) x := by
    refine (((hasDerivAt_id x).const_mul 2).div hd_sub h1x).congr_deriv ?_
    simp only [id_eq]; ring
  refine ((hd_log.const_mul (3 + γ)).sub hd_rat).congr_deriv ?_
  field_simp [h1x]; ring

private lemma tendsto_cesaroEq_atBot (γ : ℝ) :
    Filter.Tendsto (cesaroEq γ) (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
  have hy_tend : Filter.Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (nhdsWithin 1 (Set.Iio 1))
      Filter.atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr hx
  have hlog_div : Filter.Tendsto (fun y : ℝ ↦ Real.log y / y) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcoeff : Filter.Tendsto (fun y : ℝ ↦ (3 + γ) * (Real.log y / y) - 2)
      Filter.atTop (nhds (-2)) := by
    simpa using (tendsto_const_nhds.mul hlog_div).sub tendsto_const_nhds
  have hfull : Filter.Tendsto (fun y : ℝ ↦ y * ((3 + γ) * (Real.log y / y) - 2) + 2)
      Filter.atTop Filter.atBot :=
    (Filter.tendsto_id.atTop_mul_neg (by norm_num) hcoeff).atBot_add tendsto_const_nhds
  refine (hfull.comp hy_tend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  rw [Function.comp_apply, Real.log_inv, cesaroEq]
  field_simp [h1x]; ring

private lemma cesaroEq_root_props {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∃! R ∈ Set.Ioo (0 : ℝ) 1, cesaroEq γ R = 0) ∧
      (∀ R ∈ Set.Ioo (0 : ℝ) 1, cesaroEq γ R = 0 →
        (∀ x ∈ Set.Ioo 0 R, 0 < cesaroEq γ x) ∧
        (∀ x ∈ Set.Icc 0 R, 0 ≤ cesaroEq γ x) ∧
        (∀ x ∈ Set.Ioo R 1, cesaroEq γ x < 0)) :=
  root_analysis_of_linear hγ0 hγ1 (by simp [cesaroEq])
    (fun x hx ↦ hasDerivAt_cesaroEq γ hx)
    (fun x hx ↦ inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hx.2)))
    (fun _ _ ↦ by ring) (tendsto_cesaroEq_atBot γ)

/-- Existence and uniqueness of the classical Cesàro Bohr radius in `(0, 1)` for `0 ≤ γ < 1`. -/
theorem existsUnique_cesaroRadius {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1, cesaroEq γ x = 0 :=
  (cesaroEq_root_props hγ0 hγ1).1

/-- The critical Bohr radius `cesaroRadius γ ∈ (0, 1)` for the classical Cesàro operator on
$\Omega_\gamma$ ($0 \le \gamma < 1$), defaulted to `0` outside its domain. -/
def cesaroRadius (γ : ℝ) : ℝ :=
  if h : 0 ≤ γ ∧ γ < 1 then (existsUnique_cesaroRadius h.1 h.2).exists.choose else 0

/-- `cesaroRadius γ` lies in `Set.Ioo 0 1` for `0 ≤ γ < 1`. -/
theorem cesaroRadius_mem_Ioo {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    cesaroRadius γ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [cesaroRadius, dite_eq_left (⟨hγ0, hγ1⟩ : 0 ≤ γ ∧ γ < 1)]
  exact (existsUnique_cesaroRadius hγ0 hγ1).exists.choose_spec.1

/-- `cesaroRadius γ` solves `cesaroEq γ x = 0`. -/
theorem cesaroEq_cesaroRadius {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    cesaroEq γ (cesaroRadius γ) = 0 := by
  rw [cesaroRadius, dite_eq_left (⟨hγ0, hγ1⟩ : 0 ≤ γ ∧ γ < 1)]
  exact (existsUnique_cesaroRadius hγ0 hγ1).exists.choose_spec.2

/-- Strict positivity `0 < cesaroEq γ x` for `0 < x < cesaroRadius γ`. -/
theorem cesaroEq_pos_of_lt {γ x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hx0 : 0 < x) (hxR : x < cesaroRadius γ) : 0 < cesaroEq γ x :=
  ((cesaroEq_root_props hγ0 hγ1).2 _ (cesaroRadius_mem_Ioo hγ0 hγ1)
    (cesaroEq_cesaroRadius hγ0 hγ1)).1 x ⟨hx0, hxR⟩

/-- Nonnegativity `0 ≤ cesaroEq γ x` for `0 ≤ x ≤ cesaroRadius γ`. -/
theorem cesaroEq_nonneg_of_le {γ x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hx0 : 0 ≤ x) (hxR : x ≤ cesaroRadius γ) : 0 ≤ cesaroEq γ x :=
  ((cesaroEq_root_props hγ0 hγ1).2 _ (cesaroRadius_mem_Ioo hγ0 hγ1)
    (cesaroEq_cesaroRadius hγ0 hγ1)).2.1 x ⟨hx0, hxR⟩

/-- Strict negativity `cesaroEq γ x < 0` for `cesaroRadius γ < x < 1`. -/
theorem cesaroEq_neg_of_gt {γ x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hxR : cesaroRadius γ < x) (hx1 : x < 1) : cesaroEq γ x < 0 :=
  ((cesaroEq_root_props hγ0 hγ1).2 _ (cesaroRadius_mem_Ioo hγ0 hγ1)
    (cesaroEq_cesaroRadius hγ0 hγ1)).2.2 x ⟨hxR, hx1⟩

private lemma tendsto_betaCesaroEq_nhdsWithin_one (γ : ℝ) {x : ℝ} (hx1 : x < 1) :
    Filter.Tendsto (fun β : ℝ ↦ betaCesaroEq γ β x) (nhdsWithin 1 {1}ᶜ)
      (nhds (cesaroEq γ x)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  let c : ℝ := Real.log (1 - x)
  let φ : ℝ → ℝ := fun β ↦ Real.exp (c * (1 - β))
  have hφ_deriv : HasDerivAt φ (-c) 1 := by
    have hd : HasDerivAt (fun β : ℝ ↦ c * (1 - β)) (-c) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul c
    simpa [φ] using hd.exp
  have hslope : Filter.Tendsto (fun β : ℝ ↦ (1 - (1 - x) ^ (1 - β)) / (1 - β))
      (nhdsWithin 1 {1}ᶜ) (nhds (-c)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
    have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
    rw [slope_def_field, Real.rpow_def_of_pos h1x]
    simp only [φ, sub_self, mul_zero, Real.exp_zero]
    dsimp only [c]; field_simp [hβ1, h1β]; ring
  have hcont2 : ContinuousAt (fun β : ℝ ↦ ((1 - x) ^ (-β) - 1) / β) 1 :=
    (((continuousAt_const (y := 1 - x)).rpow continuousAt_neg (Or.inl h1x.ne')).sub
      continuousAt_const).div continuousAt_id one_ne_zero
  have htend2 : Filter.Tendsto (fun β : ℝ ↦ ((1 - x) ^ (-β) - 1) / β)
      (nhdsWithin 1 {1}ᶜ) (nhds (x / (1 - x))) := by
    have hval : ((1 - x) ^ (-(1 : ℝ)) - 1) / 1 = x / (1 - x) := by
      rw [Real.rpow_neg_one]; field_simp [h1x.ne']; ring
    simpa [hval] using hcont2.continuousWithinAt.tendsto
  have hcomb := ((tendsto_const_nhds (x := 3 + γ)).mul hslope).sub
    ((tendsto_const_nhds (x := 2)).mul htend2)
  have hfun : (fun β : ℝ ↦ (3 + γ) * ((1 - (1 - x) ^ (1 - β)) / (1 - β)) -
      2 * (((1 - x) ^ (-β) - 1) / β)) = fun β : ℝ ↦ betaCesaroEq γ β x := rfl
  have hlim_eq : (3 + γ) * (-c) - 2 * (x / (1 - x)) = cesaroEq γ x := by
    simp only [cesaroEq, c]; ring
  rwa [hfun, hlim_eq] at hcomb

/-- Convergence of the $\beta$-Cesàro Bohr radius to the classical Cesàro Bohr radius as
$\beta \to 1$ ($\beta \neq 1$). -/
theorem tendsto_betaCesaroRadius_nhdsWithin_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Filter.Tendsto (fun β : ℝ ↦ betaCesaroRadius γ β) (nhdsWithin 1 {1}ᶜ)
      (nhds (cesaroRadius γ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R : ℝ := cesaroRadius γ
  have hR : R ∈ Set.Ioo (0 : ℝ) 1 := cesaroRadius_mem_Ioo hγ0 hγ1
  obtain ⟨a, ha_left, haR⟩ := exists_between (max_lt hR.1 (sub_lt_self R hε))
  obtain ⟨b, hRb, hb_right⟩ := exists_between (lt_min hR.2 (lt_add_of_pos_right R hε))
  have ha0 : 0 < a := (le_max_left _ _).trans_lt ha_left
  have ha1 : a < 1 := haR.trans hR.2
  have hb0 : 0 ≤ b := ha0.le.trans (haR.le.trans hRb.le)
  have hb1 : b < 1 := hb_right.trans_le (min_le_left _ _)
  have hev_a : ∀ᶠ β in nhdsWithin 1 {1}ᶜ, 0 < betaCesaroEq γ β a :=
    (tendsto_betaCesaroEq_nhdsWithin_one γ ha1).eventually
      (eventually_gt_nhds (cesaroEq_pos_of_lt hγ0 hγ1 ha0 haR))
  have hev_b : ∀ᶠ β in nhdsWithin 1 {1}ᶜ, betaCesaroEq γ β b < 0 :=
    (tendsto_betaCesaroEq_nhdsWithin_one γ hb1).eventually
      (eventually_lt_nhds (cesaroEq_neg_of_gt hγ0 hγ1 hRb hb1))
  have hev_pos : ∀ᶠ β : ℝ in nhdsWithin 1 {1}ᶜ, 0 < β :=
    nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)
  have hev_ne : ∀ᶠ β : ℝ in nhdsWithin 1 {1}ᶜ, β ≠ 1 := self_mem_nhdsWithin
  filter_upwards [hev_a, hev_b, hev_pos, hev_ne] with β hβa hβb hβ0 hβ1
  have ha_lt : a < betaCesaroRadius γ β := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 : betaCesaroEq γ β (betaCesaroRadius γ β) = 0 :=
        betaCesaroEq_betaCesaroRadius hγ0 hγ1 hβ0 hβ1
      rw [heq] at h0; linarith
    · exact (betaCesaroEq_neg_of_gt hγ0 hγ1 hβ0 hβ1 hlt ha1).not_gt hβa
  have hb_gt : betaCesaroRadius γ β < b := by
    by_contra hle; push Not at hle
    exact (betaCesaroEq_nonneg_of_le hγ0 hγ1 hβ0 hβ1 hb0 hle).not_gt hβb
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith [hb_right.trans_le (min_le_right _ _)],
    by linarith [(le_max_right _ _).trans_lt ha_left]⟩

/-- Characteristic equation `volterraEq γ x = 0` defining the Volterra Bohr radius on
$\Omega_\gamma$. -/
@[expose] def volterraEq (γ x : ℝ) : ℝ := (3 + γ) * x + 2 * Real.log (1 - x)

/-- Definitional formula for `volterraEq`. -/
theorem volterraEq_def (γ x : ℝ) : volterraEq γ x = (3 + γ) * x + 2 * Real.log (1 - x) := rfl

private lemma hasDerivAt_volterraEq (γ : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (volterraEq γ) (((1 + γ) - (3 + γ) * x) / (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  refine (((hasDerivAt_id x).const_mul (3 + γ)).add ((hd_sub.log h1x).const_mul 2)).congr_deriv ?_
  field_simp [h1x]; ring

private lemma tendsto_volterraEq_atBot (γ : ℝ) :
    Filter.Tendsto (volterraEq γ) (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
  have hu_tend : Filter.Tendsto (fun x : ℝ ↦ 1 - x) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr hx
  have hpart1 : Filter.Tendsto (fun x : ℝ ↦ (3 + γ) * x) (nhdsWithin 1 (Set.Iio 1))
      (nhds (3 + γ)) := by
    simpa using ((by fun_prop : Continuous fun x : ℝ ↦ (3 + γ) * x).tendsto 1).mono_left
        nhdsWithin_le_nhds
  exact hpart1.add_atBot ((Real.tendsto_log_nhdsGT_zero.comp hu_tend).const_mul_atBot (by norm_num))

private lemma volterraEq_root_props {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∃! R ∈ Set.Ioo (0 : ℝ) 1, volterraEq γ R = 0) ∧
      (∀ R ∈ Set.Ioo (0 : ℝ) 1, volterraEq γ R = 0 →
        (∀ x ∈ Set.Ioo 0 R, 0 < volterraEq γ x) ∧
        (∀ x ∈ Set.Icc 0 R, 0 ≤ volterraEq γ x) ∧
        (∀ x ∈ Set.Ioo R 1, volterraEq γ x < 0)) :=
  root_analysis_of_linear hγ0 hγ1 (by simp [volterraEq])
    (fun x hx ↦ hasDerivAt_volterraEq γ hx)
    (fun x hx ↦ inv_pos.mpr (sub_pos.mpr hx.2))
    (fun _ _ ↦ by ring) (tendsto_volterraEq_atBot γ)

/-- Existence and uniqueness of the Volterra Bohr radius in `(0, 1)` for `0 ≤ γ < 1`. -/
theorem existsUnique_volterraRadius {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1, volterraEq γ x = 0 :=
  (volterraEq_root_props hγ0 hγ1).1

/-- The critical Bohr radius `volterraRadius γ ∈ (0, 1)` for the Volterra operator on
$\Omega_\gamma$ ($0 \le \gamma < 1$), defaulted to `0` outside its domain. -/
def volterraRadius (γ : ℝ) : ℝ :=
  if h : 0 ≤ γ ∧ γ < 1 then (existsUnique_volterraRadius h.1 h.2).exists.choose else 0

/-- `volterraRadius γ` lies in `Set.Ioo 0 1` for `0 ≤ γ < 1`. -/
theorem volterraRadius_mem_Ioo {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    volterraRadius γ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [volterraRadius, dite_eq_left (⟨hγ0, hγ1⟩ : 0 ≤ γ ∧ γ < 1)]
  exact (existsUnique_volterraRadius hγ0 hγ1).exists.choose_spec.1

/-- `volterraRadius γ` solves `volterraEq γ x = 0`. -/
theorem volterraEq_volterraRadius {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    volterraEq γ (volterraRadius γ) = 0 := by
  rw [volterraRadius, dite_eq_left (⟨hγ0, hγ1⟩ : 0 ≤ γ ∧ γ < 1)]
  exact (existsUnique_volterraRadius hγ0 hγ1).exists.choose_spec.2

/-- Strict positivity `0 < volterraEq γ x` for `0 < x < volterraRadius γ`. -/
theorem volterraEq_pos_of_lt {γ x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hx0 : 0 < x) (hxR : x < volterraRadius γ) : 0 < volterraEq γ x :=
  ((volterraEq_root_props hγ0 hγ1).2 _ (volterraRadius_mem_Ioo hγ0 hγ1)
    (volterraEq_volterraRadius hγ0 hγ1)).1 x ⟨hx0, hxR⟩

/-- Nonnegativity `0 ≤ volterraEq γ x` for `0 ≤ x ≤ volterraRadius γ`. -/
theorem volterraEq_nonneg_of_le {γ x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hx0 : 0 ≤ x) (hxR : x ≤ volterraRadius γ) : 0 ≤ volterraEq γ x :=
  ((volterraEq_root_props hγ0 hγ1).2 _ (volterraRadius_mem_Ioo hγ0 hγ1)
    (volterraEq_volterraRadius hγ0 hγ1)).2.1 x ⟨hx0, hxR⟩

/-- Strict negativity `volterraEq γ x < 0` for `volterraRadius γ < x < 1`. -/
theorem volterraEq_neg_of_gt {γ x : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hxR : volterraRadius γ < x) (hx1 : x < 1) : volterraEq γ x < 0 :=
  ((volterraEq_root_props hγ0 hγ1).2 _ (volterraRadius_mem_Ioo hγ0 hγ1)
    (volterraEq_volterraRadius hγ0 hγ1)).2.2 x ⟨hxR, hx1⟩

/-- Lower numerical enclosure `0.5828 < volterraRadius 0` on the unit disk. -/
theorem volterraRadius_zero_gt : (0.5828 : ℝ) < volterraRadius 0 := by
  have hb := Real.exp_bound (x := (0.8742 : ℝ)) (by norm_num) (n := 9) (by norm_num)
  have hlow : (∑ m ∈ Finset.range 9, (0.8742 : ℝ) ^ m / m.factorial) -
      |(0.8742 : ℝ)| ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℝ))) ≤
      Real.exp (0.8742 : ℝ) := sub_le_comm.mp (abs_sub_le_iff.mp hb).2
  have hnum : (1 / 0.4172 : ℝ) <
      (∑ m ∈ Finset.range 9, (0.8742 : ℝ) ^ m / m.factorial) -
      |(0.8742 : ℝ)| ^ 9 * ((9 : ℕ).succ / ((9 : ℕ).factorial * (9 : ℝ))) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlog : -Real.log (1 - (0.5828 : ℝ)) < (0.8742 : ℝ) := by
    rw [← Real.log_inv, show (1 - (0.5828 : ℝ))⁻¹ = 1 / 0.4172 by norm_num,
      Real.log_lt_iff_lt_exp (by norm_num)]
    exact hnum.trans_le hlow
  have hval : 0 < volterraEq 0 (0.5828 : ℝ) := by rw [volterraEq_def]; linarith
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h0 : volterraEq 0 (volterraRadius 0) = 0 := volterraEq_volterraRadius le_rfl zero_lt_one
    rw [heq] at h0; linarith
  · exact (volterraEq_neg_of_gt le_rfl zero_lt_one hlt (by norm_num)).not_gt hval

/-- Upper numerical enclosure `volterraRadius 0 < 0.5829` on the unit disk. -/
theorem volterraRadius_zero_lt : volterraRadius 0 < (0.5829 : ℝ) := by
  have hb := Real.exp_bound' (x := (0.87435 : ℝ)) (by norm_num) (by norm_num) (n := 9) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 9, (0.87435 : ℝ) ^ m / m.factorial) +
      (0.87435 : ℝ) ^ 9 * ((9 : ℕ) + 1) / ((9 : ℕ).factorial * (9 : ℝ)) <
      (1 / 0.4171 : ℝ) := by norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlog : (0.87435 : ℝ) < -Real.log (1 - (0.5829 : ℝ)) := by
    rw [← Real.log_inv, show (1 - (0.5829 : ℝ))⁻¹ = 1 / 0.4171 by norm_num,
      Real.lt_log_iff_exp_lt (by norm_num)]
    exact hb.trans_lt hnum
  have hval : volterraEq 0 (0.5829 : ℝ) < 0 := by rw [volterraEq_def]; linarith
  by_contra hle; push Not at hle
  exact (volterraEq_nonneg_of_le le_rfl zero_lt_one (by norm_num) hle).not_gt hval

end
end Papers.arxiv_2610_05194
end
