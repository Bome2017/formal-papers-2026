module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, Hiroshi Yanagihara, "Bohr phenomenon for certain integral operators and transforms in
   complex Banach spaces", arXiv:2603.16369, https://arxiv.org/abs/2603.16369. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.Analytic.Binomial

/-!
# Polydiscs, Disk Integral Operators, and Binomial-Gamma Identities

Foundational complex-analytic definitions and identities for Vasudevarao Allu, Raju Biswas,
Rajib Mandal, and Hiroshi Yanagihara, *Bohr phenomenon for certain integral operators and
transforms in complex Banach spaces* (`arXiv:2603.16369`, Sections 1 and 2):

1. **Polydiscs and Distinguished Boundaries**: open polydiscs `polydisc`, the open unit
   polydisc `unitPolydisc` and its identification with the $\ell^\infty$ open and closed
   unit balls in `Fin n → ℂ`, and the distinguished boundary `distinguishedBoundary`
   together with its inclusion in `frontier (polydisc n α r)`.
2. **Higher-Order Schwarz–Pick and Wiener Bounds**: combined derivative and Taylor-coefficient
   estimate `norm_iteratedDeriv_div_factorial_le_and_norm_taylorCoeffZero_le`
   for disk Schur functions.
3. **Cesàro, Bernardi, Discrete Fourier, and $\beta$-Cesàro Operators on $\mathbb{D}$**:
   `cesaroDiskOp`, `cesaroDiskMajorant`, `bernardiDiskOp`,
   `bernardiDiskMajorant`, `discreteFourierTransform`, `dftDiskOp`,
   `dftDiskMajorant`, `betaCesaroWeight`, `betaCesaroDiskOp`, and
   `betaCesaroDiskMajorant`, together with their power-series / integral representations,
   majorant summability on `[0, 1)`, and special-value identities.

## Main declarations

- `polydisc`, `unitPolydisc`, `unitPolydisc_eq_ball`,
  `closure_unitPolydisc_eq_closedBall`, `mem_closure_unitPolydisc_iff`,
  `distinguishedBoundary`, `distinguishedBoundary_subset_frontier`.
- `norm_iteratedDeriv_div_factorial_le_and_norm_taylorCoeffZero_le`.
- `cesaroDiskOp`, `cesaroDiskMajorant`, `summable_cesaroDiskMajorant`,
  `cesaroDiskOp_eq_integral`, `norm_cesaroDiskOp_le`.
- `bernardiDiskOp`, `bernardiDiskMajorant`,
  `summable_bernardiDiskMajorant`, `bernardiDiskOp_eq_tsum`.
- `discreteFourierTransform`, `dftDiskOp`,
  `dftDiskOp_eq_tsum_discreteFourierTransform`, `dftDiskMajorant`,
  `summable_dftDiskMajorant`, `norm_dftDiskOp_le_dftDiskMajorant`.
- `betaCesaroWeight`, `betaCesaroWeight_eq_multichoose`,
  `gamma_ratio_eq_sum_betaCesaroWeight`, `betaCesaroDiskOp`,
  `betaCesaroDiskMajorant`, `summable_betaCesaroDiskMajorant`,
  `betaCesaroDiskOp_eq_integral`,
  `tsum_inv_succ_mul_betaCesaroWeight_eq_integral`,
  `tsum_inv_succ_mul_betaCesaroWeight_eq`,
  `tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq_integral`,
  `tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq`,
  `tsum_inv_succ_mul_sum_range_betaCesaroWeight_eq_integral`,
  `tsum_inv_succ_mul_sum_range_betaCesaroWeight_eq`.

## Source correspondence

In `P13_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2603.16369`):

- Section 1, `\label{e14}` and radial logarithmic bound: `cesaroDiskOp`,
  `cesaroDiskMajorant`, `summable_cesaroDiskMajorant`,
  `norm_cesaroDiskOp_le_cesaroDiskMajorant`, `cesaroDiskOp_eq_integral`,
  `norm_cesaroDiskOp_le`.
- Section 1, `\label{e16}`: `bernardiDiskOp`, `bernardiDiskMajorant`,
  `summable_bernardiDiskMajorant`, `bernardiDiskOp_eq_tsum`.
- Section 1, `\label{e15}`: `discreteFourierTransform`, `dftDiskOp`,
  `dftDiskOp_eq_tsum_discreteFourierTransform`, `dftDiskMajorant`,
  `summable_dftDiskMajorant`, `norm_dftDiskOp_le_dftDiskMajorant`.
- Section 1, `\label{ceq3}`:
  `betaCesaroWeight`, `betaCesaroWeight_eq_multichoose`,
  `gamma_ratio_eq_sum_betaCesaroWeight`, `betaCesaroDiskOp`,
  `betaCesaroDiskMajorant`, `summable_betaCesaroDiskMajorant`,
  `norm_betaCesaroDiskOp_le_betaCesaroDiskMajorant`,
  `betaCesaroDiskOp_eq_integral`,
  `tsum_inv_succ_mul_betaCesaroWeight_complex`,
  `tsum_inv_succ_mul_betaCesaroWeight_complex_eq`,
  `tsum_inv_succ_mul_betaCesaroWeight_eq_integral`,
  `tsum_inv_succ_mul_betaCesaroWeight_eq`,
  `tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_complex`,
  `tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_complex_eq`,
  `tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq_integral`,
  `tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq`,
  `tsum_inv_succ_mul_sum_range_betaCesaroWeight_complex`,
  `tsum_inv_succ_mul_sum_range_betaCesaroWeight_complex_eq`,
  `tsum_inv_succ_mul_sum_range_betaCesaroWeight_eq_integral`,
  `tsum_inv_succ_mul_sum_range_betaCesaroWeight_eq`,
  `sum_Icc_betaCesaroWeight_sub_one_eq`.
- Section 1, polydiscs and distinguished boundary: `polydisc`, `isOpen_polydisc`,
  `unitPolydisc`, `unitPolydisc_eq_ball`,
  `closure_unitPolydisc_eq_closedBall`, `mem_closure_unitPolydisc_iff`,
  `mem_closure_unitPolydisc_iff_forall`, `distinguishedBoundary`,
  `distinguishedBoundary_subset_closure`, `distinguishedBoundary_subset_frontier`.
- Section 2, `\label{lem}`:
  `norm_iteratedDeriv_div_factorial_le_and_norm_taylorCoeffZero_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_2603_16369

open Complex

/-! ### Polydiscs and distinguished boundaries in `Fin n → ℂ` -/

section Polydisc

/-- The open polydisc $\mathbb{D}^n(\alpha; r) = \{z \in \mathbb{C}^n : \forall j,\,
\|z_j - \alpha_j\| < r_j\}$ with center `α` and poly-radius `r`. -/
def polydisc (n : ℕ) (α : Fin n → ℂ) (r : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ j, ‖z j - α j‖ < r j}

/-- Explicit set-builder formula for `polydisc`. -/
theorem polydisc_def (n : ℕ) (α : Fin n → ℂ) (r : Fin n → ℝ) :
    polydisc n α r = {z | ∀ j, ‖z j - α j‖ < r j} := by rfl

@[simp, grind =]
theorem mem_polydisc_iff {n : ℕ} {α : Fin n → ℂ} {r : Fin n → ℝ} {z : Fin n → ℂ} :
    z ∈ polydisc n α r ↔ ∀ j, ‖z j - α j‖ < r j := Iff.rfl

/-- Every open polydisc `polydisc n α r` is an open subset of `Fin n → ℂ`. -/
theorem isOpen_polydisc (n : ℕ) (α : Fin n → ℂ) (r : Fin n → ℝ) : IsOpen (polydisc n α r) := by
  have heq : polydisc n α r = ⋂ j : Fin n, {z : Fin n → ℂ | ‖z j - α j‖ < r j} := by
    ext z; simp [polydisc_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt (continuous_norm.comp ((continuous_apply j).sub continuous_const)) continuous_const

/-- The open unit polydisc $\mathbb{D}^n = \mathbb{D}^n(0; 1)$ in `Fin n → ℂ`. -/
def unitPolydisc (n : ℕ) : Set (Fin n → ℂ) := polydisc n 0 (fun _ ↦ 1)

/-- Explicit formula for `unitPolydisc` in terms of `polydisc`. -/
theorem unitPolydisc_def (n : ℕ) : unitPolydisc n = polydisc n 0 (fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem mem_unitPolydisc_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ unitPolydisc n ↔ ∀ j, ‖z j‖ < 1 := by
  simp [unitPolydisc_def]

/-- Under the $\ell^\infty$ norm on `Fin n → ℂ`, `unitPolydisc n` coincides with the open
unit ball `Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem unitPolydisc_eq_ball (n : ℕ) : unitPolydisc n = Metric.ball (0 : Fin n → ℂ) 1 := by
  ext z
  rw [mem_unitPolydisc_iff, mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]

/-- The closure of `unitPolydisc n` in `Fin n → ℂ` coincides with the closed unit ball
`Metric.closedBall (0 : Fin n → ℂ) 1`. -/
theorem closure_unitPolydisc_eq_closedBall (n : ℕ) :
    closure (unitPolydisc n) = Metric.closedBall (0 : Fin n → ℂ) 1 := by
  rw [unitPolydisc_eq_ball, closure_ball (0 : Fin n → ℂ) one_ne_zero]

/-- Membership in `closure (unitPolydisc n)` is equivalent to `‖z‖ ≤ 1` in the maximum
norm on `Fin n → ℂ`. -/
theorem mem_closure_unitPolydisc_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ closure (unitPolydisc n) ↔ ‖z‖ ≤ 1 := by
  rw [closure_unitPolydisc_eq_closedBall, mem_closedBall_zero_iff]

/-- Coordinatewise characterization of membership in `closure (unitPolydisc n)`. -/
theorem mem_closure_unitPolydisc_iff_forall {n : ℕ} {z : Fin n → ℂ} :
    z ∈ closure (unitPolydisc n) ↔ ∀ j, ‖z j‖ ≤ 1 := by
  rw [mem_closure_unitPolydisc_iff, pi_norm_le_iff_of_nonneg zero_le_one]

/-- The distinguished boundary $\partial_0 \mathbb{D}^n(\alpha; r) =
\{z \in \mathbb{C}^n : \forall j,\, \|z_j - \alpha_j\| = r_j\}$ of `polydisc n α r`. -/
def distinguishedBoundary (n : ℕ) (α : Fin n → ℂ) (r : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ j, ‖z j - α j‖ = r j}

/-- Explicit set-builder formula for `distinguishedBoundary`. -/
theorem distinguishedBoundary_def (n : ℕ) (α : Fin n → ℂ) (r : Fin n → ℝ) :
    distinguishedBoundary n α r = {z | ∀ j, ‖z j - α j‖ = r j} := by rfl

@[simp, grind =]
theorem mem_distinguishedBoundary_iff {n : ℕ} {α : Fin n → ℂ} {r : Fin n → ℝ} {z : Fin n → ℂ} :
    z ∈ distinguishedBoundary n α r ↔ ∀ j, ‖z j - α j‖ = r j := Iff.rfl

/-- For positive poly-radii `r`, `distinguishedBoundary n α r` lies in the closure of
`polydisc n α r`. -/
theorem distinguishedBoundary_subset_closure {n : ℕ} (α : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) : distinguishedBoundary n α r ⊆ closure (polydisc n α r) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : Fin n → ℝ := fun j ↦ min (r j / 2) (ε / 2)
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ lt_min (half_pos (hr j)) (half_pos hε)
  let w : Fin n → ℂ := fun j ↦ z j - ((δ j / r j : ℝ) : ℂ) * (z j - α j)
  refine ⟨w, ?_, ?_⟩
  · rw [mem_polydisc_iff]
    intro j
    have hrj : 0 < r j := hr j
    have hzj : ‖z j - α j‖ = r j := hz j
    have h1 : w j - α j = ((1 - δ j / r j : ℝ) : ℂ) * (z j - α j) := by
      dsimp [w]; push_cast; ring
    have hnonneg : 0 ≤ 1 - δ j / r j := by
      have hle : δ j ≤ r j / 2 := min_le_left _ _
      have hdiv : δ j / r j ≤ 1 / 2 := by
        rw [div_le_iff₀ hrj]; linarith
      linarith
    rw [h1, norm_mul, norm_real, Real.norm_of_nonneg hnonneg, hzj]
    have hmul : (1 - δ j / r j) * r j = r j - δ j := by field_simp [hrj.ne']
    linarith [hmul, hδ_pos j]
  · rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro j
    have hrj : 0 < r j := hr j
    have hzj : ‖z j - α j‖ = r j := hz j
    have hsub : z j - w j = ((δ j / r j : ℝ) : ℂ) * (z j - α j) := by dsimp [w]; ring
    rw [Pi.sub_apply, hsub, norm_mul, norm_real,
      Real.norm_of_nonneg (div_nonneg (hδ_pos j).le hrj.le), hzj, div_mul_cancel₀ _ hrj.ne']
    exact (min_le_right _ _).trans_lt (half_lt_self hε)

/-- For `1 ≤ n` and positive poly-radii `r`, the distinguished boundary
`distinguishedBoundary n α r` is contained in the topological frontier of
`polydisc n α r`. -/
theorem distinguishedBoundary_subset_frontier {n : ℕ} (hn : 1 ≤ n) (α : Fin n → ℂ) {r : Fin n → ℝ}
    (hr : ∀ j, 0 < r j) : distinguishedBoundary n α r ⊆ frontier (polydisc n α r) := by
  intro z hz
  rw [frontier, Set.mem_sdiff, (isOpen_polydisc n α r).interior_eq]
  refine ⟨distinguishedBoundary_subset_closure α hr hz, fun hmem ↦ ?_⟩
  let j₀ : Fin n := ⟨0, hn⟩
  exact (lt_irrefl (r j₀)) ((hz j₀) ▸ hmem j₀)

end Polydisc

/-! ### Combined higher-order Schwarz–Pick and Wiener coefficient bounds on `Metric.ball 0 1` -/

section DiskSchurLemma

/-- For every disk Schur function `f ∈ Complex.IsDiskSchur`, integer `1 ≤ n`, and point
`z ∈ Metric.ball (0 : ℂ) 1`, both the higher-order Schwarz–Pick derivative bound and Wiener's
Taylor coefficient bound hold simultaneously. -/
theorem norm_iteratedDeriv_div_factorial_le_and_norm_taylorCoeffZero_le
    {f : ℂ → ℂ} (hf : IsDiskSchur f) {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f z‖ / (n.factorial : ℝ) ≤
      (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) ∧
    ‖taylorCoeffZero f n‖ ≤ 1 - ‖taylorCoeffZero f 0‖ ^ 2 :=
  ⟨hf.norm_iteratedDeriv_div_factorial_le hn hz, hf.norm_taylorCoeffZero_le hn⟩

end DiskSchurLemma

/-! ### Private analytic helpers for power-series summability and uniform `[0, 1]` integration -/

private lemma summable_norm_taylorCoeffZero_mul_pow_on_Ico {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) := by
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [hr.1]
  have hrρ : r < ρ := by dsimp [ρ]; linarith [hr.2]
  have hρ_mem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hρ_pos.le]; dsimp [ρ]; linarith [hr.2]
  have hlim : Tendsto (fun n : ℕ ↦ ‖taylorCoeffZero f n * (ρ : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (hasSum_taylorCoeffZero_mul_pow hf hρ_mem).summable.tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  have hgeom : Summable (fun n : ℕ ↦ C * (r / ρ) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr.1 hρ_pos.le)
      ((div_lt_one hρ_pos).mpr hrρ)).mul_left C
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 n))
    (fun n ↦ ?_) hgeom
  have hn_le : ‖taylorCoeffZero f n‖ * ρ ^ n ≤ C := by
    simpa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ_pos.le] using
      mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hρ_pos n)]
  calc ‖taylorCoeffZero f n‖ * r ^ n * ρ ^ n
      = (‖taylorCoeffZero f n‖ * ρ ^ n) * r ^ n := by ring
    _ ≤ C * r ^ n := mul_le_mul_of_nonneg_right hn_le (pow_nonneg hr.1 n)

private lemma summable_cauchy_majorant_on_Ico {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {w : ℕ → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hw : Summable (fun m : ℕ ↦ w m * r ^ m)) :
    Summable (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), w (n - k) * ‖taylorCoeffZero f k‖) * r ^ n) := by
  let a : ℕ → ℝ := fun k ↦ ‖taylorCoeffZero f k‖ * r ^ k
  let b : ℕ → ℝ := fun m ↦ w m * r ^ m
  have ha_norm : Summable (fun k : ℕ ↦ ‖a k‖) := by
    refine (summable_norm_taylorCoeffZero_mul_pow_on_Ico hf hr).congr fun k ↦ ?_
    exact (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 k))).symm
  have hb_norm : Summable (fun m : ℕ ↦ ‖b m‖) := by
    refine hw.congr fun m ↦ ?_
    exact (Real.norm_of_nonneg (mul_nonneg (hw_nonneg m) (pow_nonneg hr.1 m))).symm
  have hcauchy := summable_norm_sum_mul_range_of_summable_norm ha_norm hb_norm
  refine hcauchy.congr fun n ↦ ?_
  have hterm : ∑ k ∈ Finset.range (n + 1), a k * b (n - k) =
      (∑ k ∈ Finset.range (n + 1), w (n - k) * ‖taylorCoeffZero f k‖) * r ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    dsimp [a, b]
    calc ‖taylorCoeffZero f k‖ * r ^ k * (w (n - k) * r ^ (n - k))
        = w (n - k) * ‖taylorCoeffZero f k‖ * (r ^ k * r ^ (n - k)) := by ring
      _ = w (n - k) * ‖taylorCoeffZero f k‖ * r ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hterm, Real.norm_of_nonneg]
  exact mul_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nonneg _) (norm_nonneg _))
    (pow_nonneg hr.1 n)

private lemma hasSum_intervalIntegral_zero_one_mul_pow {c : ℕ → ℂ} {z : ℂ}
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ * ‖z‖ ^ n)) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℂ) * c n * z ^ n)
      (∫ t in (0 : ℝ)..1, ∑' n : ℕ, c n * z ^ n * (t : ℂ) ^ n) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hν : ∀ᵐ t : ℝ ∂ν, t ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hnt : ∀ᵐ t : ℝ ∂ν, ‖(t : ℂ)‖ ≤ 1 := hν.mono fun t ht ↦ by
    rw [norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
  have hpow : ∀ n : ℕ, Integrable (fun t : ℝ ↦ (t : ℂ) ^ n) ν := fun n ↦
    Integrable.mono' (integrable_const (1 : ℝ)) (continuous_ofReal.pow n).aestronglyMeasurable
      (hnt.mono fun t ht ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht)
  have hint : ∀ n : ℕ, Integrable (fun t : ℝ ↦ c n * z ^ n * (t : ℂ) ^ n) ν :=
    fun n ↦ (hpow n).const_mul (c n * z ^ n)
  have hsum_int : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖c n * z ^ n * (t : ℂ) ^ n‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hc.mul_left (ν.real Set.univ))
    refine (integral_mono_ae (hint n).norm (integrable_const (‖c n‖ * ‖z‖ ^ n))
      (hnt.mono fun t ht ↦ ?_)).trans_eq (by simp [integral_const, smul_eq_mul, mul_comm])
    dsimp only
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    exact mul_le_of_le_one_right
      (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) n))
      (pow_le_one₀ (norm_nonneg _) ht)
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (hasSum_integral_of_summable_integral_norm hint hsum_int).congr_fun fun n ↦ ?_
  have hint_pow : ∫ t : ℝ, (t : ℂ) ^ n ∂ν = ((n + 1 : ℝ)⁻¹ : ℂ) := by
    have hreal : ∫ t in (0 : ℝ)..1, t ^ n = (n + 1 : ℝ)⁻¹ := by
      rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcast : (fun t : ℝ ↦ (t : ℂ) ^ n) = fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) := by
      ext t; simp
    rw [hcast, intervalIntegral.integral_ofReal, hreal]
    push_cast; rfl
  rw [integral_const_mul, hint_pow]; ring

private lemma norm_inv_succ_mul_sum_le {n : ℕ} {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (a : ℕ → ℂ)
    (z : ℂ) :
    ‖((n + 1 : ℝ)⁻¹ : ℂ) * (∑ k ∈ Finset.range (n + 1), (w (n - k) : ℂ) * a k) * z ^ n‖ ≤
      (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), w (n - k) * ‖a k‖) * ‖z‖ ^ n := by
  rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      (inv_nonneg.mpr (by positivity)))
    (pow_nonneg (norm_nonneg z) n)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (hw _)]

private lemma integral_zero_one_inv_one_sub_mul_cpow {p : ℝ} (hp : p ≠ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (∫ t in (0 : ℝ)..1, (1 : ℂ) / (1 - (t : ℂ) * z) ^ (p : ℂ)) =
      (1 / z) * ((1 - (1 - z) ^ ((1 - p : ℝ) : ℂ)) / ((1 - p : ℝ) : ℂ)) := by
  have h1p_ne : ((1 - p : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hp.symm)
  let F : ℝ → ℂ := fun t ↦
    -((1 - (t : ℂ) * z) ^ ((1 - p : ℝ) : ℂ)) / (((1 - p : ℝ) : ℂ) * z)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℂ) / (1 - (t : ℂ) * z) ^ (p : ℂ))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hbase : ContinuousOn (fun t : ℝ ↦ 1 - (t : ℂ) * z) (Set.Icc 0 1) :=
      continuousOn_const.sub (continuous_ofReal.continuousOn.mul continuousOn_const)
    have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - (t : ℂ) * z ∈ slitPlane := fun t ht ↦ by
      rw [one_sub_mem_slitPlane_iff]
      apply ball_zero_one_subset_slitPlaneOne
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
    refine continuousOn_const.div (hbase.cpow_const hslit) fun t ht ↦ ?_
    have hne : 1 - (t : ℂ) * z ≠ 0 := slitPlane_ne_zero (hslit t ht)
    exact (cpow_def_of_ne_zero hne (p : ℂ)) ▸ Complex.exp_ne_zero _
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 : ℂ) / (1 - (t : ℂ) * z) ^ (p : ℂ)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htz_lt : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
    have hslit : 1 - (t : ℂ) * z ∈ slitPlane :=
      one_sub_mem_slitPlane_iff.mpr
        (ball_zero_one_subset_slitPlaneOne (mem_ball_zero_iff.mpr htz_lt))
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 - u * z) (-z) (t : ℂ) := by
      simpa using ((hasDerivAt_id' (t : ℂ)).mul_const z).const_sub (1 : ℂ)
    have hcpow :=
      ((hlin.cpow_const hslit (c := ((1 - p : ℝ) : ℂ))).neg.div_const
        (((1 - p : ℝ) : ℂ) * z)).comp_ofReal
    refine hcpow.congr_deriv ?_
    have hexp : ((1 - p : ℝ) : ℂ) - 1 = -(p : ℂ) := by push_cast; ring
    rw [hexp, cpow_neg, one_div]
    field_simp [h1p_ne, hz0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, ofReal_one, one_mul, ofReal_zero, zero_mul, sub_zero, one_cpow]
  field_simp [h1p_ne, hz0]; ring

/-! ### $\beta$-Cesàro weights, binomial multichoose bridge, and Gamma sum identity -/

section BetaCesaroWeights

/-- The $\beta$-Cesàro binomial-Gamma weight $\frac{\Gamma(m + \beta)}{\Gamma(m + 1)\Gamma(\beta)}$
for `β : ℝ` and `m : ℕ`. -/
noncomputable def betaCesaroWeight (β : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma ((m : ℝ) + β) / (Real.Gamma ((m : ℝ) + 1) * Real.Gamma β)

/-- Explicit Gamma-quotient formula for `betaCesaroWeight`. -/
theorem betaCesaroWeight_def (β : ℝ) (m : ℕ) :
    betaCesaroWeight β m =
      Real.Gamma ((m : ℝ) + β) / (Real.Gamma ((m : ℝ) + 1) * Real.Gamma β) := by rfl

private lemma gamma_nat_add_eq_ascPochhammer_mul_gamma {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Real.Gamma ((m : ℝ) + β) = (ascPochhammer ℝ m).eval β * Real.Gamma β := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmβ : (m : ℝ) + β ≠ 0 := by positivity
    have harg : ((m + 1 : ℕ) : ℝ) + β = ((m : ℝ) + β) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_add_one hmβ, ih, ascPochhammer_succ_eval]; ring

/-- For `0 < β`, `betaCesaroWeight β m` coincides with the generalized multichoose
binomial coefficient `Ring.multichoose β m`. -/
theorem betaCesaroWeight_eq_multichoose {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    betaCesaroWeight β m = Ring.multichoose β m := by
  have hγ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer β m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  rw [betaCesaroWeight_def, gamma_nat_add_eq_ascPochhammer_mul_gamma hβ m,
    Real.Gamma_nat_eq_factorial m, ← hm]
  field_simp [hγ, hfac]

/-- Strict positivity of `betaCesaroWeight β m` for `0 < β`. -/
theorem betaCesaroWeight_pos {β : ℝ} (hβ : 0 < β) (m : ℕ) : 0 < betaCesaroWeight β m := by
  rw [betaCesaroWeight_def]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hβ))

/-- Nonnegativity of `betaCesaroWeight β m` for `0 < β`. -/
theorem betaCesaroWeight_nonneg {β : ℝ} (hβ : 0 < β) (m : ℕ) : 0 ≤ betaCesaroWeight β m :=
  (betaCesaroWeight_pos hβ m).le

/-- Value of `betaCesaroWeight β 0` for `0 < β`. -/
theorem betaCesaroWeight_zero_right {β : ℝ} (hβ : 0 < β) : betaCesaroWeight β 0 = 1 := by
  rw [betaCesaroWeight_def, Nat.cast_zero, zero_add, zero_add, Real.Gamma_one, one_mul,
    div_self (Real.Gamma_pos_of_pos hβ).ne']

/-- At parameter `β = 1`, `betaCesaroWeight 1 m = 1` for all `m : ℕ`. -/
theorem betaCesaroWeight_one_left (m : ℕ) : betaCesaroWeight 1 m = 1 := by
  rw [betaCesaroWeight_def, Real.Gamma_one, mul_one,
    div_self (Real.Gamma_pos_of_pos (by positivity)).ne']

/-- Finite-sum Gamma-binomial identity
$\frac{\Gamma(n + \beta + 1)}{\Gamma(n + 1)\Gamma(\beta + 1)} =
\sum_{k=0}^n \frac{\Gamma(n - k + \beta)}{\Gamma(n - k + 1)\Gamma(\beta)}$ for `0 < β` and `n : ℕ`.
-/
theorem gamma_ratio_eq_sum_betaCesaroWeight {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Real.Gamma ((n : ℝ) + β + 1) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 1)) =
      ∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) := by
  induction n with
  | zero =>
    simp [betaCesaroWeight_zero_right hβ, Real.Gamma_one,
      div_self (Real.Gamma_pos_of_pos (by positivity : 0 < β + 1)).ne']
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [← ih]
    have hγβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hγn1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnβ1 : (n : ℝ) + β + 1 ≠ 0 := by positivity
    have hβ0 : β ≠ 0 := hβ.ne'
    have h1 : Real.Gamma (((n + 1 : ℕ) : ℝ) + β + 1) =
        ((n : ℝ) + β + 1) * Real.Gamma ((n : ℝ) + β + 1) := by
      rw [show ((n + 1 : ℕ) : ℝ) + β + 1 = ((n : ℝ) + β + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one hnβ1]
    have h2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1) = ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) := by
      rw [show ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one hn1]
    have h3 : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ0
    have h4 : Real.Gamma (((n + 1 : ℕ) : ℝ) + β) = Real.Gamma ((n : ℝ) + β + 1) := by
      congr 1; push_cast; ring
    rw [betaCesaroWeight_def, h1, h2, h3, h4]
    field_simp [hγβ, hγn1, hn1, hβ0]
    ring

/-- Index-reversal identity $\sum_{k=1}^n w_\beta(k - 1) = \sum_{k=1}^n w_\beta(n - k)$ on
`Finset.Icc 1 n`. -/
theorem sum_Icc_betaCesaroWeight_sub_one_eq (β : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (k - 1) =
      ∑ k ∈ Finset.Icc 1 n, betaCesaroWeight β (n - k) := by
  refine Finset.sum_bij (fun k _ ↦ n + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨n + 1 - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]; omega
    · omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1; omega

private lemma ofReal_multichoose_eq_complex (β : ℝ) (m : ℕ) :
    ((Ring.multichoose β m : ℝ) : ℂ) = Ring.multichoose (β : ℂ) m := by
  have heval : (((ascPochhammer ℝ m).eval β : ℝ) : ℂ) = (ascPochhammer ℂ m).eval (β : ℂ) := by
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; rw [ih]
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hR := Ring.factorial_nsmul_multichoose_eq_ascPochhammer β m
  have hC := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (β : ℂ) m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hR
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hC
  apply mul_left_cancel₀ hfac
  calc (m.factorial : ℂ) * ((Ring.multichoose β m : ℝ) : ℂ)
      = (((m.factorial : ℝ) * Ring.multichoose β m : ℝ) : ℂ) := by push_cast; rfl
    _ = (((ascPochhammer ℝ m).eval β : ℝ) : ℂ) := by rw [hR]
    _ = (ascPochhammer ℂ m).eval (β : ℂ) := heval
    _ = (m.factorial : ℂ) * Ring.multichoose (β : ℂ) m := hC.symm

end BetaCesaroWeights

/-! ### $\beta$-Cesàro operator on `Metric.ball 0 1` and special-value series identities -/

section BetaCesaroOperator

/-- The $\beta$-Cesàro operator
$\mathcal{C}_\beta^f(z) = \sum_{n=0}^\infty \frac{1}{n + 1}
\left(\sum_{k=0}^n \frac{\Gamma(n - k + \beta)}{\Gamma(n - k + 1)\Gamma(\beta)} a_k(f)\right) z^n$
on `ℂ → ℂ`. -/
noncomputable def betaCesaroDiskOp (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) *
    (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f k) * z ^ n

/-- Explicit function-level formula for `betaCesaroDiskOp`. -/
theorem betaCesaroDiskOp_def (β : ℝ) (f : ℂ → ℂ) :
    betaCesaroDiskOp β f = fun z ↦ ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) *
      (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f k) *
        z ^ n := by rfl

@[simp, grind =]
theorem betaCesaroDiskOp_apply (β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    betaCesaroDiskOp β f z = ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) *
      (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f k) *
        z ^ n := by rfl

/-- The radial majorant series
$\sum_{n=0}^\infty \frac{1}{n + 1}
\left(\sum_{k=0}^n \frac{\Gamma(n - k + \beta)}{\Gamma(n - k + 1)\Gamma(\beta)} |a_k(f)|\right)
r^n$ of `betaCesaroDiskOp`. -/
noncomputable def betaCesaroDiskMajorant (β : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ)⁻¹ *
    (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) * r ^ n

/-- Explicit series formula for `betaCesaroDiskMajorant`. -/
theorem betaCesaroDiskMajorant_def (β : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    betaCesaroDiskMajorant β f r = ∑' n : ℕ, (n + 1 : ℝ)⁻¹ *
      (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) * r ^ n :=
  by rfl

/-- Summability of the terms of `betaCesaroDiskMajorant β f r` for `0 < β`, `f`
holomorphic on `Metric.ball (0 : ℂ) 1`, and `r ∈ [0, 1)`. -/
theorem summable_betaCesaroDiskMajorant {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ *
      (∑ k ∈ Finset.range (n + 1),
        betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) * r ^ n) := by
  have hw_sum : Summable (fun m : ℕ ↦ betaCesaroWeight β m * r ^ m) := by
    have hs := (TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one (𝕂 := ℝ) hβ
      (q := r)).mpr (by rw [Real.norm_of_nonneg hr.1]; exact hr.2)
    exact hs.congr fun m ↦ by simp [betaCesaroWeight_eq_multichoose hβ m]
  have hcauchy := summable_cauchy_majorant_on_Ico hf (betaCesaroWeight_nonneg hβ) hr hw_sum
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hcauchy
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (betaCesaroWeight_nonneg hβ _) (norm_nonneg _)))
      (pow_nonneg hr.1 n)
  · have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hsum_nn : 0 ≤ (∑ k ∈ Finset.range (n + 1),
        betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) * r ^ n :=
      mul_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (betaCesaroWeight_nonneg hβ _) (norm_nonneg _)) (pow_nonneg hr.1 n)
    calc (n + 1 : ℝ)⁻¹ *
          (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) * r ^ n
        = (n + 1 : ℝ)⁻¹ *
            ((∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) *
              r ^ n) := by ring
      _ ≤ 1 * ((∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) *
            r ^ n) := mul_le_mul_of_nonneg_right hinv hsum_nn
      _ = (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) *
            r ^ n := one_mul _

/-- Norm bound `‖betaCesaroDiskOp β f z‖ ≤ betaCesaroDiskMajorant β f ‖z‖` on
`Metric.ball (0 : ℂ) 1` for `0 < β` and holomorphic `f`. -/
theorem norm_betaCesaroDiskOp_le_betaCesaroDiskMajorant {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖betaCesaroDiskOp β f z‖ ≤ betaCesaroDiskMajorant β f ‖z‖ := by
  have hmaj := summable_betaCesaroDiskMajorant hβ hf ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  have hle : ∀ n : ℕ, ‖((n + 1 : ℝ)⁻¹ : ℂ) *
      (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f k) *
        z ^ n‖ ≤
      (n + 1 : ℝ)⁻¹ *
        (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) * ‖taylorCoeffZero f k‖) *
          ‖z‖ ^ n :=
    fun n ↦ norm_inv_succ_mul_sum_le (betaCesaroWeight_nonneg hβ) (taylorCoeffZero f) z
  rw [betaCesaroDiskOp_apply, betaCesaroDiskMajorant_def]
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj)).trans
    (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj) hmaj)

/-- Integral representation $\mathcal{C}_\beta^f(z) = \int_0^1 \frac{f(tz)}{(1 - tz)^\beta}\,dt$
of `betaCesaroDiskOp` for `0 < β`, `f` holomorphic on `Metric.ball (0 : ℂ) 1`, and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem betaCesaroDiskOp_eq_integral {β : ℝ} (hβ : 0 < β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    betaCesaroDiskOp β f z =
      ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z) ^ (β : ℂ) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let c : ℕ → ℂ := fun n ↦
    ∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f k
  have hw_sum : Summable (fun m : ℕ ↦ betaCesaroWeight β m * ‖z‖ ^ m) := by
    have hs := (TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one (𝕂 := ℝ) hβ
      (q := ‖z‖)).mpr (by rw [Real.norm_of_nonneg (norm_nonneg z)]; exact hz1)
    exact hs.congr fun m ↦ by simp [betaCesaroWeight_eq_multichoose hβ m]
  have hc_maj := summable_cauchy_majorant_on_Ico hf (betaCesaroWeight_nonneg hβ)
    ⟨norm_nonneg z, hz1⟩ hw_sum
  have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖ * ‖z‖ ^ n) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) n))
      (fun n ↦ mul_le_mul_of_nonneg_right
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
        (pow_nonneg (norm_nonneg z) n)) hc_maj
    rw [norm_mul, norm_real, Real.norm_of_nonneg (betaCesaroWeight_nonneg hβ _)]
  have hswap := hasSum_intervalIntegral_zero_one_mul_pow hc_sum
  have hpointwise : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      (∑' n : ℕ, c n * z ^ n * (t : ℂ) ^ n) =
        f ((t : ℂ) * z) / (1 - (t : ℂ) * z) ^ (β : ℂ) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    let w : ℂ := (t : ℂ) * z
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
    have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_lt
    let u : ℕ → ℂ := fun k ↦ taylorCoeffZero f k * w ^ k
    let v : ℕ → ℂ := fun m ↦ (betaCesaroWeight β m : ℂ) * w ^ m
    have hu_hasSum : HasSum u (f w) := hasSum_taylorCoeffZero_mul_pow hf hw_mem
    have hv_hasSum : HasSum v (1 / (1 - w) ^ (β : ℂ)) := by
      refine (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := (β : ℂ))
        hw_lt).congr_fun fun m ↦ ?_
      dsimp only [v]
      rw [betaCesaroWeight_eq_multichoose hβ m, ofReal_multichoose_eq_complex]
    have hu_norm : Summable (fun k : ℕ ↦ ‖u k‖) := by
      refine (summable_norm_taylorCoeffZero_mul_pow_on_Ico hf ⟨norm_nonneg w, hw_lt⟩).congr
        fun k ↦ ?_
      symm; dsimp only [u]; rw [norm_mul, norm_pow]
    have hv_norm : Summable (fun m : ℕ ↦ ‖v m‖) := by
      have hs := (TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one (𝕂 := ℝ) hβ
        (q := ‖w‖)).mpr (by rw [Real.norm_of_nonneg (norm_nonneg w)]; exact hw_lt)
      refine hs.congr fun m ↦ ?_
      symm; dsimp only [v]
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (betaCesaroWeight_nonneg hβ m),
        betaCesaroWeight_eq_multichoose hβ m, RCLike.ofReal_real_eq_id, id_eq]
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hu_norm hv_norm
    rw [hu_hasSum.tsum_eq, hv_hasSum.tsum_eq, mul_one_div] at hcauchy
    refine (hcauchy.congr_fun fun n ↦ ?_).tsum_eq
    have htz : w ^ n = z ^ n * (t : ℂ) ^ n := by dsimp only [w]; rw [mul_pow, mul_comm]
    symm
    calc ∑ k ∈ Finset.range (n + 1), u k * v (n - k)
        = ∑ k ∈ Finset.range (n + 1),
            ((betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f k) * w ^ n := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          dsimp only [u, v]
          calc taylorCoeffZero f k * w ^ k * ((betaCesaroWeight β (n - k) : ℂ) * w ^ (n - k))
              = (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f k *
                  (w ^ k * w ^ (n - k)) := by ring
            _ = (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f k * w ^ n := by
                  rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = c n * z ^ n * (t : ℂ) ^ n := by rw [← Finset.sum_mul, htz, mul_assoc]
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ hpointwise)] at hswap
  exact hswap.tsum_eq

private lemma taylorCoeffZero_const_one (k : ℕ) :
    taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) k = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp
  · rw [taylorCoeffZero_def, iteratedDeriv_const]
    simp

/-- Complex disk integral identity $\sum_{n=0}^\infty \frac{1}{n + 1} w_\beta(n) z^n =
\int_0^1 \frac{1}{(1 - tz)^\beta}\,dt$ for `0 < β` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tsum_inv_succ_mul_betaCesaroWeight_complex {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) * (betaCesaroWeight β n : ℂ) * z ^ n) =
      ∫ t in (0 : ℝ)..1, 1 / (1 - (t : ℂ) * z) ^ (β : ℂ) := by
  have h := betaCesaroDiskOp_eq_integral hβ (differentiableOn_const (1 : ℂ)) hz
  rw [betaCesaroDiskOp_apply] at h
  refine (tsum_congr fun n ↦ ?_).trans h
  have hsum : (∑ k ∈ Finset.range (n + 1),
      (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) k) =
      (betaCesaroWeight β n : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [taylorCoeffZero_const_one, hk0]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
  rw [hsum]

/-- Closed-form complex disk identity $\sum_{n=0}^\infty \frac{1}{n + 1} w_\beta(n) z^n =
\frac{1}{z} \frac{1 - (1 - z)^{1 - \beta}}{1 - \beta}$ for `0 < β`, `β ≠ 1`, and nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tsum_inv_succ_mul_betaCesaroWeight_complex_eq {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) * (betaCesaroWeight β n : ℂ) * z ^ n) =
      (1 / z) * ((1 - (1 - z) ^ ((1 - β : ℝ) : ℂ)) / ((1 - β : ℝ) : ℂ)) := by
  rw [tsum_inv_succ_mul_betaCesaroWeight_complex hβ hz,
    integral_zero_one_inv_one_sub_mul_cpow hβ1 hz hz0]

/-- Complex disk integral identity
$\sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n w_\beta(n - k)\right) z^n =
\int_0^1 \frac{1}{(1 - tz)^{\beta + 1}}\,dt$ for `0 < β` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tsum_inv_succ_mul_sum_range_betaCesaroWeight_complex {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) *
        (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ)) * z ^ n) =
      ∫ t in (0 : ℝ)..1, 1 / (1 - (t : ℂ) * z) ^ ((β + 1 : ℝ) : ℂ) := by
  have hβ1 : 0 < β + 1 := by linarith
  have h := tsum_inv_succ_mul_betaCesaroWeight_complex hβ1 hz
  refine (tsum_congr fun n ↦ ?_).trans h
  have hcoef : betaCesaroWeight (β + 1) n =
      ∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) := by
    rw [betaCesaroWeight_def, show (n : ℝ) + (β + 1) = (n : ℝ) + β + 1 by ring,
      gamma_ratio_eq_sum_betaCesaroWeight hβ n]
  rw [hcoef]; push_cast; rfl

/-- Closed-form complex disk identity
$\sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n w_\beta(n - k)\right) z^n =
\frac{1}{z} \frac{(1 - z)^{-\beta} - 1}{\beta}$ for `0 < β` and nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tsum_inv_succ_mul_sum_range_betaCesaroWeight_complex_eq {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) *
        (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ)) * z ^ n) =
      (1 / z) * (((1 - z) ^ (-(β : ℂ)) - 1) / (β : ℂ)) := by
  have hβ0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  rw [tsum_inv_succ_mul_sum_range_betaCesaroWeight_complex hβ hz,
    integral_zero_one_inv_one_sub_mul_cpow (by linarith : β + 1 ≠ 1) hz hz0]
  congr 1
  have hexp : ((1 - (β + 1) : ℝ) : ℂ) = -(β : ℂ) := by push_cast; ring
  rw [hexp]; field_simp [hβ0]; ring

/-- Complex disk integral identity $\sum_{n=0}^\infty \frac{1}{n + 2}
\left(\sum_{k=1}^{n+1} w_\beta(n + 1 - k)\right) z^{n+1} =
\int_0^1 \frac{tz}{(1 - tz)^{\beta + 1}}\,dt$ for `0 < β` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_complex {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑' n : ℕ, ((n + 2 : ℝ)⁻¹ : ℂ) *
        (∑ k ∈ Finset.Icc 1 (n + 1), (betaCesaroWeight β (n + 1 - k) : ℂ)) * z ^ (n + 1)) =
      ∫ t in (0 : ℝ)..1, ((t : ℂ) * z) / (1 - (t : ℂ) * z) ^ ((β + 1 : ℝ) : ℂ) := by
  let f₁ : ℂ → ℂ := fun w ↦ w / (1 - w)
  have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball 0 1) :=
    differentiableOn_id.div ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id)
      fun w hw ↦ (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero
  have hf₁_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k = 0 then (0 : ℂ) else 1) * w ^ k) (f₁ w) := by
    intro w hw
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero, f₁]
    refine ((hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hw)).mul_left w).congr_fun
      fun k ↦ ?_
    simp [pow_succ']
  have htc : ∀ k : ℕ, taylorCoeffZero f₁ k = if k = 0 then 0 else 1 :=
    taylorCoeffZero_eq_of_hasSum_on_ball hf₁_sum
  have hshift : HasSum (fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹ : ℂ) *
      (∑ k ∈ Finset.Icc 1 (n + 1), (betaCesaroWeight β (n + 1 - k) : ℂ)) * z ^ (n + 1))
      (betaCesaroDiskOp β f₁ z) := by
    have hfull : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℂ) *
        (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ) * taylorCoeffZero f₁ k) *
          z ^ n) := by
      have hmaj := summable_betaCesaroDiskMajorant hβ hf₁_diff
        ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_inv_succ_mul_sum_le (betaCesaroWeight_nonneg hβ) (taylorCoeffZero f₁) z) hmaj)
    have hs := (hasSum_nat_add_iff' 1).mpr hfull.hasSum
    rw [betaCesaroDiskOp_apply]
    simp only [Finset.sum_range_one, Nat.zero_add, htc 0, ↓reduceIte, mul_zero, zero_mul,
      sub_zero] at hs
    refine hs.congr_fun fun n ↦ ?_
    have hrange : Finset.range (n + 1 + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum_eq : (∑ k ∈ Finset.range (n + 1 + 1),
        (betaCesaroWeight β (n + 1 - k) : ℂ) * taylorCoeffZero f₁ k) =
        ∑ k ∈ Finset.Icc 1 (n + 1), (betaCesaroWeight β (n + 1 - k) : ℂ) := by
      rw [hrange, Finset.sum_insert (by simp), htc 0]
      simp only [↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
      rw [htc k, ite_eq_right (fun h ↦ absurd h hk0), mul_one]
    rw [hsum_eq, show (((n + 1 : ℕ) + 1 : ℝ)⁻¹ : ℂ) = ((n + 2 : ℝ)⁻¹ : ℂ) by push_cast; ring_nf]
  rw [hshift.tsum_eq, betaCesaroDiskOp_eq_integral hβ hf₁_diff hz]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  let w : ℂ := (t : ℂ) * z
  have hw_lt : ‖w‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have h1w_ne : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one hw_lt).ne_zero
  have hcpow : (1 - w) ^ ((β + 1 : ℝ) : ℂ) = (1 - w) ^ (β : ℂ) * (1 - w) := by
    rw [ofReal_add, ofReal_one, cpow_add _ _ h1w_ne, cpow_one]
  dsimp [f₁, w] at h1w_ne hcpow ⊢
  rw [hcpow, div_div, mul_comm (1 - (t : ℂ) * z)]

/-- Closed-form complex disk identity $\sum_{n=0}^\infty \frac{1}{n + 2}
\left(\sum_{k=1}^{n+1} w_\beta(n + 1 - k)\right) z^{n+1} =
\frac{1}{z}\left(\frac{(1 - z)^{-\beta} - 1}{\beta} -
\frac{1 - (1 - z)^{1 - \beta}}{1 - \beta}\right)$ for `0 < β`, `β ≠ 1`, and nonzero
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_complex_eq {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≠ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (∑' n : ℕ, ((n + 2 : ℝ)⁻¹ : ℂ) *
        (∑ k ∈ Finset.Icc 1 (n + 1), (betaCesaroWeight β (n + 1 - k) : ℂ)) * z ^ (n + 1)) =
      (1 / z) * (((1 - z) ^ (-(β : ℂ)) - 1) / (β : ℂ) -
        (1 - (1 - z) ^ ((1 - β : ℝ) : ℂ)) / ((1 - β : ℝ) : ℂ)) := by
  have hs2 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℂ) *
      (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ)) * z ^ n) := by
    have hmaj2 := summable_betaCesaroDiskMajorant (by linarith : 0 < β + 1)
      (differentiableOn_const (1 : ℂ)) ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj2)
    have hcoef : betaCesaroWeight (β + 1) n =
        ∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) := by
      rw [betaCesaroWeight_def, show (n : ℝ) + (β + 1) = (n : ℝ) + β + 1 by ring,
        gamma_ratio_eq_sum_betaCesaroWeight hβ n]
    have h1 : (∑ k ∈ Finset.range (n + 1),
        betaCesaroWeight (β + 1) (n - k) * ‖taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) k‖) =
        ∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) := by
      rw [Finset.sum_eq_single 0]
      · simp [hcoef]
      · intro k _ hk0; simp [taylorCoeffZero_const_one, hk0]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
    rw [h1]
    have hsum_cast : (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ)) =
        ((∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum_cast, norm_mul, norm_mul, norm_pow, norm_inv, norm_real, norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ betaCesaroWeight_nonneg hβ _)]
  have hs0 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℂ) * (betaCesaroWeight β n : ℂ) * z ^ n) := by
    have hmaj := summable_betaCesaroDiskMajorant hβ (differentiableOn_const (1 : ℂ))
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj)
    have h1 : (∑ k ∈ Finset.range (n + 1),
        betaCesaroWeight β (n - k) * ‖taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) k‖) =
        betaCesaroWeight β n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [taylorCoeffZero_const_one, hk0]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
    rw [h1, norm_mul, norm_mul, norm_pow, norm_inv, norm_real, norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1),
      Real.norm_of_nonneg (betaCesaroWeight_nonneg hβ n)]
  have hdiff := (hasSum_nat_add_iff' 1).mpr (hs2.hasSum.sub hs0.hasSum)
  simp only [Finset.sum_range_one, Nat.zero_add, Nat.sub_zero, pow_zero, mul_one, sub_self,
    sub_zero] at hdiff
  have heq : (∑' n : ℕ, ((n + 2 : ℝ)⁻¹ : ℂ) *
      (∑ k ∈ Finset.Icc 1 (n + 1), (betaCesaroWeight β (n + 1 - k) : ℂ)) * z ^ (n + 1)) =
      (∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) *
        (∑ k ∈ Finset.range (n + 1), (betaCesaroWeight β (n - k) : ℂ)) * z ^ n) -
      ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) * (betaCesaroWeight β n : ℂ) * z ^ n := by
    refine (hdiff.congr_fun fun n ↦ ?_).tsum_eq
    have hrange : Finset.range (n + 1 + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero,
      show (((n + 1 : ℕ) + 1 : ℝ)⁻¹ : ℂ) = ((n + 2 : ℝ)⁻¹ : ℂ) by push_cast; ring_nf]
    ring
  rw [heq, tsum_inv_succ_mul_sum_range_betaCesaroWeight_complex_eq hβ hz hz0,
    tsum_inv_succ_mul_betaCesaroWeight_complex_eq hβ hβ1 hz hz0, mul_sub]

private lemma integral_zero_r_inv_one_sub_rpow {p r : ℝ} (hp : p ≠ 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..r, 1 / (1 - t) ^ p) = (1 - (1 - r) ^ (1 - p)) / (1 - p) := by
  have hsub : (∫ t in (0 : ℝ)..r, (1 : ℝ) / (1 - t) ^ p) =
      ∫ u in (1 : ℝ) - r..1, u ^ (-p) := by
    have h1 := intervalIntegral.mul_integral_comp_sub_mul (a := (0 : ℝ)) (b := r)
      (f := fun u : ℝ ↦ (1 : ℝ) / u ^ p) (1 : ℝ) (1 : ℝ)
    simp only [one_mul, mul_zero, sub_zero] at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by linarith [hr.1])] at hu
    rw [one_div, Real.rpow_neg (by linarith [hu.1, hr.2])]
  have h0_notin : (0 : ℝ) ∉ Set.uIcc ((1 : ℝ) - r) 1 := by
    rw [Set.uIcc_of_le (by linarith [hr.1]), Set.mem_Icc]
    intro h0; linarith [h0.1, hr.2]
  have hp' : -p ≠ -1 := fun h ↦ hp (by linarith)
  rw [hsub, integral_rpow (Or.inr ⟨hp', h0_notin⟩), Real.one_rpow,
    show -p + 1 = 1 - p by ring]

/-- Real radial integral identity
$\sum_{n=0}^\infty \frac{1}{n + 1} w_\beta(n) r^n =
\frac{1}{r} \int_0^r \frac{1}{(1 - t)^\beta}\,dt$ for `0 < β` and `r ∈ (0, 1)`. -/
theorem tsum_inv_succ_mul_betaCesaroWeight_eq_integral {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, (n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n) =
      (1 / r) * ∫ t in (0 : ℝ)..r, 1 / (1 - t) ^ β := by
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
  have hc := tsum_inv_succ_mul_betaCesaroWeight_complex hβ hr_ball
  have hlhs : (∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) * (betaCesaroWeight β n : ℂ) * (r : ℂ) ^ n) =
      ((∑' n : ℕ, (n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n : ℝ) : ℂ) := by
    symm; rw [ofReal_tsum]; refine tsum_congr fun n ↦ by push_cast; rfl
  have hrhs : (∫ t in (0 : ℝ)..1, (1 : ℂ) / (1 - (t : ℂ) * (r : ℂ)) ^ (β : ℂ)) =
      ((∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 - t * r) ^ β : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 ≤ 1 - t * r := by nlinarith [ht.1, ht.2, hr.1, hr.2]
    rw [show (1 : ℂ) - (t : ℂ) * (r : ℂ) = ((1 - t * r : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hpos]
    push_cast; rfl
  have hreal : (∑' n : ℕ, (n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n) =
      ∫ t in (0 : ℝ)..1, 1 / (1 - t * r) ^ β :=
    ofReal_injective (hlhs.symm.trans (hc.trans hrhs))
  have hcomp := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ (1 : ℝ) / (1 - u) ^ β) r
  simp only [zero_mul, one_mul] at hcomp
  rw [hreal, ← hcomp, one_div, inv_mul_cancel_left₀ hr.1.ne']

/-- Closed-form real radial identity
$\sum_{n=0}^\infty \frac{1}{n + 1} w_\beta(n) r^n =
\frac{1}{r} \frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}$ for `0 < β`, `β ≠ 1`, and `r ∈ (0, 1)`. -/
theorem tsum_inv_succ_mul_betaCesaroWeight_eq {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, (n + 1 : ℝ)⁻¹ * betaCesaroWeight β n * r ^ n) =
      (1 / r) * ((1 - (1 - r) ^ (1 - β)) / (1 - β)) := by
  rw [tsum_inv_succ_mul_betaCesaroWeight_eq_integral hβ hr,
    integral_zero_r_inv_one_sub_rpow hβ1 hr]

/-- Real radial integral identity
$\sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n w_\beta(n - k)\right) r^n =
\frac{1}{r} \int_0^r \frac{1}{(1 - t)^{\beta + 1}}\,dt$ for `0 < β` and `r ∈ (0, 1)`. -/
theorem tsum_inv_succ_mul_sum_range_betaCesaroWeight_eq_integral {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k)) * r ^ n) =
      (1 / r) * ∫ t in (0 : ℝ)..r, 1 / (1 - t) ^ (β + 1) := by
  have h := tsum_inv_succ_mul_betaCesaroWeight_eq_integral (by linarith : 0 < β + 1) hr
  refine (tsum_congr fun n ↦ ?_).trans h
  rw [betaCesaroWeight_def (β + 1) n, show (n : ℝ) + (β + 1) = (n : ℝ) + β + 1 by ring,
    gamma_ratio_eq_sum_betaCesaroWeight hβ n]

/-- Closed-form real radial identity
$\sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n w_\beta(n - k)\right) r^n =
\frac{1}{r} \frac{(1 - r)^{-\beta} - 1}{\beta}$ for `0 < β` and `r ∈ (0, 1)`. -/
theorem tsum_inv_succ_mul_sum_range_betaCesaroWeight_eq {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), betaCesaroWeight β (n - k)) * r ^ n) =
      (1 / r) * (((1 - r) ^ (-β) - 1) / β) := by
  have hβ1_ne : β + 1 ≠ 1 := by linarith
  rw [tsum_inv_succ_mul_sum_range_betaCesaroWeight_eq_integral hβ hr,
    integral_zero_r_inv_one_sub_rpow hβ1_ne hr]
  congr 1
  rw [show 1 - (β + 1) = -β by ring]
  field_simp [hβ.ne']; ring

/-- Real radial integral identity
$\sum_{n=0}^\infty \frac{1}{n + 2}\left(\sum_{k=1}^{n+1} w_\beta(n + 1 - k)\right) r^{n+1} =
\frac{1}{r} \int_0^r \frac{t}{(1 - t)^{\beta + 1}}\,dt$ for `0 < β` and `r ∈ (0, 1)`. -/
theorem tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq_integral {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, (n + 2 : ℝ)⁻¹ *
        (∑ k ∈ Finset.Icc 1 (n + 1), betaCesaroWeight β (n + 1 - k)) * r ^ (n + 1)) =
      (1 / r) * ∫ t in (0 : ℝ)..r, t / (1 - t) ^ (β + 1) := by
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
  have hc := tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_complex hβ hr_ball
  have hlhs : (∑' n : ℕ, ((n + 2 : ℝ)⁻¹ : ℂ) *
      (∑ k ∈ Finset.Icc 1 (n + 1), (betaCesaroWeight β (n + 1 - k) : ℂ)) * (r : ℂ) ^ (n + 1)) =
      ((∑' n : ℕ, (n + 2 : ℝ)⁻¹ *
        (∑ k ∈ Finset.Icc 1 (n + 1), betaCesaroWeight β (n + 1 - k)) * r ^ (n + 1) : ℝ) : ℂ) := by
    symm; rw [ofReal_tsum]; refine tsum_congr fun n ↦ by push_cast; rfl
  have hrhs : (∫ t in (0 : ℝ)..1, ((t : ℂ) * (r : ℂ)) /
        (1 - (t : ℂ) * (r : ℂ)) ^ ((β + 1 : ℝ) : ℂ)) =
      ((∫ t in (0 : ℝ)..1, (t * r) / (1 - t * r) ^ (β + 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 ≤ 1 - t * r := by nlinarith [ht.1, ht.2, hr.1, hr.2]
    rw [show (1 : ℂ) - (t : ℂ) * (r : ℂ) = ((1 - t * r : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hpos]
    push_cast; rfl
  have hreal : (∑' n : ℕ, (n + 2 : ℝ)⁻¹ *
      (∑ k ∈ Finset.Icc 1 (n + 1), betaCesaroWeight β (n + 1 - k)) * r ^ (n + 1)) =
      ∫ t in (0 : ℝ)..1, (t * r) / (1 - t * r) ^ (β + 1) :=
    ofReal_injective (hlhs.symm.trans (hc.trans hrhs))
  have hcomp := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ u / (1 - u) ^ (β + 1)) r
  simp only [zero_mul, one_mul] at hcomp
  rw [hreal, ← hcomp, one_div, inv_mul_cancel_left₀ hr.1.ne']

private lemma continuousOn_inv_one_sub_rpow_uIcc (p : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t : ℝ ↦ 1 / (1 - t) ^ p) (Set.uIcc 0 r) := by
  rw [Set.uIcc_of_le hr.1.le]
  refine continuousOn_const.div ?_ fun t ht ↦
    (Real.rpow_pos_of_pos (by linarith [ht.2, hr.2]) _).ne'
  exact (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
    Or.inl (by dsimp only [Pi.sub_apply, id]; linarith [ht.2, hr.2])

/-- Closed-form real radial identity
$\sum_{n=0}^\infty \frac{1}{n + 2}\left(\sum_{k=1}^{n+1} w_\beta(n + 1 - k)\right) r^{n+1} =
\frac{1}{r}\left(\frac{(1 - r)^{-\beta} - 1}{\beta} -
\frac{1 - (1 - r)^{1 - \beta}}{1 - \beta}\right)$ for `0 < β`, `β ≠ 1`, and `r ∈ (0, 1)`. -/
theorem tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq {β r : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, (n + 2 : ℝ)⁻¹ *
        (∑ k ∈ Finset.Icc 1 (n + 1), betaCesaroWeight β (n + 1 - k)) * r ^ (n + 1)) =
      (1 / r) * (((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β)) := by
  rw [tsum_inv_add_two_mul_sum_Icc_betaCesaroWeight_eq_integral hβ hr]
  congr 1
  have hcont1 := continuousOn_inv_one_sub_rpow_uIcc (β + 1) hr
  have hcont2 := continuousOn_inv_one_sub_rpow_uIcc β hr
  have hsplit : ∫ t in (0 : ℝ)..r, t / (1 - t) ^ (β + 1) =
      (∫ t in (0 : ℝ)..r, 1 / (1 - t) ^ (β + 1)) - ∫ t in (0 : ℝ)..r, 1 / (1 - t) ^ β := by
    rw [← intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hr.1.le] at ht
    have hpos : 0 < 1 - t := by linarith [ht.2, hr.2]
    have hrpow : (1 - t) ^ (β + 1) = (1 - t) ^ β * (1 - t) := by
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hne : (1 - t) ^ β ≠ 0 := (Real.rpow_pos_of_pos hpos β).ne'
    rw [hrpow]; field_simp [hne, hpos.ne']; ring
  rw [hsplit, integral_zero_r_inv_one_sub_rpow (by linarith : β + 1 ≠ 1) hr,
    integral_zero_r_inv_one_sub_rpow hβ1 hr]
  congr 1
  rw [show 1 - (β + 1) = -β by ring]
  field_simp [hβ.ne']; ring

end BetaCesaroOperator

/-! ### Classical Cesàro operator on `Metric.ball 0 1` -/

section CesaroOperator

/-- The classical Cesàro operator
$\mathcal{C}f(z) = \sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n a_k(f)\right) z^n$
on `ℂ → ℂ`. -/
noncomputable def cesaroDiskOp (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) * (∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k) * z ^ n

/-- Explicit function-level formula for `cesaroDiskOp`. -/
theorem cesaroDiskOp_def (f : ℂ → ℂ) :
    cesaroDiskOp f = fun z ↦
      ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) * (∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k) * z ^ n :=
  by rfl

@[simp, grind =]
theorem cesaroDiskOp_apply (f : ℂ → ℂ) (z : ℂ) :
    cesaroDiskOp f z =
      ∑' n : ℕ, ((n + 1 : ℝ)⁻¹ : ℂ) * (∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k) * z ^ n :=
  by rfl

/-- At `β = 1`, `betaCesaroDiskOp 1 f z` reduces to `cesaroDiskOp f z`. -/
theorem betaCesaroDiskOp_one (f : ℂ → ℂ) (z : ℂ) :
    betaCesaroDiskOp 1 f z = cesaroDiskOp f z := by
  simp [betaCesaroDiskOp_apply, cesaroDiskOp_apply, betaCesaroWeight_one_left]

/-- The radial majorant series
$\mathcal{C}_f(r) = \sum_{n=0}^\infty \frac{1}{n + 1}\left(\sum_{k=0}^n |a_k(f)|\right) r^n$
of `cesaroDiskOp`. -/
noncomputable def cesaroDiskMajorant (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n

/-- Explicit series formula for `cesaroDiskMajorant`. -/
theorem cesaroDiskMajorant_def (f : ℂ → ℂ) (r : ℝ) :
    cesaroDiskMajorant f r =
      ∑' n : ℕ, (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n :=
  by rfl

/-- Summability of the terms of `cesaroDiskMajorant f r` on `r ∈ [0, 1)` for `f`
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_cesaroDiskMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦
      (n + 1 : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n) := by
  simpa [betaCesaroWeight_one_left] using summable_betaCesaroDiskMajorant zero_lt_one hf hr

/-- Norm bound `‖cesaroDiskOp f z‖ ≤ cesaroDiskMajorant f ‖z‖` on `Metric.ball (0 : ℂ) 1` for
holomorphic `f`. -/
theorem norm_cesaroDiskOp_le_cesaroDiskMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖cesaroDiskOp f z‖ ≤ cesaroDiskMajorant f ‖z‖ := by
  have h := norm_betaCesaroDiskOp_le_betaCesaroDiskMajorant zero_lt_one hf hz
  have heq : betaCesaroDiskMajorant 1 f ‖z‖ = cesaroDiskMajorant f ‖z‖ := by
    simp [betaCesaroDiskMajorant_def, cesaroDiskMajorant_def, betaCesaroWeight_one_left]
  rwa [betaCesaroDiskOp_one, heq] at h

/-- Integral representation $\mathcal{C}f(z) = \int_0^1 \frac{f(tz)}{1 - tz}\,dt$ of
`cesaroDiskOp` for `f` holomorphic on `Metric.ball (0 : ℂ) 1` and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem cesaroDiskOp_eq_integral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cesaroDiskOp f z = ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z) := by
  rw [← betaCesaroDiskOp_one, betaCesaroDiskOp_eq_integral zero_lt_one hf hz]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [ofReal_one, cpow_one]

/-- Logarithmic growth bound $\|\mathcal{C}f(z)\| \le \frac{1}{\|z\|} \log \frac{1}{1 - \|z\|}$
for every disk Schur function `f ∈ Complex.IsDiskSchur` and nonzero `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_cesaroDiskOp_le {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖cesaroDiskOp f z‖ ≤ (1 / ‖z‖) * Real.log (1 / (1 - ‖z‖)) := by
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  rw [cesaroDiskOp_eq_integral hf.differentiableOn hz]
  have hcont_maj : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (1 - t * r)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun t ht h0 ↦ by
        have h0' : 1 - t * r = 0 := h0
        nlinarith [ht.1, ht.2, hr_lt]
  have hint_maj : IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / (1 - t * r)) volume 0 1 :=
    hcont_maj.intervalIntegrable
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖f ((t : ℂ) * z) / (1 - (t : ℂ) * z)‖ ≤ 1 / (1 - t * r) := by
    intro t ht
    have htz_norm : ‖(t : ℂ) * z‖ = t * r := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
    have htz_mem : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, htz_norm]
      exact (mul_le_of_le_one_left hr_pos.le ht.2).trans_lt hr_lt
    have htr_pos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2, hr_lt]
    have hden_ge : 1 - t * r ≤ ‖1 - (t : ℂ) * z‖ := by
      have htri := norm_add_le (1 - (t : ℂ) * z) ((t : ℂ) * z)
      rw [sub_add_cancel, norm_one, htz_norm] at htri
      linarith
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (hf.norm_le_one htz_mem) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one htr_pos hden_ge)
  have hlog_int : (∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 - t * r)) =
      (1 / r) * Real.log (1 / (1 - r)) := by
    let F : ℝ → ℝ := fun t ↦ -(1 / r) * Real.log (1 - t * r)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 / (1 - t * r)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have htr_ne : 1 - t * r ≠ 0 := by nlinarith [ht.1, ht.2, hr_lt]
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t := by
        simpa using ((hasDerivAt_id t).mul_const r).const_sub (1 : ℝ)
      exact ((hlin.log htr_ne).const_mul (-(1 / r))).congr_deriv
        (by field_simp [hr_pos.ne', htr_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_maj]
    simp only [F, one_mul, zero_mul, sub_zero, Real.log_one, mul_zero, sub_zero, one_div,
      Real.log_inv]
    ring
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ hbound) hint_maj).trans_eq hlog_int

end CesaroOperator

/-! ### Bernardi integral operator on `Metric.ball 0 1` -/

section BernardiOperator

/-- The Bernardi integral operator
$\mathcal{L}_\beta f(z) = (1 + \beta) \int_0^1 t^{\beta - 1} f(tz)\,dt$ on `ℂ → ℂ`. -/
noncomputable def bernardiDiskOp (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 + β : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, (((t : ℝ) ^ (β - 1) : ℝ) : ℂ) * f ((t : ℂ) * z)

/-- Explicit function-level formula for `bernardiDiskOp`. -/
theorem bernardiDiskOp_def (β : ℝ) (f : ℂ → ℂ) :
    bernardiDiskOp β f = fun z ↦
      ((1 + β : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1,
        (((t : ℝ) ^ (β - 1) : ℝ) : ℂ) * f ((t : ℂ) * z) := by rfl

@[simp, grind =]
theorem bernardiDiskOp_apply (β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    bernardiDiskOp β f z =
      ((1 + β : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1,
        (((t : ℝ) ^ (β - 1) : ℝ) : ℂ) * f ((t : ℂ) * z) := by rfl

/-- The normalized radial majorant series
$\sum_{s=0}^\infty \frac{|a_{m+s}(f)|}{\beta + m + s} r^{m+s}$ associated with the Bernardi
operator on holomorphic functions with an `m`-fold zero at the origin. -/
noncomputable def bernardiDiskMajorant (m : ℕ) (β : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' s : ℕ, ‖taylorCoeffZero f (m + s)‖ / (β + (m + s : ℕ)) * r ^ (m + s)

/-- Explicit series formula for `bernardiDiskMajorant`. -/
theorem bernardiDiskMajorant_def (m : ℕ) (β : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    bernardiDiskMajorant m β f r =
      ∑' s : ℕ, ‖taylorCoeffZero f (m + s)‖ / (β + (m + s : ℕ)) * r ^ (m + s) := by rfl

/-- Summability of the terms of `bernardiDiskMajorant m β f r` on `r ∈ [0, 1)` for
`-(m : ℝ) < β` and `f` holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_bernardiDiskMajorant {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun s : ℕ ↦ ‖taylorCoeffZero f (m + s)‖ / (β + (m + s : ℕ)) * r ^ (m + s)) := by
  have hβm : 0 < β + (m : ℝ) := by linarith
  have hshift : Summable (fun s : ℕ ↦ ‖taylorCoeffZero f (m + s)‖ * r ^ (m + s)) := by
    have hs := (summable_nat_add_iff m).mpr (summable_norm_taylorCoeffZero_mul_pow_on_Ico hf hr)
    exact hs.congr fun s ↦ by rw [add_comm]
  refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_) (hshift.mul_left (1 / (β + (m : ℝ))))
  · have hden : 0 < β + (m + s : ℕ) := by push_cast; linarith
    exact mul_nonneg (div_nonneg (norm_nonneg _) hden.le) (pow_nonneg hr.1 _)
  · have hden_ge : β + (m : ℝ) ≤ β + (m + s : ℕ) := by push_cast; linarith
    calc ‖taylorCoeffZero f (m + s)‖ / (β + (m + s : ℕ)) * r ^ (m + s)
        ≤ (‖taylorCoeffZero f (m + s)‖ / (β + (m : ℝ))) * r ^ (m + s) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (norm_nonneg _) hβm hden_ge) (pow_nonneg hr.1 _)
      _ = 1 / (β + (m : ℝ)) * (‖taylorCoeffZero f (m + s)‖ * r ^ (m + s)) := by ring

/-- Power-series representation
$\mathcal{L}_\beta f(z) = (1 + \beta) \sum_{s=0}^\infty \frac{a_{m+s}(f)}{\beta + m + s} z^{m+s}$
of `bernardiDiskOp` for `-(m : ℝ) < β`, `f` holomorphic on `Metric.ball (0 : ℂ) 1` with
vanishing Taylor coefficients of order `< m`, and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem bernardiDiskOp_eq_tsum {m : ℕ} {β : ℝ} (hβ : -(m : ℝ) < β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hm : ∀ j < m, taylorCoeffZero f j = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bernardiDiskOp β f z =
      ((1 + β : ℝ) : ℂ) *
        ∑' s : ℕ, (taylorCoeffZero f (m + s) / ((β + (m + s : ℕ) : ℝ) : ℂ)) * z ^ (m + s) := by
  rw [bernardiDiskOp_apply]
  congr 1
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hν : ∀ᵐ t : ℝ ∂ν, t ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  let u : ℕ → ℝ → ℂ := fun s t ↦
    (taylorCoeffZero f (m + s) * z ^ (m + s)) *
      ((t ^ (β + (m + s : ℕ) - 1) : ℝ) : ℂ)
  have hrpow_int : ∀ s : ℕ, Integrable (fun t : ℝ ↦ t ^ (β + (m + s : ℕ) - 1)) ν ∧
      (∫ t : ℝ, t ^ (β + (m + s : ℕ) - 1) ∂ν) = 1 / (β + (m + s : ℕ)) := by
    intro s
    have hp : -1 < β + (m + s : ℕ) - 1 := by push_cast; linarith
    have hp1 : β + (m + s : ℕ) - 1 + 1 = β + (m + s : ℕ) := by ring
    have hp_pos : 0 < β + (m + s : ℕ) := by push_cast; linarith
    have hint_iv : IntervalIntegrable (fun t : ℝ ↦ t ^ (β + (m + s : ℕ) - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have hint_ν : Integrable (fun t : ℝ ↦ t ^ (β + (m + s : ℕ) - 1)) ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_iv
    refine ⟨hint_ν, ?_⟩
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hp), hp1,
      Real.one_rpow, Real.zero_rpow hp_pos.ne', sub_zero]
  have hu_int : ∀ s : ℕ, Integrable (u s) ν := fun s ↦
    ((Complex.ofRealCLM.integrable_comp (hrpow_int s).1).const_mul _)
  have hu_norm_int : ∀ s : ℕ, (∫ t : ℝ, ‖u s t‖ ∂ν) =
      ‖taylorCoeffZero f (m + s)‖ / (β + (m + s : ℕ)) * ‖z‖ ^ (m + s) := by
    intro s
    have hae : (fun t : ℝ ↦ ‖u s t‖) =ᵐ[ν]
        fun t : ℝ ↦ ‖taylorCoeffZero f (m + s) * z ^ (m + s)‖ * t ^ (β + (m + s : ℕ) - 1) :=
      hν.mono fun t ht ↦ by
        dsimp only [u]
        rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    rw [integral_congr_ae hae, integral_const_mul, (hrpow_int s).2, norm_mul, norm_pow]
    ring
  have hsum_norm : Summable (fun s : ℕ ↦ ∫ t : ℝ, ‖u s t‖ ∂ν) := by
    refine (summable_bernardiDiskMajorant hβ hf ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩).congr
      fun s ↦ (hu_norm_int s).symm
  have hswap := hasSum_integral_of_summable_integral_norm hu_int hsum_norm
  have hterm_int : ∀ s : ℕ, (∫ t : ℝ, u s t ∂ν) =
      (taylorCoeffZero f (m + s) / ((β + (m + s : ℕ) : ℝ) : ℂ)) * z ^ (m + s) := by
    intro s
    dsimp only [u]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
      (hrpow_int s).2]
    push_cast; ring
  have hpointwise : (fun t : ℝ ↦ (((t : ℝ) ^ (β - 1) : ℝ) : ℂ) * f ((t : ℂ) * z)) =ᵐ[ν]
      fun t : ℝ ↦ ∑' s : ℕ, u s t := hν.mono fun t ht ↦ by
    have htz_mem : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
    have hf_sum := (hasSum_nat_add_iff' m).mpr (hasSum_taylorCoeffZero_mul_pow hf htz_mem)
    have hzero : ∑ j ∈ Finset.range m, taylorCoeffZero f j * ((t : ℂ) * z) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hm j (Finset.mem_range.mp hj), zero_mul]
    rw [hzero, sub_zero] at hf_sum
    refine ((hf_sum.mul_left (((t : ℝ) ^ (β - 1) : ℝ) : ℂ)).congr_fun fun s ↦ ?_).tsum_eq.symm
    have hms : s + m = m + s := add_comm s m
    have hpow_t : ((t : ℂ) * z) ^ (m + s) =
        ((t ^ ((m + s : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (m + s) := by
      rw [mul_pow, Real.rpow_natCast]; push_cast; rfl
    have hrpow_mul : t ^ (β - 1) * t ^ ((m + s : ℕ) : ℝ) = t ^ (β + (m + s : ℕ) - 1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    dsimp only [u]
    rw [hms, hpow_t]
    symm
    calc (((t : ℝ) ^ (β - 1) : ℝ) : ℂ) *
            (taylorCoeffZero f (m + s) * (((t ^ ((m + s : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (m + s)))
        = (taylorCoeffZero f (m + s) * z ^ (m + s)) *
            (((t ^ (β - 1) * t ^ ((m + s : ℕ) : ℝ) : ℝ)) : ℂ) := by push_cast; ring
      _ = (taylorCoeffZero f (m + s) * z ^ (m + s)) *
            ((t ^ (β + (m + s : ℕ) - 1) : ℝ) : ℂ) := by rw [hrpow_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hpointwise]
  exact ((hswap.congr_fun fun s ↦ (hterm_int s).symm).tsum_eq).symm

end BernardiOperator

/-! ### Discrete Fourier transform and disk majorant series -/

section DiscreteFourierTransform

/-- The discrete Fourier transform
$\mathcal{F}(x)(k) = \sum_{n=0}^{N-1} x_n e^{-2\pi i n k / N}$ of a finite sequence
`x : Fin N → ℂ`. -/
noncomputable def discreteFourierTransform {N : ℕ} (x : Fin N → ℂ) (k : ℕ) : ℂ :=
  ∑ n : Fin N, x n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ))

/-- Explicit function-level formula for `discreteFourierTransform`. -/
theorem discreteFourierTransform_def {N : ℕ} (x : Fin N → ℂ) :
    discreteFourierTransform x = fun k : ℕ ↦
      ∑ n : Fin N, x n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) :=
  by rfl

@[simp, grind =]
theorem discreteFourierTransform_apply {N : ℕ} (x : Fin N → ℂ) (k : ℕ) :
    discreteFourierTransform x k =
      ∑ n : Fin N, x n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / (N : ℂ)) :=
  by rfl

/-- The discrete-Fourier-transform power series operator
$\mathcal{F}[f](z) = \sum_{n=0}^\infty \left(\sum_{k=0}^n a_k(f) e^{-2\pi i n k / (n + 1)}\right)
z^n$ on `ℂ → ℂ`. -/
noncomputable def dftDiskOp (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
    taylorCoeffZero f k *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n + 1 : ℕ) : ℂ))) * z ^ n

/-- Explicit function-level formula for `dftDiskOp`. -/
theorem dftDiskOp_def (f : ℂ → ℂ) :
    dftDiskOp f = fun z ↦ ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
      taylorCoeffZero f k *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n + 1 : ℕ) : ℂ))) * z ^ n :=
  by rfl

@[simp, grind =]
theorem dftDiskOp_apply (f : ℂ → ℂ) (z : ℂ) :
    dftDiskOp f z = ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1),
      taylorCoeffZero f k *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n + 1 : ℕ) : ℂ))) * z ^ n :=
  by rfl

/-- Representation of `dftDiskOp` via `discreteFourierTransform` applied to the
truncated Taylor-coefficient tuple `(a_0(f), \dots, a_n(f))`. -/
theorem dftDiskOp_eq_tsum_discreteFourierTransform (f : ℂ → ℂ) (z : ℂ) :
    dftDiskOp f z = ∑' n : ℕ,
      discreteFourierTransform (fun k : Fin (n + 1) ↦ taylorCoeffZero f k) n * z ^ n := by
  rw [dftDiskOp_apply]
  refine tsum_congr fun n ↦ ?_
  rw [discreteFourierTransform_apply, Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ taylorCoeffZero f k *
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / ((n + 1 : ℕ) : ℂ))) (n + 1)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2; ring

/-- The radial majorant series
$\mathcal{F}_f(r) = \sum_{n=0}^\infty \left(\sum_{k=0}^n |a_k(f)|\right) r^n$
of `dftDiskOp`. -/
noncomputable def dftDiskMajorant (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n

/-- Explicit series formula for `dftDiskMajorant`. -/
theorem dftDiskMajorant_def (f : ℂ → ℂ) (r : ℝ) :
    dftDiskMajorant f r =
      ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n := by rfl

/-- Summability of the terms of `dftDiskMajorant f r` on `r ∈ [0, 1)` for `f` holomorphic
on `Metric.ball (0 : ℂ) 1`. -/
theorem summable_dftDiskMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n) := by
  have hcauchy := summable_cauchy_majorant_on_Ico hf (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) hr
    (by simpa using summable_geometric_of_lt_one hr.1 hr.2)
  simpa using hcauchy

/-- Majorant inequality `‖dftDiskOp f z‖ ≤ dftDiskMajorant f ‖z‖` on `Metric.ball (0 : ℂ) 1` for
holomorphic `f`. -/
theorem norm_dftDiskOp_le_dftDiskMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖dftDiskOp f z‖ ≤ dftDiskMajorant f ‖z‖ := by
  have hmaj := summable_dftDiskMajorant hf ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  have hle : ∀ n : ℕ,
      ‖(∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n + 1 : ℕ) : ℂ))) *
        z ^ n‖ ≤
        (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * ‖z‖ ^ n := fun n ↦ by
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)) (pow_nonneg (norm_nonneg z) n)
    have hexp : ‖Complex.exp
        (-2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n + 1 : ℕ) : ℂ))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / ((n + 1 : ℕ) : ℂ) =
          ((-2 * Real.pi * (n : ℝ) * (k : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one]
  rw [dftDiskOp_apply, dftDiskMajorant_def]
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj)).trans
    (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj) hmaj)

end DiscreteFourierTransform

end Papers.arxiv_2603_16369
