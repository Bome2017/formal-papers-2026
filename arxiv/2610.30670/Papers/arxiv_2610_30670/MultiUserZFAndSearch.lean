module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30670.Defs
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-User Zero-Forcing Beamforming and Large-Timescale Element-Wise Search

Formalizes Section IV-B (through Subsection IV-B-1) and Algorithm 2 (lines 1--5) of the
two-timescale PASS paper: normalized ZF beamforming, power-budget equality, equal-rate collapse,
statistical-CSI rate monotonicity, discrete search grid, Sherman-Morrison coordinate update,
alternating sweep, Algorithm 2 large-timescale loop, and joint witnesses.

## Main declarations

- `zfGram`, `zfBeamformer`, `frobeniusNormSq_mul_zfGram_inv`, `frobeniusNormSq_zfBeamformer`:
  channel Gram matrix, normalized ZF transmit beamformer, and power equality `‖W‖_F² = P`.
- `zfRate`, `achievableRate_zfBeamformer`, `minAchievableRate_zfBeamformer`, `statRate`:
  equal-rate collapse under ZF beamforming and monotonicity in `Re(tr((H^H H)⁻¹))`.
- `largeGridVec`, `largeGrid`, `largeGrid_subset_largeRegion`: discretized search grid inside the
  feasible waveguide region.
- `statColVec`, `statGramExcept`, `statGramExcept_update`, `zfGram_statChannelMatrix_eq_add`,
  `zfGram_statChannelMatrix_inv_eq_sherman`, `trace_zfGram_statChannelMatrix_inv_eq_sub`,
  `shermanQuot`, `largeScaleUpdate`, `trace_zfGram_largeScaleUpdate_le`,
  `statRate_largeScaleUpdate_ge`: Sherman-Morrison coordinate search and optimality.
- `largeScaleSweep`, `alg2LargeLoop`, `trace_zfGram_alg2LargeLoop_antitone`,
  `statRate_alg2LargeLoop_monotone`, `alg2LargeLoop_terminates`: sweep and loop invariants.
- `sampleSearchGeometry`, `sampleSearchParams`, `sampleSearchX₀`, `sampleSearchQtilde3_def`,
  `sampleSearchGridX₀_def`, `sampleSearch_largeScaleUpdate_joint`,
  `sampleSearch_alg2LargeLoop_joint`: non-degenerate 3-waveguide, 2-user joint witnesses.

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section IV-B (through IV-B-1) and Algorithm 2 (lines 1--5), Eqs. (42)--(51)
(`\eqref{beamforming}`--`\eqref{large_scale}`), proved under standard Lean axioms.

## Formalization notes

None in Section IV-B through IV-B-1; note that `\tilde{H}_n(x_n^\circ)` is written with
argument `x_n^\circ` although independent of `x_n^\circ` (`statGramExcept_update`), and
implicitly requires `\tilde{Q}_n ≥ 2` and positive definiteness of `\tilde{H}_n` (`N > K`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex Matrix
open scoped ComplexOrder

/-! ### 1. Zero-Forcing Beamforming and Equal-Rate Collapse -/

/-- Channel Gram matrix `H^H H ∈ ℂ^{K × K}`. -/
def zfGram {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin K) (Fin K) ℂ := Hᴴ * H

theorem zfGram_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) : zfGram H = Hᴴ * H := by rw [zfGram]

@[simp]
theorem zfGram_apply {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) (k₁ k₂ : Fin K) :
    zfGram H k₁ k₂ = ∑ n : Fin N, star (H n k₁) * H n k₂ := by
  rw [zfGram_def, Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]

theorem zfGram_posSemidef {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) : (zfGram H).PosSemidef := by
  rw [zfGram_def]; exact Matrix.posSemidef_conjTranspose_mul_self H

theorem zfGram_isHermitian {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ) : (zfGram H).IsHermitian :=
  (zfGram_posSemidef H).isHermitian

/-- Zero-forcing transmit beamforming matrix `W = √P · (H (H^H H)⁻¹) / ‖H (H^H H)⁻¹‖_F`. -/
def zfBeamformer {N K : ℕ} (P : ℝ) (H : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin N) (Fin K) ℂ :=
  ((Real.sqrt P : ℝ) : ℂ) • (((frobeniusNormSq (H * (zfGram H)⁻¹)).sqrt : ℝ) : ℂ)⁻¹ •
    (H * (zfGram H)⁻¹)

theorem zfBeamformer_def {N K : ℕ} (P : ℝ) (H : Matrix (Fin N) (Fin K) ℂ) :
    zfBeamformer P H = ((Real.sqrt P : ℝ) : ℂ) •
      (((frobeniusNormSq (H * (zfGram H)⁻¹)).sqrt : ℝ) : ℂ)⁻¹ • (H * (zfGram H)⁻¹) := by
  rw [zfBeamformer]

theorem frobeniusNormSq_smul {N K : ℕ} (c : ℂ) (W : Matrix (Fin N) (Fin K) ℂ) :
    frobeniusNormSq (c • W) = ‖c‖ ^ 2 * frobeniusNormSq W := by
  simp only [frobeniusNormSq_def, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, norm_mul,
    mul_pow]

/-- When `H^H H` is positive definite, `‖H (H^H H)⁻¹‖_F² = Re(tr((H^H H)⁻¹))`. -/
theorem frobeniusNormSq_mul_zfGram_inv {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℂ}
    (hH : (zfGram H).PosDef) :
    frobeniusNormSq (H * (zfGram H)⁻¹) = ((zfGram H)⁻¹).trace.re := by
  rw [frobeniusNormSq_eq_trace, Matrix.conjTranspose_mul, hH.inv.isHermitian.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ H (zfGram H)⁻¹, ← zfGram_def,
    ← Matrix.mul_assoc (zfGram H)⁻¹ (zfGram H) (zfGram H)⁻¹,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit), Matrix.one_mul]

/-- When `K ≥ 1` and `H^H H` is positive definite, `Re(tr((H^H H)⁻¹)) > 0`. -/
theorem zfGram_inv_trace_re_pos {N K : ℕ} [NeZero K] {H : Matrix (Fin N) (Fin K) ℂ}
    (hH : (zfGram H).PosDef) : 0 < ((zfGram H)⁻¹).trace.re :=
  (RCLike.pos_iff.mp hH.inv.trace_pos).1

/-- When `H^H H` is positive definite, `Im(tr((H^H H)⁻¹)) = 0`. -/
theorem zfGram_inv_trace_im_eq_zero {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℂ}
    (hH : (zfGram H).PosDef) : ((zfGram H)⁻¹).trace.im = 0 := by
  by_cases hK : K = 0
  · subst hK; simp [Matrix.trace]
  · have : NeZero K := ⟨hK⟩; exact (RCLike.pos_iff.mp hH.inv.trace_pos).2

/-- The ZF beamformer satisfies the transmit power budget with equality `‖W‖_F² = P`. -/
theorem frobeniusNormSq_zfBeamformer {N K : ℕ} [NeZero K] {P : ℝ} (hP : 0 ≤ P)
    {H : Matrix (Fin N) (Fin K) ℂ} (hH : (zfGram H).PosDef) :
    frobeniusNormSq (zfBeamformer P H) = P := by
  have htr : 0 < ((zfGram H)⁻¹).trace.re := zfGram_inv_trace_re_pos hH
  rw [zfBeamformer_def, frobeniusNormSq_smul, frobeniusNormSq_smul,
    frobeniusNormSq_mul_zfGram_inv hH]
  simp only [Complex.norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hP, Real.sq_sqrt htr.le]
  rw [inv_mul_cancel₀ htr.ne', mul_one]

/-- The ZF beamformer satisfies the transmit power inequality `‖W‖_F² ≤ P`. -/
theorem frobeniusNormSq_zfBeamformer_le {N K : ℕ} [NeZero K] {P : ℝ} (hP : 0 ≤ P)
    {H : Matrix (Fin N) (Fin K) ℂ} (hH : (zfGram H).PosDef) :
    frobeniusNormSq (zfBeamformer P H) ≤ P := (frobeniusNormSq_zfBeamformer hP hH).le

/-- Common per-user ZF achievable rate `log₂(1 + P / (Re(tr((H^H H)⁻¹)) · σ²))`. -/
def zfRate {N K : ℕ} (P σsq : ℝ) (H : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  Real.logb 2 (1 + P / (((zfGram H)⁻¹).trace.re * σsq))

theorem zfRate_def {N K : ℕ} (P σsq : ℝ) (H : Matrix (Fin N) (Fin K) ℂ) :
    zfRate P σsq H = Real.logb 2 (1 + P / (((zfGram H)⁻¹).trace.re * σsq)) := by rw [zfRate]

/-- Under ZF beamforming, `H^H W` is a scalar multiple of the identity matrix, nulling all
inter-user interference. -/
theorem conjTranspose_mul_zfBeamformer {N K : ℕ} (P : ℝ) {H : Matrix (Fin N) (Fin K) ℂ}
    (hH : (zfGram H).PosDef) :
    Hᴴ * zfBeamformer P H = (((Real.sqrt P : ℝ) : ℂ) *
      (((frobeniusNormSq (H * (zfGram H)⁻¹)).sqrt : ℝ) : ℂ)⁻¹) •
      (1 : Matrix (Fin K) (Fin K) ℂ) := by
  rw [zfBeamformer_def, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
    ← zfGram_def, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)]

/-- Under ZF beamforming, every user attains the same receive SINR
`P / (Re(tr((H^H H)⁻¹)) · σ²)`. -/
theorem sinr_zfBeamformer {N K : ℕ} [NeZero K] {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq)
    {H : Matrix (Fin N) (Fin K) ℂ} (hH : (zfGram H).PosDef) (k : Fin K) :
    sinr H (zfBeamformer P H) σsq k = P / (((zfGram H)⁻¹).trace.re * σsq) := by
  have htr : 0 < ((zfGram H)⁻¹).trace.re := zfGram_inv_trace_re_pos hH
  rw [sinr_def, conjTranspose_mul_zfBeamformer P hH, frobeniusNormSq_mul_zfGram_inv hH]
  have hinterf : (∑ k' ∈ Finset.univ.filter (· ≠ k),
      ‖((((Real.sqrt P : ℝ) : ℂ) * (((Real.sqrt ((zfGram H)⁻¹).trace.re : ℝ) : ℂ)⁻¹)) •
        (1 : Matrix (Fin K) (Fin K) ℂ)) k k'‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun k' hk' ↦ by
      simp [Matrix.one_apply_ne ((Finset.mem_filter.mp hk').2).symm]
  rw [hinterf, zero_add]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt hP, Real.sq_sqrt htr.le, div_eq_mul_inv]
  field_simp [htr.ne', hσ.ne']

/-- Equal-rate collapse under ZF beamforming: every user `k` achieves `zfRate P σsq H`. -/
theorem achievableRate_zfBeamformer {N K : ℕ} [NeZero K] {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq)
    {H : Matrix (Fin N) (Fin K) ℂ} (hH : (zfGram H).PosDef) (k : Fin K) :
    achievableRate H (zfBeamformer P H) σsq k = zfRate P σsq H := by
  rw [achievableRate_def, sinr_zfBeamformer hP hσ hH k, zfRate_def]

/-- Minimum achievable rate across all users under ZF beamforming equals `zfRate P σsq H`. -/
theorem minAchievableRate_zfBeamformer {N K : ℕ} [NeZero K] {P σsq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σsq) {H : Matrix (Fin N) (Fin K) ℂ} (hH : (zfGram H).PosDef) :
    minAchievableRate H (zfBeamformer P H) σsq = zfRate P σsq H :=
  le_antisymm ((minAchievableRate_le H (zfBeamformer P H) σsq
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩).trans (achievableRate_zfBeamformer hP hσ hH _).le)
    (le_minAchievableRate_iff.mpr fun k ↦ (achievableRate_zfBeamformer hP hσ hH k).ge)

/-- Statistical CSI ZF rate `\bar{R}(x^∘)` evaluated at the LoS channel matrix `\bar{H}(x^∘)`. -/
def statRate {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (P σsq : ℝ)
    (x₀ : Fin N → ℝ) : ℝ := zfRate P σsq (statChannelMatrix g p x₀)

theorem statRate_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (P σsq : ℝ)
    (x₀ : Fin N → ℝ) : statRate g p P σsq x₀ = zfRate P σsq (statChannelMatrix g p x₀) := by
  rw [statRate]

/-- Decreasing `Re(tr((H^H H)⁻¹))` increases `zfRate P σsq H` when `P ≥ 0` and `σ² > 0`. -/
theorem zfRate_le_zfRate_of_trace_le {N K : ℕ} [NeZero K] {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq)
    {H₁ H₂ : Matrix (Fin N) (Fin K) ℂ} (hH₁ : (zfGram H₁).PosDef) (hH₂ : (zfGram H₂).PosDef)
    (hle : ((zfGram H₂)⁻¹).trace.re ≤ ((zfGram H₁)⁻¹).trace.re) :
    zfRate P σsq H₁ ≤ zfRate P σsq H₂ := by
  have hden₁ : 0 < ((zfGram H₁)⁻¹).trace.re * σsq := mul_pos (zfGram_inv_trace_re_pos hH₁) hσ
  have hden₂ : 0 < ((zfGram H₂)⁻¹).trace.re * σsq := mul_pos (zfGram_inv_trace_re_pos hH₂) hσ
  rw [zfRate_def, zfRate_def]
  exact Real.logb_le_logb_of_le (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hP hden₁.le)) (add_le_add le_rfl
      (div_le_div_of_nonneg_left hP hden₂ (mul_le_mul_of_nonneg_right hle hσ.le)))

/-- When `P > 0` and `σ² > 0`, `zfRate P σsq H₁ ≤ zfRate P σsq H₂` iff
`Re(tr((H₂^H H₂)⁻¹)) ≤ Re(tr((H₁^H H₁)⁻¹))`. -/
theorem zfRate_le_zfRate_iff {N K : ℕ} [NeZero K] {P σsq : ℝ} (hP : 0 < P) (hσ : 0 < σsq)
    {H₁ H₂ : Matrix (Fin N) (Fin K) ℂ} (hH₁ : (zfGram H₁).PosDef) (hH₂ : (zfGram H₂).PosDef) :
    zfRate P σsq H₁ ≤ zfRate P σsq H₂ ↔
      ((zfGram H₂)⁻¹).trace.re ≤ ((zfGram H₁)⁻¹).trace.re := by
  have hden₁ : 0 < ((zfGram H₁)⁻¹).trace.re * σsq := mul_pos (zfGram_inv_trace_re_pos hH₁) hσ
  have hden₂ : 0 < ((zfGram H₂)⁻¹).trace.re * σsq := mul_pos (zfGram_inv_trace_re_pos hH₂) hσ
  rw [zfRate_def, zfRate_def, Real.logb_le_logb (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hP.le hden₁.le))
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hP.le hden₂.le)),
    add_le_add_iff_left, div_le_div_iff₀ hden₁ hden₂, mul_le_mul_iff_right₀ hP,
    mul_le_mul_iff_left₀ hσ]

/-- Statistical rate monotonicity: smaller inverse Gram trace yields larger `statRate`. -/
theorem statRate_le_statRate_of_trace_le {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) {x₀ x₀' : Fin N → ℝ}
    (hx₀ : (zfGram (statChannelMatrix g p x₀)).PosDef)
    (hx₀' : (zfGram (statChannelMatrix g p x₀')).PosDef)
    (hle : ((zfGram (statChannelMatrix g p x₀'))⁻¹).trace.re ≤
      ((zfGram (statChannelMatrix g p x₀))⁻¹).trace.re) :
    statRate g p P σsq x₀ ≤ statRate g p P σsq x₀' := by
  rw [statRate_def, statRate_def]; exact zfRate_le_zfRate_of_trace_le hP hσ hx₀ hx₀' hle

/-- Equivalence of statistical rate comparison and inverse Gram trace comparison. -/
theorem statRate_le_statRate_iff {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) {P σsq : ℝ} (hP : 0 < P) (hσ : 0 < σsq) {x₀ x₀' : Fin N → ℝ}
    (hx₀ : (zfGram (statChannelMatrix g p x₀)).PosDef)
    (hx₀' : (zfGram (statChannelMatrix g p x₀')).PosDef) :
    statRate g p P σsq x₀ ≤ statRate g p P σsq x₀' ↔
      ((zfGram (statChannelMatrix g p x₀'))⁻¹).trace.re ≤
        ((zfGram (statChannelMatrix g p x₀))⁻¹).trace.re := by
  rw [statRate_def, statRate_def]; exact zfRate_le_zfRate_iff hP hσ hx₀ hx₀'

/-- Maximizing `statRate g p P σsq` over any feasible set `S` is equivalent to minimizing
`Re(tr((\bar{H}(x^∘)^H \bar{H}(x^∘))⁻¹))` over `S`. -/
theorem statRate_isMaxOn_iff_isMinOn_trace {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) {P σsq : ℝ} (hP : 0 < P) (hσ : 0 < σsq) {S : Set (Fin N → ℝ)}
    (hPos : ∀ x ∈ S, (zfGram (statChannelMatrix g p x)).PosDef) {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ S) :
    (∀ x ∈ S, statRate g p P σsq x ≤ statRate g p P σsq x₀) ↔
      (∀ x ∈ S, ((zfGram (statChannelMatrix g p x₀))⁻¹).trace.re ≤
        ((zfGram (statChannelMatrix g p x))⁻¹).trace.re) :=
  ⟨fun h x hx ↦ (statRate_le_statRate_iff g p hP hσ (hPos x hx) (hPos x₀ hx₀)).mp (h x hx),
   fun h x hx ↦ (statRate_le_statRate_iff g p hP hσ (hPos x hx) (hPos x₀ hx₀)).mpr (h x hx)⟩

/-! ### 2. Large-Timescale Element-Wise Search and Sherman-Morrison Update -/

/-- Discretized candidate large-timescale positions for PA `n` indexed by `Fin (Qtilde n)`. -/
def largeGridVec {N K : ℕ} (g : PassGeometry N K) (Qtilde : Fin N → ℕ) (n : Fin N) :
    Fin (Qtilde n) → ℝ :=
  fun q ↦ g.smallLength n / 2 + (g.sx - g.smallLength n) / ((Qtilde n : ℝ) - 1) * (q.val : ℝ)

theorem largeGridVec_def {N K : ℕ} (g : PassGeometry N K) (Qtilde : Fin N → ℕ) (n : Fin N) :
    largeGridVec g Qtilde n = fun q ↦ g.smallLength n / 2 +
      (g.sx - g.smallLength n) / ((Qtilde n : ℝ) - 1) * (q.val : ℝ) := by
  funext q; rw [largeGridVec]

@[simp]
theorem largeGridVec_apply {N K : ℕ} (g : PassGeometry N K) (Qtilde : Fin N → ℕ) (n : Fin N)
    (q : Fin (Qtilde n)) :
    largeGridVec g Qtilde n q =
      g.smallLength n / 2 + (g.sx - g.smallLength n) / ((Qtilde n : ℝ) - 1) * (q.val : ℝ) := by
  rw [largeGridVec_def]

/-- Discrete large-timescale search set `\tilde{\mathcal{S}}_n`. -/
def largeGrid {N K : ℕ} (g : PassGeometry N K) (Qtilde : Fin N → ℕ) (n : Fin N) : Set ℝ :=
  Set.range (largeGridVec g Qtilde n)

theorem largeGrid_def {N K : ℕ} (g : PassGeometry N K) (Qtilde : Fin N → ℕ) (n : Fin N) :
    largeGrid g Qtilde n = Set.range (largeGridVec g Qtilde n) := by rw [largeGrid]

@[simp]
theorem mem_largeGrid_iff {N K : ℕ} (g : PassGeometry N K) (Qtilde : Fin N → ℕ) (n : Fin N)
    (t : ℝ) : t ∈ largeGrid g Qtilde n ↔ ∃ q : Fin (Qtilde n), largeGridVec g Qtilde n q = t := by
  rw [largeGrid_def, Set.mem_range]

theorem largeGrid_nonempty {N K : ℕ} (g : PassGeometry N K) (Qtilde : Fin N → ℕ) (n : Fin N)
    (hQ : 1 ≤ Qtilde n) : (largeGrid g Qtilde n).Nonempty :=
  ⟨largeGridVec g Qtilde n ⟨0, hQ⟩, mem_largeGrid_iff g Qtilde n _ |>.mpr ⟨⟨0, hQ⟩, rfl⟩⟩

/-- Every discrete search grid point lies in `largeRegion g n` whenever `2 ≤ Qtilde n` and
`g.IsValid`. -/
theorem largeGridVec_mem_largeRegion {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid)
    (Qtilde : Fin N → ℕ) {n : Fin N} (hQ : 2 ≤ Qtilde n) (q : Fin (Qtilde n)) :
    largeGridVec g Qtilde n q ∈ largeRegion g n := by
  rw [PassGeometry.isValid_def] at hg
  have hQpos : (0 : ℝ) < (Qtilde n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Qtilde n := by exact_mod_cast hQ
    linarith
  have hqmax : (q.val : ℝ) ≤ (Qtilde n : ℝ) - 1 := by
    have : (q.val : ℝ) + 1 ≤ Qtilde n := by exact_mod_cast q.isLt
    linarith
  have hstep : 0 ≤ (g.sx - g.smallLength n) / ((Qtilde n : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr (hg.2.2.2.1 n).2) hQpos.le
  refine (mem_largeRegion_iff g n _).mpr ⟨?_, ?_⟩
  · rw [largeGridVec_apply]; linarith [mul_nonneg hstep (Nat.cast_nonneg q.val)]
  · rw [largeGridVec_apply]; have hmul := mul_le_mul_of_nonneg_left hqmax hstep
    rw [div_mul_cancel₀ _ hQpos.ne'] at hmul; linarith

/-- The discrete large-timescale search set `\tilde{\mathcal{S}}_n` is contained in
`largeRegion g n` whenever `2 ≤ Qtilde n` and `g.IsValid`. -/
theorem largeGrid_subset_largeRegion {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid)
    (Qtilde : Fin N → ℕ) {n : Fin N} (hQ : 2 ≤ Qtilde n) :
    largeGrid g Qtilde n ⊆ largeRegion g n := by
  rintro t ht; rcases (mem_largeGrid_iff g Qtilde n t).mp ht with ⟨q, rfl⟩
  exact largeGridVec_mem_largeRegion hg Qtilde hQ q

/-- Vector `\tilde{h}_n(x_n^∘) ∈ ℂ^K`, the `n`-th column of `\bar{H}(x^∘)^H`. -/
def statColVec {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (x₀ : Fin N → ℝ)
    (n : Fin N) : Fin K → ℂ := fun k ↦ star (statChannelVec g p x₀ k n)

theorem statColVec_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K) (x₀ : Fin N → ℝ)
    (n : Fin N) : statColVec g p x₀ n = fun k ↦ star (statChannelVec g p x₀ k n) := by
  funext k; rw [statColVec]

@[simp]
theorem statColVec_apply {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    statColVec g p x₀ n k = star (statChannelVec g p x₀ k n) := by rw [statColVec_def]

theorem conjTranspose_statChannelMatrix_apply {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (k : Fin K) (n : Fin N) :
    (statChannelMatrix g p x₀)ᴴ k n = statColVec g p x₀ n k := by
  simp only [Matrix.conjTranspose_apply, statChannelMatrix_apply, statColVec_apply]

/-- Reduced statistical Gram matrix `\tilde{H}_n = ∑_{n' ≠ n} \tilde{h}_{n'} \tilde{h}_{n'}^H`
excluding PA `n`. -/
def statGramExcept {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) : Matrix (Fin K) (Fin K) ℂ :=
  ∑ n' ∈ Finset.univ.filter (· ≠ n),
    Matrix.vecMulVec (statColVec g p x₀ n') (star (statColVec g p x₀ n'))

theorem statGramExcept_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) :
    statGramExcept g p x₀ n = ∑ n' ∈ Finset.univ.filter (· ≠ n),
      Matrix.vecMulVec (statColVec g p x₀ n') (star (statColVec g p x₀ n')) := by
  rw [statGramExcept]

theorem statGramExcept_posSemidef {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) : (statGramExcept g p x₀ n).PosSemidef := by
  rw [statGramExcept_def]
  exact Finset.sum_induction _ (fun M : Matrix (Fin K) (Fin K) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun n' _ ↦ Matrix.posSemidef_vecMulVec_self_star _

theorem statGramExcept_isHermitian {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) : (statGramExcept g p x₀ n).IsHermitian :=
  (statGramExcept_posSemidef g p x₀ n).isHermitian

theorem distToUser_update_of_ne {N K : ℕ} (g : PassGeometry N K) (x₀ : Fin N → ℝ) {n n' : Fin N}
    (hne : n' ≠ n) (t : ℝ) (k : Fin K) :
    distToUser g (Function.update x₀ n t) k n' = distToUser g x₀ k n' := by
  rw [distToUser_def, distToUser_def, paPos_def, paPos_def, Function.update_of_ne hne]

theorem statChannelVec_update_of_ne {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) {n n' : Fin N} (hne : n' ≠ n) (t : ℝ) (k : Fin K) :
    statChannelVec g p (Function.update x₀ n t) k n' = statChannelVec g p x₀ k n' := by
  rw [statChannelVec_def, statChannelVec_def, distToUser_update_of_ne g x₀ hne t k,
    Function.update_of_ne hne]

theorem statColVec_update_of_ne {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) {n n' : Fin N} (hne : n' ≠ n) (t : ℝ) :
    statColVec g p (Function.update x₀ n t) n' = statColVec g p x₀ n' := by
  ext k; rw [statColVec_apply, statColVec_apply, statChannelVec_update_of_ne g p x₀ hne t k]

/-- `\tilde{H}_n` is independent of PA `n`'s position `x₀ n`. -/
theorem statGramExcept_update {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (t : ℝ) :
    statGramExcept g p (Function.update x₀ n t) n = statGramExcept g p x₀ n := by
  rw [statGramExcept_def, statGramExcept_def]
  exact Finset.sum_congr rfl fun n' hn' ↦ by
    rw [statColVec_update_of_ne g p x₀ (Finset.mem_filter.mp hn').2 t]

/-- Rank-one decomposition of `\bar{H}(x^∘)^H \bar{H}(x^∘)` around PA `n`. -/
theorem zfGram_statChannelMatrix_eq_add {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) :
    zfGram (statChannelMatrix g p x₀) =
      statGramExcept g p x₀ n +
        Matrix.vecMulVec (statColVec g p x₀ n) (star (statColVec g p x₀ n)) := by
  have hsum : zfGram (statChannelMatrix g p x₀) =
      ∑ n' : Fin N, Matrix.vecMulVec (statColVec g p x₀ n') (star (statColVec g p x₀ n')) := by
    ext k₁ k₂; rw [zfGram_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun n' _ ↦ by
      simp [Matrix.vecMulVec_apply, statChannelMatrix_apply, statColVec_apply]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun n' ↦ Matrix.vecMulVec (statColVec g p x₀ n') (star (statColVec g p x₀ n')))
    (Finset.mem_univ n)
  have herase : Finset.univ.erase n = Finset.univ.filter (· ≠ n) := by ext n'; simp [and_comm]
  rw [herase] at hsplit; rw [hsum, statGramExcept_def, ← hsplit, add_comm]

theorem zfGram_statChannelMatrix_posDef_of_except {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) :
    (zfGram (statChannelMatrix g p x₀)).PosDef := by
  rw [zfGram_statChannelMatrix_eq_add g p x₀ n]; exact hHn.add_vecMulVec_self_star _

/-- Sherman-Morrison rank-one update formula for `(\bar{H}(x^∘)^H \bar{H}(x^∘))⁻¹`. -/
theorem zfGram_statChannelMatrix_inv_eq_sherman {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) :
    let Hn := statGramExcept g p x₀ n
    let hn := statColVec g p x₀ n
    (zfGram (statChannelMatrix g p x₀))⁻¹ =
      Hn⁻¹ - (1 + star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn))⁻¹ •
        Matrix.vecMulVec (Hn⁻¹ *ᵥ hn) (star hn ᵥ* Hn⁻¹) := by
  intro Hn hn; rw [zfGram_statChannelMatrix_eq_add g p x₀ n]
  exact hHn.inv_add_vecMulVec_self_star hn

/-- Sherman-Morrison denominator `1 + \tilde{h}_n^H \tilde{H}_n⁻¹ \tilde{h}_n` is real. -/
theorem sherman_denom_im_eq_zero {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (hHn : (statGramExcept g p x₀ n).PosDef) :
    let Hn := statGramExcept g p x₀ n
    let hn := statColVec g p x₀ n
    (1 + star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn)).im = 0 := by
  intro Hn hn; rw [Complex.add_im, Complex.one_im, zero_add]
  exact hHn.inv.isHermitian.im_star_dotProduct_mulVec_self hn

/-- Sherman-Morrison denominator has strictly positive real part `≥ 1`. -/
theorem sherman_denom_re_pos {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (hHn : (statGramExcept g p x₀ n).PosDef) :
    let Hn := statGramExcept g p x₀ n
    let hn := statColVec g p x₀ n
    0 < (1 + star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn)).re := by
  intro Hn hn; rw [Complex.add_re, Complex.one_re]
  have hnonneg : 0 ≤ (star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn)).re := hHn.inv.posSemidef.re_dotProduct_nonneg hn
  linarith

/-- Sherman-Morrison numerator `\tilde{h}_n^H \tilde{H}_n⁻² \tilde{h}_n` is real. -/
theorem sherman_num_im_eq_zero {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (hHn : (statGramExcept g p x₀ n).PosDef) :
    let Hn := statGramExcept g p x₀ n
    let hn := statColVec g p x₀ n
    (star hn ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn)).im = 0 := by
  intro Hn hn; rw [show Hn⁻¹ * Hn⁻¹ = (Hn⁻¹)ᴴ * Hn⁻¹ from by rw [hHn.inv.isHermitian.eq]]
  exact (Matrix.posSemidef_conjTranspose_mul_self Hn⁻¹).isHermitian.im_star_dotProduct_mulVec_self
    hn

/-- Sherman-Morrison numerator `\tilde{h}_n^H \tilde{H}_n⁻² \tilde{h}_n` has nonnegative real
part. -/
theorem sherman_num_re_nonneg {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (hHn : (statGramExcept g p x₀ n).PosDef) :
    let Hn := statGramExcept g p x₀ n
    let hn := statColVec g p x₀ n
    0 ≤ (star hn ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn)).re := by
  intro Hn hn; rw [show Hn⁻¹ * Hn⁻¹ = (Hn⁻¹)ᴴ * Hn⁻¹ from by rw [hHn.inv.isHermitian.eq]]
  exact (Matrix.posSemidef_conjTranspose_mul_self Hn⁻¹).re_dotProduct_nonneg hn

/-- Trace reduction of the Sherman-Morrison inverse update. -/
theorem trace_zfGram_statChannelMatrix_inv_eq_sub {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) :
    let Hn := statGramExcept g p x₀ n
    let hn := statColVec g p x₀ n
    ((zfGram (statChannelMatrix g p x₀))⁻¹).trace =
      Hn⁻¹.trace -
        (star hn ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn)) / (1 + star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn)) := by
  intro Hn hn
  have htr : (Matrix.vecMulVec (Hn⁻¹ *ᵥ hn) (star hn ᵥ* Hn⁻¹)).trace =
      star hn ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn) := by
    rw [Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [zfGram_statChannelMatrix_inv_eq_sherman g p x₀ n hHn, Matrix.trace_sub, Matrix.trace_smul,
    htr, smul_eq_mul, inv_mul_eq_div]

/-- Real-part trace reduction separating `Hn⁻¹.trace.re` from the real Sherman-Morrison
quotient. -/
theorem re_trace_zfGram_statChannelMatrix_inv_eq_sub {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) :
    let Hn := statGramExcept g p x₀ n
    let hn := statColVec g p x₀ n
    ((zfGram (statChannelMatrix g p x₀))⁻¹).trace.re =
      Hn⁻¹.trace.re -
        (star hn ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn)).re / (1 + (star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn)).re) := by
  intro Hn hn; rw [trace_zfGram_statChannelMatrix_inv_eq_sub g p x₀ n hHn, Complex.sub_re]
  congr 1
  have hden : 1 + star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn) = (((1 + (star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn)).re : ℝ) : ℂ)) :=
    Complex.ext (by simp) (by simpa using sherman_denom_im_eq_zero g p x₀ n hHn)
  rw [hden, Complex.div_ofReal_re]

/-- Pairwise coordinate-update trace comparison reduces to comparing the Sherman-Morrison
quotients with fixed `\tilde{H}_n` in reverse order. -/
theorem re_trace_zfGram_update_le_iff {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (hHn : (statGramExcept g p x₀ n).PosDef) (xn₁ xn₂ : ℝ) :
    let Hn := statGramExcept g p x₀ n
    let hn := fun t ↦ statColVec g p (Function.update x₀ n t) n
    ((zfGram (statChannelMatrix g p (Function.update x₀ n xn₁)))⁻¹).trace.re ≤
        ((zfGram (statChannelMatrix g p (Function.update x₀ n xn₂)))⁻¹).trace.re ↔
      (star (hn xn₂) ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn xn₂)).re /
          (1 + (star (hn xn₂) ⬝ᵥ (Hn⁻¹ *ᵥ hn xn₂)).re) ≤
        (star (hn xn₁) ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn xn₁)).re /
          (1 + (star (hn xn₁) ⬝ᵥ (Hn⁻¹ *ᵥ hn xn₁)).re) := by
  intro Hn hn
  have htr₁ := re_trace_zfGram_statChannelMatrix_inv_eq_sub g p (Function.update x₀ n xn₁) n
    (by rwa [statGramExcept_update])
  have htr₂ := re_trace_zfGram_statChannelMatrix_inv_eq_sub g p (Function.update x₀ n xn₂) n
    (by rwa [statGramExcept_update])
  dsimp only at htr₁ htr₂; rw [statGramExcept_update] at htr₁ htr₂
  rw [htr₁, htr₂, sub_le_sub_iff_left]

/-- Minimizing `Re(tr((\bar{H}(x^∘)^H \bar{H}(x^∘))⁻¹))` over `xn ∈ S` is equivalent to
maximizing the Sherman-Morrison quotient over `xn ∈ S`. -/
theorem re_trace_zfGram_update_isMinOn_iff_sherman {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (x₀ : Fin N → ℝ) (n : Fin N) (hHn : (statGramExcept g p x₀ n).PosDef)
    (S : Set ℝ) :
    let Hn := statGramExcept g p x₀ n
    let hn := fun t ↦ statColVec g p (Function.update x₀ n t) n
    (∃ xnOpt ∈ S, ∀ xn ∈ S,
      ((zfGram (statChannelMatrix g p (Function.update x₀ n xnOpt)))⁻¹).trace.re ≤
        ((zfGram (statChannelMatrix g p (Function.update x₀ n xn)))⁻¹).trace.re) ↔
    (∃ xnOpt ∈ S, ∀ xn ∈ S,
      (star (hn xn) ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn xn)).re /
          (1 + (star (hn xn) ⬝ᵥ (Hn⁻¹ *ᵥ hn xn)).re) ≤
        (star (hn xnOpt) ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn xnOpt)).re /
          (1 + (star (hn xnOpt) ⬝ᵥ (Hn⁻¹ *ᵥ hn xnOpt)).re)) := by
  intro Hn hn; constructor <;> rintro ⟨x, hx, h⟩ <;> refine ⟨x, hx, fun y hy ↦ ?_⟩
  · exact (re_trace_zfGram_update_le_iff g p x₀ n hHn x y).mp (h y hy)
  · exact (re_trace_zfGram_update_le_iff g p x₀ n hHn x y).mpr (h y hy)

/-- Pointwise element-wise search equivalence: a candidate `xnOpt ∈ S` maximizes `statRate`
along coordinate `n` over `S` iff it maximizes the Sherman-Morrison quotient over `S`. -/
theorem statRate_update_isMaxOn_iff_sherman {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) {P σsq : ℝ} (hP : 0 < P) (hσ : 0 < σsq) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) (S : Set ℝ) (xnOpt : ℝ) :
    let Hn := statGramExcept g p x₀ n
    let hn := fun t ↦ statColVec g p (Function.update x₀ n t) n
    (∀ xn ∈ S, statRate g p P σsq (Function.update x₀ n xn) ≤
        statRate g p P σsq (Function.update x₀ n xnOpt)) ↔
      (∀ xn ∈ S,
        (star (hn xn) ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn xn)).re /
            (1 + (star (hn xn) ⬝ᵥ (Hn⁻¹ *ᵥ hn xn)).re) ≤
          (star (hn xnOpt) ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn xnOpt)).re /
            (1 + (star (hn xnOpt) ⬝ᵥ (Hn⁻¹ *ᵥ hn xnOpt)).re)) := by
  intro Hn hn
  have hpos (t : ℝ) : (zfGram (statChannelMatrix g p (Function.update x₀ n t))).PosDef :=
    zfGram_statChannelMatrix_posDef_of_except g p (Function.update x₀ n t) n
      (by rwa [statGramExcept_update])
  exact ⟨fun h xn hxn ↦ (re_trace_zfGram_update_le_iff g p x₀ n hHn xnOpt xn).mp
      ((statRate_le_statRate_iff g p hP hσ (hpos xn) (hpos xnOpt)).mp (h xn hxn)),
    fun h xn hxn ↦ (statRate_le_statRate_iff g p hP hσ (hpos xn) (hpos xnOpt)).mpr
      ((re_trace_zfGram_update_le_iff g p x₀ n hHn xnOpt xn).mpr (h xn hxn))⟩

/-- Sherman-Morrison coordinate-update quotient for PA `n` at candidate position `t`. -/
def shermanQuot {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (t : ℝ) : ℝ :=
  let Hn := statGramExcept g p x₀ n
  let hn := statColVec g p (Function.update x₀ n t) n
  (star hn ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn)).re / (1 + (star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn)).re)

theorem shermanQuot_def {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (x₀ : Fin N → ℝ) (n : Fin N) (t : ℝ) :
    shermanQuot g p x₀ n t =
      let Hn := statGramExcept g p x₀ n
      let hn := statColVec g p (Function.update x₀ n t) n
      (star hn ⬝ᵥ ((Hn⁻¹ * Hn⁻¹) *ᵥ hn)).re / (1 + (star hn ⬝ᵥ (Hn⁻¹ *ᵥ hn)).re) := by
  rw [shermanQuot]

/-- Coordinate-wise large-timescale update of `x₀` at PA `n` maximizing `shermanQuot` over
`largeGrid g Qtilde n` when `1 ≤ Qtilde n` (leaving `x₀` unchanged if `Qtilde n = 0`). -/
def largeScaleUpdate {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) (n : Fin N) : Fin N → ℝ :=
  if hQ : 1 ≤ Qtilde n then
    Function.update x₀ n (largeGridVec g Qtilde n (Classical.choose
      (Finset.exists_max_image Finset.univ
        (fun q : Fin (Qtilde n) ↦ shermanQuot g p x₀ n (largeGridVec g Qtilde n q))
        ⟨⟨0, hQ⟩, Finset.mem_univ _⟩)))
  else x₀

private theorem largeScaleUpdate_eq_update {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) {n : Fin N}
    (hQ : 1 ≤ Qtilde n) :
    ∃ qOpt : Fin (Qtilde n),
      largeScaleUpdate g p Qtilde x₀ n = Function.update x₀ n (largeGridVec g Qtilde n qOpt) ∧
      ∀ xn ∈ largeGrid g Qtilde n,
        shermanQuot g p x₀ n xn ≤ shermanQuot g p x₀ n (largeGridVec g Qtilde n qOpt) := by
  let hEx := Finset.exists_max_image Finset.univ
    (fun q : Fin (Qtilde n) ↦ shermanQuot g p x₀ n (largeGridVec g Qtilde n q))
    ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
  refine ⟨Classical.choose hEx, by rw [largeScaleUpdate]; simp only [hQ, ↓reduceDIte], ?_⟩
  rintro xn hxn; rcases (mem_largeGrid_iff g Qtilde n xn).mp hxn with ⟨q, rfl⟩
  exact (Classical.choose_spec hEx).2 q (Finset.mem_univ q)

theorem largeScaleUpdate_apply_ne {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) {n m : Fin N} (hne : m ≠ n) :
    largeScaleUpdate g p Qtilde x₀ n m = x₀ m := by
  rw [largeScaleUpdate]; split_ifs <;> [rw [Function.update_of_ne hne]; rfl]

theorem largeScaleUpdate_mem_largeGrid {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) {n : Fin N} (hQ : 1 ≤ Qtilde n) :
    largeScaleUpdate g p Qtilde x₀ n n ∈ largeGrid g Qtilde n := by
  obtain ⟨qOpt, hupd, _⟩ := largeScaleUpdate_eq_update g p Qtilde x₀ hQ
  rw [hupd, Function.update_self]; exact (mem_largeGrid_iff g Qtilde n _).mpr ⟨qOpt, rfl⟩

theorem largeScaleUpdate_mem_largeRegion {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) {n : Fin N}
    (hQ : 2 ≤ Qtilde n) : largeScaleUpdate g p Qtilde x₀ n n ∈ largeRegion g n :=
  largeGrid_subset_largeRegion hg Qtilde hQ
    (largeScaleUpdate_mem_largeGrid g p Qtilde x₀ (by omega))

/-- `largeScaleUpdate` minimizes the inverse Gram trace over `largeGrid g Qtilde n`. -/
theorem trace_zfGram_largeScaleUpdate_isMin {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) (hQ : 1 ≤ Qtilde n) :
    ∀ xn ∈ largeGrid g Qtilde n,
      ((zfGram (statChannelMatrix g p (largeScaleUpdate g p Qtilde x₀ n)))⁻¹).trace.re ≤
        ((zfGram (statChannelMatrix g p (Function.update x₀ n xn)))⁻¹).trace.re := by
  intro xn hxn; obtain ⟨qOpt, hupd, hmax⟩ := largeScaleUpdate_eq_update g p Qtilde x₀ hQ
  rw [hupd]; exact (re_trace_zfGram_update_le_iff g p x₀ n hHn _ xn).mpr (hmax xn hxn)

/-- The inverse Gram trace after `largeScaleUpdate` equals its minimum over `largeGrid`. -/
theorem trace_zfGram_largeScaleUpdate_eq_inf {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) (hQ : 1 ≤ Qtilde n) :
    ((zfGram (statChannelMatrix g p (largeScaleUpdate g p Qtilde x₀ n)))⁻¹).trace.re =
      Finset.univ.inf' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ fun q : Fin (Qtilde n) ↦
        ((zfGram (statChannelMatrix g p
          (Function.update x₀ n (largeGridVec g Qtilde n q))))⁻¹).trace.re := by
  refine le_antisymm (Finset.le_inf' _ _ fun q _ ↦ trace_zfGram_largeScaleUpdate_isMin
    g p Qtilde x₀ n hHn hQ _ ((mem_largeGrid_iff g Qtilde n _).mpr ⟨q, rfl⟩)) ?_
  obtain ⟨qOpt, hupd, _⟩ := largeScaleUpdate_eq_update g p Qtilde x₀ hQ; rw [hupd]
  exact Finset.inf'_le _ (Finset.mem_univ qOpt)

/-- Coordinate-wise monotonicity of the inverse Gram trace under `largeScaleUpdate`. -/
theorem trace_zfGram_largeScaleUpdate_le {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) (hQ : 1 ≤ Qtilde n)
    (hx₀n : x₀ n ∈ largeGrid g Qtilde n) :
    ((zfGram (statChannelMatrix g p (largeScaleUpdate g p Qtilde x₀ n)))⁻¹).trace.re ≤
      ((zfGram (statChannelMatrix g p x₀))⁻¹).trace.re := by
  simpa only [Function.update_eq_self] using
    trace_zfGram_largeScaleUpdate_isMin g p Qtilde x₀ n hHn hQ (x₀ n) hx₀n

/-- Statistical ZF rate `statRate` is nondecreasing under `largeScaleUpdate`. -/
theorem statRate_largeScaleUpdate_ge {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq)
    (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) (n : Fin N)
    (hHn : (statGramExcept g p x₀ n).PosDef) (hQ : 1 ≤ Qtilde n)
    (hx₀n : x₀ n ∈ largeGrid g Qtilde n) :
    statRate g p P σsq x₀ ≤ statRate g p P σsq (largeScaleUpdate g p Qtilde x₀ n) := by
  obtain ⟨qOpt, hupd, _⟩ := largeScaleUpdate_eq_update g p Qtilde x₀ hQ
  have hpos2 : (zfGram (statChannelMatrix g p (largeScaleUpdate g p Qtilde x₀ n))).PosDef := by
    rw [hupd]; exact zfGram_statChannelMatrix_posDef_of_except g p _ n
      (by rwa [statGramExcept_update])
  exact statRate_le_statRate_of_trace_le g p hP hσ
    (zfGram_statChannelMatrix_posDef_of_except g p x₀ n hHn) hpos2
    (trace_zfGram_largeScaleUpdate_le g p Qtilde x₀ n hHn hQ hx₀n)

/-! ### 3. Alternating Coordinate Sweep and Algorithm 2 Large-Timescale Loop -/

private def largeScaleSweepUpTo {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) : ℕ → (Fin N → ℝ)
  | 0 => x₀
  | k + 1 =>
    let cur := largeScaleSweepUpTo g p Qtilde x₀ k
    if hk : k < N then largeScaleUpdate g p Qtilde cur ⟨k, hk⟩ else cur

/-- Full alternating coordinate-wise sweep applying `largeScaleUpdate` across `0, ..., N - 1`. -/
def largeScaleSweep {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) : Fin N → ℝ :=
  largeScaleSweepUpTo g p Qtilde x₀ N

private theorem largeScaleSweepUpTo_mem {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) (hQ : ∀ n, 1 ≤ Qtilde n) :
    ∀ k : ℕ, ∀ m : Fin N, m.val < k ∨ x₀ m ∈ largeGrid g Qtilde m →
      largeScaleSweepUpTo g p Qtilde x₀ k m ∈ largeGrid g Qtilde m
  | 0, _, hm => hm.resolve_left (by omega)
  | k + 1, m, hm => by
    rw [largeScaleSweepUpTo.eq_2]; split_ifs with hk
    · by_cases hmk : m.val = k
      · have heq : m = ⟨k, hk⟩ := Fin.ext hmk
        subst heq; exact largeScaleUpdate_mem_largeGrid g p Qtilde _ (hQ _)
      · rw [largeScaleUpdate_apply_ne g p Qtilde _ (fun h ↦ hmk (congrArg Fin.val h))]
        exact largeScaleSweepUpTo_mem g p Qtilde x₀ hQ k m (hm.imp (fun h ↦ by omega) id)
    · exact largeScaleSweepUpTo_mem g p Qtilde x₀ hQ k m
        (hm.imp (fun h ↦ by have := m.isLt; omega) id)

theorem largeScaleSweep_mem_largeGrid {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) (hQ : ∀ n, 1 ≤ Qtilde n) :
    ∀ n : Fin N, largeScaleSweep g p Qtilde x₀ n ∈ largeGrid g Qtilde n := fun n ↦
  largeScaleSweepUpTo_mem g p Qtilde x₀ hQ N n (Or.inl n.isLt)

theorem largeScaleSweep_mem_largeRegion {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ) (hQ : ∀ n, 2 ≤ Qtilde n) :
    ∀ n : Fin N, largeScaleSweep g p Qtilde x₀ n ∈ largeRegion g n := fun n ↦
  largeGrid_subset_largeRegion hg Qtilde (hQ n)
    (largeScaleSweep_mem_largeGrid g p Qtilde x₀ (fun m ↦ by have := hQ m; omega) n)

/-- A full coordinate sweep does not increase the inverse Gram trace when `PosDef` holds on the
grid. -/
theorem trace_zfGram_largeScaleSweep_le {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (hQ : ∀ n, 1 ≤ Qtilde n) (hx₀ : ∀ n, x₀ n ∈ largeGrid g Qtilde n)
    (hPos : ∀ x : Fin N → ℝ, (∀ m, x m ∈ largeGrid g Qtilde m) →
      ∀ n, (statGramExcept g p x n).PosDef) :
    ((zfGram (statChannelMatrix g p (largeScaleSweep g p Qtilde x₀)))⁻¹).trace.re ≤
      ((zfGram (statChannelMatrix g p x₀))⁻¹).trace.re := by
  have hle : ∀ k : ℕ, ((zfGram (statChannelMatrix g p
      (largeScaleSweepUpTo g p Qtilde x₀ k)))⁻¹).trace.re ≤
      ((zfGram (statChannelMatrix g p x₀))⁻¹).trace.re := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [largeScaleSweepUpTo.eq_2]; split_ifs with hk
      · have hgrid m := largeScaleSweepUpTo_mem g p Qtilde x₀ hQ k m (Or.inr (hx₀ m))
        exact (trace_zfGram_largeScaleUpdate_le g p Qtilde _ ⟨k, hk⟩
          (hPos _ hgrid ⟨k, hk⟩) (hQ ⟨k, hk⟩) (hgrid ⟨k, hk⟩)).trans ih
      · exact ih
  exact hle N

/-- A full coordinate sweep does not decrease `statRate` when `PosDef` holds on the grid. -/
theorem statRate_largeScaleSweep_ge {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq)
    (Qtilde : Fin N → ℕ) (x₀ : Fin N → ℝ)
    (hQ : ∀ n, 1 ≤ Qtilde n) (hx₀ : ∀ n, x₀ n ∈ largeGrid g Qtilde n)
    (hPos : ∀ x : Fin N → ℝ, (∀ m, x m ∈ largeGrid g Qtilde m) →
      ∀ n, (statGramExcept g p x n).PosDef) :
    statRate g p P σsq x₀ ≤ statRate g p P σsq (largeScaleSweep g p Qtilde x₀) := by
  by_cases hN : N = 0
  · subst hN; rw [largeScaleSweep, largeScaleSweepUpTo.eq_1]
  · let n0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    exact statRate_le_statRate_of_trace_le g p hP hσ
      (zfGram_statChannelMatrix_posDef_of_except g p x₀ n0 (hPos x₀ hx₀ n0))
      (zfGram_statChannelMatrix_posDef_of_except g p _ n0
        (hPos _ (largeScaleSweep_mem_largeGrid g p Qtilde x₀ hQ) n0))
      (trace_zfGram_largeScaleSweep_le g p Qtilde x₀ hQ hx₀ hPos)

private def alg2LargeStep {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (ε : ℝ) (state : (Fin N → ℝ) × Bool) : (Fin N → ℝ) × Bool :=
  if state.2 then state
  else
    let x' := largeScaleSweep g p Qtilde state.1
    let d := ((zfGram (statChannelMatrix g p state.1))⁻¹).trace.re -
      ((zfGram (statChannelMatrix g p x'))⁻¹).trace.re
    @ite _ (d < ε) (Classical.propDecidable _) (x', true) (x', false)

/-- State `(x^(t), stopped)` of Algorithm 2's large-timescale loop after `t` sweeps. -/
def alg2LargeState {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀ : Fin N → ℝ) : ℕ → (Fin N → ℝ) × Bool
  | 0 => (x₀, false)
  | t + 1 => alg2LargeStep g p Qtilde ε (alg2LargeState g p Qtilde ε x₀ t)

/-- Large-timescale PA positions after at most `maxIter` sweeps of Algorithm 2, halting early once
the inverse Gram trace decrease is `< ε`. -/
def alg2LargeLoop {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀ : Fin N → ℝ) (maxIter : ℕ) : Fin N → ℝ :=
  (alg2LargeState g p Qtilde ε x₀ maxIter).1

theorem alg2LargeLoop_zero {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀ : Fin N → ℝ) :
    alg2LargeLoop g p Qtilde ε x₀ 0 = x₀ := by rw [alg2LargeLoop, alg2LargeState.eq_1]

private theorem alg2LargeStep_fst {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (ε : ℝ) (s : (Fin N → ℝ) × Bool) :
    (alg2LargeStep g p Qtilde ε s).1 = if s.2 then s.1 else largeScaleSweep g p Qtilde s.1 := by
  rw [alg2LargeStep]; by_cases hs : s.2 = true
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl

theorem alg2LargeLoop_mem_largeGrid {N K : ℕ} (g : PassGeometry N K) (p : ChannelParams N K)
    (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀ : Fin N → ℝ) (hQ : ∀ n, 1 ≤ Qtilde n)
    (hx₀ : ∀ n, x₀ n ∈ largeGrid g Qtilde n) :
    ∀ t : ℕ, ∀ n : Fin N, alg2LargeLoop g p Qtilde ε x₀ t n ∈ largeGrid g Qtilde n
  | 0, n => by rw [alg2LargeLoop_zero]; exact hx₀ n
  | t + 1, n => by
    rw [alg2LargeLoop, alg2LargeState.eq_2, alg2LargeStep_fst]; split_ifs
    · exact alg2LargeLoop_mem_largeGrid g p Qtilde ε x₀ hQ hx₀ t n
    · exact largeScaleSweep_mem_largeGrid g p Qtilde _ hQ n

theorem alg2LargeLoop_mem_largeRegion {N K : ℕ} {g : PassGeometry N K} (hg : g.IsValid)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀ : Fin N → ℝ)
    (hQ : ∀ n, 2 ≤ Qtilde n) (hx₀ : ∀ n, x₀ n ∈ largeGrid g Qtilde n) :
    ∀ t : ℕ, ∀ n : Fin N, alg2LargeLoop g p Qtilde ε x₀ t n ∈ largeRegion g n := fun t n ↦
  largeGrid_subset_largeRegion hg Qtilde (hQ n)
    (alg2LargeLoop_mem_largeGrid g p Qtilde ε x₀ (fun m ↦ by have := hQ m; omega) hx₀ t n)

/-- Inverse Gram trace is monotonically nonincreasing along `alg2LargeLoop`. -/
theorem trace_zfGram_alg2LargeLoop_antitone {N K : ℕ} (g : PassGeometry N K)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀ : Fin N → ℝ)
    (hQ : ∀ n, 1 ≤ Qtilde n) (hx₀ : ∀ n, x₀ n ∈ largeGrid g Qtilde n)
    (hPos : ∀ x : Fin N → ℝ, (∀ m, x m ∈ largeGrid g Qtilde m) →
      ∀ n, (statGramExcept g p x n).PosDef) :
    Antitone (fun t ↦
      ((zfGram (statChannelMatrix g p (alg2LargeLoop g p Qtilde ε x₀ t)))⁻¹).trace.re) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  simp only [alg2LargeLoop, alg2LargeState.eq_2, alg2LargeStep_fst]
  split_ifs <;> [exact le_rfl; exact trace_zfGram_largeScaleSweep_le g p Qtilde _ hQ
    (alg2LargeLoop_mem_largeGrid g p Qtilde ε x₀ hQ hx₀ t) hPos]

/-- Statistical ZF rate `statRate` is monotonically nondecreasing along `alg2LargeLoop`. -/
theorem statRate_alg2LargeLoop_monotone {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq)
    (Qtilde : Fin N → ℕ) (ε : ℝ) (x₀ : Fin N → ℝ)
    (hQ : ∀ n, 1 ≤ Qtilde n) (hx₀ : ∀ n, x₀ n ∈ largeGrid g Qtilde n)
    (hPos : ∀ x : Fin N → ℝ, (∀ m, x m ∈ largeGrid g Qtilde m) →
      ∀ n, (statGramExcept g p x n).PosDef) :
    Monotone (fun t ↦ statRate g p P σsq (alg2LargeLoop g p Qtilde ε x₀ t)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  simp only [alg2LargeLoop, alg2LargeState.eq_2, alg2LargeStep_fst]
  split_ifs <;> [exact le_rfl; exact statRate_largeScaleSweep_ge g p hP hσ Qtilde _ hQ
    (alg2LargeLoop_mem_largeGrid g p Qtilde ε x₀ hQ hx₀ t) hPos]

/-- Finite termination of Algorithm 2's large-timescale loop for `0 < ε`. -/
theorem alg2LargeLoop_terminates {N K : ℕ} [NeZero K] (g : PassGeometry N K)
    (p : ChannelParams N K) (Qtilde : Fin N → ℕ) {ε : ℝ} (hε : 0 < ε) (x₀ : Fin N → ℝ)
    (hQ : ∀ n, 1 ≤ Qtilde n) (hx₀ : ∀ n, x₀ n ∈ largeGrid g Qtilde n)
    (hPos : ∀ x : Fin N → ℝ, (∀ m, x m ∈ largeGrid g Qtilde m) →
      ∀ n, (statGramExcept g p x n).PosDef) :
    ∃ T : ℕ, (alg2LargeState g p Qtilde ε x₀ T).2 = true ∧
      ∀ t ≥ T, alg2LargeLoop g p Qtilde ε x₀ t = alg2LargeLoop g p Qtilde ε x₀ T := by
  let tr : (Fin N → ℝ) → ℝ := fun x ↦ ((zfGram (statChannelMatrix g p x))⁻¹).trace.re
  have hdec : ∀ t : ℕ, (alg2LargeState g p Qtilde ε x₀ t).2 = false →
      tr (alg2LargeLoop g p Qtilde ε x₀ t) ≤ tr x₀ - (t : ℝ) * ε := fun t ↦ by
    induction t with
    | zero => intro _; simp [alg2LargeLoop_zero]
    | succ t ih =>
      intro hf; cases hst : (alg2LargeState g p Qtilde ε x₀ t).2
      · have hstep := hf; rw [alg2LargeState.eq_2, alg2LargeStep] at hstep
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hstep; split_ifs at hstep with hlt
        have hfst : alg2LargeLoop g p Qtilde ε x₀ (t + 1) =
            largeScaleSweep g p Qtilde (alg2LargeState g p Qtilde ε x₀ t).1 := by
          simp [alg2LargeLoop, alg2LargeState.eq_2, alg2LargeStep_fst, hst]
        have := ih hst; dsimp only [alg2LargeLoop] at this; rw [hfst]; push_cast
        linarith [not_lt.mp hlt]
      · rw [alg2LargeState.eq_2, alg2LargeStep] at hf; simp [hst] at hf
  have hnonneg : ∀ t : ℕ, 0 ≤ tr (alg2LargeLoop g p Qtilde ε x₀ t) := fun t ↦ by
    by_cases hN : N = 0
    · subst hN; simp [tr, zfGram_def]
    · let n0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
      exact (zfGram_inv_trace_re_pos (zfGram_statChannelMatrix_posDef_of_except g p _ n0
        (hPos _ (alg2LargeLoop_mem_largeGrid g p Qtilde ε x₀ hQ hx₀ t) n0))).le
  obtain ⟨T, hT⟩ := exists_nat_gt (tr x₀ / ε)
  have hT_true : (alg2LargeState g p Qtilde ε x₀ T).2 = true := by_contra fun hf ↦ by
    have hst := Bool.eq_false_iff.mpr hf
    have := hdec T hst; have := hnonneg T; have := (div_lt_iff₀ hε).mp hT; linarith
  have hconst : ∀ k : ℕ, alg2LargeState g p Qtilde ε x₀ (T + k) =
      alg2LargeState g p Qtilde ε x₀ T := Nat.rec rfl fun k ih ↦ by
    rw [Nat.add_succ, alg2LargeState.eq_2, ih, alg2LargeStep]; simp [hT_true]
  refine ⟨T, hT_true, fun t ht ↦ ?_⟩
  rw [← Nat.add_sub_of_le ht, alg2LargeLoop, hconst, alg2LargeLoop]

/-! ### 4. Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate 3-waveguide, 2-user PASS geometry. -/
def sampleSearchGeometry : PassGeometry 3 2 where
  sx := 20; sy := 20; height := 3; yCoord := ![0, 10, 5]; smallLength := ![2, 2, 2]
  userPos := ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![10, 10, 0]]

theorem sampleSearchGeometry_def :
    sampleSearchGeometry =
      ⟨20, 20, 3, ![0, 10, 5], ![2, 2, 2],
        ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![10, 10, 0]]⟩ := by
  rw [sampleSearchGeometry]

theorem sampleSearchGeometry_isValid : sampleSearchGeometry.IsValid := by
  rw [PassGeometry.isValid_def, sampleSearchGeometry]
  exact ⟨by norm_num, by norm_num, fun n ↦ by fin_cases n <;> norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun k ↦ by fin_cases k <;> simp; norm_num⟩

/-- Non-degenerate 3-waveguide, 2-user channel parameters with `α = 2`. -/
def sampleSearchParams : ChannelParams 3 2 where
  wavelength := 1 / 100; waveIndex := 7 / 5; refGain := 1 / 10000; pathLossExp := 2
  powerScale := ![1, 1, 1]; ricianFactor := fun _ _ ↦ 10; numPaths := fun _ _ ↦ 4

theorem sampleSearchParams_def :
    sampleSearchParams =
      ⟨1 / 100, 7 / 5, 1 / 10000, 2, ![1, 1, 1], fun _ _ ↦ 10, fun _ _ ↦ 4⟩ := by
  rw [sampleSearchParams]

theorem sampleSearchParams_isValid : sampleSearchParams.IsValid := by
  rw [ChannelParams.isValid_def, sampleSearchParams]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

/-- Feasible large-timescale PA positions `x₀ = ![1, 10, 5]`. -/
def sampleSearchX₀ : Fin 3 → ℝ := ![1, 10, 5]

theorem sampleSearchX₀_mem_largeRegion (n : Fin 3) :
    sampleSearchX₀ n ∈ largeRegion sampleSearchGeometry n := by
  rw [mem_largeRegion_iff, sampleSearchGeometry, sampleSearchX₀]; fin_cases n <;> norm_num

private theorem norm_sq_statColVec_sample (x : Fin 3 → ℝ) (k : Fin 2) (n : Fin 3) :
    ‖statColVec sampleSearchGeometry sampleSearchParams x n k‖ ^ 2 =
      (1 / 11000 : ℝ) * (distToUser sampleSearchGeometry x k n ^ 2)⁻¹ := by
  rw [statColVec_apply, norm_star, statChannelVec_def]
  have hps : sampleSearchParams.powerScale n = 1 := by
    rw [sampleSearchParams]; fin_cases n <;> rfl
  have hd := distToUser_nonneg sampleSearchGeometry x k n
  rw [hps, show sampleSearchParams.refGain = 1 / 10000 from rfl,
    show sampleSearchParams.pathLossExp = 2 from rfl,
    show sampleSearchParams.ricianFactor k n = 10 from rfl, mul_one, norm_mul,
    Complex.norm_real, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) from by norm_num, Real.rpow_intCast, _root_.zpow_neg,
    zpow_two]
  ring

private theorem posDef_two_vecMulVec {a b : Fin 2 → ℂ}
    (hdet : ‖star (a 0) * star (b 1)‖ ^ 2 ≠ ‖star (a 1) * star (b 0)‖ ^ 2) :
    (Matrix.vecMulVec a (star a) + Matrix.vecMulVec b (star b)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ((Matrix.posSemidef_vecMulVec_self_star a).add
    (Matrix.posSemidef_vecMulVec_self_star b)).isHermitian fun z hz ↦ ?_
  have hterm (v : Fin 2 → ℂ) :
      star z ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ z) = ((‖star v ⬝ᵥ z‖ ^ 2 : ℝ) : ℂ) := by
    have heq : star z ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ z) =
        (star v ⬝ᵥ z) * star (star v ⬝ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two,
        Pi.star_apply, star_add, star_mul, star_star]; ring
    rw [heq, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hdet_ne : star (a 0) * star (b 1) - star (a 1) * star (b 0) ≠ 0 :=
    fun h0 ↦ hdet (by rw [sub_eq_zero.mp h0])
  have hpos_real : 0 < ‖star a ⬝ᵥ z‖ ^ 2 + ‖star b ⬝ᵥ z‖ ^ 2 := by
    by_contra hle
    have hdot0 : star a ⬝ᵥ z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [not_lt.mp hle, sq_nonneg ‖star b ⬝ᵥ z‖, sq_nonneg ‖star a ⬝ᵥ z‖]))
    have hdot1 : star b ⬝ᵥ z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith [not_lt.mp hle, sq_nonneg ‖star a ⬝ᵥ z‖, sq_nonneg ‖star b ⬝ᵥ z‖]))
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at hdot0 hdot1
    have hz0 : (star (a 0) * star (b 1) - star (a 1) * star (b 0)) * z 0 = 0 := by
      linear_combination star (b 1) * hdot0 - star (a 1) * hdot1
    have hz1 : (star (a 0) * star (b 1) - star (a 1) * star (b 0)) * z 1 = 0 := by
      linear_combination star (a 0) * hdot1 - star (b 0) * hdot0
    exact hz (funext fun k ↦ by fin_cases k <;> exact (mul_eq_zero.mp ‹_›).resolve_left hdet_ne)
  rw [Matrix.add_mulVec, dotProduct_add, hterm a, hterm b, ← Complex.ofReal_add, RCLike.pos_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hpos_real, trivial⟩

private theorem sample_statGramExcept_posDef_of_ne (x : Fin 3 → ℝ) (n a b : Fin 3) (hab : a ≠ b)
    (hfilt : Finset.univ.filter (· ≠ n) = {a, b})
    (hd : distToUser sampleSearchGeometry x 0 a ^ 2 *
        distToUser sampleSearchGeometry x 1 b ^ 2 ≠
      distToUser sampleSearchGeometry x 1 a ^ 2 *
        distToUser sampleSearchGeometry x 0 b ^ 2) :
    (statGramExcept sampleSearchGeometry sampleSearchParams x n).PosDef := by
  rw [statGramExcept_def, hfilt, Finset.sum_pair hab]
  refine posDef_two_vecMulVec fun heq ↦ hd ?_
  simp only [norm_mul, norm_star, mul_pow, norm_sq_statColVec_sample] at heq
  have hpos (k : Fin 2) (m : Fin 3) : 0 < distToUser sampleSearchGeometry x k m ^ 2 := by
    have h3 : 0 < (sampleSearchGeometry.height - (sampleSearchGeometry.userPos k).ofLp 2) ^ 2 :=
      by rw [sampleSearchGeometry]; fin_cases k <;> norm_num
    rw [distToUser_sq]; positivity
  field_simp [(hpos 0 a).ne', (hpos 1 b).ne', (hpos 1 a).ne', (hpos 0 b).ne'] at heq
  simp only [one_div] at heq; exact _root_.inv_inj.mp heq

private theorem sample_dist_sq_eval (x : Fin 3 → ℝ) :
    (distToUser sampleSearchGeometry x 0 0 ^ 2 = (x 0 - 1) ^ 2 + 9 ∧
      distToUser sampleSearchGeometry x 1 0 ^ 2 = (x 0 - 10) ^ 2 + 109) ∧
    (distToUser sampleSearchGeometry x 0 1 ^ 2 = (x 1 - 1) ^ 2 + 109 ∧
      distToUser sampleSearchGeometry x 1 1 ^ 2 = (x 1 - 10) ^ 2 + 9) ∧
    (distToUser sampleSearchGeometry x 0 2 ^ 2 = (x 2 - 1) ^ 2 + 34 ∧
      distToUser sampleSearchGeometry x 1 2 ^ 2 = (x 2 - 10) ^ 2 + 34) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> · rw [distToUser_sq, sampleSearchGeometry]; simp; ring

theorem sampleSearch_statGramExcept_posDef_all (n : Fin 3) :
    (statGramExcept sampleSearchGeometry sampleSearchParams sampleSearchX₀ n).PosDef := by
  obtain ⟨⟨h00, h10⟩, ⟨h01, h11⟩, ⟨h02, h12⟩⟩ := sample_dist_sq_eval sampleSearchX₀
  fin_cases n
  · refine sample_statGramExcept_posDef_of_ne sampleSearchX₀ 0 1 2 (by decide) (by decide) ?_
    rw [h01, h11, h02, h12, sampleSearchX₀]; norm_num
  · refine sample_statGramExcept_posDef_of_ne sampleSearchX₀ 1 0 2 (by decide) (by decide) ?_
    rw [h00, h10, h02, h12, sampleSearchX₀]; norm_num
  · refine sample_statGramExcept_posDef_of_ne sampleSearchX₀ 2 0 1 (by decide) (by decide) ?_
    rw [h00, h10, h01, h11, sampleSearchX₀]; norm_num

/-- For `N = 3, K = 2`, the reduced Gram matrix `\tilde{H}_2` excluding PA `2` is positive
definite on `sampleSearchGeometry`, `sampleSearchParams`, `sampleSearchX₀`. -/
theorem sampleSearch_statGramExcept_posDef :
    (statGramExcept sampleSearchGeometry sampleSearchParams sampleSearchX₀ 2).PosDef :=
  sampleSearch_statGramExcept_posDef_all 2

theorem sampleSearch_zfGram_posDef :
    (zfGram (statChannelMatrix sampleSearchGeometry sampleSearchParams sampleSearchX₀)).PosDef :=
  zfGram_statChannelMatrix_posDef_of_except
    sampleSearchGeometry sampleSearchParams sampleSearchX₀ 2 sampleSearch_statGramExcept_posDef

/-- 19-point discrete grid resolution giving integer positions `1, 2, ..., 19`. -/
def sampleSearchQtilde19 : Fin 3 → ℕ := fun _ ↦ 19

theorem sampleSearchX₀_mem_largeGrid19 (n : Fin 3) :
    sampleSearchX₀ n ∈ largeGrid sampleSearchGeometry sampleSearchQtilde19 n := by
  rw [mem_largeGrid_iff]; fin_cases n <;>
    [refine ⟨⟨0, by decide⟩, ?_⟩; refine ⟨⟨9, by decide⟩, ?_⟩;
      refine ⟨⟨4, by decide⟩, ?_⟩] <;>
    · rw [largeGridVec_apply]; dsimp [sampleSearchQtilde19]
      rw [sampleSearchGeometry, sampleSearchX₀]; norm_num

/-- Joint instantiation of `largeScaleUpdate` feasibility, inverse-trace minimization, and
`statRate` monotonicity on `sampleSearchX₀` with `Qtilde = 19`. -/
theorem sampleSearch_largeScaleUpdate_joint (n : Fin 3) :
    let P : ℝ := 1 / 100
    let σsq : ℝ := 1 / 10 ^ 12
    let x' := largeScaleUpdate sampleSearchGeometry sampleSearchParams sampleSearchQtilde19
      sampleSearchX₀ n
    sampleSearchGeometry.IsValid ∧ sampleSearchParams.IsValid ∧
    (∀ m, sampleSearchX₀ m ∈ largeGrid sampleSearchGeometry sampleSearchQtilde19 m) ∧
    (statGramExcept sampleSearchGeometry sampleSearchParams sampleSearchX₀ n).PosDef ∧
    x' n ∈ largeRegion sampleSearchGeometry n ∧
    ((zfGram (statChannelMatrix sampleSearchGeometry sampleSearchParams x'))⁻¹).trace.re ≤
      ((zfGram (statChannelMatrix sampleSearchGeometry sampleSearchParams
        sampleSearchX₀))⁻¹).trace.re ∧
    statRate sampleSearchGeometry sampleSearchParams P σsq sampleSearchX₀ ≤
      statRate sampleSearchGeometry sampleSearchParams P σsq x' := by
  intro P σsq x'
  have hQ1 : 1 ≤ sampleSearchQtilde19 n := by dsimp [sampleSearchQtilde19]; decide
  have hQ2 : 2 ≤ sampleSearchQtilde19 n := by dsimp [sampleSearchQtilde19]; decide
  exact ⟨sampleSearchGeometry_isValid, sampleSearchParams_isValid, sampleSearchX₀_mem_largeGrid19,
    sampleSearch_statGramExcept_posDef_all n, largeScaleUpdate_mem_largeRegion
      sampleSearchGeometry_isValid sampleSearchParams sampleSearchQtilde19 sampleSearchX₀ hQ2,
    trace_zfGram_largeScaleUpdate_le _ _ _ _ n (sampleSearch_statGramExcept_posDef_all n) hQ1
      (sampleSearchX₀_mem_largeGrid19 n),
    statRate_largeScaleUpdate_ge _ _ (by norm_num [P]) (by norm_num [σsq]) _ _ n
      (sampleSearch_statGramExcept_posDef_all n) hQ1 (sampleSearchX₀_mem_largeGrid19 n)⟩

/-- Coarse 3-point grid resolution `{1, 10, 19}` per PA. -/
def sampleSearchQtilde3 : Fin 3 → ℕ := fun _ ↦ 3

theorem sampleSearchQtilde3_def : sampleSearchQtilde3 = fun _ ↦ 3 := by
  funext _; rw [sampleSearchQtilde3]

/-- Initial grid vector `![1, 10, 19]` on the 3-point discrete search grid. -/
def sampleSearchGridX₀ : Fin 3 → ℝ := ![1, 10, 19]

theorem sampleSearchGridX₀_def : sampleSearchGridX₀ = ![1, 10, 19] := by
  rw [sampleSearchGridX₀]

theorem sampleSearchGridX₀_mem_largeGrid3 (n : Fin 3) :
    sampleSearchGridX₀ n ∈ largeGrid sampleSearchGeometry sampleSearchQtilde3 n := by
  rw [mem_largeGrid_iff]
  refine ⟨⟨n.val, by dsimp [sampleSearchQtilde3]; exact n.isLt⟩, ?_⟩
  rw [largeGridVec_apply]; dsimp [sampleSearchQtilde3]
  rw [sampleSearchGeometry, sampleSearchGridX₀]; fin_cases n <;> norm_num

private theorem sample_grid3_cases {x : Fin 3 → ℝ} {m : Fin 3}
    (hm : x m ∈ largeGrid sampleSearchGeometry sampleSearchQtilde3 m) :
    x m = 1 ∨ x m = 10 ∨ x m = 19 := by
  rcases (mem_largeGrid_iff _ _ _ _).mp hm with ⟨q, hq⟩
  rw [← hq, largeGridVec_apply]; dsimp [sampleSearchQtilde3]; rw [sampleSearchGeometry]
  have hqlt : q.val < 3 := q.isLt
  rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 by omega) with hq0 | hq0 | hq0 <;>
    fin_cases m <;> simp [hq0] <;> norm_num

/-- Every configuration on `{1, 10, 19}³` maintains positive-definite reduced Gram matrices. -/
theorem sampleSearch_grid3_statGramExcept_posDef (x : Fin 3 → ℝ)
    (hx : ∀ m, x m ∈ largeGrid sampleSearchGeometry sampleSearchQtilde3 m) (n : Fin 3) :
    (statGramExcept sampleSearchGeometry sampleSearchParams x n).PosDef := by
  obtain ⟨⟨h00, h10⟩, ⟨h01, h11⟩, ⟨h02, h12⟩⟩ := sample_dist_sq_eval x
  fin_cases n
  · refine sample_statGramExcept_posDef_of_ne x 0 1 2 (by decide) (by decide) ?_
    rw [h01, h11, h02, h12]; rcases sample_grid3_cases (hx 1) with h1 | h1 | h1 <;>
      rcases sample_grid3_cases (hx 2) with h2 | h2 | h2 <;> rw [h1, h2] <;> norm_num
  · refine sample_statGramExcept_posDef_of_ne x 1 0 2 (by decide) (by decide) ?_
    rw [h00, h10, h02, h12]; rcases sample_grid3_cases (hx 0) with h0 | h0 | h0 <;>
      rcases sample_grid3_cases (hx 2) with h2 | h2 | h2 <;> rw [h0, h2] <;> norm_num
  · refine sample_statGramExcept_posDef_of_ne x 2 0 1 (by decide) (by decide) ?_
    rw [h00, h10, h01, h11]; rcases sample_grid3_cases (hx 0) with h0 | h0 | h0 <;>
      rcases sample_grid3_cases (hx 1) with h1 | h1 | h1 <;> rw [h0, h1] <;> norm_num

/-- Joint instantiation of `alg2LargeLoop` feasibility, trace monotonicity, `statRate`
monotonicity, and finite termination on `sampleSearchGridX₀` with `Qtilde = 3`. -/
theorem sampleSearch_alg2LargeLoop_joint {ε : ℝ} (hε : 0 < ε) :
    let P : ℝ := 1 / 100
    let σsq : ℝ := 1 / 10 ^ 12
    let loop := alg2LargeLoop sampleSearchGeometry sampleSearchParams sampleSearchQtilde3 ε
      sampleSearchGridX₀
    sampleSearchGeometry.IsValid ∧ sampleSearchParams.IsValid ∧
    (∀ t n, loop t n ∈ largeGrid sampleSearchGeometry sampleSearchQtilde3 n ∧
      loop t n ∈ largeRegion sampleSearchGeometry n) ∧
    (∀ t, (zfGram (statChannelMatrix sampleSearchGeometry sampleSearchParams (loop t))).PosDef) ∧
    Antitone (fun t ↦ ((zfGram
      (statChannelMatrix sampleSearchGeometry sampleSearchParams (loop t)))⁻¹).trace.re) ∧
    Monotone (fun t ↦ statRate sampleSearchGeometry sampleSearchParams P σsq (loop t)) ∧
    ∃ T : ℕ,
      (alg2LargeState sampleSearchGeometry sampleSearchParams sampleSearchQtilde3 ε
        sampleSearchGridX₀ T).2 = true ∧
      ∀ t ≥ T, loop t = loop T := by
  intro P σsq loop
  have hQ1 : ∀ n, 1 ≤ sampleSearchQtilde3 n := fun _ ↦ by dsimp [sampleSearchQtilde3]; decide
  have hQ2 : ∀ n, 2 ≤ sampleSearchQtilde3 n := fun _ ↦ by dsimp [sampleSearchQtilde3]; decide
  have hgrid := alg2LargeLoop_mem_largeGrid sampleSearchGeometry sampleSearchParams
    sampleSearchQtilde3 ε sampleSearchGridX₀ hQ1 sampleSearchGridX₀_mem_largeGrid3
  exact ⟨sampleSearchGeometry_isValid, sampleSearchParams_isValid,
    fun t n ↦ ⟨hgrid t n, alg2LargeLoop_mem_largeRegion sampleSearchGeometry_isValid
      sampleSearchParams sampleSearchQtilde3 ε sampleSearchGridX₀ hQ2
      sampleSearchGridX₀_mem_largeGrid3 t n⟩,
    fun t ↦ zfGram_statChannelMatrix_posDef_of_except _ _ (loop t) 0
      (sampleSearch_grid3_statGramExcept_posDef (loop t) (hgrid t) 0),
    trace_zfGram_alg2LargeLoop_antitone _ _ _ ε _ hQ1 sampleSearchGridX₀_mem_largeGrid3
      sampleSearch_grid3_statGramExcept_posDef,
    statRate_alg2LargeLoop_monotone _ _ (by norm_num [P]) (by norm_num [σsq]) _ ε _ hQ1
      sampleSearchGridX₀_mem_largeGrid3 sampleSearch_grid3_statGramExcept_posDef,
    alg2LargeLoop_terminates _ _ _ hε _ hQ1 sampleSearchGridX₀_mem_largeGrid3
      sampleSearch_grid3_statGramExcept_posDef⟩

end Papers.arxiv_2610_30670

end
