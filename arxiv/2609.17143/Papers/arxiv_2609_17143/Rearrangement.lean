module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.EReal.Operations
public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Function.MaximalRearrangement

import PaperLib.Data.EReal.ENNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Rearrangement and Distribution Function of Extended-Real Sequences

Formalizes Section 2 of Hanuš Kameník, *On certain fine properties of sequence spaces*
(`arXiv:2609.17143`), over `(ℕ, Measure.count)` with 0-based index `n : ℕ` corresponding to the
`(n + 1)`-th term of a 1-indexed sequence `{a_n}_{n=1}^∞ : ℕ → ℝ*`.

## Main declarations

* `Papers.arxiv_2609_17143.MeasurableSeq`: space `𝓜 = (ℕ → EReal)` of extended-real sequences.
* `Papers.arxiv_2609_17143.distFn`: distribution function `a_*(λ) = m({n : |a_n| > λ})`.
* `Papers.arxiv_2609_17143.rearrFn`: continuous decreasing rearrangement `a*(t)` via
  `MeasureTheory.Measure.decreasingRearrangement` on `(ℕ, Measure.count)`.
* `Papers.arxiv_2609_17143.rearrSeq`, `Papers.arxiv_2609_17143.rearrMeasSeq`: sequence
  decreasing rearrangement `a*_n = a*(n)` valued in `ℝ≥0∞` and coerced into `𝓜`.
* `Papers.arxiv_2609_17143.maxSeq`: maximal sequence `a**_n = (n + 1)⁻¹ ∑_{k=0}^n a*_k`,
  bridged to `MeasureTheory.Measure.maximalRearrangement`.
* `Papers.arxiv_2609_17143.rearrSeq_add_le`, `Papers.arxiv_2609_17143.maxSeq_add_le`:
  dilation quasi-subadditivity of `a*` and exact subadditivity of `a**`.
* `Papers.arxiv_2609_17143.rearrSeq_of_antitone`,
  `Papers.arxiv_2609_17143.rearrSeq_eq_iSup_iInf`,
  `Papers.arxiv_2609_17143.rearrSeq_mono_of_nonneg`,
  `Papers.arxiv_2609_17143.tendsto_rearrSeq_of_monotone`: Proposition 2.1(i)–(iv).
* `Papers.arxiv_2609_17143.tsum_abs_mul_le_tsum_rearrSeq_mul`: discrete Hardy–Littlewood
  rearrangement inequality `∑ |a_n b_n| ≤ ∑ a*_n b*_n`.

## Source correspondence

* Section 2 (`body.tex:23-64`): `MeasurableSeq`, `distFn`, `rearrFn`, `rearrSeq`, `maxSeq`,
  `rearrFn_eq_iInf_distFn`, `rearrSeq_add_le`, `maxSeq_add_le`.
* `\label{P:Properties-of-rearrangement}` (`body.tex:67-76`):
  `rearrSeq_of_antitone`,
  `rearrSeq_eq_iSup_iInf`,
  `rearrSeq_mono_of_nonneg`,
  `tendsto_rearrSeq_of_monotone`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- The ambient space `𝓜` of extended-real-valued sequences `ℕ → EReal`,
indexed from `0` so index `n : ℕ` represents the `(n + 1)`-th entry of `{a_n}_{n=1}^∞`. -/
abbrev MeasurableSeq : Type := ℕ → EReal

/-- Coordinatewise extended-nonnegative absolute value `n ↦ |a_n| ∈ [0, ∞]` of `a ∈ 𝓜`. -/
def enormSeq (a : MeasurableSeq) (n : ℕ) : ℝ≥0∞ := (a n).abs

theorem enormSeq_def (a : MeasurableSeq) : enormSeq a = fun n ↦ (a n).abs := (rfl)

@[simp, grind =]
theorem enormSeq_apply (a : MeasurableSeq) (n : ℕ) : enormSeq a n = (a n).abs := (rfl)

/-- The coordinatewise modulus of the zero sequence vanishes identically. -/
@[simp]
theorem enormSeq_zero : enormSeq 0 = 0 := by
  ext n; simp [enormSeq_apply]

/-- Absolute value of a coerced `ℝ≥0∞` in `EReal` equals itself. -/
@[local simp]
theorem ereal_abs_coe_ennreal (x : ℝ≥0∞) : (x : EReal).abs = x := by
  induction x using ENNReal.recTopCoe with
  | top => rfl
  | coe r =>
      change ((r : ℝ) : EReal).abs = (r : ℝ≥0∞)
      rw [EReal.abs_def, abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- For a non-negative coordinate `0 ≤ a k`, `enormSeq a k` coincides with `(a k).toENNReal`. -/
theorem enormSeq_eq_toENNReal {a : MeasurableSeq} {k : ℕ} (hk : 0 ≤ a k) :
    enormSeq a k = (a k).toENNReal := by
  cases h : a k with
  | bot => exact absurd (h ▸ hk) (by simp)
  | top => rw [enormSeq_apply, h]; rfl
  | coe r =>
      have hr : 0 ≤ r := by simpa [h] using hk
      rw [enormSeq_apply, h, EReal.abs_def, abs_of_nonneg hr]
      rfl

/-- Coordinatewise absolute value sequence `|a| ∈ 𝓜` (`n ↦ ((a n).abs : EReal)`). -/
def absSeq (a : MeasurableSeq) : MeasurableSeq := fun n ↦ ((a n).abs : EReal)

theorem absSeq_def (a : MeasurableSeq) : absSeq a = fun n ↦ ((a n).abs : EReal) := (rfl)

@[simp, grind =]
theorem absSeq_apply (a : MeasurableSeq) (n : ℕ) : absSeq a n = ((a n).abs : EReal) := (rfl)

/-- Every entry of `absSeq a` is non-negative in `EReal`. -/
theorem absSeq_nonneg (a : MeasurableSeq) (n : ℕ) : 0 ≤ absSeq a n := by
  rw [absSeq_apply]
  exact EReal.coe_ennreal_nonneg _

/-- Taking the coordinatewise modulus is idempotent with respect to `absSeq`. -/
@[simp]
theorem enormSeq_absSeq (a : MeasurableSeq) : enormSeq (absSeq a) = enormSeq a := by
  ext n; simp [enormSeq_apply, absSeq_apply]

/-- Real scalar multiplication `(c, a) ↦ (n ↦ (c : EReal) * a n)` on `𝓜`, sending `0 • a` to `0`
even at infinite coordinates (`(0 : EReal) * ⊤ = 0`). -/
def seqSMul (c : ℝ) (a : MeasurableSeq) : MeasurableSeq := fun n ↦ (c : EReal) * a n

theorem seqSMul_def (c : ℝ) (a : MeasurableSeq) : seqSMul c a = fun n ↦ (c : EReal) * a n := (rfl)

@[simp, grind =]
theorem seqSMul_apply (c : ℝ) (a : MeasurableSeq) (n : ℕ) :
    seqSMul c a n = (c : EReal) * a n := (rfl)

/-- Scaling any sequence by `0` gives the zero sequence. -/
@[simp]
theorem seqSMul_zero (a : MeasurableSeq) : seqSMul 0 a = 0 := by
  ext n; simp [seqSMul_apply]

/-- Scaling any sequence by `1` leaves it unchanged. -/
@[simp]
theorem seqSMul_one (a : MeasurableSeq) : seqSMul 1 a = a := by
  ext n; simp [seqSMul_apply]

/-- Scaling the zero sequence by any real scalar gives the zero sequence. -/
@[simp]
theorem seqSMul_zero_right (c : ℝ) : seqSMul c 0 = 0 := by
  ext n; simp [seqSMul_apply]

/-- Homogeneity of `enormSeq` under real scalar multiplication. -/
theorem enormSeq_seqSMul (c : ℝ) (a : MeasurableSeq) (n : ℕ) :
    enormSeq (seqSMul c a) n = ENNReal.ofReal |c| * enormSeq a n := by
  rw [enormSeq_apply, seqSMul_apply, EReal.abs_mul, EReal.abs_def, enormSeq_apply]

/-- Triangle inequality for `EReal.abs`: `|x + y| ≤ |x| + |y|` for all `x, y : EReal`
(including `⊤ + ⊥ = ⊥`, where both sides equal `⊤`). -/
theorem ereal_abs_add_le (x y : EReal) : (x + y).abs ≤ x.abs + y.abs := by
  induction x using EReal.rec with
  | bot => simp
  | top =>
      induction y using EReal.rec with
      | bot => simp
      | coe _ => simp
      | top => simp
  | coe r =>
      induction y using EReal.rec with
      | bot => simp
      | top => simp
      | coe s =>
          rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def, EReal.abs_def,
            ← ENNReal.ofReal_add (abs_nonneg r) (abs_nonneg s)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le r s)

/-- Coordinatewise triangle inequality for `enormSeq`. -/
theorem enormSeq_add_le (a b : MeasurableSeq) (n : ℕ) :
    enormSeq (a + b) n ≤ enormSeq a n + enormSeq b n :=
  ereal_abs_add_le (a n) (b n)

/-- Distribution function `a_*(λ) = m({n ∈ ℕ : |a_n| > λ})` on `[0, ∞)`. -/
def distFn (a : MeasurableSeq) (lam : ℝ≥0) : ℝ≥0∞ :=
  (Measure.count : Measure ℕ) {n : ℕ | (lam : ℝ≥0∞) < enormSeq a n}

theorem distFn_def (a : MeasurableSeq) :
    distFn a = fun lam : ℝ≥0 ↦
      (Measure.count : Measure ℕ) {n : ℕ | (lam : ℝ≥0∞) < enormSeq a n} := (rfl)

@[simp, grind =]
theorem distFn_apply (a : MeasurableSeq) (lam : ℝ≥0) :
    distFn a lam = (Measure.count : Measure ℕ) {n : ℕ | (lam : ℝ≥0∞) < enormSeq a n} := (rfl)

/-- Distribution function of the zero sequence vanishes identically. -/
theorem distFn_zero_seq (lam : ℝ≥0) : distFn 0 lam = 0 := by
  simp [distFn_apply]

/-- Taking the coordinatewise absolute value preserves the distribution function. -/
@[simp]
theorem distFn_absSeq (a : MeasurableSeq) : distFn (absSeq a) = distFn a := by
  ext lam; simp [distFn_apply]

/-- Bijection invariance of `distFn`: permuting `ℕ` preserves the distribution function. -/
theorem distFn_comp_equiv (a : MeasurableSeq) (σ : ℕ ≃ ℕ) :
    distFn (a ∘ σ) = distFn a := by
  ext lam
  simp only [distFn_apply, enormSeq_apply, Function.comp_apply]
  let T : Set ℕ := {n : ℕ | (lam : ℝ≥0∞) < (a n).abs}
  change (Measure.count : Measure ℕ) (σ ⁻¹' T) = (Measure.count : Measure ℕ) T
  rw [← lintegral_indicator_one MeasurableSet.of_discrete,
    ← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_count, lintegral_count]
  exact σ.tsum_eq (fun n ↦ T.indicator 1 n)

/-- The distribution function takes values in `ℕ∞` (natural numbers together with `∞`). -/
theorem distFn_mem_range_enat (a : MeasurableSeq) (lam : ℝ≥0) :
    ∃ k : ℕ∞, distFn a lam = (k : ℝ≥0∞) := by
  classical
  by_cases hfin : {n : ℕ | (lam : ℝ≥0∞) < enormSeq a n}.Finite
  · refine ⟨(hfin.toFinset.card : ℕ∞), ?_⟩
    rw [distFn_apply, Measure.count_apply_finite _ hfin]
    simp
  · refine ⟨⊤, ?_⟩
    rw [distFn_apply, Measure.count_apply_infinite hfin]
    rfl

/-- The distribution function `a_*` is non-increasing on `[0, ∞)`. -/
theorem antitone_distFn (a : MeasurableSeq) : Antitone (distFn a) := fun _ _ huv ↦
  measure_mono fun _ hn ↦ (ENNReal.coe_le_coe.2 huv).trans_lt hn

/-- The distribution function `a_*` is right-continuous on `[0, ∞)`. -/
theorem continuousWithinAt_distFn_Ici (a : MeasurableSeq) (lam : ℝ≥0) :
    ContinuousWithinAt (distFn a) (Ici lam) lam := by
  let S : ℕ → Set ℕ := fun k ↦
    {n : ℕ | ((lam + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) < enormSeq a n}
  have hmono : Monotone S := fun i j hij n (hn : _ < enormSeq a n) ↦ by
    refine lt_of_le_of_lt ?_ hn
    exact ENNReal.coe_le_coe.2 (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.2 hij) 1)) lam)
  have hiUnion : (⋃ k : ℕ, S k) = {n : ℕ | (lam : ℝ≥0∞) < enormSeq a n} := by
    ext n
    simp only [mem_iUnion, Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨k, hk⟩ ↦ (ENNReal.coe_le_coe.2 le_self_add).trans_lt hk, fun hlt ↦ ?_⟩
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hpos : 0 < (r : ℝ) - lam := sub_pos.2 (ENNReal.coe_lt_coe.1 hr1)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((r : ℝ) - lam))
    refine ⟨k, lt_of_le_of_lt ?_ hr2⟩
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    have hk' : 1 / ((k : ℝ) + 1) ≤ (r : ℝ) - lam := by
      rw [one_div_le (by positivity) hpos]
      exact hk.le.trans (by linarith)
    linarith
  have hlim : Tendsto (fun k : ℕ ↦ distFn a (lam + 1 / ((k : ℝ≥0) + 1))) atTop
      (𝓝 (distFn a lam)) := by
    have hmct := MeasureTheory.tendsto_measure_iUnion_atTop (μ := (Measure.count : Measure ℕ)) hmono
    rw [hiUnion] at hmct
    exact hmct
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hlim.eventually (eventually_gt_nhds hb)).exists
    have hpos : (0 : ℝ≥0) < 1 / ((N : ℝ≥0) + 1) := by positivity
    have hlt : lam < lam + 1 / ((N : ℝ≥0) + 1) := lt_add_of_pos_right lam hpos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x _ hx2
    exact hN.trans_le (antitone_distFn a (le_of_lt hx2))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (antitone_distFn a hx).trans_lt hb

/-- Scaling identity `(a / λ)_*(τ) = a_*(λ τ)` for `λ > 0`. -/
theorem distFn_seqSMul_inv {lam : ℝ≥0} (hlam : 0 < lam) (a : MeasurableSeq) (tau : ℝ≥0) :
    distFn (seqSMul (lam : ℝ)⁻¹ a) tau = distFn a (lam * tau) := by
  simp only [distFn_apply, enormSeq_seqSMul]
  congr 1; ext n
  have hlam0 : (lam : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hlam.ne'
  have hcoe : ENNReal.ofReal |(lam : ℝ)⁻¹| = ((lam : ℝ≥0∞))⁻¹ := by
    have hpos : (0 : ℝ) < (lam : ℝ) := hlam
    rw [abs_inv, abs_of_pos hpos, ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_coe_nnreal]
  rw [hcoe, ENNReal.coe_mul]
  simp only [Set.mem_ofPred_eq]
  rw [← ENNReal.div_eq_inv_mul,
    ENNReal.lt_div_iff_mul_lt (Or.inl hlam0) (Or.inl ENNReal.coe_ne_top), mul_comm]

/-- Continuous non-increasing rearrangement `a*(t)` of `a ∈ 𝓜`, defined via the canonical
`MeasureTheory.Measure.decreasingRearrangement` on `(ℕ, Measure.count)`. -/
def rearrFn (a : MeasurableSeq) (t : ℝ) : ℝ≥0∞ :=
  (Measure.count : Measure ℕ).decreasingRearrangement (enormSeq a) t

theorem rearrFn_def (a : MeasurableSeq) :
    rearrFn a = (Measure.count : Measure ℕ).decreasingRearrangement (enormSeq a) := (rfl)

@[simp, grind =]
theorem rearrFn_apply (a : MeasurableSeq) (t : ℝ) :
    rearrFn a t = (Measure.count : Measure ℕ).decreasingRearrangement (enormSeq a) t := (rfl)

/-- Infimum formula `a*(t) = inf {λ ∈ [0, ∞) : a_*(λ) ≤ t}` for `t ∈ [0, ∞)`. -/
theorem rearrFn_eq_iInf_distFn (a : MeasurableSeq) (t : ℝ≥0) :
    rearrFn a (t : ℝ) = ⨅ (lam : ℝ≥0) (_ : distFn a lam ≤ (t : ℝ≥0∞)), (lam : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_iInf₂ fun lam hlam ↦ ?_
    rw [rearrFn_apply, Measure.decreasingRearrangement_le_iff, ENNReal.ofReal_coe_nnreal]
    exact hlam
  · rcases eq_or_ne (rearrFn a (t : ℝ)) ∞ with htop | hfin
    · rw [htop]; exact le_top
    · lift rearrFn a (t : ℝ) to ℝ≥0 using hfin with r hr
      have hle : distFn a r ≤ (t : ℝ≥0∞) := by
        have hle' : distFn a r ≤ ENNReal.ofReal (t : ℝ) := by
          rw [distFn_apply, ← Measure.decreasingRearrangement_le_iff, ← rearrFn_apply, ← hr]
        rwa [ENNReal.ofReal_coe_nnreal] at hle'
      exact iInf₂_le r hle

/-- Sequence decreasing rearrangement `a*_n = a*(n)` (0-indexed `n : ℕ` representing the
`(n + 1)`-th entry of the 1-indexed decreasing rearrangement). -/
def rearrSeq (a : MeasurableSeq) (n : ℕ) : ℝ≥0∞ := rearrFn a n

theorem rearrSeq_def (a : MeasurableSeq) : rearrSeq a = fun n : ℕ ↦ rearrFn a n := (rfl)

@[simp, grind =]
theorem rearrSeq_apply (a : MeasurableSeq) (n : ℕ) : rearrSeq a n = rearrFn a n := (rfl)

/-- The decreasing rearrangement coerced back into `𝓜` (`n ↦ (a*_n : EReal)`). -/
def rearrMeasSeq (a : MeasurableSeq) : MeasurableSeq := fun n ↦ (rearrSeq a n : EReal)

theorem rearrMeasSeq_def (a : MeasurableSeq) :
    rearrMeasSeq a = fun n : ℕ ↦ (rearrSeq a n : EReal) := (rfl)

@[simp, grind =]
theorem rearrMeasSeq_apply (a : MeasurableSeq) (n : ℕ) :
    rearrMeasSeq a n = (rearrSeq a n : EReal) := (rfl)

/-- Every entry of `rearrMeasSeq a` is non-negative in `EReal`. -/
theorem rearrMeasSeq_nonneg (a : MeasurableSeq) (n : ℕ) : 0 ≤ rearrMeasSeq a n := by
  rw [rearrMeasSeq_apply]
  exact EReal.coe_ennreal_nonneg _

/-- Coordinatewise modulus of `rearrMeasSeq a` equals `rearrSeq a`. -/
@[simp]
theorem enormSeq_rearrMeasSeq (a : MeasurableSeq) : enormSeq (rearrMeasSeq a) = rearrSeq a := by
  ext n; simp [enormSeq_apply, rearrMeasSeq_apply]

/-- Sequence decreasing rearrangement `a*` is non-increasing. -/
theorem antitone_rearrSeq (a : MeasurableSeq) : Antitone (rearrSeq a) := fun _ _ hmn ↦
  Measure.antitone_decreasingRearrangement _ _ (Nat.cast_le.2 hmn)

/-- Coerced sequence decreasing rearrangement `rearrMeasSeq a` is non-increasing. -/
theorem antitone_rearrMeasSeq (a : MeasurableSeq) : Antitone (rearrMeasSeq a) := fun _ _ hmn ↦ by
  rw [rearrMeasSeq_apply, rearrMeasSeq_apply]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (antitone_rearrSeq a hmn)

/-- Decreasing rearrangement of the zero sequence vanishes identically. -/
theorem rearrSeq_zero_seq (n : ℕ) : rearrSeq 0 n = 0 := by
  refine le_antisymm ?_ zero_le
  rw [rearrSeq_apply, rearrFn_apply, Measure.decreasingRearrangement_le_iff]
  simp

/-- Decreasing rearrangement is invariant under coordinatewise absolute value. -/
@[simp]
theorem rearrSeq_absSeq (a : MeasurableSeq) : rearrSeq (absSeq a) = rearrSeq a := by
  ext n; simp [rearrSeq_apply, rearrFn_apply]

/-- The initial entry `a*_0` equals `sup_k |a_k|`. -/
theorem rearrSeq_zero_eq_iSup (a : MeasurableSeq) :
    rearrSeq a 0 = ⨆ k : ℕ, enormSeq a k := by
  rw [rearrSeq_apply, rearrFn_apply, Nat.cast_zero, Measure.decreasingRearrangement_zero]
  exact eLpNormEssSup_count (enormSeq a)

/-- Homogeneity of sequence decreasing rearrangement under real scalar multiplication. -/
theorem rearrSeq_seqSMul (c : ℝ) (a : MeasurableSeq) (n : ℕ) :
    rearrSeq (seqSMul c a) n = ENNReal.ofReal |c| * rearrSeq a n := by
  simp only [rearrSeq_apply, rearrFn_apply]
  have hfun : enormSeq (seqSMul c a) = fun k ↦ ENNReal.ofReal |c| * enormSeq a k := by
    ext k; exact enormSeq_seqSMul c a k
  rw [hfun, Measure.decreasingRearrangement_const_mul]

/-- Equimeasurability of `a*` and `a`: `(a*)_* = a_*`. -/
@[simp]
theorem distFn_rearrMeasSeq (a : MeasurableSeq) : distFn (rearrMeasSeq a) = distFn a := by
  ext lam
  rw [distFn_apply, enormSeq_rearrMeasSeq]
  have hset : {n : ℕ | (lam : ℝ≥0∞) < rearrSeq a n} =
      {n : ℕ | (n : ℝ≥0∞) < distFn a lam} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    rw [← not_le, rearrSeq_apply, rearrFn_apply, Measure.decreasingRearrangement_le_iff,
      ENNReal.ofReal_natCast, ← distFn_apply, not_le]
  rw [hset]
  obtain ⟨k, hk⟩ := distFn_mem_range_enat a lam
  rw [hk]
  cases k with
  | top =>
      have huniv : {n : ℕ | (n : ℝ≥0∞) < ((⊤ : ℕ∞) : ℝ≥0∞)} = Set.univ := by
        ext n; simp
      rw [huniv, Measure.count_univ]; simp
  | coe m =>
      have hfin : {n : ℕ | (n : ℝ≥0∞) < ((m : ℕ∞) : ℝ≥0∞)} = (Finset.range m : Set ℕ) := by
        ext n; simp
      rw [hfin, Measure.count_apply_finset, Finset.card_range]; rfl

/-- If `a_* = b_*`, then `a* = b*` (`Equimeasurable` bridge). -/
theorem rearrFn_eq_of_distFn_eq {a b : MeasurableSeq} (h : distFn a = distFn b) :
    rearrFn a = rearrFn b := by
  ext t
  apply le_antisymm
  · rcases eq_or_ne (rearrFn b t) ∞ with htop | hfin
    · rw [htop]; exact le_top
    · lift rearrFn b t to ℝ≥0 using hfin with r hr
      rw [rearrFn_apply, Measure.decreasingRearrangement_le_iff, ← distFn_apply, h, distFn_apply,
        ← Measure.decreasingRearrangement_le_iff, ← rearrFn_apply, ← hr]
  · rcases eq_or_ne (rearrFn a t) ∞ with htop | hfin
    · rw [htop]; exact le_top
    · lift rearrFn a t to ℝ≥0 using hfin with r hr
      rw [rearrFn_apply, Measure.decreasingRearrangement_le_iff, ← distFn_apply, ← h, distFn_apply,
        ← Measure.decreasingRearrangement_le_iff, ← rearrFn_apply, ← hr]

/-- Equal distribution functions `a_* = b_*` imply equal sequence rearrangements `a*_n = b*_n`. -/
theorem rearrSeq_eq_of_distFn_eq {a b : MeasurableSeq} (h : distFn a = distFn b) :
    rearrSeq a = rearrSeq b := by
  ext n; rw [rearrSeq_apply, rearrSeq_apply, rearrFn_eq_of_distFn_eq h]

/-- Equal distribution functions imply `MeasureTheory.Equimeasurable` on `(ℕ, Measure.count)`. -/
theorem equimeasurable_of_distFn_eq {a b : MeasurableSeq} (h : distFn a = distFn b) :
    Equimeasurable (enormSeq a) Measure.count (enormSeq b) Measure.count :=
  equimeasurable_iff_decreasingRearrangement_eq.2 (rearrFn_eq_of_distFn_eq h)

/-- Step-constant property of `rearrFn` on `[k, k + 1)` for `(ℕ, Measure.count)`. -/
theorem rearrFn_eq_rearrSeq_of_mem_Ico (a : MeasurableSeq) {k : ℕ} {s : ℝ}
    (hs : s ∈ Ico (k : ℝ) ((k : ℝ) + 1)) : rearrFn a s = rearrSeq a k := by
  have h1 : rearrFn a s ≤ rearrSeq a k :=
    Measure.antitone_decreasingRearrangement _ _ hs.1
  refine le_antisymm h1 ?_
  rw [rearrSeq_apply, rearrFn_apply, Measure.decreasingRearrangement_le_iff]
  have hlt : ENNReal.ofReal s < (k : ℝ≥0∞) + 1 := by
    calc ENNReal.ofReal s < ENNReal.ofReal ((k : ℝ) + 1) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.2 hs.2
      _ = (k : ℝ≥0∞) + 1 := by simp [ENNReal.ofReal_add]
  have hmeas := Measure.measure_setOf_decreasingRearrangement_lt_le
    (Measure.count : Measure ℕ) (enormSeq a) s
  rw [← rearrFn_apply] at hmeas
  have hstrict : (Measure.count : Measure ℕ) {y : ℕ | rearrFn a s < enormSeq a y} <
      ((k + 1 : ℕ) : ℝ≥0∞) := by
    simpa [Nat.cast_add, Nat.cast_one] using hmeas.trans_lt hlt
  by_cases hfin : {y : ℕ | rearrFn a s < enormSeq a y}.Finite
  · rw [Measure.count_apply_finite _ hfin] at hstrict ⊢
    have hcard : hfin.toFinset.card < k + 1 := Nat.cast_lt.1 hstrict
    simpa [ENNReal.ofReal_natCast] using Nat.cast_le (α := ℝ≥0∞).2 (Nat.le_of_lt_succ hcard)
  · rw [Measure.count_apply_infinite hfin] at hstrict
    exact absurd hstrict (not_lt_of_ge le_top)

/-- Cumulative integral of `rearrFn a` on `(0, N]` equals the finite partial sum of `rearrSeq a`. -/
theorem lintegral_Ioc_rearrFn_eq_sum (a : MeasurableSeq) (N : ℕ) :
    ∫⁻ s in Ioc (0 : ℝ) (N : ℝ), rearrFn a s = ∑ k ∈ Finset.range N, rearrSeq a k := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hunion : Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
          Ioc (0 : ℝ) (N : ℝ) ∪ Ioc (N : ℝ) ((N : ℝ) + 1) := by
        push_cast
        exact (Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg N) (by linarith)).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) (N : ℝ)) (Ioc (N : ℝ) ((N : ℝ) + 1)) :=
        Ioc_disjoint_Ioc_of_le le_rfl
      rw [hunion, lintegral_union measurableSet_Ioc hdisj, ih, Finset.sum_range_succ]
      congr 1
      have hae : Ioc (N : ℝ) ((N : ℝ) + 1) =ᵐ[volume] Ioo (N : ℝ) ((N : ℝ) + 1) :=
        Ioo_ae_eq_Ioc.symm
      rw [setLIntegral_congr hae]
      have hconst : ∫⁻ s in Ioo (N : ℝ) ((N : ℝ) + 1), rearrFn a s =
          ∫⁻ _ in Ioo (N : ℝ) ((N : ℝ) + 1), rearrSeq a N :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          rearrFn_eq_rearrSeq_of_mem_Ico a ⟨hs.1.le, hs.2⟩
      rw [hconst, setLIntegral_const, Real.volume_Ioo]
      simp

/-- Maximal sequence `a**_n = (n + 1)⁻¹ ∑_{k=0}^n a*_k` (0-indexed). -/
def maxSeq (a : MeasurableSeq) (n : ℕ) : ℝ≥0∞ :=
  (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * ∑ k ∈ Finset.range (n + 1), rearrSeq a k

theorem maxSeq_def (a : MeasurableSeq) :
    maxSeq a = fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * ∑ k ∈ Finset.range (n + 1), rearrSeq a k := (rfl)

@[simp, grind =]
theorem maxSeq_apply (a : MeasurableSeq) (n : ℕ) :
    maxSeq a n = (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * ∑ k ∈ Finset.range (n + 1), rearrSeq a k := (rfl)

/-- Exact bridge between `maxSeq` and `MeasureTheory.Measure.maximalRearrangement` on
`(ℕ, Measure.count)`. -/
theorem maxSeq_eq_maximalRearrangement (a : MeasurableSeq) (n : ℕ) :
    maxSeq a n =
      (Measure.count : Measure ℕ).maximalRearrangement (enormSeq a) ((n + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [(Measure.count : Measure ℕ).maximalRearrangement_of_pos (enormSeq a) hpos, ← rearrFn_def,
    lintegral_Ioc_rearrFn_eq_sum, ENNReal.ofReal_natCast, maxSeq_apply]

/-- Pointwise bound `a*_n ≤ a**_n` relating decreasing rearrangement and maximal sequence. -/
theorem rearrSeq_le_maxSeq (a : MeasurableSeq) (n : ℕ) : rearrSeq a n ≤ maxSeq a n := by
  have hsum : ((n + 1 : ℕ) : ℝ≥0∞) * rearrSeq a n ≤ ∑ k ∈ Finset.range (n + 1), rearrSeq a k := by
    calc ((n + 1 : ℕ) : ℝ≥0∞) * rearrSeq a n
        = ∑ _k ∈ Finset.range (n + 1), rearrSeq a n := by simp
      _ ≤ ∑ k ∈ Finset.range (n + 1), rearrSeq a k :=
          Finset.sum_le_sum fun k hk ↦
            antitone_rearrSeq a (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [maxSeq_apply]
  calc rearrSeq a n
      = (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * (((n + 1 : ℕ) : ℝ≥0∞) * rearrSeq a n) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
            one_mul]
    _ ≤ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ * ∑ k ∈ Finset.range (n + 1), rearrSeq a k :=
          mul_le_mul_of_nonneg_left hsum zero_le

/-- Dilation quasi-subadditivity of the sequence decreasing rearrangement:
`(a + b)*_n ≤ a*_{⌊n/2⌋} + b*_{⌊n/2⌋}` (corresponding in 1-based indexing `N = n + 1` to
`(a + b)*_N ≤ a*_{⌊(N + 1)/2⌋} + b*_{⌊(N + 1)/2⌋}`). -/
theorem rearrSeq_add_le (a b : MeasurableSeq) (n : ℕ) :
    rearrSeq (a + b) n ≤ rearrSeq a (n / 2) + rearrSeq b (n / 2) := by
  have hmono : rearrSeq (a + b) n ≤
      (Measure.count : Measure ℕ).decreasingRearrangement (enormSeq a + enormSeq b) n :=
    Measure.decreasingRearrangement_mono _ (enormSeq_add_le a b) n
  have hnat : n / 2 + n / 2 ≤ n := by omega
  have hanti : (Measure.count : Measure ℕ).decreasingRearrangement (enormSeq a + enormSeq b) n ≤
      (Measure.count : Measure ℕ).decreasingRearrangement (enormSeq a + enormSeq b)
        (((n / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ)) := by
    refine Measure.antitone_decreasingRearrangement _ _ ?_
    exact_mod_cast hnat
  exact hmono.trans <| hanti.trans <|
    Measure.decreasingRearrangement_add_le _ (enormSeq a) (enormSeq b)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Subadditivity of the maximal sequence `(a + b)**_n ≤ a**_n + b**_n`. -/
theorem maxSeq_add_le (a b : MeasurableSeq) (n : ℕ) :
    maxSeq (a + b) n ≤ maxSeq a n + maxSeq b n := by
  rw [maxSeq_eq_maximalRearrangement, maxSeq_eq_maximalRearrangement,
    maxSeq_eq_maximalRearrangement]
  refine (Measure.maximalRearrangement_mono _ (enormSeq_add_le a b) _).trans ?_
  exact (Measure.count : Measure ℕ).maximalRearrangement_add_le
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable _

/-- Cumulative partial-sum subadditivity
`∑_{k=0}^n (a + b)*_k ≤ ∑_{k=0}^n a*_k + ∑_{k=0}^n b*_k`. -/
theorem sum_rearrSeq_add_le (a b : MeasurableSeq) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), rearrSeq (a + b) k) ≤
      (∑ k ∈ Finset.range (n + 1), rearrSeq a k) + ∑ k ∈ Finset.range (n + 1), rearrSeq b k := by
  have h := mul_le_mul_of_nonneg_left (maxSeq_add_le a b n)
    (zero_le (a := ((n + 1 : ℕ) : ℝ≥0∞)))
  have hc0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hctop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [maxSeq_apply, maxSeq_apply, maxSeq_apply, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 hctop, one_mul, one_mul, one_mul] at h
  exact h

/-- If `a` is non-negative and non-increasing (`a_n ≥ a_{n+1} ≥ 0`), then `(a*_n : EReal) = a_n`. -/
theorem rearrSeq_of_antitone {a : MeasurableSeq} (h0 : ∀ n, 0 ≤ a n) (hanti : Antitone a)
    (n : ℕ) : (rearrSeq a n : EReal) = a n := by
  have habs : ∀ k, enormSeq a k = (a k).toENNReal := fun k ↦ enormSeq_eq_toENNReal (h0 k)
  have heq : rearrSeq a n = (a n).toENNReal := by
    apply le_antisymm
    · rw [rearrSeq_apply, rearrFn_apply, Measure.decreasingRearrangement_le_iff]
      have hsub : {y : ℕ | (a n).toENNReal < enormSeq a y} ⊆ (Finset.range n : Set ℕ) :=
        fun y hy ↦ by
          rw [Finset.mem_coe, Finset.mem_range]
          by_contra! hny
          have hle := EReal.toENNReal_le_toENNReal (hanti hny)
          rw [← habs y] at hle
          exact (not_lt_of_ge hle) hy
      calc (Measure.count : Measure ℕ) {y : ℕ | (a n).toENNReal < enormSeq a y}
          ≤ (Measure.count : Measure ℕ) (Finset.range n : Set ℕ) := measure_mono hsub
        _ = ENNReal.ofReal (n : ℝ) := by
          rw [Measure.count_apply_finset, Finset.card_range, ENNReal.ofReal_natCast]
    · by_contra! hlt
      have hmeas := Measure.measure_setOf_decreasingRearrangement_lt_le
        (Measure.count : Measure ℕ) (enormSeq a) n
      rw [← rearrFn_apply, ← rearrSeq_apply] at hmeas
      have hsup : (Finset.range (n + 1) : Set ℕ) ⊆ {y : ℕ | rearrSeq a n < enormSeq a y} := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hy
        rw [Set.mem_ofPred_eq, habs y]
        exact hlt.trans_le (EReal.toENNReal_le_toENNReal (hanti hy))
      have hge : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (Measure.count : Measure ℕ)
          {y : ℕ | rearrSeq a n < enormSeq a y} := by
        calc ((n + 1 : ℕ) : ℝ≥0∞)
            = (Measure.count : Measure ℕ) (Finset.range (n + 1) : Set ℕ) := by
              rw [Measure.count_apply_finset, Finset.card_range]
          _ ≤ (Measure.count : Measure ℕ) {y : ℕ | rearrSeq a n < enormSeq a y} :=
              measure_mono hsup
      have hbad : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
        simpa [ENNReal.ofReal_natCast] using hge.trans hmeas
      exact absurd (Nat.cast_le.1 hbad) (by omega)
  rw [heq, EReal.coe_toENNReal (h0 n)]

/-- Non-negative non-increasing sequences coincide with their decreasing rearrangement in `𝓜`:
`rearrMeasSeq a = a`. -/
theorem rearrMeasSeq_of_antitone {a : MeasurableSeq} (h0 : ∀ n, 0 ≤ a n) (hanti : Antitone a) :
    rearrMeasSeq a = a := by
  ext n; exact rearrSeq_of_antitone h0 hanti n

/-- Minimax characterization `a*_n = sup { inf_{k ∈ E} |a_k| : E ⊆ ℕ, m(E) = n + 1 }`. -/
theorem rearrSeq_eq_iSup_iInf (a : MeasurableSeq) (n : ℕ) :
    rearrSeq a n =
      ⨆ (E : Set ℕ) (_ : (Measure.count : Measure ℕ) E = ((n + 1 : ℕ) : ℝ≥0∞)),
        ⨅ k ∈ E, enormSeq a k := by
  apply le_antisymm
  · set c := ⨆ (E : Set ℕ) (_ : (Measure.count : Measure ℕ) E = ((n + 1 : ℕ) : ℝ≥0∞)),
      ⨅ k ∈ E, enormSeq a k
    rw [rearrSeq_apply, rearrFn_apply, Measure.decreasingRearrangement_le_iff]
    by_contra! hgt
    rw [ENNReal.ofReal_natCast] at hgt
    let S := {y : ℕ | c < enormSeq a y}
    have hexists : ∃ F : Finset ℕ, (F : Set ℕ) ⊆ S ∧ F.card = n + 1 := by
      by_cases hfin : S.Finite
      · rw [Measure.count_apply_finite _ hfin] at hgt
        have hlt : n + 1 ≤ hfin.toFinset.card := Nat.succ_le_of_lt (Nat.cast_lt.1 hgt)
        obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hlt
        exact ⟨F, fun x hx ↦ hfin.mem_toFinset.1 (hFsub hx), hFcard⟩
      · exact Set.Infinite.exists_subset_card_eq hfin (n + 1)
    obtain ⟨F, hFS, hFcard⟩ := hexists
    have hFmeas : (Measure.count : Measure ℕ) (F : Set ℕ) = ((n + 1 : ℕ) : ℝ≥0∞) := by
      rw [Measure.count_apply_finset, hFcard]
    have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨k₀, hk₀F, hk₀min⟩ := F.exists_min_image (enormSeq a) hFne
    have hinf_eq : (⨅ k ∈ (F : Set ℕ), enormSeq a k) = enormSeq a k₀ :=
      le_antisymm (iInf₂_le k₀ hk₀F) (le_iInf₂ fun k hk ↦ hk₀min k hk)
    have hc_le : enormSeq a k₀ ≤ c := hinf_eq ▸
      le_iSup₂ (f := fun (E : Set ℕ) (_ : (Measure.count : Measure ℕ) E = ((n + 1 : ℕ) : ℝ≥0∞)) ↦
        ⨅ k ∈ E, enormSeq a k) (F : Set ℕ) hFmeas
    exact (not_lt_of_ge hc_le) (hFS hk₀F)
  · refine iSup₂_le fun E hE ↦ ?_
    by_contra! hlt
    have hsub : E ⊆ {y : ℕ | rearrSeq a n < enormSeq a y} := fun k hk ↦
      hlt.trans_le (iInf₂_le k hk)
    have hmeas := (measure_mono hsub).trans
      (Measure.measure_setOf_decreasingRearrangement_lt_le (Measure.count : Measure ℕ)
        (enormSeq a) n)
    rw [hE, ENNReal.ofReal_natCast] at hmeas
    exact absurd (Nat.cast_le.1 hmeas) (by omega)

/-- Finset minimax formula `a*_n = sup_{|F| = n + 1} inf_{k ∈ F} |a_k|`. -/
theorem rearrSeq_eq_iSup_finset (a : MeasurableSeq) (n : ℕ) :
    rearrSeq a n =
      ⨆ (F : Finset ℕ) (_ : F.card = n + 1), ⨅ k ∈ F, enormSeq a k := by
  rw [rearrSeq_eq_iSup_iInf]
  apply le_antisymm
  · refine iSup₂_le fun E hE ↦ ?_
    have hfin : E.Finite := by
      by_contra hinf
      rw [Measure.count_apply_infinite hinf] at hE
      exact ENNReal.top_ne_natCast (n := n + 1) hE
    rw [Measure.count_apply_finite _ hfin] at hE
    have hcard : hfin.toFinset.card = n + 1 := Nat.cast_injective hE
    refine le_iSup₂_of_le hfin.toFinset hcard ?_
    simp [Finite.mem_toFinset]
  · refine iSup₂_le fun F hF ↦ ?_
    have hmeas : (Measure.count : Measure ℕ) (F : Set ℕ) = ((n + 1 : ℕ) : ℝ≥0∞) := by
      rw [Measure.count_apply_finset, hF]
    refine le_iSup₂_of_le (F : Set ℕ) hmeas ?_
    simp

/-- Monotonicity of `rearrSeq` in the coordinatewise absolute values `|a| ≤ |b|`. -/
theorem rearrSeq_mono_enorm {a b : MeasurableSeq} (h : enormSeq a ≤ enormSeq b) :
    rearrSeq a ≤ rearrSeq b := fun n ↦
  Measure.decreasingRearrangement_mono _ h n

/-- Monotonicity of decreasing rearrangement for non-negative sequences: if `0 ≤ a ≤ b`,
then `a* ≤ b*`. -/
theorem rearrSeq_mono_of_nonneg {a b : MeasurableSeq} (ha : ∀ n, 0 ≤ a n) (hab : a ≤ b) :
    rearrSeq a ≤ rearrSeq b := by
  refine rearrSeq_mono_enorm fun n ↦ ?_
  rw [enormSeq_eq_toENNReal (ha n), enormSeq_eq_toENNReal ((ha n).trans (hab n))]
  exact EReal.toENNReal_le_toENNReal (hab n)

private lemma iSup_finset_iInf_comm {F : Finset ℕ} (hF : F.Nonempty) (u : ℕ → ℕ → ℝ≥0∞)
    (hu : Monotone u) :
    (⨆ m : ℕ, ⨅ k ∈ F, u m k) = ⨅ k ∈ F, ⨆ m : ℕ, u m k := by
  apply le_antisymm
  · exact iSup_le fun m ↦ le_iInf₂ fun k hk ↦ iInf₂_le_of_le k hk (le_iSup (fun i ↦ u i k) m)
  · induction F using Finset.cons_induction with
    | empty => exact absurd rfl hF.ne_empty
    | cons a s _ ih =>
        simp only [Finset.mem_cons, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simp
        · calc (⨆ m, u m a) ⊓ (⨅ k ∈ s, ⨆ m, u m k)
              ≤ (⨆ m, u m a) ⊓ (⨆ m, ⨅ k ∈ s, u m k) := inf_le_inf_left _ (ih hs)
            _ = ⨆ i, ⨆ j, (u i a ⊓ ⨅ k ∈ s, u j k) := by
                  rw [iSup_inf_eq]; simp_rw [inf_iSup_eq]
            _ ≤ ⨆ m, (u m a ⊓ ⨅ k ∈ s, u m k) := by
                  refine iSup_le fun i ↦ iSup_le fun j ↦ le_iSup_of_le (max i j) ?_
                  refine inf_le_inf (hu (le_max_left i j) a) ?_
                  exact le_iInf₂ fun k hk ↦ iInf₂_le_of_le k hk (hu (le_max_right i j) k)

/-- Order-continuity of decreasing rearrangement: if `0 ≤ a^m ↗ a` pointwise,
then `⨆_m (a^m)*_n = a*_n` for every `n : ℕ`. -/
theorem iSup_rearrSeq_of_monotone {aSeq : ℕ → MeasurableSeq} {a : MeasurableSeq}
    (h0 : ∀ n, 0 ≤ aSeq 0 n) (hmono : Monotone aSeq)
    (hlim : ∀ k, Tendsto (fun m ↦ aSeq m k) atTop (𝓝 (a k))) (n : ℕ) :
    (⨆ m : ℕ, rearrSeq (aSeq m) n) = rearrSeq a n := by
  have hnn : ∀ m k, 0 ≤ aSeq m k := fun m k ↦ (h0 k).trans (hmono (Nat.zero_le m) k)
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ ge_of_tendsto' (hlim k) (fun m ↦ hnn m k)
  have habs_m : ∀ m k, enormSeq (aSeq m) k = (aSeq m k).toENNReal := fun m k ↦
    enormSeq_eq_toENNReal (hnn m k)
  have habs_a : ∀ k, enormSeq a k = (a k).toENNReal := fun k ↦ enormSeq_eq_toENNReal (ha0 k)
  have hsup_coord : ∀ k, (⨆ m : ℕ, enormSeq (aSeq m) k) = enormSeq a k := fun k ↦ by
    have hsup_ereal : (⨆ m : ℕ, aSeq m k) = a k :=
      tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij ↦ hmono hij k) (hlim k)
    rw [habs_a k, ← hsup_ereal, EReal.toENNReal_iSup]
    simp_rw [habs_m]
  simp_rw [rearrSeq_eq_iSup_finset]
  rw [iSup_comm]
  refine iSup_congr fun F ↦ ?_
  rw [iSup_comm]
  refine iSup_congr fun hF ↦ ?_
  have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
  have hmono_enorm : Monotone (fun m k ↦ enormSeq (aSeq m) k) := fun i j hij k ↦ by
    dsimp only
    rw [habs_m i k, habs_m j k]
    exact EReal.toENNReal_le_toENNReal (hmono hij k)
  rw [iSup_finset_iInf_comm hFne _ hmono_enorm]
  exact biInf_congr fun k _ ↦ hsup_coord k

/-- Pointwise monotone convergence of decreasing rearrangements: if `0 ≤ a^m ↗ a` pointwise,
then `(a^m)*` is monotone and `(a^m)*_n → a*_n` for every `n : ℕ`. -/
theorem tendsto_rearrSeq_of_monotone {aSeq : ℕ → MeasurableSeq} {a : MeasurableSeq}
    (h0 : ∀ n, 0 ≤ aSeq 0 n) (hmono : Monotone aSeq)
    (hlim : ∀ k, Tendsto (fun m ↦ aSeq m k) atTop (𝓝 (a k))) :
    Monotone (fun m ↦ rearrSeq (aSeq m)) ∧
      ∀ n, Tendsto (fun m ↦ rearrSeq (aSeq m) n) atTop (𝓝 (rearrSeq a n)) := by
  have hm : Monotone (fun m ↦ rearrSeq (aSeq m)) := fun i j hij ↦
    rearrSeq_mono_of_nonneg (fun k ↦ (h0 k).trans (hmono (Nat.zero_le i) k)) (hmono hij)
  refine ⟨hm, fun n ↦ ?_⟩
  rw [← iSup_rearrSeq_of_monotone h0 hmono hlim n]
  exact tendsto_atTop_iSup fun i j hij ↦ hm hij n

/-- Discrete **Hardy–Littlewood rearrangement inequality**:
`∑_{n=0}^∞ |a_n b_n| ≤ ∑_{n=0}^∞ a*_n b*_n` for all `a, b ∈ 𝓜`, derived from
`MeasureTheory.lintegral_mul_le_lintegral_decreasingRearrangement_mul`. -/
theorem tsum_abs_mul_le_tsum_rearrSeq_mul (a b : MeasurableSeq) :
    (∑' n : ℕ, enormSeq a n * enormSeq b n) ≤ ∑' n : ℕ, rearrSeq a n * rearrSeq b n := by
  have hhl := MeasureTheory.lintegral_mul_le_lintegral_decreasingRearrangement_mul
    (μ := (Measure.count : Measure ℕ)) (f := enormSeq a) (g := enormSeq b)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [lintegral_count] at hhl
  refine hhl.trans ?_
  have hdecomp : ∫⁻ s in Ioi (0 : ℝ), rearrFn a s * rearrFn b s =
      ∑' k : ℕ, ∫⁻ s in Ico (k : ℝ) ((k : ℝ) + 1), rearrFn a s * rearrFn b s := by
    have hunion : (⋃ k : ℕ, Ico (k : ℝ) ((k : ℝ) + 1)) = Ici (0 : ℝ) := by
      ext x
      simp only [mem_iUnion, mem_Ico, mem_Ici]
      refine ⟨fun ⟨k, hk, _⟩ ↦ (Nat.cast_nonneg k).trans hk, fun hx ↦ ?_⟩
      refine ⟨⌊x⌋₊, Nat.floor_le hx, ?_⟩
      exact_mod_cast Nat.lt_floor_add_one x
    have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ Ico (k : ℝ) ((k : ℝ) + 1)) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Set.disjoint_iff.2 fun x ⟨hx1, hx2⟩ ↦ by
          have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hx1.2, hx2.1]
      · exact Set.disjoint_iff.2 fun x ⟨hx1, hx2⟩ ↦ by
          have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hx1.1, hx2.2]
    have hae : Ioi (0 : ℝ) =ᵐ[volume] Ici (0 : ℝ) := Ioi_ae_eq_Ici
    rw [setLIntegral_congr hae, ← hunion,
      lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
  rw [← rearrFn_def, ← rearrFn_def, hdecomp]
  refine le_of_eq (tsum_congr fun k ↦ ?_)
  have hconst : ∫⁻ s in Ico (k : ℝ) ((k : ℝ) + 1), rearrFn a s * rearrFn b s =
      ∫⁻ _ in Ico (k : ℝ) ((k : ℝ) + 1), rearrSeq a k * rearrSeq b k :=
    setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ by
      rw [rearrFn_eq_rearrSeq_of_mem_Ico a hs, rearrFn_eq_rearrSeq_of_mem_Ico b hs]
  rw [hconst, setLIntegral_const, Real.volume_Ico]
  simp

end Papers.arxiv_2609_17143
