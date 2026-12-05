module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13074.SubtypeLandscape
import Papers.arxiv_2609_13074.CertifiedBounds

/-!
# Certified Stationary Bumps, Bifurcation Regimes, and Subtype Sweeps

This module establishes rigorous interval-certified non-vacuity, stationary bump existence,
multi-regime linear stability/instability, and parameter-sweep theorems for the three-population
(`exc`, `pv`, `sst`) neural field model on its intended cortical parameter sets under
standard Lean axioms:
* Existence of genuine symmetric single-active-region stationary bump solutions on both `ℝ` and the
  `360`-degree orientation ring for `tableOneParams` and
  `benchmarkHalfwidths = (7 / 4, 5 / 4, 3 / 2)`, together with `10⁻⁶`-accurate firing-threshold
  bounds and transverse negative interface slopes.
* Coexistence across inhibitory timescales `(τ_p, τ_s)` of linear stability at `(1, 1)`,
  shift-dominant (drift) instability at `(1 / 2, 4)`, and scale-dominant (oscillatory) instability
  at `(5 / 2, 5 / 2)` with `0 < \Lambda_{\mathrm{shift}} < \Lambda_{\mathrm{scale}}`.
* Nonmonotonic expansion and collapse of `stableSampleProportion` (`1 / 3 → 2 / 3 → 1 → 0`) and
  simultaneous weakening of `minSampledStabilityMetric` as SST-to-PV coupling `A_{ps}` increases
  through `{0, 1 / 20, 1 / 10, 3 / 20}`, strict expansion and deepening of stability when SST
  spatial projection scales broaden from `2` to `6`, and loss of single-bump existence when
  excitatory spatial projection scales broaden to `6`.

## Main declarations

* `Papers.arxiv_2609_13074.benchmarkThresholds_approx`,
  `Papers.arxiv_2609_13074.deriv_tableOne_benchmark_neg`,
  `Papers.arxiv_2609_13074.isSymmetricLineBump_tableOne_benchmark`,
  `Papers.arxiv_2609_13074.isSymmetricRingBump_tableOne_benchmark` — certified threshold
  approximations, negative interface derivatives, and stationary line and ring bump existence for
  `tableOneParams` and `benchmarkHalfwidths`.
* `Papers.arxiv_2609_13074.isLinearlyStable_tableOne_benchmark`,
  `Papers.arxiv_2609_13074.isShiftDominantInstability_tableOne_star`,
  `Papers.arxiv_2609_13074.isScaleDominantInstability_tableOne_diamond` — certified linear
  stability, drift instability, and oscillatory scale-dominant instability across `(τ_p, τ_s)`.
* `Papers.arxiv_2609_13074.zeroInhibCouplingParams`,
  `Papers.arxiv_2609_13074.sampleGridThree`,
  `Papers.arxiv_2609_13074.stableSampleProportion_nonmonotonic_pv_sst`,
  `Papers.arxiv_2609_13074.figureSixBaseParams`,
  `Papers.arxiv_2609_13074.figureSixBroadSSTParams`,
  `Papers.arxiv_2609_13074.broadSST_expands_stability`,
  `Papers.arxiv_2609_13074.broadExc_loses_valid_bump` — certified nonmonotonic weak inhibitory
  connectivity sweep, SST spatial footprint stabilization, and excitatory footprint bump loss.

## Source correspondence

* Section 2, Figure 1C caption (line 103) and Section 3 (`\label{sec:stationary}`, lines 148–213):
  `benchmarkThresholds_approx`, `deriv_tableOne_benchmark_neg`,
  `isSymmetricLineBump_tableOne_benchmark`, `isSymmetricRingBump_tableOne_benchmark`.
* Section 5.1 (`\label{sec:bifurication}`, lines 334–354, Figure 4B–C):
  `isLinearlyStable_tableOne_benchmark`, `isShiftDominantInstability_tableOne_star`,
  `isScaleDominantInstability_tableOne_diamond`.
* Section 5.2 (`\label{sec:weakIConnect}`, lines 355–387, Figure 6A–F):
  `zeroInhibCouplingParams`, `sampleGridThree`, `stableSampleProportion_nonmonotonic_pv_sst`,
  `figureSixBaseParams`, `figureSixBroadSSTParams`, `broadSST_expands_stability`,
  `broadExc_loses_valid_bump`.

## Formalization Notes

None.
-/

public section

open Matrix Set

namespace Papers.arxiv_2609_13074

/-! ### Computable fixed-point spectral and stationary-bump certification helpers -/

private abbrev CertParamGrid := SubtypePop → SubtypePop → (ℤ × ℕ) × (ℤ × ℕ)
private abbrev CertTauVec := SubtypePop → ℤ × ℕ

private def certHw : SubtypePop → ℤ × ℕ
  | .exc => (7, 4)
  | .pv => (5, 4)
  | .sst => (3, 2)

private def certSignFp : SubtypePop → ScaledInterval → ScaledInterval
  | .exc, iv => iv
  | .pv, iv => iv.neg
  | .sst, iv => iv.neg

private def certAllPop (p : SubtypePop → Bool) : Bool :=
  p .exc && p .pv && p .sst

private def certKernelMinus (G : CertParamGrid) (m n : SubtypePop) : ScaledInterval :=
  let am := certHw m
  let an := certHw n
  let d : ℤ × ℕ := (((am.1 * (an.2 : ℤ) - an.1 * (am.2 : ℤ)).natAbs : ℤ), am.2 * an.2)
  let r := certDivRatio d (G m n).2
  (certFp (G m n).1).mul fpScaleN (fpExp (-r.1) r.2)

private def certKernelPlus (G : CertParamGrid) (m n : SubtypePop) : ScaledInterval :=
  let am := certHw m
  let an := certHw n
  let d : ℤ × ℕ := (((am.1 * (an.2 : ℤ) + an.1 * (am.2 : ℤ)).natAbs : ℤ), am.2 * an.2)
  let r := certDivRatio d (G m n).2
  (certFp (G m n).1).mul fpScaleN (fpExp (-r.1) r.2)

private def certKernelDiff (G : CertParamGrid) (m n : SubtypePop) : ScaledInterval :=
  (certKernelMinus G m n).sub (certKernelPlus G m n)

private def certKernelSum (G : CertParamGrid) (m n : SubtypePop) : ScaledInterval :=
  (certKernelMinus G m n).add (certKernelPlus G m n)

private def certSlopeFp (G : CertParamGrid) (m : SubtypePop) : ScaledInterval :=
  ((certKernelDiff G m .exc).sub (certKernelDiff G m .pv)).sub (certKernelDiff G m .sst)

private def certCoeffDiff (G : CertParamGrid) (m n : SubtypePop) : ScaledInterval :=
  certSignFp n (ScaledInterval.divPos fpScaleN (certKernelDiff G m n) (certSlopeFp G n))

private def certCoeffSum (G : CertParamGrid) (m n : SubtypePop) : ScaledInterval :=
  certSignFp n (ScaledInterval.divPos fpScaleN (certKernelSum G m n) (certSlopeFp G n))

private def certShiftEntry (G : CertParamGrid) (taus : CertTauVec) (m n : SubtypePop) :
    ScaledInterval :=
  let num := if m = n then (certCoeffDiff G m n).sub (fpRat 1 1) else certCoeffDiff G m n
  ScaledInterval.divPos fpScaleN num (certFp (taus m))

private def certScaleEntry (G : CertParamGrid) (taus : CertTauVec) (m n : SubtypePop) :
    ScaledInterval :=
  let num := if m = n then (certCoeffSum G m n).sub (fpRat 1 1) else certCoeffSum G m n
  ScaledInterval.divPos fpScaleN num (certFp (taus m))

private def certMatTrace (M : SubtypePop → SubtypePop → ScaledInterval) : ScaledInterval :=
  ((M .exc .exc).add (M .pv .pv)).add (M .sst .sst)

private def certMatSecondInv (M : SubtypePop → SubtypePop → ScaledInterval) : ScaledInterval :=
  let m01 := ((M .exc .exc).mul fpScaleN (M .pv .pv)).sub ((M .exc .pv).mul fpScaleN (M .pv .exc))
  let m02 :=
    ((M .exc .exc).mul fpScaleN (M .sst .sst)).sub ((M .exc .sst).mul fpScaleN (M .sst .exc))
  let m12 := ((M .pv .pv).mul fpScaleN (M .sst .sst)).sub ((M .pv .sst).mul fpScaleN (M .sst .pv))
  (m01.add m02).add m12

private def certMatDet (M : SubtypePop → SubtypePop → ScaledInterval) : ScaledInterval :=
  let t0 := (M .exc .exc).mul fpScaleN
    (((M .pv .pv).mul fpScaleN (M .sst .sst)).sub ((M .pv .sst).mul fpScaleN (M .sst .pv)))
  let t1 := (M .exc .pv).mul fpScaleN
    (((M .pv .exc).mul fpScaleN (M .sst .sst)).sub ((M .pv .sst).mul fpScaleN (M .sst .exc)))
  let t2 := (M .exc .sst).mul fpScaleN
    (((M .pv .exc).mul fpScaleN (M .sst .pv)).sub ((M .pv .pv).mul fpScaleN (M .sst .exc)))
  (t0.sub t1).add t2

private def certGridValid (G : CertParamGrid) (taus : CertTauVec) : Bool :=
  certAllPop (fun m ↦
    decide (0 < (taus m).2) && decide (0 < (certFp (taus m)).lo) &&
      decide (0 < (certSlopeFp G m).lo) &&
      certAllPop (fun n ↦
        decide (0 < (G m n).1.2) && decide (0 < (G m n).2.1) && decide (0 < (G m n).2.2)))

private def certShiftLt (G : CertParamGrid) (taus : CertTauVec) (mu : ℤ × ℕ) : Bool :=
  let m := certFp mu
  let tsh := certMatTrace (certShiftEntry G taus)
  let csh := certMatSecondInv (certShiftEntry G taus)
  decide (0 < (((fpRat 2 1).mul fpScaleN m).sub tsh).lo) &&
    decide (0 < (((m.mul fpScaleN m).sub (tsh.mul fpScaleN m)).add csh).lo)

private def certScaleLt (G : CertParamGrid) (taus : CertTauVec) (mu : ℤ × ℕ) : Bool :=
  let m := certFp mu
  let s2 := certMatTrace (certScaleEntry G taus)
  let s1 := certMatSecondInv (certScaleEntry G taus)
  let s0 := certMatDet (certScaleEntry G taus)
  let m2 := m.mul fpScaleN m
  let m3 := m.mul fpScaleN m2
  let p2 := ((fpRat 3 1).mul fpScaleN m).sub s2
  let p1 := (((fpRat 3 1).mul fpScaleN m2).sub
    (((fpRat 2 1).mul fpScaleN s2).mul fpScaleN m)).add s1
  let p0 := ((m3.sub (s2.mul fpScaleN m2)).add (s1.mul fpScaleN m)).sub s0
  decide (0 < p2.lo) && decide (0 < p0.lo) && decide (0 < ((p2.mul fpScaleN p1).sub p0).lo)

private def certMetricLt (G : CertParamGrid) (taus : CertTauVec) (mu : ℤ × ℕ) : Bool :=
  let csh := certMatSecondInv (certShiftEntry G taus)
  decide (0 < mu.2) && (decide (0 < csh.lo) || decide (csh.hi < 0)) &&
    certShiftLt G taus mu && certScaleLt G taus mu

private def certShiftFail (G : CertParamGrid) (taus : CertTauVec) (mu : ℤ × ℕ) : Bool :=
  let m := certFp mu
  let tsh := certMatTrace (certShiftEntry G taus)
  let csh := certMatSecondInv (certShiftEntry G taus)
  decide ((((fpRat 2 1).mul fpScaleN m).sub tsh).hi < 0) ||
    decide ((((m.mul fpScaleN m).sub (tsh.mul fpScaleN m)).add csh).hi < 0)

private def certScaleFail (G : CertParamGrid) (taus : CertTauVec) (mu : ℤ × ℕ) : Bool :=
  let m := certFp mu
  let s2 := certMatTrace (certScaleEntry G taus)
  let s1 := certMatSecondInv (certScaleEntry G taus)
  let s0 := certMatDet (certScaleEntry G taus)
  let m2 := m.mul fpScaleN m
  let m3 := m.mul fpScaleN m2
  let p2 := ((fpRat 3 1).mul fpScaleN m).sub s2
  let p1 := (((fpRat 3 1).mul fpScaleN m2).sub
    (((fpRat 2 1).mul fpScaleN s2).mul fpScaleN m)).add s1
  let p0 := ((m3.sub (s2.mul fpScaleN m2)).add (s1.mul fpScaleN m)).sub s0
  decide (p2.hi < 0) || decide (p0.hi < 0) || decide (((p2.mul fpScaleN p1).sub p0).hi < 0)

private def certMetricGe (G : CertParamGrid) (taus : CertTauVec) (mu : ℤ × ℕ) : Bool :=
  let csh := certMatSecondInv (certShiftEntry G taus)
  decide (0 < mu.2) && (decide (0 < csh.lo) || decide (csh.hi < 0)) &&
    (certShiftFail G taus mu || certScaleFail G taus mu)

private def certShiftDom (G : CertParamGrid) (taus : CertTauVec) : Bool :=
  decide ((certMatSecondInv (certShiftEntry G taus)).hi < 0) && certScaleLt G taus (0, 1)

private def certScaleDom (G : CertParamGrid) (taus : CertTauVec) : Bool :=
  decide ((certMatSecondInv (certShiftEntry G taus)).hi < 0) &&
    certShiftLt G taus (3, 50) && certScaleFail G taus (3, 50)

private def mkBumpSpec (G : CertParamGrid) (x0s : SubtypePop → ℤ × ℕ)
    (m : SubtypePop) : CertBumpSpec :=
  { ampExc := (G m .exc).1, scaleExc := (G m .exc).2
    ampPv := (G m .pv).1, scalePv := (G m .pv).2
    ampSst := (G m .sst).1, scaleSst := (G m .sst).2
    x0 := x0s m, halfwidth := certHw m }

private def certRowBumpOk (S : CertBumpSpec) : Bool :=
  decide (0 ≤ S.ampExc.1) && decide (0 < S.ampExc.2) &&
    decide (0 < S.scaleExc.1) && decide (0 < S.scaleExc.2) &&
    decide (0 ≤ S.ampPv.1) && decide (0 < S.ampPv.2) &&
    decide (0 < S.scalePv.1) && decide (0 < S.scalePv.2) &&
    decide (0 ≤ S.ampSst.1) && decide (0 < S.ampSst.2) &&
    decide (0 < S.scaleSst.1) && decide (0 < S.scaleSst.2) &&
    decide (0 < S.x0.1) && decide (0 < S.x0.2) &&
    decide (7 * (S.x0.2 : ℤ) ≤ 4 * S.x0.1) &&
    decide ((certDerivUpperI1 S).hi < 0) &&
    decide ((certDerivUpperI2 S (5, 4) (11, 8)).hi < 0) &&
    decide ((certDerivUpperI2 S (11, 8) (3, 2)).hi < 0) &&
    decide ((certDerivUpperI3 S).hi < 0) &&
    decide ((certDerivUpperI4 S).hi < 0) &&
    decide ((certTailFp S).hi < 0)

private def certBumpGridOk (G : CertParamGrid) (x0s : SubtypePop → ℤ × ℕ) : Bool :=
  certAllPop fun m ↦ certRowBumpOk (mkBumpSpec G x0s m)

private def certProfileFp (G : CertParamGrid) (m : SubtypePop) (xq : ℤ × ℕ) : ScaledInterval :=
  ((certConvFp (G m .exc).1 (G m .exc).2 (7, 4) xq).sub
    (certConvFp (G m .pv).1 (G m .pv).2 (5, 4) xq)).sub
    (certConvFp (G m .sst).1 (G m .sst).2 (3, 2) xq)

private def t1Grid : CertParamGrid
  | .exc, .exc => ((3, 5), (1, 1)) | .exc, .pv => ((3, 20), (3, 2))
  | .exc, .sst => ((3, 20), (2, 1)) | .pv, .exc => ((1, 5), (8, 5))
  | .pv, .pv => ((1, 100), (1, 1)) | .pv, .sst => ((1, 100), (2, 1))
  | .sst, .exc => ((1, 10), (2, 1)) | .sst, .pv => ((0, 1), (2, 1))
  | .sst, .sst => ((0, 1), (2, 1))

private def pvSstGrid (alpha : ℤ × ℕ) : CertParamGrid
  | .exc, .exc => ((3, 5), (1, 1)) | .exc, .pv => ((3, 20), (3, 2))
  | .exc, .sst => ((3, 20), (2, 1)) | .pv, .exc => ((1, 5), (8, 5))
  | .pv, .pv => ((0, 1), (1, 1)) | .pv, .sst => (alpha, (2, 1))
  | .sst, .exc => ((1, 10), (2, 1)) | .sst, .pv => ((0, 1), (2, 1))
  | .sst, .sst => ((0, 1), (2, 1))

private def figSixBaseGrid : CertParamGrid
  | .exc, .exc => ((3, 5), (1, 1)) | .exc, .pv => ((3, 20), (3, 2))
  | .exc, .sst => ((3, 20), (2, 1)) | .pv, .exc => ((1, 5), (8, 5))
  | .pv, .pv => ((1, 100), (1, 1)) | .pv, .sst => ((1, 100), (2, 1))
  | .sst, .exc => ((1, 10), (2, 1)) | .sst, .pv => ((1, 100), (2, 1))
  | .sst, .sst => ((1, 100), (2, 1))

private def figSixBroadSstGrid : CertParamGrid :=
  fun m n ↦ if n = .sst then ((figSixBaseGrid m n).1, (6, 1)) else figSixBaseGrid m n

private def figSixBroadExcGrid : CertParamGrid :=
  fun m n ↦ if n = .exc then ((figSixBaseGrid m n).1, (6, 1)) else figSixBaseGrid m n

private def tauUnit : CertTauVec := fun _ ↦ (1, 1)

private def tauPair (p s : ℤ × ℕ) : CertTauVec
  | .exc => (1, 1) | .pv => p | .sst => s

private def x0Three : SubtypePop → ℤ × ℕ := fun _ ↦ (3, 1)
private def x0PvFour : SubtypePop → ℤ × ℕ | .pv => (4, 1) | _ => (3, 1)
private def x0ExcFour : SubtypePop → ℤ × ℕ | .exc => (4, 1) | _ => (3, 1)

noncomputable section

private lemma certAllPop_iff (p : SubtypePop → Bool) :
    certAllPop p = true ↔ ∀ m, p m = true := by
  simp only [certAllPop, Bool.and_eq_true]
  exact ⟨fun ⟨⟨he, hp⟩, hs⟩ m ↦ by cases m <;> assumption, fun h ↦ ⟨⟨h .exc, h .pv⟩, h .sst⟩⟩

private lemma mem_divPos {A B : ScaledInterval} {x y : ℝ} (hx : A.mem fpScaleN x)
    (hy : B.mem fpScaleN y) (hB : 0 < B.lo) :
    (ScaledInterval.divPos fpScaleN A B).mem fpScaleN (x / y) := by
  have hS : (0 : ℝ) < fpScaleN := Nat.cast_pos.mpr fpScaleN_pos
  have hBhi : 0 < B.hi := by
    have hle : (B.lo : ℝ) / fpScaleN ≤ (B.hi : ℝ) / fpScaleN := hy.1.trans hy.2
    have hle' : (B.lo : ℝ) ≤ (B.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp hle
    exact lt_of_lt_of_le hB (Int.cast_le.mp hle')
  have hdiv : A.div? fpScaleN B = some (ScaledInterval.divPos fpScaleN A B) :=
    (ite_eq_left hB).trans (ite_eq_left hBhi)
  exact ScaledInterval.mem_div? fpScaleN_pos hdiv hx hy

private lemma pos_of_mem_lo_pos {iv : ScaledInterval} {x : ℝ}
    (hx : iv.mem fpScaleN x) (h : 0 < iv.lo) : 0 < x :=
  ScaledInterval.pos_of_isPos fpScaleN_pos ((ScaledInterval.isPos_eq_true iv).mpr h) hx

private lemma lt_zero_of_mem_hi_neg {iv : ScaledInterval} {x : ℝ}
    (hx : iv.mem fpScaleN x) (h : iv.hi < 0) : x < 0 :=
  ScaledInterval.neg_of_isNeg fpScaleN_pos ((ScaledInterval.isNeg_eq_true iv).mpr h) hx

private lemma mem_fpRat_one : (fpRat 1 1).mem fpScaleN (1 : ℝ) := by
  simpa using mem_fpRat 1 one_pos

private lemma mem_fpRat_two : (fpRat 2 1).mem fpScaleN (2 : ℝ) := by
  simpa using mem_fpRat 2 one_pos

private lemma mem_fpRat_three : (fpRat 3 1).mem fpScaleN (3 : ℝ) := by
  simpa using mem_fpRat 3 one_pos

private def popFin3 : SubtypePop ≃ Fin 3 where
  toFun | .exc => 0 | .pv => 1 | .sst => 2
  invFun | ⟨0, _⟩ => .exc | ⟨1, _⟩ => .pv | ⟨2, _⟩ => .sst
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma det_subtypePop_eq (M : Matrix SubtypePop SubtypePop ℝ) :
    Matrix.det M =
      M .exc .exc * (M .pv .pv * M .sst .sst - M .pv .sst * M .sst .pv) -
        M .exc .pv * (M .pv .exc * M .sst .sst - M .pv .sst * M .sst .exc) +
        M .exc .sst * (M .pv .exc * M .sst .pv - M .pv .pv * M .sst .exc) := by
  let Mf : Matrix (Fin 3) (Fin 3) ℝ := Matrix.reindex popFin3 popFin3 M
  have hd : Matrix.det M = Matrix.det Mf := (Matrix.det_reindex_self popFin3 M).symm
  rw [hd, Matrix.det_fin_three Mf]
  simp only [Mf, Matrix.reindex_apply, Matrix.submatrix_apply, popFin3, Equiv.coe_fn_symm_mk]
  ring

private lemma certRat_div_eq (a b : ℤ × ℕ) (hb : 0 < b.1) :
    certRat a / certRat b = ((certDivRatio a b).1 : ℝ) / ((certDivRatio a b).2 : ℝ) := by
  have hb1 : (b.1.natAbs : ℝ) = (b.1 : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb.le]
  rw [certRat_def, certRat_def, certDivRatio_def]
  push_cast
  rw [hb1]
  field_simp

private lemma mem_certFp (pq : ℤ × ℕ) (hq : 0 < pq.2) :
    (certFp pq).mem fpScaleN (certRat pq) := by
  simpa only [certRat_def, certFp_def] using mem_fpRat pq.1 hq

private lemma benchmarkHalfwidths_eq_certHw (m : SubtypePop) :
    benchmarkHalfwidths m = certRat (certHw m) := by
  cases m <;> norm_num [certRat_def, certHw]

private lemma mem_certKernelMinus_Plus {P : NeuralFieldParams} (G : CertParamGrid)
    (m n : SubtypePop) (hA : 0 < (G m n).1.2) (hs1 : 0 < (G m n).2.1)
    (hEqA : P.amp m n = certRat (G m n).1) (hEqS : P.scale m n = certRat (G m n).2) :
    (certKernelMinus G m n).mem fpScaleN (interfaceKernelMinus P benchmarkHalfwidths m n) ∧
      (certKernelPlus G m n).mem fpScaleN (interfaceKernelPlus P benchmarkHalfwidths m n) := by
  have hhw_pos (k : SubtypePop) : 0 < (certHw k).2 := by cases k <;> decide
  have hd_den : 0 < (certHw m).2 * (certHw n).2 := Nat.mul_pos (hhw_pos m) (hhw_pos n)
  let dm : ℤ × ℕ :=
    ((((certHw m).1 * ((certHw n).2 : ℤ) - (certHw n).1 * ((certHw m).2 : ℤ)).natAbs : ℤ),
      (certHw m).2 * (certHw n).2)
  let dp : ℤ × ℕ :=
    ((((certHw m).1 * ((certHw n).2 : ℤ) + (certHw n).1 * ((certHw m).2 : ℤ)).natAbs : ℤ),
      (certHw m).2 * (certHw n).2)
  have hsub_abs : |benchmarkHalfwidths m - benchmarkHalfwidths n| = certRat dm := by
    cases m <;> cases n <;> norm_num [dm, certHw, certRat_def]
  have hadd_abs : |benchmarkHalfwidths m + benchmarkHalfwidths n| = certRat dp := by
    cases m <;> cases n <;> norm_num [dp, certHw, certRat_def]
  refine ⟨?_, ?_⟩
  · rw [interfaceKernelMinus_def, expWeightKernel_def, hEqA, hEqS, hsub_abs, neg_div,
      certRat_div_eq _ _ hs1, ← neg_div]
    exact ScaledInterval.mem_mul fpScaleN_pos (mem_certFp _ hA)
      (mem_fpExp_neg (certDivRatio dm (G m n).2).1
        (Nat.mul_pos hd_den (Int.natAbs_pos.mpr hs1.ne')))
  · rw [interfaceKernelPlus_def, expWeightKernel_def, hEqA, hEqS, hadd_abs, neg_div,
      certRat_div_eq _ _ hs1, ← neg_div]
    exact ScaledInterval.mem_mul fpScaleN_pos (mem_certFp _ hA)
      (mem_fpExp_neg (certDivRatio dp (G m n).2).1
        (Nat.mul_pos hd_den (Int.natAbs_pos.mpr hs1.ne')))

private lemma certSpectral_sound {P : NeuralFieldParams} (G : CertParamGrid) (taus : CertTauVec)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (hTau : ∀ m, P.tau m = certRat (taus m))
    (hvalid : certGridValid G taus = true) :
    (∀ m, P.tau m ≠ 0) ∧
      (∀ n, deriv (stationaryBumpProfile P benchmarkHalfwidths n) (benchmarkHalfwidths n) < 0) ∧
      (certMatTrace (certShiftEntry G taus)).mem fpScaleN (shiftTrace P benchmarkHalfwidths) ∧
      (certMatSecondInv (certShiftEntry G taus)).mem fpScaleN
        (shiftSecondInvariant P benchmarkHalfwidths) ∧
      (certMatTrace (certScaleEntry G taus)).mem fpScaleN (scaleTrace P benchmarkHalfwidths) ∧
      (certMatSecondInv (certScaleEntry G taus)).mem fpScaleN
        (scaleSecondInvariant P benchmarkHalfwidths) ∧
      (certMatDet (certScaleEntry G taus)).mem fpScaleN (scaleDet P benchmarkHalfwidths) := by
  have hv := (certAllPop_iff _).mp hvalid
  have htau_q (m : SubtypePop) : 0 < (taus m).2 := by
    have hm := hv m; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.1.1
  have htau_lo (m : SubtypePop) : 0 < (certFp (taus m)).lo := by
    have hm := hv m; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.1.2
  have hsl_lo (m : SubtypePop) : 0 < (certSlopeFp G m).lo := by
    have hm := hv m; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.1.2
  have hG (m n : SubtypePop) :
      0 < (G m n).1.2 ∧ 0 < (G m n).2.1 ∧ 0 < (G m n).2.2 := by
    have hm := hv m; simp only [Bool.and_eq_true] at hm
    have hmn := (certAllPop_iff _).mp hm.2 n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmn
    exact ⟨hmn.1.1, hmn.1.2, hmn.2⟩
  have htau_iv (m : SubtypePop) : (certFp (taus m)).mem fpScaleN (P.tau m) := by
    rw [hTau m]; exact mem_certFp _ (htau_q m)
  have htau_ne (m : SubtypePop) : P.tau m ≠ 0 :=
    (pos_of_mem_lo_pos (htau_iv m) (htau_lo m)).ne'
  have hK (m n : SubtypePop) :=
    mem_certKernelMinus_Plus G m n (hG m n).1 (hG m n).2.1 (hEq m n).1 (hEq m n).2
  have hKd (m n : SubtypePop) :
      (certKernelDiff G m n).mem fpScaleN (interfaceKernelDiff P benchmarkHalfwidths m n) := by
    rw [interfaceKernelDiff_def]; exact ScaledInterval.mem_sub (hK m n).1 (hK m n).2
  have hKs (m n : SubtypePop) :
      (certKernelSum G m n).mem fpScaleN
        (interfaceKernelMinus P benchmarkHalfwidths m n +
          interfaceKernelPlus P benchmarkHalfwidths m n) :=
    ScaledInterval.mem_add (hK m n).1 (hK m n).2
  have hneg_deriv_iv (n : SubtypePop) :
      (certSlopeFp G n).mem fpScaleN
        (-deriv (stationaryBumpProfile P benchmarkHalfwidths n) (benchmarkHalfwidths n)) := by
    have hd : -deriv (stationaryBumpProfile P benchmarkHalfwidths n) (benchmarkHalfwidths n) =
        interfaceKernelDiff P benchmarkHalfwidths n .exc -
          interfaceKernelDiff P benchmarkHalfwidths n .pv -
          interfaceKernelDiff P benchmarkHalfwidths n .sst := by
      rw [deriv_stationaryBumpProfile_at_halfwidth_eq_neg_sum, neg_neg, sum_subtypePop]
      simp only [popSign_exc, popSign_pv, popSign_sst]; ring
    rw [hd]
    exact ScaledInterval.mem_sub (ScaledInterval.mem_sub (hKd n .exc) (hKd n .pv)) (hKd n .sst)
  have hderiv (n : SubtypePop) :
      deriv (stationaryBumpProfile P benchmarkHalfwidths n) (benchmarkHalfwidths n) < 0 := by
    have hpos := pos_of_mem_lo_pos (hneg_deriv_iv n) (hsl_lo n)
    linarith only [hpos]
  have hsl_iv (n : SubtypePop) :
      (certSlopeFp G n).mem fpScaleN (interfaceSlopeAbs P benchmarkHalfwidths n) := by
    rw [interfaceSlopeAbs_eq_neg_deriv_of_neg (hderiv n)]
    exact hneg_deriv_iv n
  have hSign {iv : ScaledInterval} {x : ℝ} (n : SubtypePop) (hx : iv.mem fpScaleN x) :
      (certSignFp n iv).mem fpScaleN (popSign n * x) := by
    cases n <;> simp only [certSignFp, popSign_exc, popSign_pv, popSign_sst, one_mul, neg_one_mul]
    · exact hx
    · exact ScaledInterval.mem_neg hx
    · exact ScaledInterval.mem_neg hx
  have hCd (m n : SubtypePop) :
      (certCoeffDiff G m n).mem fpScaleN
        (interfaceCoeffMinus P benchmarkHalfwidths m n -
          interfaceCoeffPlus P benchmarkHalfwidths m n) := by
    have hrew : interfaceCoeffMinus P benchmarkHalfwidths m n -
        interfaceCoeffPlus P benchmarkHalfwidths m n =
        popSign n *
          (interfaceKernelDiff P benchmarkHalfwidths m n /
            interfaceSlopeAbs P benchmarkHalfwidths n) := by
      rw [interfaceCoeffMinus_def, interfaceCoeffPlus_def, interfaceKernelDiff_def]; ring
    rw [hrew]
    exact hSign n (mem_divPos (hKd m n) (hsl_iv n) (hsl_lo n))
  have hCs (m n : SubtypePop) :
      (certCoeffSum G m n).mem fpScaleN
        (interfaceCoeffMinus P benchmarkHalfwidths m n +
          interfaceCoeffPlus P benchmarkHalfwidths m n) := by
    have hrew : interfaceCoeffMinus P benchmarkHalfwidths m n +
        interfaceCoeffPlus P benchmarkHalfwidths m n =
        popSign n *
          ((interfaceKernelMinus P benchmarkHalfwidths m n +
            interfaceKernelPlus P benchmarkHalfwidths m n) /
            interfaceSlopeAbs P benchmarkHalfwidths n) := by
      rw [interfaceCoeffMinus_def, interfaceCoeffPlus_def]; ring
    rw [hrew]
    exact hSign n (mem_divPos (hKs m n) (hsl_iv n) (hsl_lo n))
  have hSh (m n : SubtypePop) :
      (certShiftEntry G taus m n).mem fpScaleN
        (shiftGenMatrixReal P benchmarkHalfwidths m n) := by
    rw [shiftGenMatrixReal_apply]
    dsimp [certShiftEntry]
    refine mem_divPos ?_ (htau_iv m) (htau_lo m)
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]; exact ScaledInterval.mem_sub (hCd m m) mem_fpRat_one
    · simp only [hmn, ↓reduceIte, sub_zero]; exact hCd m n
  have hSc (m n : SubtypePop) :
      (certScaleEntry G taus m n).mem fpScaleN
        (scaleGenMatrixReal P benchmarkHalfwidths m n) := by
    rw [scaleGenMatrixReal_apply]
    dsimp [certScaleEntry]
    refine mem_divPos ?_ (htau_iv m) (htau_lo m)
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]; exact ScaledInterval.mem_sub (hCs m m) mem_fpRat_one
    · simp only [hmn, ↓reduceIte, sub_zero]; exact hCs m n
  have hMatInvs (Miv : SubtypePop → SubtypePop → ScaledInterval)
      (M : Matrix SubtypePop SubtypePop ℝ)
      (hM : ∀ m n, (Miv m n).mem fpScaleN (M m n)) :
      (certMatTrace Miv).mem fpScaleN (Matrix.trace M) ∧
        (certMatSecondInv Miv).mem fpScaleN (M.principalMinorSum 2) ∧
        (certMatDet Miv).mem fpScaleN (Matrix.det M) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.trace, sum_subtypePop]
      exact ScaledInterval.mem_add
        (ScaledInterval.mem_add (hM .exc .exc) (hM .pv .pv)) (hM .sst .sst)
    · rw [principalMinorSum_two_subtypePop]
      exact ScaledInterval.mem_add (ScaledInterval.mem_add
        (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos (hM .exc .exc) (hM .pv .pv))
          (ScaledInterval.mem_mul fpScaleN_pos (hM .exc .pv) (hM .pv .exc)))
        (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos (hM .exc .exc) (hM .sst .sst))
          (ScaledInterval.mem_mul fpScaleN_pos (hM .exc .sst) (hM .sst .exc))))
        (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos (hM .pv .pv) (hM .sst .sst))
          (ScaledInterval.mem_mul fpScaleN_pos (hM .pv .sst) (hM .sst .pv)))
    · rw [det_subtypePop_eq]
      exact ScaledInterval.mem_add
        (ScaledInterval.mem_sub
          (ScaledInterval.mem_mul fpScaleN_pos (hM .exc .exc)
            (ScaledInterval.mem_sub
              (ScaledInterval.mem_mul fpScaleN_pos (hM .pv .pv) (hM .sst .sst))
              (ScaledInterval.mem_mul fpScaleN_pos (hM .pv .sst) (hM .sst .pv))))
          (ScaledInterval.mem_mul fpScaleN_pos (hM .exc .pv)
            (ScaledInterval.mem_sub
              (ScaledInterval.mem_mul fpScaleN_pos (hM .pv .exc) (hM .sst .sst))
              (ScaledInterval.mem_mul fpScaleN_pos (hM .pv .sst) (hM .sst .exc)))))
        (ScaledInterval.mem_mul fpScaleN_pos (hM .exc .sst)
          (ScaledInterval.mem_sub
            (ScaledInterval.mem_mul fpScaleN_pos (hM .pv .exc) (hM .sst .pv))
            (ScaledInterval.mem_mul fpScaleN_pos (hM .pv .pv) (hM .sst .exc))))
  obtain ⟨hTrSh, hC1Sh, _⟩ := hMatInvs _ _ hSh
  obtain ⟨hTrSc, hC1Sc, hDetSc⟩ := hMatInvs _ _ hSc
  rw [← shiftTrace_def] at hTrSh
  rw [← shiftSecondInvariant_def] at hC1Sh
  rw [← scaleTrace_def] at hTrSc
  rw [← scaleSecondInvariant_def] at hC1Sc
  rw [← scaleDet_def] at hDetSc
  exact ⟨htau_ne, hderiv, hTrSh, hC1Sh, hTrSc, hC1Sc, hDetSc⟩

private lemma certShiftLt_sound {P : NeuralFieldParams} {G : CertParamGrid} {taus : CertTauVec}
    (htsh : (certMatTrace (certShiftEntry G taus)).mem fpScaleN (shiftTrace P benchmarkHalfwidths))
    (hcsh : (certMatSecondInv (certShiftEntry G taus)).mem fpScaleN
      (shiftSecondInvariant P benchmarkHalfwidths))
    {mu : ℤ × ℕ} (hmu : 0 < mu.2) (hok : certShiftLt G taus mu = true) :
    lambdaShiftReduced P benchmarkHalfwidths < certRat mu := by
  simp only [certShiftLt, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hm := mem_certFp mu hmu
  have h1 := pos_of_mem_lo_pos
    (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two hm) htsh) hok.1
  have h2 := pos_of_mem_lo_pos
    (ScaledInterval.mem_add
      (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos hm hm)
        (ScaledInterval.mem_mul fpScaleN_pos htsh hm)) hcsh) hok.2
  rw [lambdaShiftReduced_lt_iff]
  exact ⟨by linarith only [h1], by simpa only [sq] using h2⟩

private lemma certScaleLt_sound {P : NeuralFieldParams} {G : CertParamGrid} {taus : CertTauVec}
    (hs2 : (certMatTrace (certScaleEntry G taus)).mem fpScaleN (scaleTrace P benchmarkHalfwidths))
    (hs1 : (certMatSecondInv (certScaleEntry G taus)).mem fpScaleN
      (scaleSecondInvariant P benchmarkHalfwidths))
    (hs0 : (certMatDet (certScaleEntry G taus)).mem fpScaleN (scaleDet P benchmarkHalfwidths))
    {mu : ℤ × ℕ} (hmu : 0 < mu.2) (hok : certScaleLt G taus mu = true) :
    lambdaScale P benchmarkHalfwidths < certRat mu := by
  simp only [certScaleLt, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hm := mem_certFp mu hmu
  have hm2 := ScaledInterval.mem_mul fpScaleN_pos hm hm
  have hm3 := ScaledInterval.mem_mul fpScaleN_pos hm hm2
  have hp2 := ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_three hm) hs2
  have hp1 := ScaledInterval.mem_add
    (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_three hm2)
      (ScaledInterval.mem_mul fpScaleN_pos
        (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two hs2) hm)) hs1
  have hp0 := ScaledInterval.mem_sub
    (ScaledInterval.mem_add
      (ScaledInterval.mem_sub hm3 (ScaledInterval.mem_mul fpScaleN_pos hs2 hm2))
      (ScaledInterval.mem_mul fpScaleN_pos hs1 hm)) hs0
  have c1 := pos_of_mem_lo_pos hp2 hok.1.1
  have c2 := pos_of_mem_lo_pos hp0 hok.1.2
  have c3 := pos_of_mem_lo_pos
    (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos hp2 hp1) hp0) hok.2
  rw [lambdaScale_lt_iff]
  refine ⟨c1, ?_, ?_⟩
  · convert c2 using 1; ring
  · have h3' : 0 < (3 * certRat mu - scaleTrace P benchmarkHalfwidths) *
        (3 * (certRat mu * certRat mu) - 2 * scaleTrace P benchmarkHalfwidths * certRat mu +
          scaleSecondInvariant P benchmarkHalfwidths) -
        (certRat mu * (certRat mu * certRat mu) -
          scaleTrace P benchmarkHalfwidths * (certRat mu * certRat mu) +
          scaleSecondInvariant P benchmarkHalfwidths * certRat mu -
          scaleDet P benchmarkHalfwidths) := c3
    linarith [show certRat mu ^ 2 = certRat mu * certRat mu by ring,
      show certRat mu ^ 3 = certRat mu * (certRat mu * certRat mu) by ring]

private lemma certShiftFail_sound {P : NeuralFieldParams} {G : CertParamGrid} {taus : CertTauVec}
    (htsh : (certMatTrace (certShiftEntry G taus)).mem fpScaleN (shiftTrace P benchmarkHalfwidths))
    (hcsh : (certMatSecondInv (certShiftEntry G taus)).mem fpScaleN
      (shiftSecondInvariant P benchmarkHalfwidths))
    {mu : ℤ × ℕ} (hmu : 0 < mu.2) (hfail : certShiftFail G taus mu = true) :
    certRat mu ≤ lambdaShiftReduced P benchmarkHalfwidths := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := (lambdaShiftReduced_lt_iff P benchmarkHalfwidths (certRat mu)).mp hlt
  have hm := mem_certFp mu hmu
  simp only [certShiftFail, Bool.or_eq_true, decide_eq_true_eq] at hfail
  rcases hfail with hf1 | hf2
  · have hn := lt_zero_of_mem_hi_neg
      (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two hm) htsh) hf1
    linarith only [h1, hn]
  · have hn := lt_zero_of_mem_hi_neg
      (ScaledInterval.mem_add
        (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos hm hm)
          (ScaledInterval.mem_mul fpScaleN_pos htsh hm)) hcsh) hf2
    rw [sq] at h2
    linarith only [h2, hn]

private lemma certScaleFail_sound {P : NeuralFieldParams} {G : CertParamGrid} {taus : CertTauVec}
    (hs2 : (certMatTrace (certScaleEntry G taus)).mem fpScaleN (scaleTrace P benchmarkHalfwidths))
    (hs1 : (certMatSecondInv (certScaleEntry G taus)).mem fpScaleN
      (scaleSecondInvariant P benchmarkHalfwidths))
    (hs0 : (certMatDet (certScaleEntry G taus)).mem fpScaleN (scaleDet P benchmarkHalfwidths))
    {mu : ℤ × ℕ} (hmu : 0 < mu.2) (hfail : certScaleFail G taus mu = true) :
    certRat mu ≤ lambdaScale P benchmarkHalfwidths := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2, h3⟩ := (lambdaScale_lt_iff P benchmarkHalfwidths (certRat mu)).mp hlt
  have hm := mem_certFp mu hmu
  have hm2 := ScaledInterval.mem_mul fpScaleN_pos hm hm
  have hm3 := ScaledInterval.mem_mul fpScaleN_pos hm hm2
  have hp2 := ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_three hm) hs2
  have hp1 := ScaledInterval.mem_add
    (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_three hm2)
      (ScaledInterval.mem_mul fpScaleN_pos
        (ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two hs2) hm)) hs1
  have hp0 := ScaledInterval.mem_sub
    (ScaledInterval.mem_add
      (ScaledInterval.mem_sub hm3 (ScaledInterval.mem_mul fpScaleN_pos hs2 hm2))
      (ScaledInterval.mem_mul fpScaleN_pos hs1 hm)) hs0
  simp only [certScaleFail, Bool.or_eq_true, decide_eq_true_eq] at hfail
  have hsq : certRat mu ^ 2 = certRat mu * certRat mu := by ring
  have hcb : certRat mu ^ 3 = certRat mu * (certRat mu * certRat mu) := by ring
  rcases hfail with (hf1 | hf2) | hf3
  · have hn := lt_zero_of_mem_hi_neg hp2 hf1; linarith only [h1, hn]
  · have hn := lt_zero_of_mem_hi_neg hp0 hf2; rw [hcb, hsq] at h2; linarith only [h2, hn]
  · have hn := lt_zero_of_mem_hi_neg
      (ScaledInterval.mem_sub (ScaledInterval.mem_mul fpScaleN_pos hp2 hp1) hp0) hf3
    rw [hcb, hsq] at h3; linarith only [h3, hn]

private lemma cert_stabilityMetric_lt {P : NeuralFieldParams} (G : CertParamGrid)
    (taus : CertTauVec)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (hTau : ∀ m, P.tau m = certRat (taus m)) (mu : ℤ × ℕ)
    (hvalid : certGridValid G taus = true := by decide +kernel)
    (hok : certMetricLt G taus mu = true := by decide +kernel) :
    stabilityMetric P benchmarkHalfwidths < certRat mu := by
  obtain ⟨htau_ne, hderiv, htsh, hcsh, hs2, hs1, hs0⟩ := certSpectral_sound G taus hEq hTau hvalid
  simp only [certMetricLt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hmu, hc1_nz⟩, hsh⟩, hsc⟩
  have hc1 : shiftSecondInvariant P benchmarkHalfwidths ≠ 0 := by
    rcases hc1_nz with hp | hn
    · exact (pos_of_mem_lo_pos hcsh hp).ne'
    · exact (lt_zero_of_mem_hi_neg hcsh hn).ne
  rw [stabilityMetric_def, max_lt_iff, lambdaShift_eq_lambdaShiftReduced htau_ne hderiv hc1]
  exact ⟨certShiftLt_sound htsh hcsh hmu hsh, certScaleLt_sound hs2 hs1 hs0 hmu hsc⟩

private lemma cert_le_stabilityMetric {P : NeuralFieldParams} (G : CertParamGrid)
    (taus : CertTauVec)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (hTau : ∀ m, P.tau m = certRat (taus m)) (mu : ℤ × ℕ)
    (hvalid : certGridValid G taus = true := by decide +kernel)
    (hok : certMetricGe G taus mu = true := by decide +kernel) :
    certRat mu ≤ stabilityMetric P benchmarkHalfwidths := by
  obtain ⟨htau_ne, hderiv, htsh, hcsh, hs2, hs1, hs0⟩ := certSpectral_sound G taus hEq hTau hvalid
  simp only [certMetricGe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hmu, hc1_nz⟩, hfail⟩
  have hc1 : shiftSecondInvariant P benchmarkHalfwidths ≠ 0 := by
    rcases hc1_nz with hp | hn
    · exact (pos_of_mem_lo_pos hcsh hp).ne'
    · exact (lt_zero_of_mem_hi_neg hcsh hn).ne
  rw [stabilityMetric_def, lambdaShift_eq_lambdaShiftReduced htau_ne hderiv hc1]
  rcases hfail with hf_sh | hf_sc
  · exact (certShiftFail_sound htsh hcsh hmu hf_sh).trans (le_max_left _ _)
  · exact (certScaleFail_sound hs2 hs1 hs0 hmu hf_sc).trans (le_max_right _ _)

private lemma cert_isLinearlyStable {P : NeuralFieldParams} (G : CertParamGrid) (taus : CertTauVec)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (hTau : ∀ m, P.tau m = certRat (taus m))
    (hvalid : certGridValid G taus = true := by decide +kernel)
    (hok : certMetricLt G taus (0, 1) = true := by decide +kernel) :
    IsLinearlyStable P benchmarkHalfwidths := by
  rw [isLinearlyStable_def]
  simpa [certRat_def] using cert_stabilityMetric_lt G taus hEq hTau (0, 1) hvalid hok

private lemma cert_not_isLinearlyStable {P : NeuralFieldParams} (G : CertParamGrid)
    (taus : CertTauVec)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (hTau : ∀ m, P.tau m = certRat (taus m))
    (hvalid : certGridValid G taus = true := by decide +kernel)
    (hok : certMetricGe G taus (0, 1) = true := by decide +kernel) :
    ¬ IsLinearlyStable P benchmarkHalfwidths := by
  rw [isLinearlyStable_def, not_lt]
  simpa [certRat_def] using cert_le_stabilityMetric G taus hEq hTau (0, 1) hvalid hok

private lemma cert_isShiftDominantInstability {P : NeuralFieldParams} (G : CertParamGrid)
    (taus : CertTauVec)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (hTau : ∀ m, P.tau m = certRat (taus m))
    (hvalid : certGridValid G taus = true := by decide +kernel)
    (hok : certShiftDom G taus = true := by decide +kernel) :
    IsShiftDominantInstability P benchmarkHalfwidths := by
  obtain ⟨htau_ne, hderiv, _, hcsh, hs2, hs1, hs0⟩ := certSpectral_sound G taus hEq hTau hvalid
  simp only [certShiftDom, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hsh_pos :=
    lambdaShift_pos_of_shiftSecondInvariant_neg htau_ne hderiv (lt_zero_of_mem_hi_neg hcsh hok.1)
  have hsc_neg : lambdaScale P benchmarkHalfwidths < 0 := by
    simpa [certRat_def] using certScaleLt_sound hs2 hs1 hs0 one_pos hok.2
  exact isShiftDominantInstability_of_pos_neg hsh_pos hsc_neg

private lemma cert_isScaleDominantInstability {P : NeuralFieldParams} (G : CertParamGrid)
    (taus : CertTauVec)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (hTau : ∀ m, P.tau m = certRat (taus m))
    (hvalid : certGridValid G taus = true := by decide +kernel)
    (hok : certScaleDom G taus = true := by decide +kernel) :
    IsScaleDominantInstability P benchmarkHalfwidths := by
  obtain ⟨htau_ne, hderiv, htsh, hcsh, hs2, hs1, hs0⟩ := certSpectral_sound G taus hEq hTau hvalid
  simp only [certScaleDom, Bool.and_eq_true, decide_eq_true_eq] at hok
  have hc1_neg := lt_zero_of_mem_hi_neg hcsh hok.1.1
  have hsh_pos := lambdaShift_pos_of_shiftSecondInvariant_neg htau_ne hderiv hc1_neg
  have hsh_lt : lambdaShift P benchmarkHalfwidths < 3 / 50 := by
    rw [lambdaShift_eq_lambdaShiftReduced htau_ne hderiv hc1_neg.ne]
    simpa [certRat_def] using certShiftLt_sound htsh hcsh (by decide) hok.1.2
  have hsc_ge : (3 / 50 : ℝ) ≤ lambdaScale P benchmarkHalfwidths := by
    simpa [certRat_def] using certScaleFail_sound hs2 hs1 hs0 (by decide) hok.2
  rw [isScaleDominantInstability_def, stabilityMetric_def]
  exact ⟨lt_max_of_lt_left hsh_pos, lt_of_lt_of_le hsh_lt hsc_ge⟩

private lemma cert_isSymmetricLineBump {P : NeuralFieldParams} (G : CertParamGrid)
    (x0s : SubtypePop → ℤ × ℕ)
    (hamp : ∀ m n, 0 ≤ P.amp m n) (hscale : ∀ m n, 0 < P.scale m n)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (hok : certBumpGridOk G x0s = true := by decide +kernel) :
    IsSymmetricLineBump P (piecewiseThreshold P benchmarkHalfwidths) benchmarkHalfwidths
      (stationaryBumpProfile P benchmarkHalfwidths) := by
  have hall := (certAllPop_iff _).mp hok
  have hrow (m : SubtypePop) := hall m
  have hx0_ge (m : SubtypePop) : 7 / 4 ≤ certRat (mkBumpSpec G x0s m).x0 := by
    have hm := hrow m
    simp only [certRowBumpOk, Bool.and_eq_true, decide_eq_true_eq] at hm
    have hx2 : (0 : ℝ) < ((mkBumpSpec G x0s m).x0.2 : ℝ) :=
      Nat.cast_pos.mpr hm.1.1.1.1.1.1.1.2
    have hmul : (7 : ℝ) * ((mkBumpSpec G x0s m).x0.2 : ℝ) ≤
        4 * ((mkBumpSpec G x0s m).x0.1 : ℝ) := by
      exact_mod_cast hm.1.1.1.1.1.1.2
    rw [certRat_def, div_le_div_iff₀ (by norm_num) hx2]
    linarith only [hmul]
  have he := hrow .exc; have hp := hrow .pv; have hs := hrow .sst
  simp only [certRowBumpOk, Bool.and_eq_true, decide_eq_true_eq] at he hp hs
  refine isSymmetricLineBump_of_specs hamp hscale
    (mkBumpSpec G x0s .exc) (mkBumpSpec G x0s .pv) (mkBumpSpec G x0s .sst)
    ⟨he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, he.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     he.1.1.1.1.1.1.1.1.1.1.1.1.2, he.1.1.1.1.1.1.1.1.1.1.1.2,
     he.1.1.1.1.1.1.1.1.1.1.2, he.1.1.1.1.1.1.1.1.1.2,
     he.1.1.1.1.1.1.1.1.2, he.1.1.1.1.1.1.1.2, rfl⟩
    ⟨hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hp.1.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.1.2,
     hp.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.2,
     hp.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.2, rfl⟩
    ⟨hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hs.1.1.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.1.1.2,
     hs.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.2,
     hs.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.2, rfl⟩
    (hx0_ge .exc) (hx0_ge .pv) (hx0_ge .sst)
    ⟨(hEq .exc .exc).1, (hEq .exc .exc).2, (hEq .exc .pv).1, (hEq .exc .pv).2,
     (hEq .exc .sst).1, (hEq .exc .sst).2⟩
    ⟨(hEq .pv .exc).1, (hEq .pv .exc).2, (hEq .pv .pv).1, (hEq .pv .pv).2,
     (hEq .pv .sst).1, (hEq .pv .sst).2⟩
    ⟨(hEq .sst .exc).1, (hEq .sst .exc).2, (hEq .sst .pv).1, (hEq .sst .pv).2,
     (hEq .sst .sst).1, (hEq .sst .sst).2⟩
    ⟨he.1.1.1.1.1.2, he.1.1.1.1.2, he.1.1.1.2, he.1.1.2, he.1.2, he.2⟩
    ⟨hp.1.1.1.1.1.2, hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩
    ⟨hs.1.1.1.1.1.2, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2, hs.2⟩

private lemma mem_certProfileFp {P : NeuralFieldParams} (G : CertParamGrid)
    (m : SubtypePop) (xq : ℤ × ℕ) (hxq : 0 ≤ xq.1 ∧ 0 < xq.2)
    (hG : ∀ n, 0 < (G m n).1.2 ∧ 0 < (G m n).2.1 ∧ 0 < (G m n).2.2)
    (hEq : ∀ n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2) :
    (certProfileFp G m xq).mem fpScaleN
      (stationaryBumpProfile P benchmarkHalfwidths m (certRat xq)) := by
  have hx_nonneg : 0 ≤ certRat xq := div_nonneg (Int.cast_nonneg hxq.1) (Nat.cast_nonneg _)
  rw [stationaryBumpProfile_eq_three_terms]
  have hterm (n : SubtypePop) :
      (certConvFp (G m n).1 (G m n).2 (certHw n) xq).mem fpScaleN
        (∫ y in (-benchmarkHalfwidths n)..benchmarkHalfwidths n,
          expWeightKernel P m n (certRat xq - y)) := by
    have hσ : 0 < P.scale m n := by
      rw [(hEq n).2]
      exact div_pos (Int.cast_pos.mpr (hG n).2.1) (Nat.cast_pos.mpr (hG n).2.2)
    rw [intervalIntegral_expWeightKernel_eq_expActiveConv hσ (benchmarkHalfwidths_nonneg n),
      benchmarkHalfwidths_eq_certHw n, (hEq n).1, (hEq n).2]
    set c := certHw n
    set A := (G m n).1
    set σ := (G m n).2
    have hc_pos : 0 ≤ c.1 ∧ 0 < c.2 := by cases n <;> decide
    have hc_nonneg : 0 ≤ certRat c := div_nonneg (Int.cast_nonneg hc_pos.1) (Nat.cast_nonneg _)
    set r1 := certDivRatio c σ
    set r2 := certDivRatio xq σ
    have hr1_pos : 0 < r1.2 := Nat.mul_pos hc_pos.2 (Int.natAbs_pos.mpr (hG n).2.1.ne')
    have hr2_pos : 0 < r2.2 := Nat.mul_pos hxq.2 (Int.natAbs_pos.mpr (hG n).2.1.ne')
    have hr1_eq : certRat c / certRat σ = (r1.1 : ℝ) / (r1.2 : ℝ) := certRat_div_eq c σ (hG n).2.1
    have hr2_eq : certRat xq / certRat σ = (r2.1 : ℝ) / (r2.2 : ℝ) :=
      certRat_div_eq xq σ (hG n).2.1
    have hr1_neg : -certRat c / certRat σ = -(r1.1 : ℝ) / (r1.2 : ℝ) := by
      rw [neg_div, hr1_eq, neg_div]
    have hr2_neg : -certRat xq / certRat σ = -(r2.1 : ℝ) / (r2.2 : ℝ) := by
      rw [neg_div, hr2_eq, neg_div]
    have hcmp : (c.1 * (xq.2 : ℤ) ≤ xq.1 * (c.2 : ℤ)) ↔ certRat c ≤ certRat xq := by
      rw [certRat_def, certRat_def,
        div_le_div_iff₀ (Nat.cast_pos.mpr hc_pos.2) (Nat.cast_pos.mpr hxq.2)]
      exact_mod_cast Iff.rfl
    have hpref : ((fpRat 2 1).mul fpScaleN ((certFp A).mul fpScaleN (certFp σ))).mem fpScaleN
        (2 * certRat A * certRat σ) := by
      rw [mul_assoc]
      exact ScaledInterval.mem_mul fpScaleN_pos mem_fpRat_two
        (ScaledInterval.mem_mul fpScaleN_pos (mem_certFp A (hG n).1) (mem_certFp σ (hG n).2.2))
    rw [certConvFp_def]; dsimp only
    by_cases h : c.1 * (xq.2 : ℤ) ≤ xq.1 * (c.2 : ℤ)
    · have h' : certRat c ≤ certRat xq := hcmp.mp h
      rw [ite_eq_left h, expActiveConv_of_ge hc_nonneg h', mul_assoc (2 * certRat A * certRat σ),
        hr2_neg, hr1_eq]
      exact ScaledInterval.mem_mul fpScaleN_pos hpref
        (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg r2.1 hr2_pos)
          (mem_fpSinh r1.1 hr1_pos))
    · have h' : |certRat xq| < certRat c := by
        rw [abs_of_nonneg hx_nonneg, ← not_le]
        exact fun hle ↦ h (hcmp.mpr hle)
      rw [ite_eq_right h, expActiveConv_of_abs_lt h', hr1_neg, hr2_eq]
      exact ScaledInterval.mem_mul fpScaleN_pos hpref
        (ScaledInterval.mem_sub mem_fpRat_one
          (ScaledInterval.mem_mul fpScaleN_pos (mem_fpExp_neg r1.1 hr1_pos)
            (mem_fpCosh r2.1 hr2_pos)))
  exact ScaledInterval.mem_sub (ScaledInterval.mem_sub (hterm .exc) (hterm .pv)) (hterm .sst)

/-! ### Certified benchmark stationary bumps and firing thresholds (Figure 1C & Section 3) -/

private lemma t1Grid_eq (m n : SubtypePop) :
    tableOneParams.amp m n = certRat (t1Grid m n).1 ∧
      tableOneParams.scale m n = certRat (t1Grid m n).2 := by
  cases m <;> cases n <;> norm_num [t1Grid, certRat_def]

private lemma t1Tau_eq (m : SubtypePop) : tableOneParams.tau m = certRat (tauUnit m) := by
  cases m <;> norm_num [tauUnit, certRat_def]

private lemma t1Threshold_ppm_lt (m : SubtypePop) (k : ℤ)
    (hlo : (k - 1) * 1000000 < (certProfileFp t1Grid m (certHw m)).lo)
    (hhi : (certProfileFp t1Grid m (certHw m)).hi < (k + 1) * 1000000) :
    |benchmarkThresholds m - (k : ℝ) / 1000000| < 1 / 1000000 := by
  have hiv : (certProfileFp t1Grid m (certHw m)).mem fpScaleN (benchmarkThresholds m) := by
    rw [← stationaryBumpProfile_benchmarkHalfwidths_at_halfwidth m, benchmarkHalfwidths_eq_certHw m]
    exact mem_certProfileFp t1Grid m (certHw m) (by cases m <;> decide)
      (fun n ↦ by cases m <;> cases n <;> decide) (fun n ↦ t1Grid_eq m n)
  have hloR : (((k - 1) * 1000000 : ℤ) : ℝ) < ((certProfileFp t1Grid m (certHw m)).lo : ℝ) :=
    Int.cast_lt.mpr hlo
  have hhiR : ((certProfileFp t1Grid m (certHw m)).hi : ℝ) < (((k + 1) * 1000000 : ℤ) : ℝ) :=
    Int.cast_lt.mpr hhi
  refine abs_sub_lt_of_mem hiv ?_ ?_
  · refine lt_of_eq_of_lt ?_ hloR
    norm_num [fpScaleR_def]; ring
  · refine lt_of_lt_of_eq hhiR ?_
    norm_num [fpScaleR_def]; ring

/-- Certified `10⁻⁶`-accurate firing thresholds for `tableOneParams` and
`benchmarkHalfwidths = (7 / 4, 5 / 4, 3 / 2)`:
`|\theta_e - 0.245436| < 10^{-6}`, `|\theta_p - 0.330337| < 10^{-6}`, and
`|\theta_s - 0.184118| < 10^{-6}`. -/
theorem benchmarkThresholds_approx :
    |benchmarkThresholds .exc - 245436 / 1000000| < 1 / 1000000 ∧
      |benchmarkThresholds .pv - 330337 / 1000000| < 1 / 1000000 ∧
      |benchmarkThresholds .sst - 184118 / 1000000| < 1 / 1000000 :=
  ⟨by simpa using t1Threshold_ppm_lt .exc 245436 (by decide +kernel) (by decide +kernel),
   by simpa using t1Threshold_ppm_lt .pv 330337 (by decide +kernel) (by decide +kernel),
   by simpa using t1Threshold_ppm_lt .sst 184118 (by decide +kernel) (by decide +kernel)⟩

/-- For `tableOneParams` and `benchmarkHalfwidths`, every population crosses its right threshold
interface strictly downward (`U_m'(a_m) < 0`). -/
theorem deriv_tableOne_benchmark_neg (m : SubtypePop) :
    deriv (stationaryBumpProfile tableOneParams benchmarkHalfwidths m)
      (benchmarkHalfwidths m) < 0 :=
  (certSpectral_sound t1Grid tauUnit t1Grid_eq t1Tau_eq (by decide +kernel)).2.1 m

/-- **Certified Stationary Line Bump Existence**: `tableOneParams` and `benchmarkThresholds` support
a genuine symmetric single-active-region stationary bump solution on `ℝ` with half-widths
`benchmarkHalfwidths = (7 / 4, 5 / 4, 3 / 2)`. -/
theorem isSymmetricLineBump_tableOne_benchmark :
    IsSymmetricLineBump tableOneParams benchmarkThresholds benchmarkHalfwidths
      (stationaryBumpProfile tableOneParams benchmarkHalfwidths) := by
  rw [benchmarkThresholds_def]
  exact cert_isSymmetricLineBump t1Grid x0Three
    isAdmissibleParams_tableOneParams.amp_nonneg
    isAdmissibleParams_tableOneParams.scale_pos t1Grid_eq

/-- **Certified Stationary Orientation-Ring Bump Existence**: `tableOneParams` and
`benchmarkThresholds` support a genuine symmetric single-active-region stationary bump solution on
the `360`-degree orientation ring `[-180, 180]` with half-widths `benchmarkHalfwidths`. -/
theorem isSymmetricRingBump_tableOne_benchmark :
    IsSymmetricRingBump tableOneParams benchmarkThresholds benchmarkHalfwidths
      (stationaryRingProfile tableOneParams benchmarkHalfwidths) := by
  have hagree : ∀ {x : ℝ}, |x| ≤ 713 / 4 → ∀ m,
      stationaryRingProfile tableOneParams benchmarkHalfwidths m x =
        stationaryBumpProfile tableOneParams benchmarkHalfwidths m x :=
    fun hx m ↦ stationaryRingProfile_eq_stationaryBumpProfile benchmarkHalfwidths_nonneg
      (fun n ↦ by cases n <;> norm_num <;> linarith only [hx]) m
  refine isSymmetricRingBump_stationaryRingProfile benchmarkHalfwidths_pos
    benchmarkHalfwidths_lt_180 (fun n ↦ ?_) (fun n x hx ↦ ?_) (fun n x hx habs ↦ ?_)
  · rw [hagree (by cases n <;> norm_num) n, stationaryBumpProfile_benchmarkHalfwidths_at_halfwidth]
  · have hx_le : |x| ≤ 713 / 4 := abs_le.mpr (by
      cases n <;> norm_num at hx ⊢ <;> constructor <;> linarith only [hx.1, hx.2])
    rw [hagree hx_le n]
    exact isSymmetricLineBump_tableOne_benchmark.gt_on_active n x hx
  · rcases le_or_gt |x| (713 / 4) with hnear | hfar
    · rw [hagree hnear n]
      exact isSymmetricLineBump_tableOne_benchmark.lt_outside n x habs
    · wlog hx_nn : 0 ≤ x generalizing x
      · have hneg := this (-x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
          (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith only [hx_nn])
        rwa [stationaryRingProfile_neg] at hneg
      rw [abs_of_nonneg hx_nn] at hfar
      rw [stationaryRingProfile_eq_three_terms]
      have hp_nn : 0 ≤ ∫ y in (-benchmarkHalfwidths .pv)..benchmarkHalfwidths .pv,
          ringWeightKernel tableOneParams n .pv (x - y) :=
        intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦
          ringWeightKernel_nonneg (isAdmissibleParams_tableOneParams.amp_nonneg n .pv) (x - y)
      have hs_nn : 0 ≤ ∫ y in (-benchmarkHalfwidths .sst)..benchmarkHalfwidths .sst,
          ringWeightKernel tableOneParams n .sst (x - y) :=
        intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦
          ringWeightKernel_nonneg (isAdmissibleParams_tableOneParams.amp_nonneg n .sst) (x - y)
      have hexp88 : Real.exp (-88 : ℝ) ≤ 1 / 89 := by
        rw [Real.exp_neg]
        have h89 : (89 : ℝ) ≤ Real.exp 88 := by linarith [Real.add_one_le_exp (88 : ℝ)]
        simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 89) h89
      have he_le : (∫ y in (-benchmarkHalfwidths .exc)..benchmarkHalfwidths .exc,
          ringWeightKernel tableOneParams n .exc (x - y)) ≤ 21 / 890 := by
        rw [benchmarkHalfwidths_exc]
        have hpt : ∀ y ∈ Icc (-(7 / 4) : ℝ) (7 / 4),
            ringWeightKernel tableOneParams n .exc (x - y) ≤ (3 / 5) * (1 / 89) := by
          intro y hy
          have hxy_lo : 353 / 2 ≤ x - y := by linarith only [hfar, hy.2]
          have hxy_hi : x - y ≤ 727 / 4 := by linarith only [hx.2, hy.1]
          have hdist : 176 ≤ periodicRingDist (x - y) := by
            rw [periodicRingDist_eq_min_of_abs_le
              (abs_le.mpr ⟨by linarith only [hxy_lo], by linarith only [hxy_hi]⟩),
              abs_of_nonneg (by linarith only [hxy_lo])]
            exact le_min (by linarith only [hxy_lo]) (by linarith only [hxy_hi])
          have hA_le : tableOneParams.amp n .exc ≤ 3 / 5 := by cases n <;> norm_num
          have hA_nn : 0 ≤ tableOneParams.amp n .exc :=
            isAdmissibleParams_tableOneParams.amp_nonneg n .exc
          have hσ_pos : 0 < tableOneParams.scale n .exc :=
            isAdmissibleParams_tableOneParams.scale_pos n .exc
          have hσ_le : tableOneParams.scale n .exc ≤ 2 := by cases n <;> norm_num
          have hdiv : -periodicRingDist (x - y) / tableOneParams.scale n .exc ≤ -88 := by
            rw [div_le_iff₀ hσ_pos]
            linarith only [hdist, hσ_le]
          rw [ringWeightKernel_def]
          exact (mul_le_mul hA_le ((Real.exp_le_exp.mpr hdiv).trans hexp88)
            (Real.exp_nonneg _) (by norm_num))
        have hcont : Continuous (fun y ↦ ringWeightKernel tableOneParams n .exc (x - y)) :=
          (continuous_ringWeightKernel tableOneParams n .exc).comp
            (continuous_const.sub continuous_id')
        have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
          (by norm_num : (-(7 / 4) : ℝ) ≤ 7 / 4)
          (hcont.intervalIntegrable _ _) intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint
        linarith only [hint]
      have hth_gt : 184 / 1000 < benchmarkThresholds n := by
        obtain ⟨he, hp, hs⟩ := benchmarkThresholds_approx
        cases n
        · linarith [(abs_lt.mp he).1]
        · linarith [(abs_lt.mp hp).1]
        · linarith [(abs_lt.mp hs).1]
      linarith only [he_le, hp_nn, hs_nn, hth_gt]

/-! ### Certified linear stability and shift/scale instabilities across `(τ_p, τ_s)` (Fig. 4B–C) -/

private lemma withTimescales_grid_eq {P : NeuralFieldParams} {G : CertParamGrid}
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    (q : ℝ × ℝ) (m n : SubtypePop) :
    (withInhibitoryTimescales P q).amp m n = certRat (G m n).1 ∧
      (withInhibitoryTimescales P q).scale m n = certRat (G m n).2 := by
  simpa using hEq m n

/-- **Certified Baseline Linear Stability**: at the default unit timescales `(τ_e, τ_p, τ_s) =
(1, 1, 1)`, the stationary bump for `tableOneParams` and `benchmarkHalfwidths` is linearly stable
(`\Lambda < 0`). -/
theorem isLinearlyStable_tableOne_benchmark :
    IsLinearlyStable tableOneParams benchmarkHalfwidths :=
  cert_isLinearlyStable t1Grid tauUnit t1Grid_eq t1Tau_eq

/-- **Certified Shift-Dominant (Drift) Instability**: at `(τ_p, τ_s) = (1 / 2, 4)`,
`tableOneParams` and `benchmarkHalfwidths` exhibit a shift-dominant instability
(`0 < \Lambda_{\mathrm{shift}}` and `\Lambda_{\mathrm{scale}} < 0`). -/
theorem isShiftDominantInstability_tableOne_star :
    IsShiftDominantInstability (withInhibitoryTimescales tableOneParams (1 / 2, 4))
      benchmarkHalfwidths :=
  cert_isShiftDominantInstability t1Grid (tauPair (1, 2) (4, 1))
    (withTimescales_grid_eq t1Grid_eq (1 / 2, 4))
    (fun m ↦ by cases m <;> norm_num [tauPair, certRat_def])

/-- **Certified Scale-Dominant (Oscillatory) Instability**: at `(τ_p, τ_s) = (5 / 2, 5 / 2)`,
`tableOneParams` and `benchmarkHalfwidths` exhibit a scale-dominant instability
(`0 < \Lambda_{\mathrm{shift}} < \Lambda_{\mathrm{scale}}`). -/
theorem isScaleDominantInstability_tableOne_diamond :
    IsScaleDominantInstability (withInhibitoryTimescales tableOneParams (5 / 2, 5 / 2))
      benchmarkHalfwidths :=
  cert_isScaleDominantInstability t1Grid (tauPair (5, 2) (5, 2))
    (withTimescales_grid_eq t1Grid_eq (5 / 2, 5 / 2))
    (fun m ↦ by cases m <;> norm_num [tauPair, certRat_def])

/-! ### Certified nonmonotonic inhibitory coupling sweep and spatial footprint stabilization
(Section 5.2, Figure 6A–F) -/

/-- Parameter baseline initializing all four inhibitory-to-inhibitory amplitudes `A_{mn}`
(`m, n ∈ {.pv, .sst}`) to `0` while keeping all remaining amplitudes, spatial scales, and
timescales at `tableOneParams`. -/
def zeroInhibCouplingParams : NeuralFieldParams where
  amp m n := if (m = .pv ∨ m = .sst) ∧ (n = .pv ∨ n = .sst) then 0 else tableOneParams.amp m n
  scale := tableOneParams.scale
  tau := tableOneParams.tau

/-- Unfolds `zeroInhibCouplingParams`. -/
theorem zeroInhibCouplingParams_def :
    zeroInhibCouplingParams =
      { amp := fun m n ↦
          if (m = .pv ∨ m = .sst) ∧ (n = .pv ∨ n = .sst) then 0 else tableOneParams.amp m n
        scale := tableOneParams.scale
        tau := tableOneParams.tau } := by rfl

/-- Entrywise amplitudes of `zeroInhibCouplingParams`. -/
@[simp, grind =]
theorem zeroInhibCouplingParams_amp (m n : SubtypePop) :
    zeroInhibCouplingParams.amp m n =
      if (m = .pv ∨ m = .sst) ∧ (n = .pv ∨ n = .sst) then 0 else tableOneParams.amp m n := by rfl

/-- Entrywise spatial scales of `zeroInhibCouplingParams`. -/
@[simp, grind =]
theorem zeroInhibCouplingParams_scale (m n : SubtypePop) :
    zeroInhibCouplingParams.scale m n = tableOneParams.scale m n := by rfl

/-- Entrywise membrane time constants of `zeroInhibCouplingParams`. -/
@[simp, grind =]
theorem zeroInhibCouplingParams_tau (m : SubtypePop) :
    zeroInhibCouplingParams.tau m = 1 := by
  change tableOneParams.tau m = 1; simp

/-- `zeroInhibCouplingParams` satisfies `IsAdmissibleParams`. -/
theorem isAdmissibleParams_zeroInhibCouplingParams :
    IsAdmissibleParams zeroInhibCouplingParams := by
  rw [isAdmissibleParams_iff]
  refine ⟨fun m n ↦ ?_, isAdmissibleParams_tableOneParams.scale_pos,
    zeroInhibCouplingParams_tau .exc, isAdmissibleParams_tableOneParams.tau_pos⟩
  cases m <;> cases n <;> simp <;> norm_num

/-- Three-point witness grid `{(1, 1), (2, 2), (2, 3)}` in the inhibitory timescale plane
`(τ_p, τ_s)` for sampled stability-proportion and `\Lambda_{\min}` comparisons. -/
def sampleGridThree : Finset (ℝ × ℝ) := {(1, 1), (2, 2), (2, 3)}

/-- Unfolds `sampleGridThree`. -/
theorem sampleGridThree_def :
    sampleGridThree = ({(1, 1), (2, 2), (2, 3)} : Finset (ℝ × ℝ)) := by rfl

/-- `sampleGridThree` contains exactly `3` sampled inhibitory-timescale pairs. -/
@[simp, grind =]
theorem card_sampleGridThree : sampleGridThree.card = 3 := by
  rw [sampleGridThree_def, Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]

private lemma mem_sampleGridThree_iff {q : ℝ × ℝ} :
    q ∈ sampleGridThree ↔ q = (1, 1) ∨ q = (2, 2) ∨ q = (2, 3) := by
  simp [sampleGridThree_def]

private lemma subset_sampleGridThree_of_three {P : NeuralFieldParams}
    (hval : IsSymmetricLineBump P (piecewiseThreshold P benchmarkHalfwidths) benchmarkHalfwidths
      (stationaryBumpProfile P benchmarkHalfwidths))
    {s11 s22 s23 : Prop}
    (h11 : IsLinearlyStable (withInhibitoryTimescales P (1, 1)) benchmarkHalfwidths ↔ s11)
    (h22 : IsLinearlyStable (withInhibitoryTimescales P (2, 2)) benchmarkHalfwidths ↔ s22)
    (h23 : IsLinearlyStable (withInhibitoryTimescales P (2, 3)) benchmarkHalfwidths ↔ s23)
    {S : Finset (ℝ × ℝ)}
    (hS : ∀ q, q ∈ S ↔ (q = (1, 1) ∧ s11) ∨ (q = (2, 2) ∧ s22) ∨ (q = (2, 3) ∧ s23)) :
    stableSampleSubset P benchmarkHalfwidths sampleGridThree = S := by
  ext q
  rw [mem_stableSampleSubset, mem_sampleGridThree_iff, validBumpPoint_iff_base, hS]
  rcases eq_or_ne q (1, 1) with rfl | hne1
  · simp [hval, h11]
  · rcases eq_or_ne q (2, 2) with rfl | hne2
    · simp [hne1, hval, h22]
    · rcases eq_or_ne q (2, 3) with rfl | hne3
      · simp [hne1, hne2, hval, h23]
      · simp [hne1, hne2, hne3]

private lemma minSampledStabilityMetric_sampleGridThree_bounds {P : NeuralFieldParams}
    (hval : IsSymmetricLineBump P (piecewiseThreshold P benchmarkHalfwidths) benchmarkHalfwidths
      (stationaryBumpProfile P benchmarkHalfwidths))
    {lb ub : ℝ} {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ sampleGridThree)
    (hub : stabilityMetric (withInhibitoryTimescales P q₀) benchmarkHalfwidths < ub)
    (hlb11 : lb ≤ stabilityMetric (withInhibitoryTimescales P (1, 1)) benchmarkHalfwidths)
    (hlb22 : lb ≤ stabilityMetric (withInhibitoryTimescales P (2, 2)) benchmarkHalfwidths)
    (hlb23 : lb ≤ stabilityMetric (withInhibitoryTimescales P (2, 3)) benchmarkHalfwidths) :
    ∃ l : ℝ, minSampledStabilityMetric P benchmarkHalfwidths sampleGridThree = some l ∧
      lb ≤ l ∧ l < ub := by
  have hv (q : ℝ × ℝ) : validBumpPoint P benchmarkHalfwidths q :=
    (validBumpPoint_iff_base P benchmarkHalfwidths q).mpr hval
  have hmem₀ : stabilityMetric (withInhibitoryTimescales P q₀) benchmarkHalfwidths ∈
      validSampleMetrics P benchmarkHalfwidths sampleGridThree :=
    mem_validSampleMetrics.mpr ⟨q₀, hq₀, hv q₀, rfl⟩
  have hne : (validSampleMetrics P benchmarkHalfwidths sampleGridThree).Nonempty := ⟨_, hmem₀⟩
  refine ⟨(validSampleMetrics P benchmarkHalfwidths sampleGridThree).min' hne, ?_, ?_, ?_⟩
  · rw [minSampledStabilityMetric_def, dite_eq_left hne]
  · refine Finset.le_min' _ _ _ fun v hv_mem ↦ ?_
    obtain ⟨q, hq, _, rfl⟩ := mem_validSampleMetrics.mp hv_mem
    rcases mem_sampleGridThree_iff.mp hq with rfl | rfl | rfl
    · exact hlb11
    · exact hlb22
    · exact hlb23
  · exact (Finset.min'_le _ _ hmem₀).trans_lt hub

private lemma tauGrid_eq (P : NeuralFieldParams) (a b : ℕ) (m : SubtypePop) :
    (withInhibitoryTimescales P ((a : ℝ), (b : ℝ))).tau m =
      certRat (tauPair (a, 1) (b, 1) m) := by
  cases m <;> simp [tauPair, certRat_def]

private lemma cert_wt_lt {P : NeuralFieldParams} (G : CertParamGrid)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    {q : ℝ × ℝ} (a b : ℕ) {v : ℝ} (mu : ℤ × ℕ)
    (hq : q = ((a : ℝ), (b : ℝ)) := by norm_num)
    (hv : v = certRat mu := by norm_num [certRat_def])
    (hvalid : certGridValid G (tauPair (a, 1) (b, 1)) = true := by decide +kernel)
    (hok : certMetricLt G (tauPair (a, 1) (b, 1)) mu = true := by decide +kernel) :
    stabilityMetric (withInhibitoryTimescales P q) benchmarkHalfwidths < v := by
  rw [hq, hv]
  exact cert_stabilityMetric_lt G (tauPair (a, 1) (b, 1))
    (withTimescales_grid_eq hEq ((a : ℝ), (b : ℝ))) (tauGrid_eq P a b) mu hvalid hok

private lemma cert_wt_ge {P : NeuralFieldParams} (G : CertParamGrid)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    {q : ℝ × ℝ} (a b : ℕ) {v : ℝ} (mu : ℤ × ℕ)
    (hq : q = ((a : ℝ), (b : ℝ)) := by norm_num)
    (hv : v = certRat mu := by norm_num [certRat_def])
    (hvalid : certGridValid G (tauPair (a, 1) (b, 1)) = true := by decide +kernel)
    (hok : certMetricGe G (tauPair (a, 1) (b, 1)) mu = true := by decide +kernel) :
    v ≤ stabilityMetric (withInhibitoryTimescales P q) benchmarkHalfwidths := by
  rw [hq, hv]
  exact cert_le_stabilityMetric G (tauPair (a, 1) (b, 1))
    (withTimescales_grid_eq hEq ((a : ℝ), (b : ℝ))) (tauGrid_eq P a b) mu hvalid hok

private lemma cert_wt_stable {P : NeuralFieldParams} (G : CertParamGrid)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    {q : ℝ × ℝ} (a b : ℕ) (hq : q = ((a : ℝ), (b : ℝ)) := by norm_num)
    (hvalid : certGridValid G (tauPair (a, 1) (b, 1)) = true := by decide +kernel)
    (hok : certMetricLt G (tauPair (a, 1) (b, 1)) (0, 1) = true := by decide +kernel) :
    IsLinearlyStable (withInhibitoryTimescales P q) benchmarkHalfwidths := by
  rw [hq]
  exact cert_isLinearlyStable G (tauPair (a, 1) (b, 1))
    (withTimescales_grid_eq hEq ((a : ℝ), (b : ℝ))) (tauGrid_eq P a b) hvalid hok

private lemma cert_wt_unstable {P : NeuralFieldParams} (G : CertParamGrid)
    (hEq : ∀ m n, P.amp m n = certRat (G m n).1 ∧ P.scale m n = certRat (G m n).2)
    {q : ℝ × ℝ} (a b : ℕ) (hq : q = ((a : ℝ), (b : ℝ)) := by norm_num)
    (hvalid : certGridValid G (tauPair (a, 1) (b, 1)) = true := by decide +kernel)
    (hok : certMetricGe G (tauPair (a, 1) (b, 1)) (0, 1) = true := by decide +kernel) :
    ¬ IsLinearlyStable (withInhibitoryTimescales P q) benchmarkHalfwidths := by
  rw [hq]
  exact cert_not_isLinearlyStable G (tauPair (a, 1) (b, 1))
    (withTimescales_grid_eq hEq ((a : ℝ), (b : ℝ))) (tauGrid_eq P a b) hvalid hok

private lemma pvSst_eq {α : ℝ} (alpha : ℤ × ℕ)
    (hα : α = certRat alpha := by norm_num [certRat_def]) :
    ∀ m n, (withSingleAmp zeroInhibCouplingParams .pv .sst α).amp m n =
        certRat (pvSstGrid alpha m n).1 ∧
      (withSingleAmp zeroInhibCouplingParams .pv .sst α).scale m n =
        certRat (pvSstGrid alpha m n).2 := by
  rw [hα]; intro m n; cases m <;> cases n <;> simp [pvSstGrid, certRat_def]

private lemma pvSst_bump {α : ℝ} (alpha : ℤ × ℕ) (x0s : SubtypePop → ℤ × ℕ)
    (hα_eq : α = certRat alpha := by norm_num [certRat_def])
    (hα_nn : 0 ≤ α := by norm_num)
    (hok : certBumpGridOk (pvSstGrid alpha) x0s = true := by decide +kernel) :
    let P := withSingleAmp zeroInhibCouplingParams .pv .sst α
    IsSymmetricLineBump P (piecewiseThreshold P benchmarkHalfwidths) benchmarkHalfwidths
      (stationaryBumpProfile P benchmarkHalfwidths) := by
  have hadm := isAdmissibleParams_zeroInhibCouplingParams.withSingleAmp .pv .sst hα_nn
  exact cert_isSymmetricLineBump (pvSstGrid alpha) x0s hadm.amp_nonneg hadm.scale_pos
    (pvSst_eq alpha hα_eq) hok

/-- **Certified Nonmonotonic Weak Inhibitory Connectivity Sweep**: varying SST-to-PV coupling
`A_{ps} = α` over `{0, 1 / 20, 1 / 10, 3 / 20}` from `zeroInhibCouplingParams` at
`benchmarkHalfwidths` over `sampleGridThree`:
1. All four parameter sets admit certified symmetric single-active-region stationary line bumps.
2. `stableSampleProportion` rises from `1 / 3` (`α = 0`) to `2 / 3` (`α = 1 / 20`) and `1`
   (`α = 1 / 10`), then collapses to `0` (`α = 3 / 20`).
3. Simultaneously, `\Lambda_{\min}` weakens toward zero as the stable region expands
   (`l_{1/20} < -2 / 5 < -1 / 20 ≤ l_{1/10} < 0`) and crosses above zero (`1 / 10 ≤ l_{3/20}`)
   at `α = 3 / 20`. -/
theorem stableSampleProportion_nonmonotonic_pv_sst :
    let P := fun α : ℝ ↦ withSingleAmp zeroInhibCouplingParams .pv .sst α
    let a := benchmarkHalfwidths
    IsSymmetricLineBump (P 0) (piecewiseThreshold (P 0) a) a (stationaryBumpProfile (P 0) a) ∧
    IsSymmetricLineBump (P (1 / 20)) (piecewiseThreshold (P (1 / 20)) a) a
      (stationaryBumpProfile (P (1 / 20)) a) ∧
    IsSymmetricLineBump (P (1 / 10)) (piecewiseThreshold (P (1 / 10)) a) a
      (stationaryBumpProfile (P (1 / 10)) a) ∧
    IsSymmetricLineBump (P (3 / 20)) (piecewiseThreshold (P (3 / 20)) a) a
      (stationaryBumpProfile (P (3 / 20)) a) ∧
    stableSampleProportion (P 0) a sampleGridThree = 1 / 3 ∧
    stableSampleProportion (P (1 / 20)) a sampleGridThree = 2 / 3 ∧
    stableSampleProportion (P (1 / 10)) a sampleGridThree = 1 ∧
    stableSampleProportion (P (3 / 20)) a sampleGridThree = 0 ∧
    (∃ l₁ l₂ l₃ : ℝ,
      minSampledStabilityMetric (P (1 / 20)) a sampleGridThree = some l₁ ∧
      minSampledStabilityMetric (P (1 / 10)) a sampleGridThree = some l₂ ∧
      minSampledStabilityMetric (P (3 / 20)) a sampleGridThree = some l₃ ∧
      l₁ < -2 / 5 ∧ -1 / 20 ≤ l₂ ∧ l₂ < 0 ∧ 1 / 10 ≤ l₃) := by
  dsimp only
  have hb0 := pvSst_bump (α := 0) (0, 1) x0Three
  have hb05 := pvSst_bump (α := 1 / 20) (1, 20) x0Three
  have hb10 := pvSst_bump (α := 1 / 10) (1, 10) x0Three
  have hb15 := pvSst_bump (α := 3 / 20) (3, 20) x0PvFour
  have hsub0 : stableSampleSubset (withSingleAmp zeroInhibCouplingParams .pv .sst 0)
      benchmarkHalfwidths sampleGridThree = {(1, 1)} :=
    subset_sampleGridThree_of_three hb0 (s11 := True) (s22 := False) (s23 := False)
      (iff_true_intro (cert_wt_stable (pvSstGrid (0, 1)) (pvSst_eq (0, 1)) 1 1))
      (iff_false_intro (cert_wt_unstable (pvSstGrid (0, 1)) (pvSst_eq (0, 1)) 2 2))
      (iff_false_intro (cert_wt_unstable (pvSstGrid (0, 1)) (pvSst_eq (0, 1)) 2 3))
      (fun q ↦ by simp)
  have hsub05 : stableSampleSubset (withSingleAmp zeroInhibCouplingParams .pv .sst (1 / 20))
      benchmarkHalfwidths sampleGridThree = {(1, 1), (2, 2)} :=
    subset_sampleGridThree_of_three hb05 (s11 := True) (s22 := True) (s23 := False)
      (iff_true_intro (cert_wt_stable (pvSstGrid (1, 20)) (pvSst_eq (1, 20)) 1 1))
      (iff_true_intro (cert_wt_stable (pvSstGrid (1, 20)) (pvSst_eq (1, 20)) 2 2))
      (iff_false_intro (cert_wt_unstable (pvSstGrid (1, 20)) (pvSst_eq (1, 20)) 2 3))
      (fun q ↦ by simp)
  have hsub10 : stableSampleSubset (withSingleAmp zeroInhibCouplingParams .pv .sst (1 / 10))
      benchmarkHalfwidths sampleGridThree = sampleGridThree :=
    subset_sampleGridThree_of_three hb10 (s11 := True) (s22 := True) (s23 := True)
      (iff_true_intro (cert_wt_stable (pvSstGrid (1, 10)) (pvSst_eq (1, 10)) 1 1))
      (iff_true_intro (cert_wt_stable (pvSstGrid (1, 10)) (pvSst_eq (1, 10)) 2 2))
      (iff_true_intro (cert_wt_stable (pvSstGrid (1, 10)) (pvSst_eq (1, 10)) 2 3))
      (fun q ↦ by simp [mem_sampleGridThree_iff])
  obtain ⟨l₁, hl₁, _, hl₁_ub⟩ := minSampledStabilityMetric_sampleGridThree_bounds hb05
    (lb := -2) (ub := -2 / 5) (q₀ := (1, 1)) (by simp [sampleGridThree_def])
    (cert_wt_lt (pvSstGrid (1, 20)) (pvSst_eq (1, 20)) 1 1 (-2, 5))
    (cert_wt_ge (pvSstGrid (1, 20)) (pvSst_eq (1, 20)) 1 1 (-2, 1))
    (cert_wt_ge (pvSstGrid (1, 20)) (pvSst_eq (1, 20)) 2 2 (-2, 1))
    (cert_wt_ge (pvSstGrid (1, 20)) (pvSst_eq (1, 20)) 2 3 (-2, 1))
  obtain ⟨l₂, hl₂, hl₂_lb, hl₂_ub⟩ := minSampledStabilityMetric_sampleGridThree_bounds hb10
    (lb := -1 / 20) (ub := 0) (q₀ := (1, 1)) (by simp [sampleGridThree_def])
    (cert_wt_lt (pvSstGrid (1, 10)) (pvSst_eq (1, 10)) 1 1 (0, 1))
    (cert_wt_ge (pvSstGrid (1, 10)) (pvSst_eq (1, 10)) 1 1 (-1, 20))
    (cert_wt_ge (pvSstGrid (1, 10)) (pvSst_eq (1, 10)) 2 2 (-1, 20))
    (cert_wt_ge (pvSstGrid (1, 10)) (pvSst_eq (1, 10)) 2 3 (-1, 20))
  obtain ⟨l₃, hl₃, hl₃_lb, _⟩ := minSampledStabilityMetric_sampleGridThree_bounds hb15
    (lb := 1 / 10) (ub := 1) (q₀ := (2, 3)) (by simp [sampleGridThree_def])
    (cert_wt_lt (pvSstGrid (3, 20)) (pvSst_eq (3, 20)) 2 3 (1, 1))
    (cert_wt_ge (pvSstGrid (3, 20)) (pvSst_eq (3, 20)) 1 1 (1, 10))
    (cert_wt_ge (pvSstGrid (3, 20)) (pvSst_eq (3, 20)) 2 2 (1, 10))
    (cert_wt_ge (pvSstGrid (3, 20)) (pvSst_eq (3, 20)) 2 3 (1, 10))
  have hp0 : stableSampleProportion (withSingleAmp zeroInhibCouplingParams .pv .sst 0)
      benchmarkHalfwidths sampleGridThree = 1 / 3 := by
    rw [stableSampleProportion_def, hsub0, card_sampleGridThree]; norm_num
  have hp05 : stableSampleProportion (withSingleAmp zeroInhibCouplingParams .pv .sst (1 / 20))
      benchmarkHalfwidths sampleGridThree = 2 / 3 := by
    rw [stableSampleProportion_def, hsub05, card_sampleGridThree,
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]; norm_num
  have hp10 : stableSampleProportion (withSingleAmp zeroInhibCouplingParams .pv .sst (1 / 10))
      benchmarkHalfwidths sampleGridThree = 1 := by
    rw [stableSampleProportion_def, hsub10, card_sampleGridThree]; norm_num
  have hp15 : stableSampleProportion (withSingleAmp zeroInhibCouplingParams .pv .sst (3 / 20))
      benchmarkHalfwidths sampleGridThree = 0 :=
    minSampledStabilityMetric_pos_implies_stableSampleProportion_eq_zero hl₃
      (lt_of_lt_of_le (by norm_num) hl₃_lb)
  exact ⟨hb0, hb05, hb10, hb15, hp0, hp05, hp10, hp15,
    ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hl₁_ub, hl₂_lb, hl₂_ub, hl₃_lb⟩⟩

/-- Weak inter-inhibitory coupling baseline parameter set setting all four inhibitory-to-inhibitory
amplitudes `A_{mn} = 1 / 100` (`m, n ∈ {.pv, .sst}`) while keeping all other parameters at
`tableOneParams`. -/
def figureSixBaseParams : NeuralFieldParams where
  amp m n := if (m = .pv ∨ m = .sst) ∧ (n = .pv ∨ n = .sst) then 1 / 100 else tableOneParams.amp m n
  scale := tableOneParams.scale
  tau := tableOneParams.tau

/-- Unfolds `figureSixBaseParams`. -/
theorem figureSixBaseParams_def :
    figureSixBaseParams =
      { amp := fun m n ↦
          if (m = .pv ∨ m = .sst) ∧ (n = .pv ∨ n = .sst) then 1 / 100 else tableOneParams.amp m n
        scale := tableOneParams.scale
        tau := tableOneParams.tau } := by rfl

/-- Entrywise amplitudes of `figureSixBaseParams`. -/
@[simp, grind =]
theorem figureSixBaseParams_amp (m n : SubtypePop) :
    figureSixBaseParams.amp m n =
      if (m = .pv ∨ m = .sst) ∧ (n = .pv ∨ n = .sst) then 1 / 100
      else tableOneParams.amp m n := by rfl

/-- Entrywise spatial scales of `figureSixBaseParams`. -/
@[simp, grind =]
theorem figureSixBaseParams_scale (m n : SubtypePop) :
    figureSixBaseParams.scale m n = tableOneParams.scale m n := by rfl

/-- Entrywise membrane time constants of `figureSixBaseParams`. -/
@[simp, grind =]
theorem figureSixBaseParams_tau (m : SubtypePop) :
    figureSixBaseParams.tau m = 1 := by
  change tableOneParams.tau m = 1; simp

/-- `figureSixBaseParams` satisfies `IsAdmissibleParams`. -/
theorem isAdmissibleParams_figureSixBaseParams : IsAdmissibleParams figureSixBaseParams := by
  rw [isAdmissibleParams_iff]
  refine ⟨fun m n ↦ ?_, isAdmissibleParams_tableOneParams.scale_pos,
    figureSixBaseParams_tau .exc, isAdmissibleParams_tableOneParams.tau_pos⟩
  cases m <;> cases n <;> simp <;> norm_num

/-- Broadened SST spatial footprint parameter set (`\sigma_{es} = \sigma_{ps} = \sigma_{ss} = 6`
tripled from `2` relative to `figureSixBaseParams`). -/
def figureSixBroadSSTParams : NeuralFieldParams :=
  withPresynapticScale figureSixBaseParams .sst 6

/-- Unfolds `figureSixBroadSSTParams`. -/
theorem figureSixBroadSSTParams_def :
    figureSixBroadSSTParams = withPresynapticScale figureSixBaseParams .sst 6 := by rfl

/-- `figureSixBroadSSTParams` satisfies `IsAdmissibleParams`. -/
theorem isAdmissibleParams_figureSixBroadSSTParams :
    IsAdmissibleParams figureSixBroadSSTParams :=
  isAdmissibleParams_figureSixBaseParams.withPresynapticScale .sst (by norm_num)

private lemma figSixBase_eq (m n : SubtypePop) :
    figureSixBaseParams.amp m n = certRat (figSixBaseGrid m n).1 ∧
      figureSixBaseParams.scale m n = certRat (figSixBaseGrid m n).2 := by
  cases m <;> cases n <;> simp [figSixBaseGrid, certRat_def]

private lemma figSixBroadSst_eq (m n : SubtypePop) :
    figureSixBroadSSTParams.amp m n = certRat (figSixBroadSstGrid m n).1 ∧
      figureSixBroadSSTParams.scale m n = certRat (figSixBroadSstGrid m n).2 := by
  cases m <;> cases n <;> simp [figureSixBroadSSTParams_def, figSixBroadSstGrid, figSixBaseGrid,
    certRat_def]

/-- **Certified SST Spatial Footprint Stabilization**: tripling the presynaptic SST spatial decay
scales `\sigma_{ms}` from `2` (`figureSixBaseParams`) to `6` (`figureSixBroadSSTParams`) at
`benchmarkHalfwidths` over `sampleGridThree`:
1. Preserves certified symmetric single-active-region stationary line bumps.
2. Strictly expands `stableSampleSubset` from `{(1, 1), (2, 2)}` to `{(1, 1), (2, 2), (2, 3)}`,
   increasing `stableSampleProportion` from `2 / 3` to `1`.
3. Simultaneously deepens the strongest linear restoring rate (`l_{\mathrm{broad}} < -48 / 100 <
   -40 / 100 ≤ l_{\mathrm{base}} < 0`). -/
theorem broadSST_expands_stability :
    let a := benchmarkHalfwidths
    IsSymmetricLineBump figureSixBaseParams (piecewiseThreshold figureSixBaseParams a) a
      (stationaryBumpProfile figureSixBaseParams a) ∧
    IsSymmetricLineBump figureSixBroadSSTParams (piecewiseThreshold figureSixBroadSSTParams a) a
      (stationaryBumpProfile figureSixBroadSSTParams a) ∧
    stableSampleSubset figureSixBaseParams a sampleGridThree = {(1, 1), (2, 2)} ∧
    stableSampleSubset figureSixBroadSSTParams a sampleGridThree = sampleGridThree ∧
    stableSampleSubset figureSixBaseParams a sampleGridThree ⊂
      stableSampleSubset figureSixBroadSSTParams a sampleGridThree ∧
    stableSampleProportion figureSixBaseParams a sampleGridThree = 2 / 3 ∧
    stableSampleProportion figureSixBroadSSTParams a sampleGridThree = 1 ∧
    (∃ l_base l_broad : ℝ,
      minSampledStabilityMetric figureSixBaseParams a sampleGridThree = some l_base ∧
      minSampledStabilityMetric figureSixBroadSSTParams a sampleGridThree = some l_broad ∧
      l_broad < -48 / 100 ∧ -40 / 100 ≤ l_base ∧ l_base < 0) := by
  dsimp only
  have hb_base := cert_isSymmetricLineBump figSixBaseGrid x0Three
    isAdmissibleParams_figureSixBaseParams.amp_nonneg
    isAdmissibleParams_figureSixBaseParams.scale_pos figSixBase_eq
  have hb_broad := cert_isSymmetricLineBump figSixBroadSstGrid x0ExcFour
    isAdmissibleParams_figureSixBroadSSTParams.amp_nonneg
    isAdmissibleParams_figureSixBroadSSTParams.scale_pos figSixBroadSst_eq
  have hsub_base : stableSampleSubset figureSixBaseParams benchmarkHalfwidths sampleGridThree =
      {(1, 1), (2, 2)} :=
    subset_sampleGridThree_of_three hb_base (s11 := True) (s22 := True) (s23 := False)
      (iff_true_intro (cert_wt_stable figSixBaseGrid figSixBase_eq 1 1))
      (iff_true_intro (cert_wt_stable figSixBaseGrid figSixBase_eq 2 2))
      (iff_false_intro (cert_wt_unstable figSixBaseGrid figSixBase_eq 2 3))
      (fun q ↦ by simp)
  have hsub_broad :
      stableSampleSubset figureSixBroadSSTParams benchmarkHalfwidths sampleGridThree =
        sampleGridThree :=
    subset_sampleGridThree_of_three hb_broad (s11 := True) (s22 := True) (s23 := True)
      (iff_true_intro (cert_wt_stable figSixBroadSstGrid figSixBroadSst_eq 1 1))
      (iff_true_intro (cert_wt_stable figSixBroadSstGrid figSixBroadSst_eq 2 2))
      (iff_true_intro (cert_wt_stable figSixBroadSstGrid figSixBroadSst_eq 2 3))
      (fun q ↦ by simp [mem_sampleGridThree_iff])
  have hssub : stableSampleSubset figureSixBaseParams benchmarkHalfwidths sampleGridThree ⊂
      stableSampleSubset figureSixBroadSSTParams benchmarkHalfwidths sampleGridThree := by
    rw [hsub_base, hsub_broad, Finset.ssubset_iff_subset_ne]
    refine ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp [sampleGridThree_def]
    · have h23 : ((2 : ℝ), (3 : ℝ)) ∈ sampleGridThree := by simp [sampleGridThree_def]
      rw [← heq] at h23; norm_num at h23
  have hp_base :
      stableSampleProportion figureSixBaseParams benchmarkHalfwidths sampleGridThree = 2 / 3 := by
    rw [stableSampleProportion_def, hsub_base, card_sampleGridThree,
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]; norm_num
  have hp_broad :
      stableSampleProportion figureSixBroadSSTParams benchmarkHalfwidths sampleGridThree = 1 := by
    rw [stableSampleProportion_def, hsub_broad, card_sampleGridThree]; norm_num
  obtain ⟨l_base, hl_base, hl_base_lb, hl_base_ub⟩ :=
    minSampledStabilityMetric_sampleGridThree_bounds hb_base
      (lb := -40 / 100) (ub := 0) (q₀ := (1, 1)) (by simp [sampleGridThree_def])
      (cert_wt_lt figSixBaseGrid figSixBase_eq 1 1 (0, 1))
      (cert_wt_ge figSixBaseGrid figSixBase_eq 1 1 (-40, 100))
      (cert_wt_ge figSixBaseGrid figSixBase_eq 2 2 (-40, 100))
      (cert_wt_ge figSixBaseGrid figSixBase_eq 2 3 (-40, 100))
  obtain ⟨l_broad, hl_broad, _, hl_broad_ub⟩ :=
    minSampledStabilityMetric_sampleGridThree_bounds hb_broad
      (lb := -2) (ub := -48 / 100) (q₀ := (1, 1)) (by simp [sampleGridThree_def])
      (cert_wt_lt figSixBroadSstGrid figSixBroadSst_eq 1 1 (-48, 100))
      (cert_wt_ge figSixBroadSstGrid figSixBroadSst_eq 1 1 (-2, 1))
      (cert_wt_ge figSixBroadSstGrid figSixBroadSst_eq 2 2 (-2, 1))
      (cert_wt_ge figSixBroadSstGrid figSixBroadSst_eq 2 3 (-2, 1))
  exact ⟨hb_base, hb_broad, hsub_base, hsub_broad, hssub, hp_base, hp_broad,
    ⟨l_base, l_broad, hl_base, hl_broad, hl_broad_ub, hl_base_lb, hl_base_ub⟩⟩

/-- **Certified Loss of Single-Active-Region Bump Under Broad Excitatory Projections**: when
outgoing excitatory spatial scales `\sigma_{me}` broaden to `6`
(`withPresynapticScale figureSixBaseParams .exc 6`), the excitatory profile dips below threshold at
`x = 0`, so no `(τ_p, τ_s)` point admits a valid single-active-region bump at `benchmarkHalfwidths`
and `minSampledStabilityMetric` evaluates to `none`. -/
theorem broadExc_loses_valid_bump :
    let P_exc6 := withPresynapticScale figureSixBaseParams .exc 6
    (∀ q, ¬ validBumpPoint P_exc6 benchmarkHalfwidths q) ∧
      minSampledStabilityMetric P_exc6 benchmarkHalfwidths sampleGridThree = none := by
  dsimp only
  set P_exc6 := withPresynapticScale figureSixBaseParams .exc 6
  have hEq (n : SubtypePop) :
      P_exc6.amp .exc n = certRat (figSixBroadExcGrid .exc n).1 ∧
        P_exc6.scale .exc n = certRat (figSixBroadExcGrid .exc n).2 := by
    cases n <;> simp [P_exc6, figSixBroadExcGrid, figSixBaseGrid, certRat_def]
  have hscale : ∀ m n, 0 < P_exc6.scale m n :=
    (isAdmissibleParams_figureSixBaseParams.withPresynapticScale .exc (by norm_num)).scale_pos
  have hu0 : (certProfileFp figSixBroadExcGrid .exc (0, 1)).mem fpScaleN
      (stationaryBumpProfile P_exc6 benchmarkHalfwidths .exc 0) := by
    simpa [certRat_def] using mem_certProfileFp figSixBroadExcGrid .exc (0, 1) (by decide)
      (fun n ↦ by cases n <;> decide) hEq
  have hth : (certProfileFp figSixBroadExcGrid .exc (7, 4)).mem fpScaleN
      (piecewiseThreshold P_exc6 benchmarkHalfwidths .exc) := by
    rw [← stationaryBumpProfile_at_halfwidth_eq_piecewiseThreshold hscale
      benchmarkHalfwidths_nonneg .exc, benchmarkHalfwidths_exc]
    simpa [certRat_def] using mem_certProfileFp figSixBroadExcGrid .exc (7, 4) (by decide)
      (fun n ↦ by cases n <;> decide) hEq
  have hdip : stationaryBumpProfile P_exc6 benchmarkHalfwidths .exc 0 <
      piecewiseThreshold P_exc6 benchmarkHalfwidths .exc := by
    have hneg := lt_zero_of_mem_hi_neg (ScaledInterval.mem_sub hu0 hth) (by decide +kernel)
    linarith only [hneg]
  have hno : ∀ q, ¬ validBumpPoint P_exc6 benchmarkHalfwidths q := by
    intro q hval
    have hb := (validBumpPoint_iff_base P_exc6 benchmarkHalfwidths q).mp hval
    have hgt := hb.gt_on_active .exc 0 (by norm_num [benchmarkHalfwidths_exc])
    linarith only [hdip, hgt]
  exact ⟨hno, (minSampledStabilityMetric_eq_none_iff _ _ _).mpr fun q _ ↦ hno q⟩

end

end Papers.arxiv_2609_13074
