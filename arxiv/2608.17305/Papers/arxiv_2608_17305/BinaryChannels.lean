module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, and Bella Bose,
"Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis",
arXiv:2608.17305 (v1), https://arxiv.org/abs/2608.17305v1. Original paper copyright (c) 2026
Hassan Tavakoli, Thinh Nguyen, and Bella Bose, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.BinaryErasure
public import Papers.arxiv_2608_17305.Dispersion
public import Papers.arxiv_2608_17305.RatioExpansion

/-!
# Chi-Squared Geometry for DMCs: BSC/BEC Structural Duality

Formalization of Section IV.B of Tavakoli, Nguyen, and Bose,
*"Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis"*
(`arXiv:2608.17305v1`):

1. **Two-point binary-input column statistics**: closed-form output marginal, column variance,
   column mean, and column conditional information variance under uniform input
   `PMF.uniformFintype Bool`.
2. **Binary symmetric channel dispersion is entirely within-column**:
   Corollary 2 showing that for `binarySymmetricChannel p hp0 hp1` under uniform input
   `PMF.uniformFintype Bool`, $I(X; Y) = \ln 2 - h_b(p)$, every column mean equals $I(X; Y)$,
   the between-column dispersion vanishes identically (`betweenColDispersion = 0`), and for
   $p \in (0, 1)$, each column conditional variance and the full channel dispersion equal
   $p(1 - p)(\ln((1 - p) / p))^2$.
3. **Binary erasure channel dispersion is entirely between-column and BSC/BEC structural
duality**: identification of canonical
   `InformationTheory.binaryErasureChannel` with `InformationTheory.erasureChannel` applied to
   `PMF.pure` (`binaryErasureChannel_eq_erasureChannel_pure`), Corollary 3 showing that under
   uniform input, $\mu_{\mathrm{some}\,b} = \ln 2$, $\mu_{\mathrm{none}} = 0$, every column
   conditional variance and the within-column dispersion vanish identically (`colInfoVar = 0`,
   `withinColDispersion = 0`), $I(X; Y) = (1 - \varepsilon)\ln 2$,
   $V(X; Y) = \varepsilon(1 - \varepsilon)(\ln 2)^2$, and $\chi^2(X; Y) = 1 - \varepsilon$,
   together with Remark 3 (`bsc_bec_dispersion_duality`).

## Main declarations

- `Papers.arxiv_2608_17305.toReal_channelOutputPMF_uniformFintype_bool`,
  `Papers.arxiv_2608_17305.colVar_uniformFintype_bool`,
  `Papers.arxiv_2608_17305.colMean_uniformFintype_bool`,
  `Papers.arxiv_2608_17305.colInfoVar_uniformFintype_bool`.
- `Papers.arxiv_2608_17305.natMutualInfo_uniformFintype_binarySymmetricChannel`,
  `Papers.arxiv_2608_17305.colMean_uniformFintype_binarySymmetricChannel`,
  `Papers.arxiv_2608_17305.betweenColDispersion_uniformFintype_binarySymmetricChannel`,
  `Papers.arxiv_2608_17305.colInfoVar_uniformFintype_binarySymmetricChannel`,
  `Papers.arxiv_2608_17305.withinColDispersion_uniformFintype_binarySymmetricChannel`,
  `Papers.arxiv_2608_17305.channelDispersion_uniformFintype_binarySymmetricChannel`.
- `Papers.arxiv_2608_17305.binaryErasureChannel_eq_erasureChannel_pure`,
  `Papers.arxiv_2608_17305.colMean_uniformFintype_binaryErasureChannel_some`,
  `Papers.arxiv_2608_17305.colMean_uniformFintype_binaryErasureChannel_none`,
  `Papers.arxiv_2608_17305.colInfoVar_uniformFintype_binaryErasureChannel`,
  `Papers.arxiv_2608_17305.withinColDispersion_uniformFintype_binaryErasureChannel`,
  `Papers.arxiv_2608_17305.natMutualInfo_uniformFintype_binaryErasureChannel`,
  `Papers.arxiv_2608_17305.betweenColDispersion_uniformFintype_binaryErasureChannel`,
  `Papers.arxiv_2608_17305.channelDispersion_uniformFintype_binaryErasureChannel`,
  `Papers.arxiv_2608_17305.chiSqMutualInfo_uniformFintype_binaryErasureChannel`,
  `Papers.arxiv_2608_17305.bsc_bec_dispersion_duality`.

## Source correspondence

In `CameraReadyJG.tex`:
- Section IV.B:
  - `\label{cor:bsc}`: `natMutualInfo_uniformFintype_binarySymmetricChannel`,
    `colMean_uniformFintype_binarySymmetricChannel`,
    `betweenColDispersion_uniformFintype_binarySymmetricChannel`,
    `colInfoVar_uniformFintype_binarySymmetricChannel`,
    `withinColDispersion_uniformFintype_binarySymmetricChannel`,
    `channelDispersion_uniformFintype_binarySymmetricChannel_eq_withinColDispersion`,
    `channelDispersion_uniformFintype_binarySymmetricChannel`.
  - `\label{cor:bec}`: `binaryErasureChannel_eq_erasureChannel_pure`,
    `toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_some`,
    `toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_none`,
    `colMean_uniformFintype_binaryErasureChannel_some`,
    `colMean_uniformFintype_binaryErasureChannel_none`,
    `colInfoVar_uniformFintype_binaryErasureChannel`,
    `withinColDispersion_uniformFintype_binaryErasureChannel`,
    `natMutualInfo_uniformFintype_binaryErasureChannel`,
    `betweenColDispersion_uniformFintype_binaryErasureChannel`,
    `channelDispersion_uniformFintype_binaryErasureChannel_eq_betweenColDispersion`,
    `channelDispersion_uniformFintype_binaryErasureChannel`,
    `chiSqMutualInfo_uniformFintype_binaryErasureChannel`.
  - `\label{rem:structure}`: `bsc_bec_dispersion_duality`.

## Formalization Notes

- None in the scope of this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2608_17305

/-! ### 0. Two-point binary-input column helper lemmas -/

section BinaryInputHelpers

variable {Y : Type*}

/-- Under uniform input `PMF.uniformFintype Bool`, the output marginal of a binary-input channel
`W : DiscreteChannel Bool Y` at `y : Y` is the average of the two transition probabilities. -/
theorem toReal_channelOutputPMF_uniformFintype_bool (W : DiscreteChannel Bool Y) (y : Y) :
    (channelOutputPMF (PMF.uniformFintype Bool) W y).toReal =
      ((W false y).toReal + (W true y).toReal) / 2 := by
  rw [toReal_channelOutputPMF_apply]
  simp [PMF.uniformFintype_apply, Fintype.card_bool]
  ring

/-- Under uniform input `PMF.uniformFintype Bool`, the column variance `colVar` of a binary-input
channel `W : DiscreteChannel Bool Y` at `y : Y` is
`((W false y).toReal - (W true y).toReal) ^ 2 / 4`. -/
theorem colVar_uniformFintype_bool (W : DiscreteChannel Bool Y) (y : Y) :
    colVar (PMF.uniformFintype Bool) W y =
      ((W false y).toReal - (W true y).toReal) ^ 2 / 4 := by
  rw [colVar_def, toReal_channelOutputPMF_uniformFintype_bool]
  simp [PMF.uniformFintype_apply, Fintype.card_bool]
  ring

/-- Under uniform input `PMF.uniformFintype Bool`, when the output marginal at `y : Y` is nonzero
(i.e. `(W false y).toReal + (W true y).toReal ≠ 0`), the column mean `colMean` is given by the
normalized weighted log-ratio sum. -/
theorem colMean_uniformFintype_bool (W : DiscreteChannel Bool Y) (y : Y)
    (hs : (W false y).toReal + (W true y).toReal ≠ 0) :
    let a := (W false y).toReal
    let c := (W true y).toReal
    let s := (a + c) / 2
    colMean (PMF.uniformFintype Bool) W y =
      (a * Real.log (a / s) + c * Real.log (c / s)) / (a + c) := by
  dsimp only
  rw [colMean_def]
  simp only [posteriorWeight_def, natInfoDensity_def, toReal_channelOutputPMF_uniformFintype_bool,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Fintype.sum_bool]
  field_simp [hs]
  ring

/-- Under uniform input `PMF.uniformFintype Bool`, when both transition probabilities into `y : Y`
are strictly positive, the column conditional information variance `colInfoVar` is the two-point
variance `a * c / (a + c) ^ 2 * (Real.log (a / c)) ^ 2`. -/
theorem colInfoVar_uniformFintype_bool (W : DiscreteChannel Bool Y) (y : Y)
    (ha : 0 < (W false y).toReal) (hc : 0 < (W true y).toReal) :
    let a := (W false y).toReal
    let c := (W true y).toReal
    colInfoVar (PMF.uniformFintype Bool) W y =
      a * c / (a + c) ^ 2 * (Real.log (a / c)) ^ 2 := by
  dsimp only
  have ha' : (W false y).toReal ≠ 0 := ha.ne'
  have hc' : (W true y).toReal ≠ 0 := hc.ne'
  have hac : 0 < (W false y).toReal + (W true y).toReal := add_pos ha hc
  have hs : ((W false y).toReal + (W true y).toReal) / 2 ≠ 0 := (half_pos hac).ne'
  rw [colInfoVar_def, colMean_uniformFintype_bool W y hac.ne', Fintype.sum_bool]
  simp only [posteriorWeight_def, natInfoDensity_def, toReal_channelOutputPMF_uniformFintype_bool,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  rw [Real.log_div ha' hs, Real.log_div hc' hs, Real.log_div ha' hc']
  field_simp [hac.ne', hs]
  ring

end BinaryInputHelpers

/-! ### 1. BSC dispersion is entirely within-column (Section IV.B, Corollary 2) -/

section BinarySymmetricChannelDispersion

/-- **Corollary 2**: for `binarySymmetricChannel p hp0 hp1` with uniform input,
$I(X; Y) = \ln 2 - h_b(p)$. -/
theorem natMutualInfo_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    natMutualInfo (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) =
      Real.log 2 - Real.binEntropy p := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [natMutualInfo_eq_channelMutualInfo_mul_log_two,
    channelMutualInfo_uniformFintype_binarySymmetricChannel,
    Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two, sub_mul, one_mul,
    div_mul_cancel₀ _ hlog2]

/-- Posterior weight of `binarySymmetricChannel p hp0 hp1` under uniform input. -/
theorem posteriorWeight_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Bool) :
    posteriorWeight (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) x y =
      if y = x then 1 - p else p := by
  rw [posteriorWeight_def, toReal_binarySymmetricChannel_apply,
    toReal_channelOutputPMF_uniformFintype_binarySymmetricChannel]
  simp [PMF.uniformFintype_apply, Fintype.card_bool]
  split_ifs <;> ring

/-- **Corollary 2**: for `binarySymmetricChannel p hp0 hp1` with uniform input,
every column mean equals $\ln 2 - h_b(p)$. -/
theorem colMean_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y : Bool) :
    colMean (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) y =
      Real.log 2 - Real.binEntropy p := by
  have hgap := colJensenGap_eq_mul_colMean (PMF.uniformFintype Bool)
    (binarySymmetricChannel p hp0 hp1) y
  rw [toReal_channelOutputPMF_uniformFintype_binarySymmetricChannel] at hgap
  have hgap_val : colJensenGap (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) y =
      (1 / 2 : ℝ) * (Real.log 2 - Real.binEntropy p) := by
    rw [colJensenGap_def, toReal_channelOutputPMF_uniformFintype_binarySymmetricChannel,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp_rw [toReal_binarySymmetricChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool,
      Real.mulLog_apply, Real.negMulLog_def]
    cases y <;> simp [Real.log_inv] <;> ring
  linarith

/-- **Corollary 2**: for `binarySymmetricChannel p hp0 hp1` with uniform input,
the between-column dispersion component vanishes identically. -/
@[simp, grind =]
theorem betweenColDispersion_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    betweenColDispersion (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) = 0 := by
  simp [betweenColDispersion_def, colMean_uniformFintype_binarySymmetricChannel,
    natMutualInfo_uniformFintype_binarySymmetricChannel]

/-- **Corollary 2**: for `binarySymmetricChannel p` ($0 < p < 1$) with uniform
input, each column conditional information variance is
$\sigma_y^2 = p(1 - p)(\ln((1 - p) / p))^2$. -/
theorem colInfoVar_uniformFintype_binarySymmetricChannel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : Bool) :
    colInfoVar (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0.le hp1.le) y =
      p * (1 - p) * (Real.log ((1 - p) / p)) ^ 2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  cases y
  · have h := colInfoVar_uniformFintype_bool (binarySymmetricChannel p hp0.le hp1.le) false
      (by rw [toReal_binarySymmetricChannel_apply]; exact h1p)
      (by rw [toReal_binarySymmetricChannel_apply]; exact hp0)
    dsimp only at h
    rw [h]
    simp_rw [toReal_binarySymmetricChannel_apply]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · have h := colInfoVar_uniformFintype_bool (binarySymmetricChannel p hp0.le hp1.le) true
      (by rw [toReal_binarySymmetricChannel_apply]; exact hp0)
      (by rw [toReal_binarySymmetricChannel_apply]; exact h1p)
    dsimp only at h
    rw [h]
    simp_rw [toReal_binarySymmetricChannel_apply]
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hlog : Real.log (p / (1 - p)) = -Real.log ((1 - p) / p) := by
      rw [Real.log_div hp0.ne' h1p.ne', Real.log_div h1p.ne' hp0.ne']
      ring
    rw [hlog]
    ring

/-- **Corollary 2**: for `binarySymmetricChannel p` ($0 < p < 1$) with uniform
input, the within-column dispersion is $p(1 - p)(\ln((1 - p) / p))^2$. -/
theorem withinColDispersion_uniformFintype_binarySymmetricChannel {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    withinColDispersion (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0.le hp1.le) =
      p * (1 - p) * (Real.log ((1 - p) / p)) ^ 2 := by
  rw [withinColDispersion_def]
  simp_rw [toReal_channelOutputPMF_uniformFintype_binarySymmetricChannel,
    colInfoVar_uniformFintype_binarySymmetricChannel hp0 hp1]
  simp

/-- **Corollary 2**: for `binarySymmetricChannel p hp0 hp1` with uniform input,
channel dispersion equals the within-column dispersion component. -/
theorem channelDispersion_uniformFintype_binarySymmetricChannel_eq_withinColDispersion (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    channelDispersion (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) =
      withinColDispersion (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) := by
  rw [channelDispersion_eq_withinColDispersion_add_betweenColDispersion,
    betweenColDispersion_uniformFintype_binarySymmetricChannel, add_zero]

/-- **Corollary 2**: for `binarySymmetricChannel p` ($0 < p < 1$) with uniform
input, $V(X; Y) = p(1 - p)(\ln((1 - p) / p))^2$. -/
theorem channelDispersion_uniformFintype_binarySymmetricChannel {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    channelDispersion (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0.le hp1.le) =
      p * (1 - p) * (Real.log ((1 - p) / p)) ^ 2 := by
  rw [channelDispersion_uniformFintype_binarySymmetricChannel_eq_withinColDispersion,
    withinColDispersion_uniformFintype_binarySymmetricChannel hp0 hp1]

end BinarySymmetricChannelDispersion

/-! ### 2. BEC dispersion is entirely between-column and BSC/BEC structural duality -/

section BinaryErasureChannelDispersion

/-- Canonical `InformationTheory.binaryErasureChannel` coincides with `erasureChannel` applied
to the noiseless identity channel `PMF.pure`. -/
theorem binaryErasureChannel_eq_erasureChannel_pure (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    InformationTheory.binaryErasureChannel ε hε0 hε1 =
      InformationTheory.erasureChannel ε hε0 hε1 (PMF.pure : DiscreteChannel Bool Bool) := by
  funext x
  ext y
  cases y with
  | none => rw [binaryErasureChannel_apply_none, erasureChannel_apply_none]
  | some b =>
    rw [binaryErasureChannel_apply_some, erasureChannel_apply_some, PMF.pure_apply]
    by_cases hbx : b = x <;> simp [hbx]

/-- Under uniform input, each non-erasure output `some b` of `binaryErasureChannel ε hε0 hε1` has
marginal probability `(1 - ε) / 2`. -/
theorem toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_some (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (b : Bool) :
    (channelOutputPMF (PMF.uniformFintype Bool)
      (InformationTheory.binaryErasureChannel ε hε0 hε1) (some b)).toReal = (1 - ε) / 2 := by
  rw [toReal_channelOutputPMF_uniformFintype_bool]
  simp_rw [toReal_binaryErasureChannel_apply_some]
  cases b <;> simp

/-- Under uniform input, the erasure output `none` of `binaryErasureChannel ε hε0 hε1` has
marginal probability `ε`. -/
theorem toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_none (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    (channelOutputPMF (PMF.uniformFintype Bool)
      (InformationTheory.binaryErasureChannel ε hε0 hε1) none).toReal = ε := by
  rw [toReal_channelOutputPMF_uniformFintype_bool]
  simp_rw [toReal_binaryErasureChannel_apply_none]
  ring

/-- **Corollary 3**: for `binaryErasureChannel ε` ($\varepsilon < 1$) with
uniform input, each non-erasure column `some b` has column mean $\mu_{\mathrm{some}\,b} = \ln 2$. -/
theorem colMean_uniformFintype_binaryErasureChannel_some {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (b : Bool) :
    colMean (PMF.uniformFintype Bool)
      (InformationTheory.binaryErasureChannel ε hε0 hε1.le) (some b) = Real.log 2 := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hdiv : (1 - ε) / ((1 - ε) / 2) = 2 := by
    field_simp [h1ε.ne']
  rw [colMean_def]
  simp_rw [posteriorWeight_def, natInfoDensity_def,
    toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_some,
    toReal_binaryErasureChannel_apply_some, PMF.uniformFintype_apply, Fintype.card_bool]
  cases b <;> simp [hdiv] <;> field_simp [h1ε.ne']

/-- **Corollary 3**: for `binaryErasureChannel ε hε0 hε1` with uniform input,
the erasure column `none` has column mean $\mu_{\mathrm{none}} = 0$. -/
@[simp, grind =]
theorem colMean_uniformFintype_binaryErasureChannel_none (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    colMean (PMF.uniformFintype Bool) (InformationTheory.binaryErasureChannel ε hε0 hε1) none = 0 :=
  by
  have hdens : ∀ x : Bool,
      natInfoDensity (PMF.uniformFintype Bool)
        (InformationTheory.binaryErasureChannel ε hε0 hε1) x none = 0 :=
    fun x ↦ by
      rw [natInfoDensity_def, toReal_binaryErasureChannel_apply_none,
        toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_none]
      by_cases hε : ε = 0 <;> simp [hε]
  simp [colMean_def, hdens]

/-- **Corollary 3**: for `binaryErasureChannel ε hε0 hε1` with uniform input,
every column conditional information variance vanishes ($\sigma_y^2 = 0$). -/
@[simp, grind =]
theorem colInfoVar_uniformFintype_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (y : Option Bool) :
    colInfoVar (PMF.uniformFintype Bool) (InformationTheory.binaryErasureChannel ε hε0 hε1) y = 0 :=
  by
  cases y with
  | none =>
    have hdens : ∀ x : Bool,
        natInfoDensity (PMF.uniformFintype Bool)
          (InformationTheory.binaryErasureChannel ε hε0 hε1) x none = 0 :=
      fun x ↦ by
        rw [natInfoDensity_def, toReal_binaryErasureChannel_apply_none,
          toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_none]
        by_cases hε : ε = 0 <;> simp [hε]
    simp [colInfoVar_def, hdens]
  | some b =>
    rcases eq_or_lt_of_le hε1 with rfl | hε_lt
    · simp [colInfoVar_def, posteriorWeight_def,
        toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_some]
    · have h1ε : 0 < 1 - ε := sub_pos.mpr hε_lt
      have hdiv : (1 - ε) / ((1 - ε) / 2) = 2 := by
        field_simp [h1ε.ne']
      rw [colInfoVar_def, colMean_uniformFintype_binaryErasureChannel_some hε0 hε_lt b]
      simp_rw [posteriorWeight_def, natInfoDensity_def,
        toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_some,
        toReal_binaryErasureChannel_apply_some]
      cases b <;> simp [hdiv]

/-- **Corollary 3**: for `binaryErasureChannel ε hε0 hε1` with uniform input,
the within-column dispersion component vanishes identically. -/
@[simp, grind =]
theorem withinColDispersion_uniformFintype_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    withinColDispersion (PMF.uniformFintype Bool)
      (InformationTheory.binaryErasureChannel ε hε0 hε1) = 0 := by
  simp [withinColDispersion_def]

/-- **Corollary 3**: for `binaryErasureChannel ε hε0 hε1` with uniform input,
$I(X; Y) = (1 - \varepsilon)\ln 2$. -/
theorem natMutualInfo_uniformFintype_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    natMutualInfo (PMF.uniformFintype Bool) (InformationTheory.binaryErasureChannel ε hε0 hε1) =
      (1 - ε) * Real.log 2 := by
  rw [natMutualInfo_eq_channelMutualInfo_mul_log_two,
    channelMutualInfo_uniformFintype_binaryErasureChannel]

/-- **Corollary 3**: for `binaryErasureChannel ε hε0 hε1` with uniform input,
the between-column dispersion component is $\varepsilon(1 - \varepsilon)(\ln 2)^2$. -/
theorem betweenColDispersion_uniformFintype_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    betweenColDispersion (PMF.uniformFintype Bool)
      (InformationTheory.binaryErasureChannel ε hε0 hε1) = ε * (1 - ε) * (Real.log 2) ^ 2 := by
  rw [betweenColDispersion_def, Fintype.sum_option,
    natMutualInfo_uniformFintype_binaryErasureChannel]
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · simp [toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_some]
  · simp [toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_none,
      toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_some,
      colMean_uniformFintype_binaryErasureChannel_some hε0 hε_lt]
    ring

/-- **Corollary 3**: for `binaryErasureChannel ε hε0 hε1` with uniform input,
channel dispersion equals the between-column dispersion component. -/
theorem channelDispersion_uniformFintype_binaryErasureChannel_eq_betweenColDispersion (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    channelDispersion (PMF.uniformFintype Bool)
        (InformationTheory.binaryErasureChannel ε hε0 hε1) =
      betweenColDispersion (PMF.uniformFintype Bool)
        (InformationTheory.binaryErasureChannel ε hε0 hε1) := by
  rw [channelDispersion_eq_withinColDispersion_add_betweenColDispersion,
    withinColDispersion_uniformFintype_binaryErasureChannel, zero_add]

/-- **Corollary 3**: for `binaryErasureChannel ε hε0 hε1` with uniform input,
$V(X; Y) = \varepsilon(1 - \varepsilon)(\ln 2)^2$. -/
theorem channelDispersion_uniformFintype_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    channelDispersion (PMF.uniformFintype Bool)
      (InformationTheory.binaryErasureChannel ε hε0 hε1) = ε * (1 - ε) * (Real.log 2) ^ 2 := by
  rw [channelDispersion_uniformFintype_binaryErasureChannel_eq_betweenColDispersion,
    betweenColDispersion_uniformFintype_binaryErasureChannel]

/-- **Corollary 3**: for `binaryErasureChannel ε hε0 hε1` with uniform input,
$\chi^2(X; Y) = 1 - \varepsilon$. -/
theorem chiSqMutualInfo_uniformFintype_binaryErasureChannel (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    chiSqMutualInfo (PMF.uniformFintype Bool)
      (InformationTheory.binaryErasureChannel ε hε0 hε1) = 1 - ε := by
  rw [chiSqMutualInfo_def, Fintype.sum_option]
  simp_rw [colVar_uniformFintype_bool,
    toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_none,
    toReal_channelOutputPMF_uniformFintype_binaryErasureChannel_some,
    toReal_binaryErasureChannel_apply_none,
    toReal_binaryErasureChannel_apply_some]
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · simp
  · have h1ε : 1 - ε ≠ 0 := (sub_pos.mpr hε_lt).ne'
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_add]
    field_simp [h1ε]
    ring

/-- **Remark 3 (`\label{rem:structure}`, BSC/BEC structural duality)**: under uniform input,
$\mathrm{BSC}(p)$ and $\mathrm{BEC}(\varepsilon)$ occupy opposite extremes of the
law-of-total-variance dispersion decomposition: $\mathrm{BSC}(p)$ has zero between-column
dispersion (`V = within`), whereas $\mathrm{BEC}(\varepsilon)$ has zero within-column dispersion
(`V = between`). -/
theorem bsc_bec_dispersion_duality (p ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    let u := PMF.uniformFintype Bool
    let bsc := binarySymmetricChannel p hp0 hp1
    let bec := InformationTheory.binaryErasureChannel ε hε0 hε1
    (betweenColDispersion u bsc = 0 ∧ channelDispersion u bsc = withinColDispersion u bsc) ∧
      (withinColDispersion u bec = 0 ∧ channelDispersion u bec = betweenColDispersion u bec) :=
  ⟨⟨betweenColDispersion_uniformFintype_binarySymmetricChannel p hp0 hp1,
    channelDispersion_uniformFintype_binarySymmetricChannel_eq_withinColDispersion p hp0 hp1⟩,
    ⟨withinColDispersion_uniformFintype_binaryErasureChannel ε hε0 hε1,
    channelDispersion_uniformFintype_binaryErasureChannel_eq_betweenColDispersion ε hε0 hε1⟩⟩

end BinaryErasureChannelDispersion

end Papers.arxiv_2608_17305

end
