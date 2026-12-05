/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.TaylorSobolev
public import PaperLib.Analysis.DeBrangesRovnyak.NonExtremeModel
public import PaperLib.Analysis.DeBrangesRovnyak.SmirnovClass
public import Mathlib.Analysis.Analytic.Binomial

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-!
# Definitions, Coefficient Bridges, and Section 2 Results (`arXiv:2605.30114v3`)

Core definitions, Taylor/Fourier coefficient bridges on `TauCeti.HardySpace`, Sarason's
characterization of non-extreme de Branges–Rovnyak spaces, and the
Chevrot–Guillot–Ransford norm formula for functions holomorphic on a neighborhood of
$\overline{\mathbb{D}}$ from Section 2 of
Thomas Ransford, *"On the coefficient formula for de Branges--Rovnyak norms"*, `arXiv:2605.30114v3`.

Note on pair ordering: the paper writes $(b, a)$ with the Schur symbol $b$ first and outer
Pythagorean mate $a$ second, whereas upstream `Complex.IsPythagoreanPair a b` places the outer
mate $a$ first and Schur symbol $b$ second.

## Main declarations

* `Papers.arxiv_2605_30114.smirnovQuot`: Smirnov quotient $\phi = b / a$ on $B(0, 1)$.
* `Papers.arxiv_2605_30114.hardyCoeff`: $\mathbb{Z}$-indexed Fourier/Taylor coefficient
  $\hat f(k)$ for `f : TauCeti.HardySpace`.
* `Papers.arxiv_2605_30114.hardySpaceOfSummable`: construct `TauCeti.HardySpace` from an
  $\ell^2(\mathbb{N})$ sequence.
* `Papers.arxiv_2605_30114.hardyBasis_repr_adjoint_analyticToeplitz`: coefficient action of
  $T_{\overline{\psi}}$ on $H^2$.
* `Papers.arxiv_2605_30114.sarason_tb_ta_iff`,
  `Papers.arxiv_2605_30114.sarason_tb_ta_unique_norm_sq`: Section 2 Theorem.
* `Papers.arxiv_2605_30114.cgr_formula_of_differentiableOn_closedBall`: Section 2
  Chevrot–Guillot–Ransford formula.

## Source correspondence

* `arXiv_R2.tex`:
  - `\label{T:TbTa,E:TbTa}`: `sarason_tb_ta_iff`, `sarason_tb_ta_unique_norm_sq`.
  - `\label{T:CGR}`: `cgr_formula_of_differentiableOn_closedBall`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

open TauCeti DeBrangesRovnyak

/-! ### 1. Smirnov quotient and Hardy coefficient bridges -/

/-- The Smirnov quotient $\phi(z) = b(z) / a(z)$ associated with a Pythagorean pair `(a, b)`
(paper notation $(b, a)$). -/
def smirnovQuot (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) : ℂ :=
  Complex.evalHInftyDisc b z / Complex.evalHInftyDisc a z

/-- Unfolding lemma for `smirnovQuot`. -/
theorem smirnovQuot_def (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    smirnovQuot a b z = Complex.evalHInftyDisc b z / Complex.evalHInftyDisc a z := by rfl

/-- Evaluation lemma for `smirnovQuot`. -/
theorem smirnovQuot_apply (a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) :
    smirnovQuot a b z = Complex.evalHInftyDisc b z / Complex.evalHInftyDisc a z := by rfl

/-- For a Pythagorean pair `(a, b)`, `smirnovQuot a b` is holomorphic on the open unit disc. -/
theorem differentiableOn_smirnovQuot {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    DifferentiableOn ℂ (smirnovQuot a b) (ball (0 : ℂ) 1) :=
  (Complex.differentiableOn_evalHInftyDisc b).div
    (Complex.differentiableOn_evalHInftyDisc a) fun z hz ↦ hab.evalHInftyDisc_ne_zero z hz

/-- Integer-indexed Fourier/Taylor coefficient $\hat{f}(k)$ of a Hardy space element
`f : TauCeti.HardySpace` (`0` for $k < 0$). -/
def hardyCoeff (f : HardySpace) (k : ℤ) : ℂ :=
  fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) k

/-- Unfolding lemma for `hardyCoeff`. -/
theorem hardyCoeff_def (f : HardySpace) (k : ℤ) :
    hardyCoeff f k = fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) k := by rfl

@[simp] theorem hardyCoeff_natCast (f : HardySpace) (n : ℕ) :
    hardyCoeff f n = hardyBasis.repr f n := by
  rw [hardyCoeff_def, hardyBasis_repr]

@[simp] theorem hardyCoeff_neg (f : HardySpace) {k : ℤ} (hk : k < 0) :
    hardyCoeff f k = 0 := by
  rw [hardyCoeff_def, HardySpace.fourierCoeff_eq_zero f hk]

/-- The `n`-th Hardy coefficient of `f` agrees with the `n`-th Taylor coefficient of
`f.diskFunction` at `0`. -/
theorem hardyCoeff_eq_diskTaylorCoeff (f : HardySpace) (n : ℕ) :
    hardyCoeff f n = Complex.diskTaylorCoeff f.diskFunction n := by
  have hfps := HardySpace.hasFPowerSeriesOnBall_diskFunction f
  have hsmul := hfps.factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.ofScalars_apply_eq,
    one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hsmul
  rw [hardyCoeff_def, Complex.diskTaylorCoeff_def, ← hsmul]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Alias matching `hardyBasis.repr f n = Complex.diskTaylorCoeff f.diskFunction n`. -/
theorem hardyBasis_repr_eq_diskTaylorCoeff (f : HardySpace) (n : ℕ) :
    hardyBasis.repr f n = Complex.diskTaylorCoeff f.diskFunction n := by
  rw [← hardyCoeff_natCast, hardyCoeff_eq_diskTaylorCoeff]

/-- Parseval identity for `hardyBasis.repr` on `TauCeti.HardySpace`. -/
theorem hasSum_norm_sq_hardyBasis_repr (f : HardySpace) :
    HasSum (fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2) (‖f‖ ^ 2) := by
  have hC : HasSum (fun n : ℕ ↦ ((‖hardyBasis.repr f n‖ ^ 2 : ℝ) : ℂ))
      (((‖f‖ ^ 2 : ℝ) : ℂ)) := by
    convert hardyBasis.hasSum_inner_mul_inner f f using 1
    · ext n
      rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm (hardyBasis n) f,
        Complex.norm_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    · rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  exact Complex.hasSum_ofReal.mp hC

/-- Summability of squared moduli of Taylor coefficients of `f : TauCeti.HardySpace`. -/
theorem summable_norm_sq_hardyBasis_repr (f : HardySpace) :
    Summable (fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2) :=
  (hasSum_norm_sq_hardyBasis_repr f).summable

/-- Parseval norm-squared formula `‖f‖ ^ 2 = ∑' n, ‖hardyBasis.repr f n‖ ^ 2`. -/
theorem norm_sq_eq_tsum_hardyBasis_repr (f : HardySpace) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖hardyBasis.repr f n‖ ^ 2 :=
  (hasSum_norm_sq_hardyBasis_repr f).tsum_eq.symm

/-- Construct a `TauCeti.HardySpace` vector from an $\ell^2(\mathbb{N})$ coefficient sequence. -/
def hardySpaceOfSummable {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ ‖c n‖ ^ 2) : HardySpace :=
  hardyBasis.repr.symm ⟨c, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hc)⟩

/-- Coefficient evaluation for `hardySpaceOfSummable`. -/
@[simp] theorem hardyBasis_repr_hardySpaceOfSummable {c : ℕ → ℂ}
    (hc : Summable fun n : ℕ ↦ ‖c n‖ ^ 2) (n : ℕ) :
    hardyBasis.repr (hardySpaceOfSummable hc) n = c n := by
  rw [hardySpaceOfSummable, LinearIsometryEquiv.apply_symm_apply]

/-- Norm-squared formula for `hardySpaceOfSummable`. -/
theorem norm_sq_hardySpaceOfSummable {c : ℕ → ℂ} (hc : Summable fun n : ℕ ↦ ‖c n‖ ^ 2) :
    ‖hardySpaceOfSummable hc‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
  rw [norm_sq_eq_tsum_hardyBasis_repr]
  exact tsum_congr fun n ↦ by rw [hardyBasis_repr_hardySpaceOfSummable]

/-- Any holomorphic function `f` on `ball (0 : ℂ) 1` with $\ell^2$-summable Taylor coefficients
is realized by a unique vector in `TauCeti.HardySpace`. -/
theorem exists_hardySpace_of_differentiableOn_summable {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hsum : Summable fun n : ℕ ↦ ‖Complex.diskTaylorCoeff f n‖ ^ 2) :
    ∃ F : HardySpace, (∀ z ∈ ball (0 : ℂ) 1, F.diskFunction z = f z) ∧
      (∀ n : ℕ, hardyBasis.repr F n = Complex.diskTaylorCoeff f n) ∧
      ‖F‖ ^ 2 = ∑' n : ℕ, ‖Complex.diskTaylorCoeff f n‖ ^ 2 := by
  let F : HardySpace := hardySpaceOfSummable hsum
  refine ⟨F, fun z hz ↦ ?_, fun n ↦ hardyBasis_repr_hardySpaceOfSummable hsum n,
    norm_sq_hardySpaceOfSummable hsum⟩
  have hF_sum : HasSum (fun n : ℕ ↦ Complex.diskTaylorCoeff f n * z ^ n) (F.diskFunction z) := by
    have h := HardySpace.hasSum_diskFunction F (mem_ball_zero_iff.mp hz)
    refine h.congr_fun fun n ↦ ?_
    rw [← hardyBasis_repr F n, hardyBasis_repr_hardySpaceOfSummable hsum n]
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ≥0 := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hr0 : (0 : ℝ≥0) < r := by
    change (0 : ℝ) < (‖z‖ + 1) / 2
    linarith [norm_nonneg z]
  have hzr : ‖z‖ < (r : ℝ) := by
    change ‖z‖ < (‖z‖ + 1) / 2
    linarith
  have hr1 : (r : ℝ) < 1 := by
    change (‖z‖ + 1) / 2 < 1
    linarith
  have hc := (hf.mono (closedBall_subset_ball hr1)).hasFPowerSeriesOnBall hr0
  have hcoeff : ∀ n : ℕ, (cauchyPowerSeries f 0 r).coeff n = Complex.diskTaylorCoeff f n := by
    intro n
    have h1 := hc.factorial_smul 1 n
    rw [← iteratedDeriv_eq_iteratedFDeriv] at h1
    rw [Complex.diskTaylorCoeff_def]
    have h2 : (n.factorial : ℂ) * (cauchyPowerSeries f 0 r).coeff n = iteratedDeriv n f 0 := by
      change (n.factorial : ℂ) * (cauchyPowerSeries f 0 r n fun _ ↦ 1) = iteratedDeriv n f 0
      rw [← nsmul_eq_mul]
      exact h1
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← h2, mul_comm, mul_div_cancel_right₀ _ hn0]
  have hz_em : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right]
    exact_mod_cast (show ‖z‖₊ < r by exact_mod_cast hzr)
  have hzc : HasSum (fun n : ℕ ↦ (cauchyPowerSeries f 0 r) n fun _ ↦ z) (f z) := by
    simpa only [zero_add] using hc.hasSum hz_em
  have hf_sum : HasSum (fun n : ℕ ↦ Complex.diskTaylorCoeff f n * z ^ n) (f z) := by
    refine hzc.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, hcoeff n, mul_comm]
  exact hF_sum.unique hf_sum

/-- Cauchy product formula for `diskTaylorCoeff (g * h) n` of two holomorphic functions on
`ball (0 : ℂ) 1`. -/
theorem diskTaylorCoeff_mul_of_differentiableOn {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (n : ℕ) :
    Complex.diskTaylorCoeff (fun z ↦ g z * h z) n =
      ∑ j ∈ Finset.range (n + 1),
        Complex.diskTaylorCoeff g j * Complex.diskTaylorCoeff h (n - j) := by
  have hg_an : ContDiffAt ℂ n g 0 :=
    ((hg.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt).of_le le_top
  have hh_an : ContDiffAt ℂ n h 0 :=
    ((hh.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt).of_le le_top
  change Complex.diskTaylorCoeff (g * h) n = _
  rw [Complex.diskTaylorCoeff_def, iteratedDeriv_mul hg_an hh_an]
  simp only [Complex.diskTaylorCoeff_def]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchooseC : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast hchoose
  field_simp [hj0, hnj0, hn0]
  rw [← hchooseC]
  ring

/-! ### 2. Taylor coefficients of $H^\infty$ symbols and coanalytic Toeplitz action -/

/-- Taylor coefficients of `Complex.evalHInftyDisc ψ` equal
`hardyBasis.repr (analyticToeplitz ψ (hardyBasis 0))`. -/
theorem diskTaylorCoeff_evalHInftyDisc_eq_hardyBasis_repr
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (n : ℕ) :
    Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) n =
      hardyBasis.repr (analyticToeplitz ψ (hardyBasis 0)) n := by
  rw [hardyBasis_repr_eq_diskTaylorCoeff, Complex.diskTaylorCoeff_def, Complex.diskTaylorCoeff_def]
  congr 1
  refine Filter.EventuallyEq.iteratedDeriv_eq n
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦ ?_)
  rw [diskFunction_analyticToeplitz ψ (hardyBasis 0) (mem_ball_zero_iff.mp hz),
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

/-- Matrix entries of `analyticToeplitz ψ` in the standard Hardy basis `hardyBasis`. -/
theorem hardyBasis_repr_analyticToeplitz_hardyBasis
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (m k : ℕ) :
    hardyBasis.repr (analyticToeplitz ψ (hardyBasis m)) k =
      if m ≤ k then Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) (k - m) else 0 := by
  have hm : analyticToeplitz ψ (hardyBasis m) =
      (hardyShift ^ m) (analyticToeplitz ψ (hardyBasis 0)) := by
    induction m with
    | zero => simp
    | succ d ih =>
      rw [← hardyShift_hardyBasis d, ← ContinuousLinearMap.comp_apply,
        analyticToeplitz_comp_hardyShift, ContinuousLinearMap.comp_apply, ih, pow_succ',
        mul_apply_eq_comp]
  have hS0 : ∀ u : HardySpace, hardyBasis.repr (hardyShift u) 0 = 0 := fun u ↦ by
    rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left hardyShift,
      ← hardyBackwardShift_def, hardyBackwardShift_hardyBasis_zero, inner_zero_left]
  have hS_succ : ∀ (r : ℕ) (u : HardySpace),
      hardyBasis.repr (hardyShift u) (r + 1) = hardyBasis.repr u r := fun r u ↦ by
    rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left hardyShift,
      ← hardyBackwardShift_def, hardyBackwardShift_hardyBasis_succ,
      ← HilbertBasis.repr_apply_apply]
  have hshift_lt : ∀ d r : ℕ, r < d → ∀ u : HardySpace,
      hardyBasis.repr ((hardyShift ^ d) u) r = 0 := by
    intro d
    induction d with
    | zero => intro r hr; omega
    | succ d ih =>
      intro r hr u
      rw [pow_succ', mul_apply_eq_comp]
      rcases r with _ | r
      · exact hS0 _
      · rw [hS_succ]
        exact ih r (by omega) u
  have hshift_add : ∀ d r : ℕ, ∀ u : HardySpace,
      hardyBasis.repr ((hardyShift ^ d) u) (r + d) = hardyBasis.repr u r := by
    intro d
    induction d with
    | zero => intro r u; simp
    | succ d ih =>
      intro r u
      rw [pow_succ', mul_apply_eq_comp, show r + (d + 1) = (r + d) + 1 by ring, hS_succ]
      exact ih r u
  rw [hm]
  split_ifs with hmk
  · have hk : k = (k - m) + m := (Nat.sub_add_cancel hmk).symm
    conv_lhs => rw [hk]
    rw [hshift_add, diskTaylorCoeff_evalHInftyDisc_eq_hardyBasis_repr]
  · exact hshift_lt m k (not_le.mp hmk) _

/-- Absolute summability of the series defining the `m`-th coefficient of
`((analyticToeplitz ψ)†) f`. -/
theorem summable_norm_conj_diskTaylorCoeff_mul_hardyBasis_repr
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (f : HardySpace) (m : ℕ) :
    Summable fun n : ℕ ↦
      ‖starRingEnd ℂ (Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) n) *
        hardyBasis.repr f (m + n)‖ := by
  have h1 : Summable fun n : ℕ ↦ ‖hardyBasis.repr (analyticToeplitz ψ (hardyBasis 0)) n‖ ^ 2 :=
    summable_norm_sq_hardyBasis_repr _
  have h2 : Summable fun n : ℕ ↦ ‖hardyBasis.repr f (m + n)‖ ^ 2 :=
    (summable_norm_sq_hardyBasis_repr f).comp_injective fun _ _ h ↦ by omega
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((h1.add h2).mul_left (1 / 2))
  rw [norm_mul, Complex.norm_conj, diskTaylorCoeff_evalHInftyDisc_eq_hardyBasis_repr]
  nlinarith [sq_nonneg (‖hardyBasis.repr (analyticToeplitz ψ (hardyBasis 0)) n‖ -
    ‖hardyBasis.repr f (m + n)‖)]

/-- Exact Taylor/Fourier coefficient formula for the coanalytic Toeplitz operator
`((analyticToeplitz ψ)†) f` (`T_{\overline{\psi}} f`). -/
theorem hardyBasis_repr_adjoint_analyticToeplitz
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (f : HardySpace) (m : ℕ) :
    hardyBasis.repr (((analyticToeplitz ψ)†) f) m =
      ∑' n : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) n) *
        hardyBasis.repr f (m + n) := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  have hsum : HasSum (fun k : ℕ ↦
      starRingEnd ℂ (hardyBasis.repr (analyticToeplitz ψ (hardyBasis m)) k) *
        hardyBasis.repr f k) ⟪analyticToeplitz ψ (hardyBasis m), f⟫_ℂ := by
    refine (hardyBasis.hasSum_inner_mul_inner (analyticToeplitz ψ (hardyBasis m)) f).congr_fun
      fun k ↦ ?_
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_conj_symm, mul_comm]
  rw [← hsum.tsum_eq]
  let g : ℕ → ℂ := fun n ↦
    starRingEnd ℂ (Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) n) *
      hardyBasis.repr f (m + n)
  have hg_sum : Summable g :=
    (summable_norm_conj_diskTaylorCoeff_mul_hardyBasis_repr ψ f m).of_norm
  have hhas : HasSum (fun k : ℕ ↦
      starRingEnd ℂ (hardyBasis.repr (analyticToeplitz ψ (hardyBasis m)) k) *
        hardyBasis.repr f k) (∑' n : ℕ, g n) := by
    rw [← (add_left_injective m).hasSum_iff (f := fun k ↦
        starRingEnd ℂ (hardyBasis.repr (analyticToeplitz ψ (hardyBasis m)) k) *
          hardyBasis.repr f k) (fun k hk ↦ by
      have hlt : k < m := by
        by_contra hge
        push Not at hge
        exact hk ⟨k - m, Nat.sub_add_cancel hge⟩
      simp [hardyBasis_repr_analyticToeplitz_hardyBasis, hlt.not_ge])]
    exact hg_sum.hasSum.congr_fun fun n ↦ by
      simp only [Function.comp_apply, g, hardyBasis_repr_analyticToeplitz_hardyBasis,
        Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, add_comm n m]
  exact hhas.tsum_eq

/-! ### 3. Section 2 main results: Sarason and CGR -/

/-- **Sarason characterization of non-extreme $\mathcal{H}(b)$ spaces**
(`arXiv:2605.30114v3`, Theorem `\label{T:TbTa}`): for a Pythagorean pair `(a, b)` (paper $(b, a)$)
and $f \in H^2$, $f \in \mathcal{H}(b)$ if and only if there exists $g \in H^2$ such that
$T_{\overline{b}} f = T_{\overline{a}} g$. -/
theorem sarason_tb_ta_iff {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (f : HardySpace) :
    f ∈ (DeBrangesRovnyakSpace.toHardy b).range ↔
      ∃ g : HardySpace, ((analyticToeplitz b)†) f = ((analyticToeplitz a)†) g := by
  rw [LinearMap.mem_range]; simp only [ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨F, rfl⟩
    have hadd :=
      SarasonPairSpace.adjoint_analyticToeplitz_add_eq_zero ((sarasonPairEquiv hab).symm F)
    rw [← SarasonPairSpace.fstCLM_apply, fstCLM_sarasonPairEquiv_symm] at hadd
    refine ⟨-(((sarasonPairEquiv hab).symm F).1.snd), ?_⟩
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hadd
  · rintro ⟨g, hg⟩
    have hadd : ((analyticToeplitz b)†) f + ((analyticToeplitz a)†) (-g) = 0 := by
      rw [map_neg, hg, add_neg_cancel]
    let pS : SarasonPairSpace a b := ⟨WithLp.toLp 2 (f, -g), mem_sarasonPairSubmodule_iff.mpr hadd⟩
    refine ⟨sarasonPairEquiv hab pS, ?_⟩
    rw [toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply, WithLp.toLp_fst]

/-- Uniqueness of $g \in H^2$ and Sarason norm-squared identity
$\|f\|_{\mathcal{H}(b)}^2 = \|f\|_{H^2}^2 + \|g\|_{H^2}^2$ when
$T_{\overline{b}} f = T_{\overline{a}} g$. -/
theorem sarason_tb_ta_unique_norm_sq {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) {f g : HardySpace}
    (heq : ((analyticToeplitz b)†) f = ((analyticToeplitz a)†) g) :
    (∀ g' : HardySpace, ((analyticToeplitz b)†) f = ((analyticToeplitz a)†) g' → g' = g) ∧
      ∃! F : DeBrangesRovnyakSpace b,
        DeBrangesRovnyakSpace.toHardy b F = f ∧ ‖F‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  refine ⟨fun g' hg' ↦ hab.injective_adjoint_analyticToeplitz (hg'.symm.trans heq), ?_⟩
  have hadd : ((analyticToeplitz b)†) f + ((analyticToeplitz a)†) (-g) = 0 := by
    rw [map_neg, heq, add_neg_cancel]
  let pS : SarasonPairSpace a b := ⟨WithLp.toLp 2 (f, -g), mem_sarasonPairSubmodule_iff.mpr hadd⟩
  let F : DeBrangesRovnyakSpace b := sarasonPairEquiv hab pS
  refine ⟨F, ⟨?_, ?_⟩, fun F' hF' ↦ DeBrangesRovnyakSpace.injective_toHardy b (hF'.1.trans ?_)⟩
  · rw [toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply, WithLp.toLp_fst]
  · change ‖sarasonPairEquiv hab pS‖ ^ 2 = _
    rw [(sarasonPairEquiv hab).norm_map, SarasonPairSpace.norm_sq_eq]
    simp [pS, norm_neg]
  · rw [toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply, WithLp.toLp_fst]

/-- Parseval norm-squared formula for the coanalytic Toeplitz operator
`((analyticToeplitz ψ)†) f`. -/
theorem norm_sq_adjoint_analyticToeplitz_eq (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (f : HardySpace) :
    ‖((analyticToeplitz ψ)†) f‖ ^ 2 =
      ∑' m : ℕ, ‖∑' n : ℕ,
        starRingEnd ℂ (Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) n) *
          hardyBasis.repr f (m + n)‖ ^ 2 := by
  rw [norm_sq_eq_tsum_hardyBasis_repr]
  exact tsum_congr fun m ↦ by rw [hardyBasis_repr_adjoint_analyticToeplitz]

private lemma exists_bound_diskTaylorCoeff_of_closedBall {f : ℂ → ℂ} {U : Set ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : closedBall (0 : ℂ) r ⊆ U) (hf : DifferentiableOn ℂ f U) :
    ∃ M ≥ (0 : ℝ), ∀ n : ℕ, ‖Complex.diskTaylorCoeff f n‖ ≤ M * r⁻¹ ^ n := by
  have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) r) :=
    ⟨hf.mono (ball_subset_closedBall.trans hsub),
      (hf.mono (closure_ball_subset_closedBall.trans hsub)).continuousOn⟩
  obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hf.mono hsub).continuousOn
  refine ⟨max M' 0, le_max_right _ _, fun n ↦ ?_⟩
  have hderiv : ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * max M' 0 / r ^ n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff
      fun z hz ↦ (hM' z (sphere_subset_closedBall hz)).trans (le_max_left _ _)
  rw [Complex.diskTaylorCoeff_def, norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
      ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * max M' 0 / r ^ n) := by gcongr
    _ = max M' 0 * r⁻¹ ^ n := by
      rw [div_eq_mul_inv, inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul]

private lemma exists_exponential_decay_diskTaylorCoeff_of_closedBall
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hclosure : closedBall (0 : ℂ) 1 ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    ∃ r₁ > (1 : ℝ), ∃ M₁ ≥ (0 : ℝ),
      ∀ n : ℕ, ‖Complex.diskTaylorCoeff f n‖ ≤ M₁ * r₁⁻¹ ^ n := by
  obtain ⟨ε, hε, hball⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    hU hclosure
  refine ⟨1 + ε / 2, by linarith, ?_⟩
  have hsub : closedBall (0 : ℂ) (1 + ε / 2) ⊆ U := by
    refine Subset.trans (fun z hz ↦ ?_) hball
    rw [mem_closedBall_zero_iff] at hz
    by_cases hz1 : ‖z‖ ≤ 1
    · exact Metric.mem_thickening_iff.mpr
        ⟨z, mem_closedBall_zero_iff.mpr hz1, by simpa using hε⟩
    · push Not at hz1
      have hz0 : 0 < ‖z‖ := by linarith
      refine Metric.mem_thickening_iff.mpr ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (inv_nonneg.mpr hz0.le), inv_mul_cancel₀ hz0.ne']
      · calc
          dist z (((‖z‖⁻¹ : ℝ) : ℂ) * z)
            = ‖((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z‖ := by
              rw [dist_eq_norm, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
          _ = |1 - ‖z‖⁻¹| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ = (1 - ‖z‖⁻¹) * ‖z‖ := by
              rw [abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hz1.le))]
          _ = ‖z‖ - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hz0.ne']
          _ ≤ (1 + ε / 2) - 1 := by linarith
          _ = ε / 2 := by ring
          _ < ε := by linarith
  exact exists_bound_diskTaylorCoeff_of_closedBall (by linarith) hsub hf

private lemma diskTaylorCoeff_congr_ball {g h : ℂ → ℂ}
    (hgh : ∀ z ∈ ball (0 : ℂ) 1, g z = h z) (n : ℕ) :
    Complex.diskTaylorCoeff g n = Complex.diskTaylorCoeff h n := by
  simp only [Complex.diskTaylorCoeff_def]
  congr 1
  exact Filter.EventuallyEq.iteratedDeriv_eq n
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hgh)

private def sigmaAntidiagonalEquivProd : (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv p := by
    rcases p with ⟨j, ⟨k, hk⟩⟩
    have hj : k + (j - k) = j := add_tsub_cancel_of_le (Nat.lt_succ_iff.mp hk)
    refine Sigma.ext hj ?_
    dsimp
    rw [Fin.heq_ext_iff (congrArg (· + 1) hj)]
  right_inv q := by
    ext <;> dsimp
    exact Nat.add_sub_cancel_left q.1 q.2

/-- **Chevrot–Guillot–Ransford formula** (`arXiv:2605.30114v3`, Theorem `\label{T:CGR}`):
if $(b, a)$ is a Pythagorean pair, $\phi = b / a$, and $f$ is holomorphic on an open neighborhood
of $\overline{\mathbb{D}}$, then $f \in \mathcal{H}(b)$, every shifted convolution series
$\sum_{n \ge 0} \overline{\hat{\phi}(n)}\hat{f}(m+n)$ converges, and
$$\|f\|_{\mathcal{H}(b)}^2 = \sum_{m \ge 0} |\hat{f}(m)|^2
  + \sum_{m \ge 0} \Bigl|\sum_{n \ge 0} \overline{\hat{\phi}(n)}\hat{f}(m+n)\Bigr|^2.$$ -/
theorem cgr_formula_of_differentiableOn_closedBall
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) {U : Set ℂ} (hU : IsOpen U)
    (hclosure : closedBall (0 : ℂ) 1 ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (∀ m : ℕ, Summable fun n : ℕ ↦
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        Complex.diskTaylorCoeff f (m + n)) ∧
    Summable (fun m : ℕ ↦ ‖∑' n : ℕ,
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        Complex.diskTaylorCoeff f (m + n)‖ ^ 2) ∧
    ∃ F : DeBrangesRovnyakSpace b,
      (∀ z ∈ ball (0 : ℂ) 1, F.diskFunction z = f z) ∧
      ‖F‖ ^ 2 = (∑' m : ℕ, ‖Complex.diskTaylorCoeff f m‖ ^ 2) +
        ∑' m : ℕ, ‖∑' n : ℕ,
          starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
            Complex.diskTaylorCoeff f (m + n)‖ ^ 2 := by
  obtain ⟨r₁, hr₁, M₁, hM₁, hf_bd⟩ :=
    exists_exponential_decay_diskTaylorCoeff_of_closedBall hU hclosure hf
  let r₀ : ℝ := (r₁⁻¹ + 1) / 2
  have hr₀_pos : 0 < r₀ := by
    have : 0 < r₁⁻¹ := inv_pos.mpr (by linarith)
    dsimp [r₀]; linarith
  have hr₁_lt_r₀ : r₁⁻¹ < r₀ := by
    have : r₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₁
    dsimp [r₀]; linarith
  have hr₀_lt_one : r₀ < 1 := by
    have : r₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₁
    dsimp [r₀]; linarith
  have hsub₀ : closedBall (0 : ℂ) r₀ ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr₀_lt_one
  obtain ⟨M₀, hM₀, hφ_bd⟩ :=
    exists_bound_diskTaylorCoeff_of_closedBall hr₀_pos hsub₀ (differentiableOn_smirnovQuot hab)
  let q : ℝ := r₀⁻¹ * r₁⁻¹
  have hq0 : 0 ≤ q := mul_nonneg (inv_nonneg.mpr hr₀_pos.le) (inv_nonneg.mpr (by linarith))
  have hq1 : q < 1 := by
    have : r₀⁻¹ < r₁ := by
      rw [inv_lt_comm₀ hr₀_pos (by linarith)]
      exact hr₁_lt_r₀
    dsimp [q]
    calc
      r₀⁻¹ * r₁⁻¹ < r₁ * r₁⁻¹ := mul_lt_mul_of_pos_right this (inv_pos.mpr (by linarith))
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hq_sum : Summable fun n : ℕ ↦ q ^ n := summable_geometric_of_lt_one hq0 hq1
  have hr₁_inv0 : 0 ≤ r₁⁻¹ := inv_nonneg.mpr (by linarith)
  have hr₁_inv1 : r₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₁
  have hr₁_inv_sq1 : r₁⁻¹ ^ 2 < 1 := (sq_lt_one_iff₀ hr₁_inv0).mpr hr₁_inv1
  have hr₁_sum : Summable fun m : ℕ ↦ r₁⁻¹ ^ m := summable_geometric_of_lt_one hr₁_inv0 hr₁_inv1
  let s : ℕ → ℕ → ℂ := fun m n ↦
    starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
      Complex.diskTaylorCoeff f (m + n)
  have hs_norm : ∀ m n : ℕ, ‖s m n‖ ≤ (M₀ * M₁ * r₁⁻¹ ^ m) * q ^ n := fun m n ↦ by
    dsimp [s, q]
    rw [norm_mul, Complex.norm_conj]
    have h1 := hφ_bd n
    have h2 := hf_bd (m + n)
    calc
      ‖Complex.diskTaylorCoeff (smirnovQuot a b) n‖ * ‖Complex.diskTaylorCoeff f (m + n)‖
        ≤ (M₀ * r₀⁻¹ ^ n) * (M₁ * r₁⁻¹ ^ (m + n)) := mul_le_mul h1 h2 (norm_nonneg _)
          (mul_nonneg hM₀ (pow_nonneg (inv_nonneg.mpr hr₀_pos.le) n))
      _ = (M₀ * M₁ * r₁⁻¹ ^ m) * (r₀⁻¹ ^ n * r₁⁻¹ ^ n) := by rw [pow_add]; ring
      _ = (M₀ * M₁ * r₁⁻¹ ^ m) * (r₀⁻¹ * r₁⁻¹) ^ n := by rw [← mul_pow]
  have hs_sum : ∀ m : ℕ, Summable (s m) := fun m ↦
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hs_norm m)
      (hq_sum.mul_left (M₀ * M₁ * r₁⁻¹ ^ m))).of_norm
  let c : ℕ → ℂ := fun m ↦ ∑' n : ℕ, s m n
  let C₀ : ℝ := M₀ * M₁ * (∑' n : ℕ, q ^ n)
  have hc_bd : ∀ m : ℕ, ‖c m‖ ≤ C₀ * r₁⁻¹ ^ m := fun m ↦ by
    calc
      ‖∑' n : ℕ, s m n‖ ≤ ∑' n : ℕ, ‖s m n‖ := norm_tsum_le_tsum_norm
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hs_norm m)
          (hq_sum.mul_left (M₀ * M₁ * r₁⁻¹ ^ m)))
      _ ≤ ∑' n : ℕ, (M₀ * M₁ * r₁⁻¹ ^ m) * q ^ n :=
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hs_norm m)
          (hq_sum.mul_left (M₀ * M₁ * r₁⁻¹ ^ m))).tsum_le_tsum (hs_norm m)
          (hq_sum.mul_left _)
      _ = (M₀ * M₁ * r₁⁻¹ ^ m) * ∑' n : ℕ, q ^ n := tsum_mul_left
      _ = C₀ * r₁⁻¹ ^ m := by dsimp [C₀]; ring
  have hc_sq_sum : Summable fun m : ℕ ↦ ‖c m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg _) hr₁_inv_sq1).mul_left (C₀ ^ 2))
    calc
      ‖c m‖ ^ 2 ≤ (C₀ * r₁⁻¹ ^ m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc_bd m) 2
      _ = C₀ ^ 2 * (r₁⁻¹ ^ 2) ^ m := by rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  have hf_sq_sum : Summable fun m : ℕ ↦ ‖Complex.diskTaylorCoeff f m‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (sq_nonneg _) hr₁_inv_sq1).mul_left (M₁ ^ 2))
    calc
      ‖Complex.diskTaylorCoeff f m‖ ^ 2 ≤ (M₁ * r₁⁻¹ ^ m) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hf_bd m) 2
      _ = M₁ ^ 2 * (r₁⁻¹ ^ 2) ^ m := by rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
  have hf_ball : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    hf.mono (ball_subset_closedBall.trans hclosure)
  obtain ⟨F₀, hF₀_disk, hF₀_coeff, hF₀_norm⟩ :=
    exists_hardySpace_of_differentiableOn_summable hf_ball hf_sq_sum
  let G : HardySpace := hardySpaceOfSummable hc_sq_sum
  have htb_ta : ((analyticToeplitz b)†) F₀ = ((analyticToeplitz a)†) G := by
    refine hardyBasis.repr.injective ?_
    ext m
    rw [hardyBasis_repr_adjoint_analyticToeplitz, hardyBasis_repr_adjoint_analyticToeplitz]
    dsimp only [G]
    simp only [hF₀_coeff, hardyBasis_repr_hardySpaceOfSummable]
    let term : ℕ × ℕ → ℂ := fun p ↦
      starRingEnd ℂ (Complex.diskTaylorCoeff (Complex.evalHInftyDisc a) p.1) *
        s (m + p.1) p.2
    have hterm_norm : ∀ p : ℕ × ℕ,
        ‖term p‖ ≤ (‖a‖ * M₀ * M₁ * r₁⁻¹ ^ m) * (r₁⁻¹ ^ p.1 * q ^ p.2) := fun ⟨k, n⟩ ↦ by
      dsimp [term]
      rw [norm_mul, Complex.norm_conj, diskTaylorCoeff_evalHInftyDisc_eq_hardyBasis_repr]
      have ha_k : ‖hardyBasis.repr (analyticToeplitz a (hardyBasis 0)) k‖ ≤ ‖a‖ := by
        calc
          ‖hardyBasis.repr (analyticToeplitz a (hardyBasis 0)) k‖
            ≤ ‖analyticToeplitz a (hardyBasis 0)‖ := by
              simpa only [hardyBasis_repr] using
                HardySpace.norm_fourierCoeff_le (analyticToeplitz a (hardyBasis 0)) k
          _ ≤ ‖analyticToeplitz a‖ * ‖hardyBasis 0‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖a‖ := by rw [norm_analyticToeplitz, hardyBasis.orthonormal.norm_eq_one 0, mul_one]
      have hs_kn := hs_norm (m + k) n
      calc
        ‖hardyBasis.repr (analyticToeplitz a (hardyBasis 0)) k‖ * ‖s (m + k) n‖
          ≤ ‖a‖ * ((M₀ * M₁ * r₁⁻¹ ^ (m + k)) * q ^ n) :=
            mul_le_mul ha_k hs_kn (norm_nonneg _) (norm_nonneg a)
        _ = (‖a‖ * M₀ * M₁ * r₁⁻¹ ^ m) * (r₁⁻¹ ^ k * q ^ n) := by rw [pow_add]; ring
    have hprod_sum : Summable term := by
      have hgeoms : Summable fun p : ℕ × ℕ ↦ r₁⁻¹ ^ p.1 * q ^ p.2 :=
        summable_mul_of_summable_norm
          (hr₁_sum.congr fun k ↦ by rw [Real.norm_of_nonneg (pow_nonneg hr₁_inv0 k)])
          (hq_sum.congr fun n ↦ by rw [Real.norm_of_nonneg (pow_nonneg hq0 n)])
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm
        (hgeoms.mul_left _)).of_norm
    have h_rhs :
        (∑' k : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (Complex.evalHInftyDisc a) k) *
          c (m + k)) = ∑' p : ℕ × ℕ, term p := by
      rw [hprod_sum.tsum_prod]
      refine tsum_congr fun k ↦ ?_
      dsimp [c, term]
      rw [← tsum_mul_left]
    have h_reidx :
        (∑' p : ℕ × ℕ, term p) =
          ∑' j : ℕ, ∑' k : Fin (j + 1), term (k.1, j - k.1) := by
      rw [← sigmaAntidiagonalEquivProd.tsum_eq]
      exact Summable.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)
        (sigmaAntidiagonalEquivProd.summable_iff.mpr hprod_sum)
    have h_cauchy :
        (∑' j : ℕ, ∑' k : Fin (j + 1), term (k.1, j - k.1)) =
          ∑' j : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (Complex.evalHInftyDisc b) j) *
            Complex.diskTaylorCoeff f (m + j) := by
      refine tsum_congr fun j ↦ ?_
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦ term (k, j - k))]
      have hb_eq : Complex.diskTaylorCoeff (Complex.evalHInftyDisc b) j =
          ∑ k ∈ Finset.range (j + 1),
            Complex.diskTaylorCoeff (Complex.evalHInftyDisc a) k *
              Complex.diskTaylorCoeff (smirnovQuot a b) (j - k) := by
        have hmul_ball : ∀ z ∈ ball (0 : ℂ) 1,
            Complex.evalHInftyDisc b z =
              Complex.evalHInftyDisc a z * smirnovQuot a b z := fun z hz ↦ by
          rw [smirnovQuot_apply, mul_div_cancel₀ _ (hab.evalHInftyDisc_ne_zero z hz)]
        rw [diskTaylorCoeff_congr_ball hmul_ball j]
        exact diskTaylorCoeff_mul_of_differentiableOn
          (Complex.differentiableOn_evalHInftyDisc a) (differentiableOn_smirnovQuot hab) j
      rw [hb_eq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmk : m + k + (j - k) = m + j := by omega
      dsimp [term, s]
      rw [map_mul, hmk, mul_assoc]
    exact (h_rhs.trans (h_reidx.trans h_cauchy)).symm
  obtain ⟨_, F, ⟨hF_hardy, hF_norm⟩, _⟩ := sarason_tb_ta_unique_norm_sq hab htb_ta
  refine ⟨hs_sum, hc_sq_sum, F, fun z hz ↦ ?_, ?_⟩
  · rw [DeBrangesRovnyakSpace.diskFunction_def, hF_hardy, hF₀_disk z hz]
  · rw [hF_norm, hF₀_norm, norm_sq_hardySpaceOfSummable hc_sq_sum]

end Papers.arxiv_2605_30114

end
