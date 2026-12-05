module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2603_07088.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Nonlinear Programming Formulation and KKT First-Order Conditions

This module formalizes the nonlinear programming reformulation `(NLP)` from Section 2 of the paper
and derives the Karush–Kuhn–Tucker first-order necessary optimality conditions (`thm:KKTNec`,
`eq:summationth12`) via the Mangasarian–Fromovitz Constraint Qualification (`HasMFCQ`).

## Main declarations

- `Papers.arxiv_2603_07088.nlpObj`: the logarithmic objective
  $f(\mathbf{z}) = \sum_{j < k} \log(|z_k - z_j|^2)$
- `Papers.arxiv_2603_07088.nlpObj_eq_log_discProd`: $f(\mathbf{z}) = \log \Delta(\mathbf{z})$
  when the points are pairwise distinct
- `Papers.arxiv_2603_07088.nlpProgram`: the minimization problem
  $\min \{-f(\mathbf{w}) : 4 - |w_k - w_j|^2 \ge 0 \text{ for } j < k\}$
- `Papers.arxiv_2603_07088.isFeasible_nlpProgram_iff`: equivalence between `(nlpProgram n)`
  feasibility and `IsDiamTwoFeasible`
- `Papers.arxiv_2603_07088.hasMFCQ_nlpProgram`: MFCQ holds everywhere via the radial inward
  direction $d_k = -\frac{1}{2} z_k$
- `Papers.arxiv_2603_07088.injective_of_isLocalMaxOn_discProd` and
  `Papers.arxiv_2603_07088.isLocalMaxOn_nlpObj_of_isLocalMaxOn_discProd`: local maximizers of
  $\Delta$ are injective and locally maximize `nlpObj`
- `Papers.arxiv_2603_07088.exists_kkt_multipliers_of_isLocalMaxOn_nlpObj`,
  `Papers.arxiv_2603_07088.exists_kkt_multipliers_of_isLocalMaxOn_discProd`, and
  `Papers.arxiv_2603_07088.exists_kkt_multipliers_of_isMaximizer`: Theorem `\ref{thm:KKTNec}`
  and stationarity equation `\eqref{eq:summationth12}`

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 2: `nlpObj`, `nlpProgram`, `isFeasible_nlpProgram_iff`
  - Section 2: `hasMFCQ_nlpProgram`,
    `exists_kkt_multipliers_of_isLocalMaxOn_nlpObj`,
    `exists_kkt_multipliers_of_isLocalMaxOn_discProd`, `exists_kkt_multipliers_of_isMaximizer`

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Nonlinear Program Objective and Feasibility Equivalence -/

/-- The logarithmic objective $f(\mathbf{z}) = \sum_{j < k} \log(|z_k - z_j|^2)$ of `(NLP)`. -/
noncomputable def nlpObj {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    Real.log (‖z p.2 - z p.1‖ ^ 2)

/-- Definitional unfolding of `nlpObj`. -/
theorem nlpObj_def {n : ℕ} (z : Fin n → ℂ) :
    nlpObj z = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      Real.log (‖z p.2 - z p.1‖ ^ 2) := by
  rfl

/-- For pairwise distinct points, `nlpObj z = Real.log (discProd z)`. -/
theorem nlpObj_eq_log_discProd {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    nlpObj z = Real.log (discProd z) := by
  rw [nlpObj_def, discProd_eq_prod_lt_sq, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [norm_sub_rev]
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hne : z p.1 - z p.2 ≠ 0 := sub_ne_zero.mpr (hz.ne hp.2.ne)
    positivity

/-- The minimization formulation of `(NLP)` over `Fin n → ℂ` with no equality constraints and
inequality constraints $4 - |w_k - w_j|^2 \ge 0$ for $j < k$. -/
noncomputable def nlpProgram (n : ℕ) :
    Optimization.NonlinearProgram (Fin n → ℂ) Empty {p : Fin n × Fin n // p.1 < p.2} where
  obj := fun w ↦ -nlpObj w
  eqCon := Empty.elim
  ineqCon := fun p w ↦ 4 - ‖w p.1.2 - w p.1.1‖ ^ 2

/-- Definitional unfolding of `nlpProgram`. -/
theorem nlpProgram_def (n : ℕ) :
    nlpProgram n =
      { obj := fun w ↦ -nlpObj w
        eqCon := Empty.elim
        ineqCon := fun p w ↦ 4 - ‖w p.1.2 - w p.1.1‖ ^ 2 } := by
  rfl

@[simp] theorem nlpProgram_obj (n : ℕ) (w : Fin n → ℂ) :
    (nlpProgram n).obj w = -nlpObj w := by
  rfl

theorem nlpProgram_eqCon (n : ℕ) (i : Empty) :
    (nlpProgram n).eqCon i = Empty.elim i := by
  rfl

@[simp] theorem nlpProgram_ineqCon (n : ℕ) (p : {p : Fin n × Fin n // p.1 < p.2})
    (w : Fin n → ℂ) :
    (nlpProgram n).ineqCon p w = 4 - ‖w p.1.2 - w p.1.1‖ ^ 2 := by
  rfl

/-- Feasibility in `(nlpProgram n)` is equivalent to `IsDiamTwoFeasible`. -/
theorem isFeasible_nlpProgram_iff {n : ℕ} {w : Fin n → ℂ} :
    (nlpProgram n).IsFeasible w ↔ IsDiamTwoFeasible w := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isDiamTwoFeasible_iff]
  constructor
  · rintro ⟨_, hineq⟩ i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h4 := hineq ⟨(i, j), hij⟩
      rw [nlpProgram_ineqCon] at h4
      have hsq : ‖w i - w j‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [norm_sub_rev]; linarith
      exact le_of_sq_le_sq hsq (by positivity)
    · simp
    · have h4 := hineq ⟨(j, i), hji⟩
      rw [nlpProgram_ineqCon] at h4
      have hsq : ‖w i - w j‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
      exact le_of_sq_le_sq hsq (by positivity)
  · intro hw
    refine ⟨fun i ↦ Empty.elim i, fun p ↦ ?_⟩
    rw [nlpProgram_ineqCon]
    have hle : ‖w p.1.2 - w p.1.1‖ ≤ 2 := hw p.1.2 p.1.1
    have hsq : ‖w p.1.2 - w p.1.1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (w p.1.2 - w p.1.1)]
    linarith

/-- The feasible set of `nlpProgram n` coincides with `{w | IsDiamTwoFeasible w}`. -/
theorem feasibleSet_nlpProgram (n : ℕ) :
    (nlpProgram n).feasibleSet = {w : Fin n → ℂ | IsDiamTwoFeasible w} := by
  ext w
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, Set.mem_ofPred_eq,
    isFeasible_nlpProgram_iff]

/-- Active constraint pairs in `nlpProgram n` match `nlpActiveSet`. -/
theorem mem_activeSet_nlpProgram_iff {n : ℕ} {z : Fin n → ℂ}
    {p : {p : Fin n × Fin n // p.1 < p.2}} :
    p ∈ (nlpProgram n).activeSet z ↔ p.1 ∈ nlpActiveSet z := by
  rw [Optimization.NonlinearProgram.mem_activeSet_iff, nlpProgram_ineqCon, mem_nlpActiveSet_iff]
  exact ⟨fun h ↦ ⟨p.2, by linarith⟩, fun h ↦ by linarith [h.2]⟩

/-! ### 2. Smoothness, Fréchet Derivatives, and MFCQ -/

private noncomputable def sqDistDiffRe {n : ℕ} (a b : Fin n) : StrongDual ℝ (Fin n → ℂ) :=
  Complex.reCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) b -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) a)

private noncomputable def sqDistDiffIm {n : ℕ} (a b : Fin n) : StrongDual ℝ (Fin n → ℂ) :=
  Complex.imCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) b -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) a)

@[simp] private lemma sqDistDiffRe_apply {n : ℕ} (a b : Fin n) (w : Fin n → ℂ) :
    sqDistDiffRe a b w = (w b - w a).re := by
  simp [sqDistDiffRe]

@[simp] private lemma sqDistDiffIm_apply {n : ℕ} (a b : Fin n) (w : Fin n → ℂ) :
    sqDistDiffIm a b w = (w b - w a).im := by
  simp [sqDistDiffIm]

private lemma norm_sq_eq_diffRe_sq_add_diffIm_sq {n : ℕ} (a b : Fin n) (w : Fin n → ℂ) :
    ‖w b - w a‖ ^ 2 = (sqDistDiffRe a b w) ^ 2 + (sqDistDiffIm a b w) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sqDistDiffRe_apply, sqDistDiffIm_apply]
  ring

private lemma contDiffAt_sqDist {n : ℕ} (a b : Fin n) (z : Fin n → ℂ) :
    ContDiffAt ℝ 1 (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2) z := by
  have heq : (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2) =
      fun w ↦ (sqDistDiffRe a b w) ^ 2 + (sqDistDiffIm a b w) ^ 2 :=
    funext (norm_sq_eq_diffRe_sq_add_diffIm_sq a b)
  rw [heq]
  exact ((sqDistDiffRe a b).contDiff.contDiffAt.pow 2).add
    ((sqDistDiffIm a b).contDiff.contDiffAt.pow 2)

private lemma hasFDerivAt_sqDist {n : ℕ} (a b : Fin n) (z : Fin n → ℂ) :
    HasFDerivAt (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2)
      ((2 * (z b - z a).re) • sqDistDiffRe a b + (2 * (z b - z a).im) • sqDistDiffIm a b) z := by
  have heq : (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2) =
      fun w ↦ (sqDistDiffRe a b w) ^ 2 + (sqDistDiffIm a b w) ^ 2 :=
    funext (norm_sq_eq_diffRe_sq_add_diffIm_sq a b)
  rw [heq]
  have hre := ((sqDistDiffRe a b).hasFDerivAt (x := z)).pow 2
  have him := ((sqDistDiffIm a b).hasFDerivAt (x := z)).pow 2
  simpa using hre.fun_add him

private lemma fderiv_sqDist_apply {n : ℕ} (a b : Fin n) (z h : Fin n → ℂ) :
    fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2) z h =
      2 * ((z b - z a).re * (h b - h a).re + (z b - z a).im * (h b - h a).im) := by
  rw [(hasFDerivAt_sqDist a b z).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, sqDistDiffRe_apply, sqDistDiffIm_apply]
  ring

private lemma contDiffAt_nlpProgram_ineqCon {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 < p.2}) (z : Fin n → ℂ) :
    ContDiffAt ℝ 1 ((nlpProgram n).ineqCon p) z := by
  have heq : (nlpProgram n).ineqCon p = fun w ↦ 4 - ‖w p.1.2 - w p.1.1‖ ^ 2 :=
    funext (nlpProgram_ineqCon n p)
  rw [heq]
  exact contDiffAt_const.sub (contDiffAt_sqDist p.1.1 p.1.2 z)

private lemma fderiv_nlpProgram_ineqCon_apply {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 < p.2}) (z h : Fin n → ℂ) :
    fderiv ℝ ((nlpProgram n).ineqCon p) z h =
      -(2 * ((z p.1.2 - z p.1.1).re * (h p.1.2 - h p.1.1).re +
        (z p.1.2 - z p.1.1).im * (h p.1.2 - h p.1.1).im)) := by
  have heq : (nlpProgram n).ineqCon p = fun w ↦ 4 - ‖w p.1.2 - w p.1.1‖ ^ 2 :=
    funext (nlpProgram_ineqCon n p)
  rw [heq]
  have hd : HasFDerivAt (fun w : Fin n → ℂ ↦ 4 - ‖w p.1.2 - w p.1.1‖ ^ 2)
      (-((2 * (z p.1.2 - z p.1.1).re) • sqDistDiffRe p.1.1 p.1.2 +
        (2 * (z p.1.2 - z p.1.1).im) • sqDistDiffIm p.1.1 p.1.2)) z := by
    simpa using (hasFDerivAt_const (4 : ℝ) z).fun_sub (hasFDerivAt_sqDist p.1.1 p.1.2 z)
  rw [hd.fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, sqDistDiffRe_apply,
    sqDistDiffIm_apply]
  ring

/-- The Mangasarian–Fromovitz constraint qualification holds at every configuration `z` using the
inward scaling direction $d_k = -\frac{1}{2} z_k$. -/
theorem hasMFCQ_nlpProgram {n : ℕ} (z : Fin n → ℂ) : (nlpProgram n).HasMFCQ z := by
  rw [Optimization.NonlinearProgram.hasMFCQ_iff]
  refine ⟨linearIndependent_empty_type, fun k ↦ (-1 / 2 : ℝ) • z k, fun i ↦ Empty.elim i,
    fun p hp ↦ ?_⟩
  rw [Optimization.NonlinearProgram.mem_activeSet_iff, nlpProgram_ineqCon] at hp
  have hsq : ‖z p.1.2 - z p.1.1‖ ^ 2 = 4 := by linarith
  rw [fderiv_nlpProgram_ineqCon_apply]
  have hsub : ((-1 / 2 : ℝ) • z p.1.2 - (-1 / 2 : ℝ) • z p.1.1 : ℂ) =
      (-1 / 2 : ℝ) • (z p.1.2 - z p.1.1) := by
    rw [smul_sub]
  rw [hsub, Complex.real_smul]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hre_cast : (((-1 : ℂ) / 2) * (z p.1.2 - z p.1.1)).re =
      (-1 / 2 : ℝ) * (z p.1.2 - z p.1.1).re := by
    simp
  have him_cast : (((-1 : ℂ) / 2) * (z p.1.2 - z p.1.1)).im =
      (-1 / 2 : ℝ) * (z p.1.2 - z p.1.1).im := by
    simp
  rw [hre_cast, him_cast]
  have hnorm : (z p.1.2 - z p.1.1).re ^ 2 + (z p.1.2 - z p.1.1).im ^ 2 = 4 := by
    calc (z p.1.2 - z p.1.1).re ^ 2 + (z p.1.2 - z p.1.1).im ^ 2
        = Complex.normSq (z p.1.2 - z p.1.1) := by rw [Complex.normSq_apply]; ring
      _ = ‖z p.1.2 - z p.1.1‖ ^ 2 := (Complex.sq_norm _).symm
      _ = 4 := hsq
  linarith

/-! ### 3. Injectivity of Local Maximizers of `discProd` -/

/-- Any feasible local maximizer of `discProd` has pairwise distinct points. -/
theorem injective_of_isLocalMaxOn_discProd {n : ℕ} {z : Fin n → ℂ}
    (hz : IsDiamTwoFeasible z) (hmax : IsLocalMaxOn discProd {w | IsDiamTwoFeasible w} z) :
    Function.Injective z := by
  by_contra hinj
  have hdisc0 : discProd z = 0 := by
    have hle : discProd z ≤ 0 := by
      by_contra hlt
      exact hinj ((discProd_pos_iff_injective z).mp (not_le.mp hlt))
    exact le_antisymm hle (discProd_nonneg z)
  let w : ℝ → Fin n → ℂ := fun t k ↦ ((1 - t : ℝ) : ℂ) * z k + (t : ℂ) * rootsOfUnity n k
  have htend : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.2 fun k ↦ ?_)
    have hcont : Continuous (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * z k + (t : ℂ) * rootsOfUnity n k) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
        |>.add (Complex.continuous_ofReal.mul continuous_const)
    simpa [w] using hcont.tendsto 0
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ {u : Fin n → ℂ | IsDiamTwoFeasible u} := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds one_pos)
    filter_upwards [hIoo] with t ht
    rw [isDiamTwoFeasible_iff]
    intro a b
    have hdiff : w t a - w t b =
        ((1 - t : ℝ) : ℂ) * (z a - z b) + (t : ℂ) * (rootsOfUnity n a - rootsOfUnity n b) := by
      simp only [w]; ring
    rw [hdiff]
    have hza : ‖z a - z b‖ ≤ 2 := (isDiamTwoFeasible_iff z).mp hz a b
    have hua : ‖rootsOfUnity n a - rootsOfUnity n b‖ ≤ 2 :=
      (isDiamTwoFeasible_iff _).mp (isDiamTwoFeasible_rootsOfUnity n) a b
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖((1 - t : ℝ) : ℂ) * (z a - z b) +
          (t : ℂ) * (rootsOfUnity n a - rootsOfUnity n b)‖
        ≤ ‖((1 - t : ℝ) : ℂ) * (z a - z b)‖ +
          ‖(t : ℂ) * (rootsOfUnity n a - rootsOfUnity n b)‖ := norm_add_le _ _
      _ = (1 - t) * ‖z a - z b‖ + t * ‖rootsOfUnity n a - rootsOfUnity n b‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * 2 + t * 2 := by nlinarith
      _ = 2 := by ring
  have hinj_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (w t) := by
    have hpair : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Fin n × Fin n, p.1 ≠ p.2 → w t p.1 ≠ w t p.2 := by
      refine Filter.eventually_all.2 fun ⟨a, b⟩ ↦ ?_
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ h ↦ absurd hab h
      · by_cases hzab : z a = z b
        · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t) _
          intro heq
          have hsub : w t a - w t b = (t : ℂ) * (rootsOfUnity n a - rootsOfUnity n b) := by
            simp only [w, hzab]; ring
          have hzero : (t : ℂ) * (rootsOfUnity n a - rootsOfUnity n b) = 0 := by
            rw [← hsub, heq, sub_self]
          rcases mul_eq_zero.mp hzero with ht0 | hu0
          · exact ht.ne' (Complex.ofReal_eq_zero.mp ht0)
          · exact hab (rootsOfUnity_injective n (sub_eq_zero.mp hu0))
        · have hcont : Continuous (fun t : ℝ ↦ w t a - w t b) := by
            refine ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
              continuous_const |>.add (Complex.continuous_ofReal.mul continuous_const)).sub ?_
            exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
              continuous_const |>.add (Complex.continuous_ofReal.mul continuous_const)
          have hne0 : (fun t : ℝ ↦ w t a - w t b) 0 ≠ 0 := by
            simpa [w, sub_ne_zero] using hzab
          have hev0 := hcont.continuousAt.eventually_ne hne0
          filter_upwards [nhdsWithin_le_nhds hev0] with t ht _ heq
          exact ht (sub_eq_zero.mpr heq)
    filter_upwards [hpair] with t ht a b heq
    by_contra hne
    exact ht (a, b) hne heq
  have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), discProd (w t) ≤ discProd z :=
    (tendsto_nhdsWithin_iff.2 ⟨htend, hfeas⟩).eventually hmax
  obtain ⟨t, ht_inj, ht_le⟩ := (hinj_ev.and hle_ev).exists
  have ht_pos : 0 < discProd (w t) := (discProd_pos_iff_injective (w t)).mpr ht_inj
  linarith

/-- Any feasible local maximizer of `discProd` is also a feasible local maximizer of `nlpObj`. -/
theorem isLocalMaxOn_nlpObj_of_isLocalMaxOn_discProd {n : ℕ} {z : Fin n → ℂ}
    (hz : IsDiamTwoFeasible z) (hmax : IsLocalMaxOn discProd {w | IsDiamTwoFeasible w} z) :
    IsLocalMaxOn nlpObj {w | IsDiamTwoFeasible w} z := by
  have hinj : Function.Injective z := injective_of_isLocalMaxOn_discProd hz hmax
  have hz_pos : 0 < discProd z := (discProd_pos_iff_injective z).mpr hinj
  have hpos_ev : ∀ᶠ w in 𝓝[{w | IsDiamTwoFeasible w}] z, 0 < discProd w :=
    nhdsWithin_le_nhds (continuous_discProd.continuousAt.eventually (Ioi_mem_nhds hz_pos))
  filter_upwards [hpos_ev, hmax] with w hw_pos hw_le
  have hwinj : Function.Injective w := (discProd_pos_iff_injective w).mp hw_pos
  rw [nlpObj_eq_log_discProd hwinj, nlpObj_eq_log_discProd hinj]
  exact Real.log_le_log hw_pos hw_le

/-! ### 4. KKT First-Order Necessary Conditions (`thm:KKTNec`, `eq:summationth12`) -/

private lemma hasFDerivAt_log_sqDist {n : ℕ} (a b : Fin n) {z : Fin n → ℂ}
    (hne : z b ≠ z a) :
    HasFDerivAt (fun w : Fin n → ℂ ↦ Real.log (‖w b - w a‖ ^ 2))
      ((‖z b - z a‖ ^ 2)⁻¹ •
        ((2 * (z b - z a).re) • sqDistDiffRe a b + (2 * (z b - z a).im) • sqDistDiffIm a b))
      z := by
  refine (hasFDerivAt_sqDist a b z).log ?_
  have hne0 : z b - z a ≠ 0 := sub_ne_zero.mpr hne
  positivity

private lemma hasFDerivAt_nlpObj {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    HasFDerivAt nlpObj
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (‖z p.2 - z p.1‖ ^ 2)⁻¹ •
          ((2 * (z p.2 - z p.1).re) • sqDistDiffRe p.1 p.2 +
            (2 * (z p.2 - z p.1).im) • sqDistDiffIm p.1 p.2)) z := by
  have heq : nlpObj = fun w : Fin n → ℂ ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        Real.log (‖w p.2 - w p.1‖ ^ 2) := funext nlpObj_def
  rw [heq]
  refine HasFDerivAt.fun_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  exact hasFDerivAt_log_sqDist p.1 p.2 (hz.ne hp.2.ne')

private lemma complex_deriv_sqDist {n : ℕ} {a b : Fin n} (k : Fin n) (hab : a < b)
    (z : Fin n → ℂ) :
    (fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2) z (Pi.single k (1 : ℂ)) : ℂ) -
      Complex.I *
        (fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2) z (Pi.single k Complex.I) : ℂ) =
      if b = k then -2 * (starRingEnd ℂ (z a) - starRingEnd ℂ (z k))
      else if a = k then -2 * (starRingEnd ℂ (z b) - starRingEnd ℂ (z k))
      else 0 := by
  rw [fderiv_sqDist_apply, fderiv_sqDist_apply]
  by_cases hbk : b = k
  · subst hbk
    have hak : a ≠ b := hab.ne
    simp only [↓reduceIte, Pi.single_eq_same, Pi.single_eq_of_ne hak, sub_zero, Complex.one_re,
      Complex.one_im, mul_zero, add_zero, mul_one, Complex.I_re, Complex.I_im, zero_add]
    apply Complex.ext <;> simp <;> ring
  · by_cases hak : a = k
    · subst hak
      have hba : b ≠ a := hab.ne'
      simp only [hbk, ↓reduceIte, Pi.single_eq_of_ne hba, Pi.single_eq_same, zero_sub,
        Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, mul_zero,
        add_zero, Complex.I_re, Complex.I_im]
      apply Complex.ext <;> simp <;> ring
    · simp only [hbk, hak, ↓reduceIte, Pi.single_eq_of_ne hbk, Pi.single_eq_of_ne hak,
        sub_self, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, Complex.ofReal_zero]

private lemma complex_deriv_log_sqDist {n : ℕ} {a b : Fin n} (k : Fin n) (hab : a < b)
    {z : Fin n → ℂ} (hz : Function.Injective z) :
    ((((‖z b - z a‖ ^ 2)⁻¹ *
        fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2) z (Pi.single k (1 : ℂ)) : ℝ) : ℂ) -
      Complex.I *
        (((‖z b - z a‖ ^ 2)⁻¹ *
          fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w b - w a‖ ^ 2) z (Pi.single k Complex.I) : ℝ) : ℂ)) =
      if b = k then -2 * (z a - z k)⁻¹
      else if a = k then -2 * (z b - z k)⁻¹
      else 0 := by
  have hscale : ∀ u v : ℝ,
      ((((‖z b - z a‖ ^ 2)⁻¹ * u : ℝ) : ℂ) - Complex.I * (((‖z b - z a‖ ^ 2)⁻¹ * v : ℝ) : ℂ)) =
        (((‖z b - z a‖ ^ 2 : ℝ) : ℂ))⁻¹ * ((u : ℂ) - Complex.I * (v : ℂ)) := by
    intro u v
    push_cast
    ring
  rw [hscale, complex_deriv_sqDist k hab z]
  have hinv_id : ∀ x y : ℂ, x ≠ y →
      ((‖y - x‖ ^ 2 : ℝ) : ℂ)⁻¹ * (-2 * (starRingEnd ℂ x - starRingEnd ℂ y)) =
        -2 * (x - y)⁻¹ := by
    intro x y hxy
    have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hnorm : ((‖y - x‖ ^ 2 : ℝ) : ℂ) = (x - y) * starRingEnd ℂ (x - y) := by
      rw [norm_sub_rev, Complex.sq_norm, Complex.mul_conj]
    have hconj0 : starRingEnd ℂ (x - y) ≠ 0 := by
      simpa using (starRingEnd ℂ).injective.ne hxy0
    rw [hnorm, ← map_sub]
    field_simp [hxy0, hconj0]
  by_cases hbk : b = k
  · subst hbk
    simp only [↓reduceIte]
    exact hinv_id (z a) (z b) (hz.ne hab.ne)
  · by_cases hak : a = k
    · subst hak
      simp only [hbk, ↓reduceIte]
      have hsym : ‖z b - z a‖ ^ 2 = ‖z a - z b‖ ^ 2 := by rw [norm_sub_rev]
      rw [hsym]
      exact hinv_id (z b) (z a) (hz.ne hab.ne')
    · simp [hbk, hak]

private lemma sum_filter_lt_of_vanish {n : ℕ} (k : Fin n) (F : Fin n → Fin n → ℂ)
    (hvan : ∀ a b : Fin n, a < b → a ≠ k → b ≠ k → F a b = 0) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), F p.1 p.2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), F j k) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), F k j) := by
  let f₁ : Fin n ↪ Fin n × Fin n := ⟨fun j ↦ (j, k), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  let f₂ : Fin n ↪ Fin n × Fin n := ⟨fun j ↦ (k, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S₁ := (Finset.univ.filter (fun j : Fin n ↦ j < k)).map f₁
  let S₂ := (Finset.univ.filter (fun j : Fin n ↦ k < j)).map f₂
  have hsub₁ : S₁ ⊆ S := by
    intro p hp
    simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  have hsub₂ : S₂ ⊆ S := by
    intro p hp
    simp only [S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨j, hj, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁
    simp only [S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp₂
    rcases hp₁ with ⟨j₁, hj₁, h₁⟩
    rcases hp₂ with ⟨j₂, hj₂, h₂⟩
    have heq : (j₁, k) = (k, j₂) := h₁.trans h₂.symm
    exact hj₁.ne (Prod.ext_iff.mp heq).1
  have hzero : ∀ p ∈ S, p ∉ S₁ ∪ S₂ → F p.1 p.2 = 0 := by
    intro p hp hnot
    rw [Finset.mem_filter] at hp
    have h1 : p.2 ≠ k := by
      intro hpk
      apply hnot
      refine Finset.mem_union_left S₂ ?_
      simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨p.1, by simpa [hpk] using hp.2, ?_⟩
      change (p.1, k) = p
      exact Prod.ext rfl hpk.symm
    have h2 : p.1 ≠ k := by
      intro hpk
      apply hnot
      refine Finset.mem_union_right S₁ ?_
      simp only [S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨p.2, by simpa [hpk] using hp.2, ?_⟩
      change (k, p.2) = p
      exact Prod.ext hpk.symm rfl
    exact hvan p.1 p.2 hp.2 h2 h1
  rw [← Finset.sum_subset (Finset.union_subset hsub₁ hsub₂) hzero,
    Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-- **Theorem (`\ref{thm:KKTNec}`, `\eqref{eq:summationth12}`)**: at any feasible local maximizer
`z` of `nlpObj` with pairwise distinct points, there exist nonnegative Lagrange multipliers
satisfying complementary slackness and the KKT stationarity equations. -/
theorem exists_kkt_multipliers_of_isLocalMaxOn_nlpObj {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) (hfeas : IsDiamTwoFeasible z)
    (hmax : IsLocalMaxOn nlpObj {w | IsDiamTwoFeasible w} z) :
    ∃ lam : Fin n → Fin n → ℝ,
      (∀ j k : Fin n, 0 ≤ lam j k) ∧
      (∀ j k : Fin n, lam j k * (‖z k - z j‖ ^ 2 - 4) = 0) ∧
      ∀ k : Fin n,
        ∑ j ∈ Finset.univ.erase k, (z j - z k)⁻¹ =
          (∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
            (lam j k : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k))) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ k < j),
            (lam k j : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k))) := by
  have hf_obj : DifferentiableAt ℝ (nlpProgram n).obj z := by
    have heq : (nlpProgram n).obj = fun w ↦ -nlpObj w := funext (nlpProgram_obj n)
    rw [heq]
    exact (hasFDerivAt_nlpObj hinj).differentiableAt.neg
  have hmin : IsLocalMinOn (nlpProgram n).obj (nlpProgram n).feasibleSet z := by
    rw [feasibleSet_nlpProgram]
    filter_upwards [hmax] with w hw
    simp only [nlpProgram_obj, neg_le_neg_iff]
    exact hw
  obtain ⟨μ, lam', hkkt⟩ :=
    (nlpProgram n).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      (isFeasible_nlpProgram_iff.mpr hfeas) hmin hf_obj
      (fun i ↦ Empty.elim i)
      (fun p ↦ contDiffAt_nlpProgram_ineqCon p z)
      (hasMFCQ_nlpProgram z)
  let lam : Fin n → Fin n → ℝ := fun j k ↦ if h : j < k then lam' ⟨(j, k), h⟩ else 0
  have hlam_nn : ∀ j k : Fin n, 0 ≤ lam j k := by
    intro j k
    dsimp only [lam]
    split_ifs with h
    · exact hkkt.2.1 ⟨(j, k), h⟩
    · exact le_rfl
  have hlam_comp : ∀ j k : Fin n, lam j k * (‖z k - z j‖ ^ 2 - 4) = 0 := by
    intro j k
    dsimp only [lam]
    split_ifs with h
    · have hc := hkkt.compl_slackness ⟨(j, k), h⟩
      rw [nlpProgram_ineqCon] at hc
      linarith
    · ring
  refine ⟨lam, hlam_nn, hlam_comp, fun k ↦ ?_⟩
  have hstat := hkkt.stationarity
  have hobj_fd : fderiv ℝ (nlpProgram n).obj z = -fderiv ℝ nlpObj z := by
    have heq : (nlpProgram n).obj = fun w ↦ -nlpObj w := funext (nlpProgram_obj n)
    rw [heq, fderiv_fun_neg]
  have hineq_fd : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
      fderiv ℝ ((nlpProgram n).ineqCon p) z = -fderiv ℝ (fun w ↦ ‖w p.1.2 - w p.1.1‖ ^ 2) z := by
    intro p
    ext h
    simp only [neg_apply, fderiv_nlpProgram_ineqCon_apply, fderiv_sqDist_apply]
  have hstat_eq :
      fderiv ℝ nlpObj z =
        ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          lam' p • fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.1.2 - w p.1.1‖ ^ 2) z := by
    rw [hobj_fd, Fintype.sum_empty, sub_zero] at hstat
    simp_rw [hineq_fd, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add] at hstat
    exact neg_add_eq_zero.mp hstat
  have hev : ∀ h : Fin n → ℂ,
      fderiv ℝ nlpObj z h =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          lam p.1 p.2 * fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z h := by
    intro h
    have h1 := congr_arg (fun L : StrongDual ℝ (Fin n → ℂ) ↦ L h) hstat_eq
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] at h1
    rw [h1]
    have hlam_eq : ∀ p : {p : Fin n × Fin n // p.1 < p.2},
        lam' p * fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.1.2 - w p.1.1‖ ^ 2) z h =
          lam p.1.1 p.1.2 * fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.1.2 - w p.1.1‖ ^ 2) z h := by
      intro p
      simp only [lam, p.2, ↓reduceDIte]
    simp_rw [hlam_eq]
    exact (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
      (p := fun p : Fin n × Fin n ↦ p.1 < p.2) (fun _ ↦ by simp)
      (fun p ↦ lam p.1 p.2 * fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z h)).symm
  have hlhs_fd : ∀ h : Fin n → ℂ,
      fderiv ℝ nlpObj z h =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (‖z p.2 - z p.1‖ ^ 2)⁻¹ *
            fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z h := by
    intro h
    rw [(hasFDerivAt_nlpObj hinj).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply, smul_eq_mul,
      sqDistDiffRe_apply, sqDistDiffIm_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fderiv_sqDist_apply]
    ring
  have hev1 := (hlhs_fd (Pi.single k (1 : ℂ))).symm.trans (hev (Pi.single k (1 : ℂ)))
  have hevI := (hlhs_fd (Pi.single k Complex.I)).symm.trans (hev (Pi.single k Complex.I))
  have hcomb :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ((((‖z p.2 - z p.1‖ ^ 2)⁻¹ *
          fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z (Pi.single k (1 : ℂ)) : ℝ) : ℂ) -
          Complex.I * (((‖z p.2 - z p.1‖ ^ 2)⁻¹ *
            fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z
              (Pi.single k Complex.I) : ℝ) : ℂ))) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (lam p.1 p.2 : ℂ) *
          ((fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z (Pi.single k (1 : ℂ)) : ℂ) -
            Complex.I *
              (fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z
                (Pi.single k Complex.I) : ℂ)) := by
    have hC := congr_arg₂ (fun a b : ℝ ↦ (a : ℂ) - Complex.I * (b : ℂ)) hev1 hevI
    push_cast at hC
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib] at hC
    refine Eq.trans ?_ (hC.trans ?_)
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      push_cast; ring
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
  have hL :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ((((‖z p.2 - z p.1‖ ^ 2)⁻¹ *
          fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z (Pi.single k (1 : ℂ)) : ℝ) : ℂ) -
          Complex.I * (((‖z p.2 - z p.1‖ ^ 2)⁻¹ *
            fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z
              (Pi.single k Complex.I) : ℝ) : ℂ))) =
      (-2 : ℂ) * ∑ j ∈ Finset.univ.erase k, (z j - z k)⁻¹ := by
    let F : Fin n → Fin n → ℂ := fun a b ↦
      if b = k then -2 * (z a - z k)⁻¹
      else if a = k then -2 * (z b - z k)⁻¹
      else 0
    have hterm :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ((((‖z p.2 - z p.1‖ ^ 2)⁻¹ *
            fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z (Pi.single k (1 : ℂ)) : ℝ) : ℂ) -
            Complex.I * (((‖z p.2 - z p.1‖ ^ 2)⁻¹ *
              fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z
                (Pi.single k Complex.I) : ℝ) : ℂ)) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), F p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      exact complex_deriv_log_sqDist k hp.2 hinj
    rw [hterm, sum_filter_lt_of_vanish k F (fun a b _ hak hbk ↦ by simp [F, hbk, hak])]
    have hF1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), F j k =
        (-2 : ℂ) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), (z j - z k)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [F]
    have hF2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), F k j =
        (-2 : ℂ) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), (z j - z k)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      simp [F, hj.2.ne']
    rw [hF1, hF2, ← mul_add]
    have herase : Finset.univ.erase k =
        Finset.univ.filter (fun j : Fin n ↦ j < k) ∪
        Finset.univ.filter (fun j : Fin n ↦ k < j) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j < k))
        (Finset.univ.filter (fun j : Fin n ↦ k < j)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
    rw [herase, Finset.sum_union hdisj]
  have hR :
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (lam p.1 p.2 : ℂ) *
          ((fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z (Pi.single k (1 : ℂ)) : ℂ) -
            Complex.I *
              (fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z
                (Pi.single k Complex.I) : ℂ))) =
      (-2 : ℂ) *
        ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k),
          (lam j k : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k))) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j),
          (lam k j : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k)))) := by
    let G : Fin n → Fin n → ℂ := fun a b ↦
      (lam a b : ℂ) *
        (if b = k then -2 * (starRingEnd ℂ (z a) - starRingEnd ℂ (z k))
        else if a = k then -2 * (starRingEnd ℂ (z b) - starRingEnd ℂ (z k))
        else 0)
    have hterm :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (lam p.1 p.2 : ℂ) *
            ((fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z (Pi.single k (1 : ℂ)) : ℂ) -
              Complex.I *
                (fderiv ℝ (fun w : Fin n → ℂ ↦ ‖w p.2 - w p.1‖ ^ 2) z
                  (Pi.single k Complex.I) : ℂ))) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), G p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      rw [complex_deriv_sqDist k hp.2 z]
    rw [hterm, sum_filter_lt_of_vanish k G (fun a b _ hak hbk ↦ by simp [G, hbk, hak])]
    have hG1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), G j k =
        (-2 : ℂ) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k),
          (lam j k : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [G]; ring
    have hG2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j), G k j =
        (-2 : ℂ) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k < j),
          (lam k j : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      simp [G, hj.2.ne']; ring
    rw [hG1, hG2, ← mul_add]
  exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) (hL.symm.trans (hcomb.trans hR))

/-- **Theorem (`\ref{thm:KKTNec}`, `\eqref{eq:summationth12}`) for `discProd`**: any feasible
local maximizer of `discProd` satisfies the KKT stationarity equations (without assuming
injectivity). -/
theorem exists_kkt_multipliers_of_isLocalMaxOn_discProd {n : ℕ} {z : Fin n → ℂ}
    (hfeas : IsDiamTwoFeasible z) (hmax : IsLocalMaxOn discProd {w | IsDiamTwoFeasible w} z) :
    ∃ lam : Fin n → Fin n → ℝ,
      (∀ j k : Fin n, 0 ≤ lam j k) ∧
      (∀ j k : Fin n, lam j k * (‖z k - z j‖ ^ 2 - 4) = 0) ∧
      ∀ k : Fin n,
        ∑ j ∈ Finset.univ.erase k, (z j - z k)⁻¹ =
          (∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
            (lam j k : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k))) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ k < j),
            (lam k j : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k))) :=
  exists_kkt_multipliers_of_isLocalMaxOn_nlpObj
    (injective_of_isLocalMaxOn_discProd hfeas hmax)
    hfeas
    (isLocalMaxOn_nlpObj_of_isLocalMaxOn_discProd hfeas hmax)

/-- **Corollary (`\ref{thm:KKTNec}` for global maximizers)**: any `IsMaximizer z` satisfies the
KKT stationarity equations `\eqref{eq:summationth12}`. -/
theorem exists_kkt_multipliers_of_isMaximizer {n : ℕ} {z : Fin n → ℂ} (hz : IsMaximizer z) :
    ∃ lam : Fin n → Fin n → ℝ,
      (∀ j k : Fin n, 0 ≤ lam j k) ∧
      (∀ j k : Fin n, lam j k * (‖z k - z j‖ ^ 2 - 4) = 0) ∧
      ∀ k : Fin n,
        ∑ j ∈ Finset.univ.erase k, (z j - z k)⁻¹ =
          (∑ j ∈ Finset.univ.filter (fun j ↦ j < k),
            (lam j k : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k))) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ k < j),
            (lam k j : ℂ) * (starRingEnd ℂ (z j) - starRingEnd ℂ (z k))) :=
  exists_kkt_multipliers_of_isLocalMaxOn_discProd hz.feasible
    (IsMaxOn.isLocalMaxOn fun _ hw ↦ hz.le_discProd hw)

end Papers.arxiv_2603_07088
