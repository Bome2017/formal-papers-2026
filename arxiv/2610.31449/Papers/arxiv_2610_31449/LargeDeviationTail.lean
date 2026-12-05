module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius and Matas Šileikis,
   "Concentration inequalities for vector-valued martingales", arXiv:2610.31449,
   https://arxiv.org/abs/2610.31449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.RademacherComparison
public import PaperLib.Probability.Martingale.KallenbergSztencel
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2610_31449.Moments

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.InfinitePi

/-!
# Large-Deviation and Pinelis Tail Bounds for Vector-Valued Martingales

This module formalizes Section 4's hyperbolic-cosine moment bound (`\label{eq:cosh}`), the
large-deviation tail inequality (`\label{thm:largedeviation_tail}`), the vanishing tail remark for
$x > na$ (line 147), and Pinelis's sub-Gaussian tail inequality (`\label{eq:Pinelis}`) of
Juškevičius and Šileikis, *Concentration inequalities for vector-valued martingales*
(`arXiv:2610.31449`, staged source dated `2026-10-22`, licensed under CC BY 4.0):

1. **Hyperbolic-cosine moment bound (`\label{eq:cosh}`)**:
   `VectorMartingale.integral_cosh_mul_norm_le_prod` reduces an arbitrary real Hilbert-space
   martingale $M$ with $M_0 = 0$ a.s. and $\|M_{k+1} - M_k\| \le a_k$ a.s. to a planar martingale
   via Kallenberg–Sztencel (`MeasureTheory.exists_martingale_finTwo_identDistrib_norm`), applies
   `VectorMartingale.integral_norm_martingale_le_rademacher` to $t \mapsto \cosh(\lambda t)$, and
   factorizes the Rademacher exponential moment into $\prod_{k=0}^{n-1} \cosh(\lambda a_k)$.
2. **Binary entropy rate and Cramér transform**:
   `VectorMartingale.binaryEntropyRate` defines
   $h(u) = ((1 + u)\ln(1 + u) + (1 - u)\ln(1 - u)) / 2$, establishes continuity on $\mathbb{R}$,
   boundary values, evenness, nonnegativity and upper bound $\ln 2$ on $[-1, 1]$, the exact
   evaluation at $\mathrm{artanh}(u)$ (`VectorMartingale.artanh_cramer_eval`), and both the
   normalized (`VectorMartingale.sSup_cramer_cosh_eq_binaryEntropyRate`) and unnormalized
   (`VectorMartingale.sSup_cramer_cosh_mul_eq_mul_binaryEntropyRate`) Cramér suprema over
   $(0, \infty)$ with explicit `BddAbove` witnesses.
3. **Large-deviation, beyond-support, and Pinelis tail bounds**:
   `VectorMartingale.measureReal_norm_ge_le_large_deviation_tail`,
   `VectorMartingale.measureReal_norm_ge_eq_zero_of_mul_avg_lt`, and
   `VectorMartingale.measureReal_norm_ge_le_pinelis`.
4. **Concrete 3-dimensional non-vacuity witness**:
   `VectorMartingale.exists_nontrivial_largeDeviation_witness_finThree` constructs a genuine
   non-planar 2-step martingale in `EuclideanSpace ℝ (Fin 3)` satisfying all hypotheses of the
   three tail theorems simultaneously with nontrivial tail probability
   $0 < \mathbb{P}(\|M_2\| \ge 2) < 1$.

## Main declarations

* `VectorMartingale.integral_cosh_mul_norm_le_prod`
* `VectorMartingale.binaryEntropyRate`, `VectorMartingale.binaryEntropyRate_def`,
  `VectorMartingale.binaryEntropyRate_apply`, `VectorMartingale.binaryEntropyRate_zero`,
  `VectorMartingale.binaryEntropyRate_one`, `VectorMartingale.binaryEntropyRate_neg`,
  `VectorMartingale.continuous_binaryEntropyRate`, `VectorMartingale.binaryEntropyRate_nonneg`,
  `VectorMartingale.binaryEntropyRate_le_log_two`
* `VectorMartingale.artanh_cramer_eval`, `VectorMartingale.bddAbove_cramer_cosh`,
  `VectorMartingale.sSup_cramer_cosh_eq_binaryEntropyRate`,
  `VectorMartingale.bddAbove_cramer_cosh_mul`,
  `VectorMartingale.sSup_cramer_cosh_mul_eq_mul_binaryEntropyRate`
* `VectorMartingale.measureReal_norm_ge_le_large_deviation_tail`,
  `VectorMartingale.measureReal_norm_ge_eq_zero_of_mul_avg_lt`,
  `VectorMartingale.measureReal_norm_ge_le_pinelis`
* `VectorMartingale.exists_nontrivial_largeDeviation_witness_finThree`

## Source correspondence

Read against `main__3_.tex`:
* `\label{eq:cosh}`: `VectorMartingale.integral_cosh_mul_norm_le_prod`
* `\label{thm:largedeviation_tail}`: `VectorMartingale.binaryEntropyRate`,
  `VectorMartingale.artanh_cramer_eval`, `VectorMartingale.sSup_cramer_cosh_eq_binaryEntropyRate`,
  `VectorMartingale.sSup_cramer_cosh_mul_eq_mul_binaryEntropyRate`,
  `VectorMartingale.measureReal_norm_ge_le_large_deviation_tail`
* Line 147 remark ($x > na$ vanishing):
  `VectorMartingale.measureReal_norm_ge_eq_zero_of_mul_avg_lt`
* `\label{eq:Pinelis}`: `VectorMartingale.measureReal_norm_ge_le_pinelis`

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_31449

namespace VectorMartingale

/-! ### Hyperbolic-cosine moment bound (`eq:cosh`) -/

section CoshMoment

private lemma even_contDiff_convex_cosh_mul (lam : ℝ) :
    Function.Even (fun t : ℝ ↦ Real.cosh (lam * t)) ∧
      ContDiff ℝ 2 (fun t : ℝ ↦ Real.cosh (lam * t)) ∧
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.cosh (lam * t)) ∧
      ConvexOn ℝ Set.univ (iteratedDeriv 2 (fun t : ℝ ↦ Real.cosh (lam * t))) := by
  have hd_c : ∀ c t : ℝ, HasDerivAt (fun x ↦ c * Real.cosh (lam * x))
      (c * lam * Real.sinh (lam * t)) t := fun c t ↦ (((Real.hasDerivAt_cosh (lam * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul lam)).const_mul c).congr_deriv (by ring)
  have hd_s : ∀ c t : ℝ, HasDerivAt (fun x ↦ c * Real.sinh (lam * x))
      (c * lam * Real.cosh (lam * t)) t := fun c t ↦ (((Real.hasDerivAt_sinh (lam * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul lam)).const_mul c).congr_deriv (by ring)
  have hd1 : deriv (fun t : ℝ ↦ Real.cosh (lam * t)) = fun t ↦ (1 * lam) * Real.sinh (lam * t) :=
    funext fun t ↦ by simpa using (hd_c 1 t).deriv
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ Real.cosh (lam * t)) =
      fun t : ℝ ↦ lam ^ 2 * Real.cosh (lam * t) := funext fun t ↦ by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, (hd_s (1 * lam) t).deriv]
    ring
  have hd3 : deriv (fun t : ℝ ↦ lam ^ 2 * Real.cosh (lam * t)) =
      fun t ↦ lam ^ 3 * Real.sinh (lam * t) := funext fun t ↦ by
    rw [(hd_c (lam ^ 2) t).deriv]
    ring
  have hconv0 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.cosh (lam * t)) := by
    refine convexOn_univ_of_deriv2_nonneg (by fun_prop) (by rw [hd1]; fun_prop) fun t ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd1,
      (hd_s (1 * lam) t).deriv]
    have : 1 * lam * lam = lam ^ 2 := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le
  refine ⟨fun t ↦ by dsimp only; rw [mul_neg, Real.cosh_neg],
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).of_le le_top, hconv0, ?_⟩
  rw [hd2]
  refine convexOn_univ_of_deriv2_nonneg (by fun_prop) (by rw [hd3]; fun_prop) fun t ↦ ?_
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd3,
    (hd_s (lam ^ 3) t).deriv, show lam ^ 3 * lam = lam ^ 4 by ring]
  exact mul_nonneg (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _)
    (Real.cosh_pos _).le

private lemma integral_cosh_sum_rademacher_range (n : ℕ) (a : ℕ → ℝ) (lam : ℝ) :
    ∫ x : ℕ → ℝ, Real.cosh (lam * ∑ k ∈ Finset.range n, a k * x k)
        ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) =
      ∏ k ∈ Finset.range n, Real.cosh (lam * a k) := by
  let Pinf : Measure (ℕ → ℝ) :=
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let μn : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ x k
  have hindep : iIndepFun ξ Pinf := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hξ : ∀ k, HasLaw (ξ k) TauCeti.Probability.rademacherMeasure Pinf := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hpi : HasLaw (fun (x : ℕ → ℝ) (i : Fin n) ↦ x i.1) μn Pinf :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hξ i.1
  have hcont : Continuous (fun y : Fin n → ℝ ↦ Real.cosh (lam * ∑ i : Fin n, a i.1 * y i)) := by
    fun_prop
  have hcomp := hpi.integral_comp hcont.aestronglyMeasurable
  dsimp only [Function.comp_def] at hcomp
  have hlhs : ∫ x : ℕ → ℝ, Real.cosh (lam * ∑ k ∈ Finset.range n, a k * x k) ∂Pinf =
      ∫ y : Fin n → ℝ, Real.cosh (lam * ∑ i : Fin n, a i.1 * y i) ∂μn := by
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact hcomp
  have hprod : ∀ s : ℝ, (fun y : Fin n → ℝ ↦ Real.exp (s * ∑ i : Fin n, a i.1 * y i)) =
      fun y ↦ ∏ i : Fin n, Real.exp ((s * a i.1) * y i) := fun s ↦ funext fun y ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by ring_nf
  have hexp : ∀ s : ℝ, ∫ y : Fin n → ℝ, Real.exp (s * ∑ i : Fin n, a i.1 * y i) ∂μn =
      ∏ i : Fin n, Real.cosh (s * a i.1) := fun s ↦ by
    have hpi_eq := integral_fintype_prod_eq_prod (E := fun _ : Fin n ↦ ℝ)
      (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
      (fun (i : Fin n) (z : ℝ) ↦ Real.exp ((s * a i.1) * z))
    dsimp only [μn]
    rw [hprod s, hpi_eq]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simpa [mgf, id_eq] using TauCeti.Probability.mgf_id_rademacherMeasure (s * a i.1)
  have hint : ∀ s : ℝ, Integrable (fun y : Fin n → ℝ ↦ Real.exp (s * ∑ i : Fin n, a i.1 * y i))
      μn := fun s ↦ by
    rw [hprod s]
    exact Integrable.fintype_prod fun (i : Fin n) ↦
      TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure (s * a i.1)
  rw [hlhs, show (fun y : Fin n → ℝ ↦ Real.cosh (lam * ∑ i : Fin n, a i.1 * y i)) = fun y ↦
      (Real.exp (lam * ∑ i : Fin n, a i.1 * y i) +
        Real.exp ((-lam) * ∑ i : Fin n, a i.1 * y i)) / 2 from
      funext fun y ↦ by rw [Real.cosh_eq, neg_mul],
    integral_div, integral_add (hint lam) (hint (-lam)), hexp lam, hexp (-lam),
    show ∏ i : Fin n, Real.cosh (-lam * a i.1) = ∏ i : Fin n, Real.cosh (lam * a i.1) from
      Finset.prod_congr rfl fun i _ ↦ by rw [neg_mul, Real.cosh_neg],
    ← Fin.prod_univ_eq_prod_range]
  ring

/-- **Hyperbolic-cosine moment bound (`eq:cosh`)**: for any discrete-time martingale `M` taking
values in a real Hilbert space `E` with `M 0 =ᵐ[P] 0` and almost-sure increment bounds
`‖M (k + 1) - M k‖ ≤ a k` for `k < n`, and every `lam : ℝ`,
`∫ ω, Real.cosh (lam * ‖M n ω‖) ∂P ≤ ∏ k ∈ Finset.range n, Real.cosh (lam * a k)`. -/
theorem integral_cosh_mul_norm_le_prod {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0) (n : ℕ) (a : ℕ → ℝ)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k) (lam : ℝ) :
    ∫ ω, Real.cosh (lam * ‖M n ω‖) ∂P ≤ ∏ k ∈ Finset.range n, Real.cosh (lam * a k) := by
  obtain ⟨Ω', mΩ', P', ℱ', N, hP', hN, _, _, _, hN_bdd, hid, hN0⟩ :=
    MeasureTheory.exists_martingale_finTwo_identDistrib_norm hM n
  have hP'_inst : IsProbabilityMeasure P' := hP'
  have hid_cosh : IdentDistrib (fun p ↦ Real.cosh (lam * ‖N n p‖))
      (fun ω ↦ Real.cosh (lam * ‖M n ω‖)) P' P :=
    hid.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).measurable
  let Pinf : Measure (ℕ → ℝ) :=
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ x k
  have hindep : iIndepFun ξ Pinf := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hξ : ∀ k < n, HasLaw (ξ k) TauCeti.Probability.rademacherMeasure Pinf := fun k _ ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  obtain ⟨heven, hcd, hconv, hconv2⟩ := even_contDiff_convex_cosh_mul lam
  calc ∫ ω, Real.cosh (lam * ‖M n ω‖) ∂P
      = ∫ p, Real.cosh (lam * ‖N n p‖) ∂P' := hid_cosh.integral_eq.symm
    _ ≤ ∫ x : ℕ → ℝ, Real.cosh (lam * ∑ k ∈ Finset.range n, a k * ξ k x) ∂Pinf :=
      integral_norm_martingale_le_rademacher hN (hN0 hM0) n a (hN_bdd a hX_bdd)
        heven hcd hconv hconv2 hindep hξ
    _ = ∏ k ∈ Finset.range n, Real.cosh (lam * a k) :=
      integral_cosh_sum_rademacher_range n a lam

end CoshMoment

/-! ### Binary entropy rate and Cramér transform -/

section BinaryEntropyAndCramer

/-- Binary entropy rate function
`h(u) = ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2`, continuous on all of `ℝ`
with `0 * Real.log 0 = 0` at `u = ±1`. -/
@[expose] def binaryEntropyRate (u : ℝ) : ℝ :=
  ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2

/-- Definitional unfolding of `VectorMartingale.binaryEntropyRate`. -/
theorem binaryEntropyRate_def :
    binaryEntropyRate = fun u ↦
      ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2 := rfl

/-- Evaluation formula for `VectorMartingale.binaryEntropyRate`. -/
@[simp, grind =]
theorem binaryEntropyRate_apply (u : ℝ) :
    binaryEntropyRate u = ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2 := rfl

/-- `VectorMartingale.binaryEntropyRate 0 = 0`. -/
theorem binaryEntropyRate_zero : binaryEntropyRate 0 = 0 := by simp

/-- `VectorMartingale.binaryEntropyRate 1 = Real.log 2`. -/
theorem binaryEntropyRate_one : binaryEntropyRate 1 = Real.log 2 := by
  simp only [binaryEntropyRate_apply, sub_self, zero_mul, add_zero]; norm_num

/-- Evenness of `VectorMartingale.binaryEntropyRate`. -/
theorem binaryEntropyRate_neg (u : ℝ) : binaryEntropyRate (-u) = binaryEntropyRate u := by
  simp only [binaryEntropyRate_apply]
  rw [show 1 + -u = 1 - u by ring, show 1 - -u = 1 + u by ring, add_comm]

/-- Continuity of `VectorMartingale.binaryEntropyRate` on `ℝ`. -/
@[fun_prop]
theorem continuous_binaryEntropyRate : Continuous binaryEntropyRate := by
  rw [binaryEntropyRate_def]
  exact ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2

/-- Nonnegativity of `VectorMartingale.binaryEntropyRate` on `[-1, 1]`. -/
theorem binaryEntropyRate_nonneg {u : ℝ} (hu : u ∈ Icc (-1) 1) : 0 ≤ binaryEntropyRate u := by
  rw [binaryEntropyRate_apply]
  have h1 : u ≤ (1 + u) * Real.log (1 + u) := by
    have h := Real.self_sub_one_le_mul_log (by linarith [hu.1] : 0 ≤ 1 + u)
    linarith
  have h2 : -u ≤ (1 - u) * Real.log (1 - u) := by
    have h := Real.self_sub_one_le_mul_log (by linarith [hu.2] : 0 ≤ 1 - u)
    linarith
  linarith

private lemma mul_log_le_mul_log_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x * Real.log x ≤ x * Real.log 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos hx2) hx0

/-- Upper bound `VectorMartingale.binaryEntropyRate u ≤ Real.log 2` on `[-1, 1]`. -/
theorem binaryEntropyRate_le_log_two {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    binaryEntropyRate u ≤ Real.log 2 := by
  rw [binaryEntropyRate_apply]
  have h1 := mul_log_le_mul_log_two (by linarith [hu.1] : 0 ≤ 1 + u) (by linarith [hu.2])
  have h2 := mul_log_le_mul_log_two (by linarith [hu.2] : 0 ≤ 1 - u) (by linarith [hu.1])
  linarith

/-- Closed-form Cramér objective evaluation at `Real.artanh u` for `u ∈ (0, 1)`. -/
theorem artanh_cramer_eval {u : ℝ} (hu : u ∈ Ioo 0 1) :
    Real.artanh u * u - Real.log (Real.cosh (Real.artanh u)) = binaryEntropyRate u ∧
      0 < Real.artanh u := by
  refine ⟨?_, Real.artanh_pos hu⟩
  have hu' : u ∈ Ioo (-1) 1 := ⟨by linarith [hu.1], hu.2⟩
  have h1p : 0 < 1 + u := by linarith [hu.1]
  have h1m : 0 < 1 - u := by linarith [hu.2]
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hart : Real.artanh u = (Real.log (1 + u) - Real.log (1 - u)) / 2 := by
    rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hu'), Real.log_div h1p.ne' h1m.ne']
    ring
  have hcosh : Real.log (Real.cosh (Real.artanh u)) =
      -((Real.log (1 + u) + Real.log (1 - u)) / 2) := by
    rw [Real.cosh_artanh hu', one_div, Real.log_inv, Real.log_sqrt h1u2.le,
      show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, Real.log_mul h1p.ne' h1m.ne']
  rw [hcosh, hart, binaryEntropyRate_apply]
  ring

private lemma cramer_cosh_le_binaryEntropyRate {u : ℝ} (hu : u ∈ Icc (-1) 1) (t : ℝ) :
    t * u - Real.log (Real.cosh t) ≤ binaryEntropyRate u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
  · have hexp_lt : Real.exp (-t) / 2 < Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos t]
    have hlog := Real.log_le_log (by positivity) hexp_lt.le
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at hlog
    rw [binaryEntropyRate_neg, binaryEntropyRate_one]
    linarith
  · rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · have hexp_lt : Real.exp t / 2 < Real.cosh t := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-t)]
      have hlog := Real.log_le_log (by positivity) hexp_lt.le
      rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at hlog
      rw [binaryEntropyRate_one]
      linarith
    · have h1p : 0 < 1 + u := by linarith
      have h1m : 0 < 1 - u := by linarith
      have hc : 0 < Real.cosh t := Real.cosh_pos t
      let p : ℝ := (1 + u) / 2
      let q : ℝ := (1 - u) / 2
      let a : ℝ := Real.exp t / (1 + u)
      let b : ℝ := Real.exp (-t) / (1 - u)
      have ha_pos : 0 < a := div_pos (Real.exp_pos t) h1p
      have hb_pos : 0 < b := div_pos (Real.exp_pos (-t)) h1m
      have hlin : p * (a / Real.cosh t) + q * (b / Real.cosh t) = 1 := by
        have hsum : p * a + q * b = Real.cosh t := by
          dsimp only [p, q, a, b]
          rw [Real.cosh_eq]
          field_simp [h1p.ne', h1m.ne']
        calc p * (a / Real.cosh t) + q * (b / Real.cosh t)
            = (p * a + q * b) / Real.cosh t := by ring
          _ = 1 := by rw [hsum, div_self hc.ne']
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hc)
      have hlog2 := Real.log_le_sub_one_of_pos (div_pos hb_pos hc)
      have hcomb : p * Real.log (a / Real.cosh t) + q * Real.log (b / Real.cosh t) ≤ 0 := by
        have hp_nn : 0 ≤ p := by dsimp only [p]; positivity
        have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
        have h1 := mul_le_mul_of_nonneg_left hlog1 hp_nn
        have h2 := mul_le_mul_of_nonneg_left hlog2 hq_nn
        have hpq : p + q = 1 := by dsimp only [p, q]; ring
        linarith
      rw [Real.log_div ha_pos.ne' hc.ne', Real.log_div hb_pos.ne' hc.ne'] at hcomb
      have hla : Real.log a = t - Real.log (1 + u) := by
        dsimp only [a]
        rw [Real.log_div (Real.exp_pos t).ne' h1p.ne', Real.log_exp]
      have hlb : Real.log b = -t - Real.log (1 - u) := by
        dsimp only [b]
        rw [Real.log_div (Real.exp_pos (-t)).ne' h1m.ne', Real.log_exp]
      rw [hla, hlb] at hcomb
      dsimp only [p, q] at hcomb
      rw [binaryEntropyRate_apply]
      linarith

/-- Upper boundedness of the Cramér objective `(fun t ↦ t * u - Real.log (Real.cosh t)) '' Ioi 0`
for `u ∈ [-1, 1]`. -/
theorem bddAbove_cramer_cosh {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    BddAbove ((fun t : ℝ ↦ t * u - Real.log (Real.cosh t)) '' Set.Ioi 0) :=
  ⟨binaryEntropyRate u, by rintro _ ⟨t, _, rfl⟩; exact cramer_cosh_le_binaryEntropyRate hu t⟩

/-- Exact Cramér supremum on `(0, ∞)` for `u ∈ [0, 1]`:
`sSup ((fun t ↦ t * u - Real.log (Real.cosh t)) '' Ioi 0) = binaryEntropyRate u`. -/
theorem sSup_cramer_cosh_eq_binaryEntropyRate {u : ℝ} (hu : u ∈ Icc 0 1) :
    sSup ((fun t : ℝ ↦ t * u - Real.log (Real.cosh t)) '' Set.Ioi 0) = binaryEntropyRate u := by
  have hu1 : u ∈ Icc (-1) 1 := ⟨by linarith [hu.1], hu.2⟩
  have hbdd := bddAbove_cramer_cosh hu1
  have hne : ((fun t : ℝ ↦ t * u - Real.log (Real.cosh t)) '' Set.Ioi 0).Nonempty :=
    ⟨1 * u - Real.log (Real.cosh 1), 1, zero_lt_one, rfl⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨t, _, rfl⟩
    exact cramer_cosh_le_binaryEntropyRate hu1 t
  · rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [binaryEntropyRate_zero]
      have hcont : Continuous fun t : ℝ ↦ t * 0 - Real.log (Real.cosh t) := by
        refine (continuous_id.mul continuous_const).sub ?_
        exact Real.continuous_cosh.log fun t ↦ (Real.cosh_pos t).ne'
      have htend : Tendsto (fun t : ℝ ↦ t * 0 - Real.log (Real.cosh t)) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using h0
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact le_csSup hbdd ⟨t, ht, rfl⟩
    · rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
      · rw [binaryEntropyRate_one]
        have heq : (fun t : ℝ ↦ t * 1 - Real.log (Real.cosh t)) =
            fun t : ℝ ↦ Real.log 2 - Real.log (1 + Real.exp (-2 * t)) := funext fun t ↦ by
          have h1e : 0 < 1 + Real.exp (-2 * t) := by positivity
          have hcosh : Real.cosh t = Real.exp t * (1 + Real.exp (-2 * t)) / 2 := by
            rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
            congr 2
            ring_nf
          rw [mul_one, hcosh, Real.log_div (mul_pos (Real.exp_pos t) h1e).ne' two_ne_zero,
            Real.log_mul (Real.exp_pos t).ne' h1e.ne', Real.log_exp]
          ring
        have htend : Tendsto (fun t : ℝ ↦ t * 1 - Real.log (Real.cosh t))
            atTop (𝓝 (Real.log 2)) := by
          rw [heq]
          have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
            refine Real.tendsto_exp_atBot.comp ?_
            exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
          have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (-2 * t))) atTop (𝓝 0) := by
            have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-2 * t)) atTop (𝓝 (1 + 0)) :=
              tendsto_const_nhds.add hexp
            rw [add_zero] at h1
            simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
          simpa using (tendsto_const_nhds (x := Real.log 2)).sub hlog
        refine le_of_tendsto htend ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact le_csSup hbdd ⟨t, ht, rfl⟩
      · obtain ⟨heval, hpos⟩ := artanh_cramer_eval ⟨hu_pos, hu_lt⟩
        rw [← heval]
        exact le_csSup hbdd ⟨Real.artanh u, hpos, rfl⟩

private lemma cramer_cosh_mul_image_eq {n : ℕ} {a x : ℝ} (hn : 0 < n) (ha : 0 < a) :
    (fun lam : ℝ ↦ lam * x - (n : ℝ) * Real.log (Real.cosh (lam * a))) '' Set.Ioi 0 =
      (fun y : ℝ ↦ (n : ℝ) * y) ''
        ((fun t : ℝ ↦ t * (x / ((n : ℝ) * a)) - Real.log (Real.cosh t)) '' Set.Ioi 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  ext z
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨(lam * a) * (x / ((n : ℝ) * a)) - Real.log (Real.cosh (lam * a)),
      ⟨lam * a, mul_pos hlam ha, rfl⟩, ?_⟩
    field_simp [hn_pos.ne', ha.ne']
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t / a, div_pos ht ha, ?_⟩
    field_simp [hn_pos.ne', ha.ne']

/-- Upper boundedness of the unnormalized Cramér objective
`(fun lam ↦ lam * x - n * Real.log (Real.cosh (lam * a))) '' Ioi 0` for `0 < n`, `0 < a`, and
`0 ≤ x ≤ n * a`. -/
theorem bddAbove_cramer_cosh_mul {n : ℕ} {a x : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxa : x ≤ (n : ℝ) * a) :
    BddAbove ((fun lam : ℝ ↦ lam * x - (n : ℝ) * Real.log (Real.cosh (lam * a))) '' Set.Ioi 0) := by
  have hna : 0 < (n : ℝ) * a := mul_pos (Nat.cast_pos.mpr hn) ha
  have hu : x / ((n : ℝ) * a) ∈ Icc (-1) 1 :=
    ⟨by linarith [div_nonneg hx0 hna.le], (div_le_one hna).mpr hxa⟩
  rw [cramer_cosh_mul_image_eq hn ha]
  obtain ⟨M, hM⟩ := bddAbove_cramer_cosh hu
  refine ⟨(n : ℝ) * M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mul_le_mul_of_nonneg_left (hM hy) (Nat.cast_nonneg n)

/-- Unnormalized Cramér supremum on `(0, ∞)` for `0 < n`, `0 < a`, and `0 ≤ x ≤ n * a`:
`sSup ((fun lam ↦ lam * x - n * Real.log (Real.cosh (lam * a))) '' Ioi 0)` equals
`n * binaryEntropyRate (x / (n * a))`. -/
theorem sSup_cramer_cosh_mul_eq_mul_binaryEntropyRate {n : ℕ} {a x : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hxa : x ≤ (n : ℝ) * a) :
    sSup ((fun lam : ℝ ↦ lam * x - (n : ℝ) * Real.log (Real.cosh (lam * a))) '' Set.Ioi 0) =
      (n : ℝ) * binaryEntropyRate (x / ((n : ℝ) * a)) := by
  have hna : 0 < (n : ℝ) * a := mul_pos (Nat.cast_pos.mpr hn) ha
  have hu : x / ((n : ℝ) * a) ∈ Icc 0 1 := ⟨div_nonneg hx0 hna.le, (div_le_one hna).mpr hxa⟩
  let S : Set ℝ := (fun t : ℝ ↦ t * (x / ((n : ℝ) * a)) - Real.log (Real.cosh t)) '' Set.Ioi 0
  have hbdd_S : BddAbove S := bddAbove_cramer_cosh ⟨by linarith [hu.1], hu.2⟩
  have hne_S : S.Nonempty := ⟨1 * (x / ((n : ℝ) * a)) - Real.log (Real.cosh 1), 1, zero_lt_one, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale : sSup ((fun y : ℝ ↦ (n : ℝ) * y) '' S) = (n : ℝ) * sSup S := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne_S.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd_S hy) hn_pos.le
    · rw [← le_div_iff₀' hn_pos]
      refine csSup_le hne_S fun y hy ↦ ?_
      have hmem : (n : ℝ) * y ≤ sSup ((fun z : ℝ ↦ (n : ℝ) * z) '' S) :=
        le_csSup (cramer_cosh_mul_image_eq hn ha ▸ bddAbove_cramer_cosh_mul hn ha hx0 hxa)
          ⟨y, hy, rfl⟩
      exact (le_div_iff₀' hn_pos).mpr hmem
  rw [cramer_cosh_mul_image_eq hn ha, hscale, sSup_cramer_cosh_eq_binaryEntropyRate hu]

end BinaryEntropyAndCramer

/-! ### Large-deviation, beyond-support, and Pinelis tail bounds -/

section TailInequalities

private lemma measureReal_norm_ge_le_exp_mul_prod_cosh {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0) (n : ℕ) (aSeq : ℕ → ℝ)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ aSeq k)
    {lam x : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | x ≤ ‖M n ω‖} ≤
      2 * Real.exp (-(lam * x)) * ∏ k ∈ Finset.range n, Real.cosh (lam * aSeq k) := by
  have hnorm_sm : StronglyMeasurable (fun ω ↦ ‖M n ω‖) :=
    ((hM.stronglyMeasurable n).mono (ℱ.le n)).norm
  have hS_meas : MeasurableSet {ω | x ≤ ‖M n ω‖} :=
    measurableSet_le measurable_const hnorm_sm.measurable
  let R : ℝ := max (∑ k ∈ Finset.range n, aSeq k) 0
  have hcosh_int : Integrable (fun ω ↦ Real.cosh (lam * ‖M n ω‖)) P := by
    have hsm : StronglyMeasurable (fun ω ↦ Real.cosh (lam * ‖M n ω‖)) :=
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).comp_stronglyMeasurable
        hnorm_sm
    refine Integrable.of_bound hsm.aestronglyMeasurable (Real.cosh (lam * R)) ?_
    filter_upwards [norm_martingale_le_sum_ae M hM0 n aSeq hX_bdd] with ω hω
    have hle_R : ‖M n ω‖ ≤ R := hω.trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg hlam (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hlam (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left hle_R hlam
  have hpt : ∀ ω, {ω' | x ≤ ‖M n ω'‖}.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      2 * Real.exp (-(lam * x)) * Real.cosh (lam * ‖M n ω‖) := fun ω ↦ by
    by_cases hmem : ω ∈ {ω' | x ≤ ‖M n ω'‖}
    · rw [Set.indicator_of_mem hmem]
      have hxt : x ≤ ‖M n ω‖ := hmem
      have hexp : Real.exp (lam * x) ≤ 2 * Real.cosh (lam * ‖M n ω‖) := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (lam * x) ≤ Real.exp (lam * ‖M n ω‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt hlam)
        linarith [Real.exp_pos (-(lam * ‖M n ω‖))]
      calc (1 : ℝ) = Real.exp (-(lam * x)) * Real.exp (lam * x) := by
            rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne']
        _ ≤ Real.exp (-(lam * x)) * (2 * Real.cosh (lam * ‖M n ω‖)) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
        _ = 2 * Real.exp (-(lam * x)) * Real.cosh (lam * ‖M n ω‖) := by ring
    · rw [Set.indicator_of_notMem hmem]
      exact mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (Real.cosh_pos _).le
  have hind_int : Integrable ({ω | x ≤ ‖M n ω‖}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_indicator_iff hS_meas).mpr integrableOn_const
  calc P.real {ω | x ≤ ‖M n ω‖}
      = ∫ ω, {ω' | x ≤ ‖M n ω'‖}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        simpa [Pi.one_def] using (integral_indicator_one hS_meas).symm
    _ ≤ ∫ ω, 2 * Real.exp (-(lam * x)) * Real.cosh (lam * ‖M n ω‖) ∂P :=
        integral_mono hind_int (hcosh_int.const_mul _) hpt
    _ = 2 * Real.exp (-(lam * x)) * ∫ ω, Real.cosh (lam * ‖M n ω‖) ∂P := integral_const_mul _ _
    _ ≤ 2 * Real.exp (-(lam * x)) * ∏ k ∈ Finset.range n, Real.cosh (lam * aSeq k) :=
        mul_le_mul_of_nonneg_left
          (integral_cosh_mul_norm_le_prod hM hM0 n aSeq hX_bdd lam)
          (mul_nonneg zero_le_two (Real.exp_pos _).le)

/-- **Large-deviation tail bound (`thm:largedeviation_tail`)**: for any discrete-time martingale `M`
taking values in a real Hilbert space `E` with `M 0 =ᵐ[P] 0`, increment bounds
`‖M (k + 1) - M k‖ ≤ aSeq k` a.s. for `k < n`, averaged bound
`a = Real.sqrt ((1 / n) * ∑ k ∈ Finset.range n, aSeq k ^ 2) > 0`, and `0 ≤ x ≤ n * a`,
`P.real {ω | x ≤ ‖M n ω‖} ≤ 2 * Real.exp (-(n * binaryEntropyRate (x / (n * a))))`. -/
theorem measureReal_norm_ge_le_large_deviation_tail {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0) (n : ℕ) (aSeq : ℕ → ℝ)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ aSeq k)
    (ha : 0 < Real.sqrt ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2))
    {x : ℝ} (hx0 : 0 ≤ x)
    (hxa : x ≤ (n : ℝ) * Real.sqrt ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2)) :
    P.real {ω | x ≤ ‖M n ω‖} ≤
      2 * Real.exp (-((n : ℝ) * binaryEntropyRate
        (x / ((n : ℝ) * Real.sqrt ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2))))) := by
  let a : ℝ := Real.sqrt ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2)
  change P.real {ω | x ≤ ‖M n ω‖} ≤
    2 * Real.exp (-((n : ℝ) * binaryEntropyRate (x / ((n : ℝ) * a))))
  have ha_pos : 0 < a := ha
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    have ha0 : a = 0 := by simp [a, hn_eq]
    linarith
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hna_pos : 0 < (n : ℝ) * a := mul_pos hn_real ha_pos
  have hexp_bound : ∀ lam : ℝ, 0 ≤ lam →
      P.real {ω | x ≤ ‖M n ω‖} ≤
        2 * Real.exp (-(lam * x - (n : ℝ) * Real.log (Real.cosh (lam * a)))) := fun lam hlam ↦ by
    have h1 := measureReal_norm_ge_le_exp_mul_prod_cosh hM hM0 n aSeq hX_bdd (x := x) hlam
    have h2 := prod_range_cosh_mul_le_cosh_pow n aSeq lam
    rw [show (∑ k ∈ Finset.range n, aSeq k ^ 2) / (n : ℝ) =
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2 by ring] at h2
    have hpow : Real.cosh (lam * a) ^ n =
        Real.exp ((n : ℝ) * Real.log (Real.cosh (lam * a))) := by
      rw [Real.exp_nat_mul, Real.exp_log (Real.cosh_pos _)]
    have h3 : P.real {ω | x ≤ ‖M n ω‖} ≤
        2 * Real.exp (-(lam * x)) * Real.exp ((n : ℝ) * Real.log (Real.cosh (lam * a))) :=
      h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq hpow)
        (mul_nonneg zero_le_two (Real.exp_pos _).le))
    rwa [mul_assoc, ← Real.exp_add, show -(lam * x) + (n : ℝ) * Real.log (Real.cosh (lam * a)) =
      -(lam * x - (n : ℝ) * Real.log (Real.cosh (lam * a))) by ring] at h3
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [zero_div, binaryEntropyRate_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · rcases eq_or_lt_of_le hxa with rfl | hx_lt
    · rw [div_self hna_pos.ne', binaryEntropyRate_one]
      have ht_bound : ∀ t : ℝ, 0 < t →
          P.real {ω | (n : ℝ) * a ≤ ‖M n ω‖} ≤
            2 * Real.exp (-((n : ℝ) * (t * 1 - Real.log (Real.cosh t)))) := fun t ht ↦ by
        have hlam := hexp_bound (t / a) (div_pos ht ha_pos).le
        rw [div_mul_cancel₀ _ ha_pos.ne'] at hlam
        have heq : (t / a) * ((n : ℝ) * a) - (n : ℝ) * Real.log (Real.cosh t) =
            (n : ℝ) * (t * 1 - Real.log (Real.cosh t)) := by
          field_simp [ha_pos.ne']
        rwa [heq] at hlam
      have hlim_inner : Tendsto (fun t : ℝ ↦ t * 1 - Real.log (Real.cosh t))
          atTop (𝓝 (Real.log 2)) := by
        have heq : (fun t : ℝ ↦ t * 1 - Real.log (Real.cosh t)) =
            fun t : ℝ ↦ Real.log 2 - Real.log (1 + Real.exp (-2 * t)) := funext fun t ↦ by
          have h1e : 0 < 1 + Real.exp (-2 * t) := by positivity
          have hcosh : Real.cosh t = Real.exp t * (1 + Real.exp (-2 * t)) / 2 := by
            rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
            congr 2
            ring_nf
          rw [mul_one, hcosh, Real.log_div (mul_pos (Real.exp_pos t) h1e).ne' two_ne_zero,
            Real.log_mul (Real.exp_pos t).ne' h1e.ne', Real.log_exp]
          ring
        rw [heq]
        have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
        have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (-2 * t))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-2 * t)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add hexp
          rw [add_zero] at h1
          simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
        simpa using (tendsto_const_nhds (x := Real.log 2)).sub hlog
      have hlim_outer : Tendsto
          (fun t : ℝ ↦ 2 * Real.exp (-((n : ℝ) * (t * 1 - Real.log (Real.cosh t)))))
          atTop (𝓝 (2 * Real.exp (-((n : ℝ) * Real.log 2)))) := by
        have harg : Tendsto (fun t : ℝ ↦ -((n : ℝ) * (t * 1 - Real.log (Real.cosh t))))
            atTop (𝓝 (-((n : ℝ) * Real.log 2))) := (hlim_inner.const_mul (n : ℝ)).neg
        simpa [Function.comp_def] using
          (Real.continuous_exp.continuousAt.tendsto.comp harg).const_mul 2
      refine ge_of_tendsto hlim_outer ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact ht_bound t ht
    · let u : ℝ := x / ((n : ℝ) * a)
      have hu : u ∈ Ioo 0 1 := ⟨div_pos hx_pos hna_pos, (div_lt_one hna_pos).mpr hx_lt⟩
      obtain ⟨heval, hart_pos⟩ := artanh_cramer_eval hu
      have hbound := hexp_bound (Real.artanh u / a) (div_pos hart_pos ha_pos).le
      rw [div_mul_cancel₀ _ ha_pos.ne'] at hbound
      have heq : (Real.artanh u / a) * x - (n : ℝ) * Real.log (Real.cosh (Real.artanh u)) =
          (n : ℝ) * binaryEntropyRate u := by
        rw [← heval]
        dsimp only [u]
        field_simp [hn_real.ne', ha_pos.ne']
      rwa [heq] at hbound

/-- **Vanishing tail beyond `n * a` (line 147 remark)**: if `M 0 =ᵐ[P] 0` and
`‖M (k + 1) - M k‖ ≤ aSeq k` a.s. for `k < n` in an arbitrary normed additive commutative group `E`,
then `P.real {ω | x ≤ ‖M n ω‖} = 0` whenever
`(n : ℝ) * Real.sqrt ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2) < x`. -/
theorem measureReal_norm_ge_eq_zero_of_mul_avg_lt {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] (M : ℕ → Ω → E) (hM0 : M 0 =ᵐ[P] 0)
    (n : ℕ) (aSeq : ℕ → ℝ)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ aSeq k)
    {x : ℝ}
    (hx : (n : ℝ) * Real.sqrt ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2) < x) :
    P.real {ω | x ≤ ‖M n ω‖} = 0 := by
  have hsum_le : ∑ k ∈ Finset.range n, aSeq k ≤
      (n : ℝ) * Real.sqrt ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2) := by
    rcases le_or_gt (∑ k ∈ Finset.range n, aSeq k) 0 with hneg | hpos
    · exact hneg.trans (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1 : ℝ)) aSeq
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        at hcs
      have hn_ne : (n : ℝ) ≠ 0 := by
        intro hn0
        have hn_zero : n = 0 := Nat.cast_eq_zero.mp hn0
        rw [hn_zero, Finset.range_zero, Finset.sum_empty] at hpos
        exact lt_irrefl 0 hpos
      have hsq : (∑ k ∈ Finset.range n, aSeq k) ^ 2 ≤
          ((n : ℝ) * Real.sqrt ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        calc (∑ k ∈ Finset.range n, aSeq k) ^ 2
            ≤ (n : ℝ) * ∑ k ∈ Finset.range n, aSeq k ^ 2 := hcs
          _ = (n : ℝ) ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, aSeq k ^ 2) := by
              field_simp [hn_ne]
      exact (sq_le_sq₀ hpos.le (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))).mp hsq
  have hae_lt : ∀ᵐ ω ∂P, ‖M n ω‖ < x := by
    filter_upwards [norm_martingale_le_sum_ae M hM0 n aSeq hX_bdd] with ω hω
    exact hω.trans_lt (hsum_le.trans_lt hx)
  have hnull : P {ω | x ≤ ‖M n ω‖} = 0 := by
    rw [show {ω | x ≤ ‖M n ω‖} = {ω | ¬(‖M n ω‖ < x)} from by ext ω; simp [not_lt]]
    exact ae_iff.mp hae_lt
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Pinelis's tail inequality (`eq:Pinelis`)**: for any discrete-time martingale `M` taking values
in a real Hilbert space `E` with `M 0 =ᵐ[P] 0`, increment bounds `‖M (k + 1) - M k‖ ≤ aSeq k` a.s.
for `k < n`, `0 < ∑ k ∈ Finset.range n, aSeq k ^ 2`, and `0 ≤ x`,
`P.real {ω | x ≤ ‖M n ω‖} ≤ 2 * Real.exp (-(x ^ 2 / (2 * ∑ k ∈ Finset.range n, aSeq k ^ 2)))`. -/
theorem measureReal_norm_ge_le_pinelis {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0) (n : ℕ) (aSeq : ℕ → ℝ)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ aSeq k)
    (hσ : 0 < ∑ k ∈ Finset.range n, aSeq k ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ ‖M n ω‖} ≤
      2 * Real.exp (-(x ^ 2 / (2 * ∑ k ∈ Finset.range n, aSeq k ^ 2))) := by
  let σ2 : ℝ := ∑ k ∈ Finset.range n, aSeq k ^ 2
  let lam : ℝ := x / σ2
  have hlam : 0 ≤ lam := div_nonneg hx hσ.le
  have h1 := measureReal_norm_ge_le_exp_mul_prod_cosh hM hM0 n aSeq hX_bdd (x := x) hlam
  have hprod : ∏ k ∈ Finset.range n, Real.cosh (lam * aSeq k) ≤
      Real.exp (lam ^ 2 / 2 * σ2) := by
    calc ∏ k ∈ Finset.range n, Real.cosh (lam * aSeq k)
        ≤ ∏ k ∈ Finset.range n, Real.exp ((lam * aSeq k) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.cosh_pos _).le) fun k _ ↦
            Real.cosh_le_exp_half_sq (lam * aSeq k)
      _ = Real.exp (∑ k ∈ Finset.range n, (lam * aSeq k) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (lam ^ 2 / 2 * σ2) := by
          congr 1
          simp only [σ2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg zero_le_two (Real.exp_pos _).le))
  rw [mul_assoc, ← Real.exp_add] at h2
  have hexp : -(lam * x) + lam ^ 2 / 2 * σ2 = -(x ^ 2 / (2 * σ2)) := by
    dsimp only [lam]
    field_simp [hσ.ne']
    ring
  rwa [hexp] at h2

end TailInequalities

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` -/

section Witness

private noncomputable def fin3LdCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureFin3LdCoin : IsProbabilityMeasure fin3LdCoin := by
  rw [fin3LdCoin]
  infer_instance

private noncomputable def fin3LdUnif : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • Measure.count

private instance instIsProbabilityMeasureFin3LdUnif : IsProbabilityMeasure fin3LdUnif := by
  refine ⟨?_⟩
  rw [fin3LdUnif]
  simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  norm_num [one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def fin3LdMeasure : Measure (Bool × Fin 3) :=
  fin3LdCoin.prod fin3LdUnif

private instance instIsProbabilityMeasureFin3Ld : IsProbabilityMeasure fin3LdMeasure := by
  rw [fin3LdMeasure]
  infer_instance

private def fin3LdFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Bool × Fin 3)) where
  seq k :=
    if k = 0 then ⊥
    else if k = 1 then MeasurableSpace.comap Prod.fst inferInstance
    else inferInstance
  mono' := by
    intro i j hij
    dsimp only
    split_ifs with hi0 hi1 hj0 hj1
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact (measurable_fst : Measurable (Prod.fst : Bool × Fin 3 → Bool)).comap_le
      | omega
  le' k := by
    split_ifs
    · exact bot_le
    · exact (measurable_fst : Measurable (Prod.fst : Bool × Fin 3 → Bool)).comap_le
    · exact le_rfl

private noncomputable def fin3LdVec (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  match j with
  | 0 => !₂[0, 1, 0]
  | 1 => !₂[0, -1, 2]
  | 2 => !₂[0, 0, -2]

private noncomputable def fin3LdMartingale :
    ℕ → (Bool × Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0 => fun _ ↦ 0
  | 1 => fun p ↦ if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0]
  | _ + 2 => fun p ↦ (if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0]) + fin3LdVec p.2

private lemma fin3LdVec_sum_zero : fin3LdVec 0 + fin3LdVec 1 + fin3LdVec 2 = 0 := by
  ext i
  fin_cases i <;> simp [fin3LdVec]

private lemma fin3LdMartingale_martingale :
    Martingale fin3LdMartingale fin3LdFiltration fin3LdMeasure := by
  classical
  have hadp : StronglyAdapted fin3LdFiltration fin3LdMartingale := fun k ↦ by
    rcases k with _ | _ | k
    · change StronglyMeasurable[⊥] (fun _ : Bool × Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      exact stronglyMeasurable_zero
    · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun p : Bool × Fin 3 ↦ if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0])
      exact StronglyMeasurable.ite
        ((measurable_iff_comap_le.mpr le_rfl) (measurableSet_singleton true))
        stronglyMeasurable_const stronglyMeasurable_const
    · change StronglyMeasurable[inferInstance] (fin3LdMartingale (k + 2))
      exact StronglyMeasurable.of_discrete
  have hint : ∀ k, Integrable (fin3LdMartingale k) fin3LdMeasure := fun k ↦ by
    refine Integrable.of_bound ((hadp k).mono (fin3LdFiltration.le k)).aestronglyMeasurable 4
      (.of_forall fun p ↦ ?_)
    rcases k with _ | _ | k
    · simp [fin3LdMartingale]
    · rcases p with ⟨_ | _, _⟩ <;>
        simp [fin3LdMartingale, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    · have h1 : ‖if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0]‖ ≤ 1 := by
        cases p.1 <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have h2 : ‖fin3LdVec p.2‖ ≤ 3 := by
        rcases p with ⟨_, j⟩
        fin_cases j
        · simp [fin3LdVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        · simp only [fin3LdVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
          norm_num
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        · simp only [fin3LdVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
          norm_num
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact (norm_add_le _ _).trans (by linarith)
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  have hstep : ∀ k, ∀ B, MeasurableSet[fin3LdFiltration k] B →
      ∫ p in B, fin3LdMartingale k p ∂fin3LdMeasure =
        ∫ p in B, fin3LdMartingale (k + 1) p ∂fin3LdMeasure := by
    intro k B hB
    rcases k with _ | _ | k
    · change MeasurableSet[⊥] B at hB
      rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, fin3LdMartingale, integral_zero]
        symm
        have h1 : Integrable (fun p : Bool × Fin 3 ↦
            if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0])
            (fin3LdCoin.prod fin3LdUnif) := by
          simpa only [fin3LdMeasure, fin3LdMartingale] using hint 1
        rw [fin3LdMeasure]
        change ∫ p : Bool × Fin 3,
          (if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0])
          ∂(fin3LdCoin.prod fin3LdUnif) = 0
        rw [integral_prod _ h1]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          fin3LdCoin, ProbabilityTheory.integral_bernoulliMeasure]
        ext i
        fin_cases i <;> simp
        norm_num
    · change MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] B at hB
      rcases hB with ⟨S, hS, rfl⟩
      refine Eq.symm (sub_eq_zero.mp ?_)
      rw [← integral_sub (hint 2).integrableOn (hint 1).integrableOn]
      have hdiff : (fun p : Bool × Fin 3 ↦
          fin3LdMartingale 2 p - fin3LdMartingale 1 p) = fun p ↦ fin3LdVec p.2 := by
        ext p i
        simp [fin3LdMartingale]
      rw [hdiff, ← integral_indicator (measurable_fst hS)]
      rw [show ((Prod.fst ⁻¹' S).indicator fun p : Bool × Fin 3 ↦ fin3LdVec p.2) =
          fun p ↦ (if p.1 ∈ S then (1 : ℝ) else 0) • fin3LdVec p.2 from by
        ext p i
        by_cases hp : p.1 ∈ S <;> simp [hp]]
      dsimp only
      rw [fin3LdMeasure,
        integral_prod_smul (fun b : Bool ↦ if b ∈ S then (1 : ℝ) else 0) fin3LdVec]
      have hsum : ∫ j : Fin 3, fin3LdVec j ∂fin3LdUnif = 0 := by
        rw [fin3LdUnif, integral_smul_measure, integral_fintype]
        · simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
            Fin.sum_univ_three]
          rw [fin3LdVec_sum_zero, smul_zero]
        · exact Integrable.of_finite
      rw [hsum, smul_zero]
    · rfl
  have heq : ∀ A, MeasurableSet[fin3LdFiltration s] A →
      ∫ p in A, fin3LdMartingale s p ∂fin3LdMeasure =
        ∫ p in A, fin3LdMartingale t p ∂fin3LdMeasure := by
    intro A hA
    induction t, hst using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact ih.trans (hstep m A (fin3LdFiltration.mono hm A hA))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (fin3LdFiltration.le s) (hint t)
    (fun _ _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ heq A hA)
    (hadp s).aestronglyMeasurable).symm

/-- **Concrete 3D non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`**: constructs a genuine
non-planar 2-step martingale `M` in `ℝ³` satisfying all hypotheses of
`VectorMartingale.measureReal_norm_ge_le_large_deviation_tail`,
`VectorMartingale.measureReal_norm_ge_le_pinelis`, and
`VectorMartingale.measureReal_norm_ge_eq_zero_of_mul_avg_lt` simultaneously, with
`0 < P.real {ω | 2 ≤ ‖M 2 ω‖} < 1`. -/
theorem exists_nontrivial_largeDeviation_witness_finThree :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → EuclideanSpace ℝ (Fin 3)) (aSeq : ℕ → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      Martingale M ℱ P ∧
      (M 0 =ᵐ[P] 0) ∧
      (∀ k < 2, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ aSeq k) ∧
      0 < Real.sqrt ((1 / (2 : ℝ)) * ∑ k ∈ Finset.range 2, aSeq k ^ 2) ∧
      0 < ∑ k ∈ Finset.range 2, aSeq k ^ 2 ∧
      (2 : ℝ) ≤ (2 : ℝ) * Real.sqrt ((1 / (2 : ℝ)) * ∑ k ∈ Finset.range 2, aSeq k ^ 2) ∧
      (2 : ℝ) * Real.sqrt ((1 / (2 : ℝ)) * ∑ k ∈ Finset.range 2, aSeq k ^ 2) < 4 ∧
      (∃ ω₀ ω₁ ω₂ : Ω,
        LinearIndependent ℝ ![M 1 ω₀, M 2 ω₁ - M 1 ω₁, M 2 ω₂ - M 1 ω₂]) ∧
      0 < P.real {ω | (2 : ℝ) ≤ ‖M 2 ω‖} ∧
      P.real {ω | (2 : ℝ) ≤ ‖M 2 ω‖} < 1 ∧
      P.real {ω | (2 : ℝ) ≤ ‖M 2 ω‖} ≤
        2 * Real.exp (-((2 : ℝ) * binaryEntropyRate
          ((2 : ℝ) / ((2 : ℝ) *
            Real.sqrt ((1 / (2 : ℝ)) * ∑ k ∈ Finset.range 2, aSeq k ^ 2))))) ∧
      P.real {ω | (2 : ℝ) ≤ ‖M 2 ω‖} ≤
        2 * Real.exp (-((2 : ℝ) ^ 2 / (2 * ∑ k ∈ Finset.range 2, aSeq k ^ 2))) ∧
      P.real {ω | (4 : ℝ) ≤ ‖M 2 ω‖} = 0 := by
  let aSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else Real.sqrt 5
  have hM0 : fin3LdMartingale 0 =ᵐ[fin3LdMeasure] 0 := .of_forall fun _ ↦ rfl
  have hX_bdd : ∀ k < 2, ∀ᵐ p ∂fin3LdMeasure,
      ‖fin3LdMartingale (k + 1) p - fin3LdMartingale k p‖ ≤ aSeq k := by
    intro k hk
    refine .of_forall fun ⟨b, j⟩ ↦ ?_
    have hsq_le : ‖fin3LdMartingale (k + 1) (b, j) - fin3LdMartingale k (b, j)‖ ^ 2 ≤
        aSeq k ^ 2 := by
      interval_cases k
      · simp only [fin3LdMartingale, sub_zero, aSeq, ↓reduceIte, one_pow]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        cases b <;> norm_num
      · rw [show fin3LdMartingale 2 (b, j) - fin3LdMartingale 1 (b, j) = fin3LdVec j from by
          simp [fin3LdMartingale]]
        simp only [aSeq, one_ne_zero, ↓reduceIte, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        fin_cases j <;> simp [fin3LdVec] <;> norm_num
    have ha_nn : 0 ≤ aSeq k := by dsimp only [aSeq]; split_ifs <;> positivity
    exact (sq_le_sq₀ (norm_nonneg _) ha_nn).mp hsq_le
  have hsum_sq : ∑ k ∈ Finset.range 2, aSeq k ^ 2 = 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [aSeq, ↓reduceIte, one_ne_zero, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have ha_val : Real.sqrt ((1 / (2 : ℝ)) * ∑ k ∈ Finset.range 2, aSeq k ^ 2) = Real.sqrt 3 := by
    rw [hsum_sq]
    norm_num
  have ha_pos : 0 < Real.sqrt ((1 / (2 : ℝ)) * ∑ k ∈ Finset.range 2, aSeq k ^ 2) := by
    rw [ha_val]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hσ_pos : 0 < ∑ k ∈ Finset.range 2, aSeq k ^ 2 := by
    rw [hsum_sq]
    norm_num
  have h2_le :
      (2 : ℝ) ≤ (2 : ℝ) * Real.sqrt ((1 / (2 : ℝ)) * ∑ k ∈ Finset.range 2, aSeq k ^ 2) := by
    rw [ha_val]
    have h1_lt : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have h_lt_4 : (2 : ℝ) * Real.sqrt ((1 / (2 : ℝ)) * ∑ k ∈ Finset.range 2, aSeq k ^ 2) < 4 := by
    rw [ha_val]
    have hlt2 : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hmem_iff : ∀ p : Bool × Fin 3, (2 : ℝ) ≤ ‖fin3LdMartingale 2 p‖ ↔ p.2 = 1 ∨ p.2 = 2 := by
    rintro ⟨b, j⟩
    have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 3), (2 : ℝ) ≤ ‖x‖ ↔ (4 : ℝ) ≤ ‖x‖ ^ 2 := fun x ↦ by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
      exact (sq_le_sq₀ (by norm_num) (norm_nonneg x)).symm
    rw [hnorm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    cases b <;> fin_cases j <;> simp [fin3LdMartingale, fin3LdVec] <;> norm_num
  have hset : {p : Bool × Fin 3 | (2 : ℝ) ≤ ‖fin3LdMartingale 2 p‖} =
      Set.univ ×ˢ ({(1 : Fin 3), 2} : Set (Fin 3)) := by
    ext ⟨b, j⟩
    simp [hmem_iff]
  have hprob : fin3LdMeasure.real {p | (2 : ℝ) ≤ ‖fin3LdMartingale 2 p‖} = 2 / 3 := by
    rw [hset, measureReal_def, fin3LdMeasure, Measure.prod_prod, measure_univ, one_mul,
      fin3LdUnif, smul_apply, smul_eq_mul,
      show ({(1 : Fin 3), 2} : Set (Fin 3)) = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) by
        simp, Measure.count_apply_finset]
    norm_num [one_div]
  refine ⟨Bool × Fin 3, inferInstance, fin3LdMeasure, fin3LdFiltration, fin3LdMartingale, aSeq,
    inferInstance, fin3LdMartingale_martingale, hM0, hX_bdd, ha_pos, hσ_pos, h2_le, h_lt_4,
    ⟨(true, 0), (true, 0), (true, 2), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_three] at hc
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hc
      simpa [fin3LdMartingale, fin3LdVec] using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hc
      simpa [fin3LdMartingale, fin3LdVec] using h
    have hc2 : c 2 = 0 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hc
      have h' : -2 * c 2 = 0 := by simpa [fin3LdMartingale, fin3LdVec] using h
      linarith
    fin_cases i <;> [exact hc0; exact hc1; exact hc2]
  · rw [hprob]; norm_num
  · rw [hprob]; norm_num
  · exact measureReal_norm_ge_le_large_deviation_tail fin3LdMartingale_martingale hM0 2 aSeq
      hX_bdd ha_pos (by norm_num) h2_le
  · exact measureReal_norm_ge_le_pinelis fin3LdMartingale_martingale hM0 2 aSeq hX_bdd hσ_pos
      (by norm_num)
  · exact measureReal_norm_ge_eq_zero_of_mul_avg_lt fin3LdMartingale hM0 2 aSeq hX_bdd h_lt_4

end Witness

end VectorMartingale

end Papers.arxiv_2610_31449

end
